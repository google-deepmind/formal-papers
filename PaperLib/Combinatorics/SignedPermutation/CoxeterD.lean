module

public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.GroupTheory.Coxeter.ExchangeCondition

/-!
# Type-$D_n$ Coxeter Structure on Even-Signed Permutations

This module equips the even-signed hyperoctahedral subgroup `SignedPerm.typeDSubgroup n` ($D_n
\trianglelefteq B_n$) for `2 ≤ n` with its canonical type-$D_n$ Coxeter group structure over
`(TauCeti.DynkinType.D n).coxeterMatrix`, constructed via Bourbaki's exchange condition
(`CoxeterSystem.ofExchange`).

Note that `(TauCeti.DynkinType.D n).coxeterMatrix` is used rather than `CoxeterMatrix.D n`, as
`CoxeterMatrix.D n` retains an extraneous edge between the two fork nodes for `4 ≤ n` (see
`TauCeti.DynkinType.coxeterMatrix_D_ne_coxeterMatrix_D`).

## Main declarations

- `SignedPerm.forkGen`, `SignedPerm.forkGen_eq_swapGen_mul_flipGen_mul_flipGen`,
  `SignedPerm.forkGen_mem_typeDSubgroup`, `SignedPerm.swapGen_mem_typeDSubgroup`: the fork
  reflection $\varrho_{0,1} = s_0 t_0 t_1 \in D_n$ swapping and negating the first two coordinates,
  together with `typeDSubgroup` membership of `forkGen` and `swapGen`.
- `SignedPerm.typeDSimpleRev`, `SignedPerm.typeDSimple`,
  `SignedPerm.orderOf_typeDSimpleRev_mul_typeDSimpleRev`,
  `SignedPerm.orderOf_typeDSimple_mul_typeDSimple`: reversed-index simple reflections
  (`0 ↦ forkGen`, `k + 1 ↦ swapGen k`) and Bourbaki-indexed simple reflections in
  `typeDSubgroup n` (`2 ≤ n`), with exact pairwise product orders matching
  `(TauCeti.DynkinType.D n).coxeterMatrix`.
- `SignedPerm.invCountD`, `SignedPerm.invCount_eq_invCountD_add_negCount`,
  `SignedPerm.invCountD_eq_card_inversions_add_sum_perm_val`,
  `SignedPerm.invCountD_eq_zero_iff_of_mem_typeDSubgroup`, `SignedPerm.invCountD_mul_swapGen`,
  `SignedPerm.invCountD_mul_forkGen`, `SignedPerm.invCountD_le`: intrinsic type-$D$ inversion
  count, relation to `invCount` and `negCount`, generator step laws, and $n(n - 1)$ upper bound.
- `SignedPerm.typeDLongestElement`, `SignedPerm.invCountD_typeDLongestElement`,
  `SignedPerm.eq_typeDLongestElement_of_invCountD_eq`: longest element of `typeDSubgroup n`
  (`2 ≤ n`), equal to $-I$ for even $n$ and $-I \cdot t_0$ for odd $n$, of length $n(n - 1)$.
- `SignedPerm.typeDCoxeterSystem`, `SignedPerm.typeDCoxeterSystemRev`,
  `SignedPerm.typeDCoxeterSystem_length_eq_invCountD`,
  `SignedPerm.typeDCoxeterSystemRev_length_eq_invCountD`,
  `SignedPerm.isRightDescent_typeDCoxeterSystemRev_zero_iff`,
  `SignedPerm.isRightDescent_typeDCoxeterSystemRev_succ_iff`,
  `SignedPerm.natDegree_poincarePolynomial_typeDCoxeterSystem`,
  `SignedPerm.leadingCoeff_poincarePolynomial_typeDCoxeterSystem`,
  `SignedPerm.isEmpty_coxeterSystem_typeDSubgroup_one`: type-$D_n$ Coxeter systems for `2 ≤ n`,
  length and right-descent characterizations, Poincaré polynomial degree and monicity, boundary
  non-existence at `n = 1`, and concrete witnesses on `typeDSubgroup 3` and `typeDSubgroup 4`.

## References

* Saúl A. Blanco, Charles Buehrle, *Presentations of Coxeter groups of type $A$, $B$, and $D$
  using prefix-reversal generators*, arXiv:2010.13274 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SignedPerm

section Generators

variable {n : ℕ}

/-- The type-$D$ fork reflection $\tilde{s}_0 = \varrho_{0,1} \in B_n$ for `2 ≤ n`, swapping
coordinates `0` and `1` and negating both while fixing all coordinates `k ≥ 2`. -/
def forkGen {n : ℕ} (hn : 2 ≤ n) : SignedPerm n :=
  signedRevRange (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩

lemma forkGen_def (hn : 2 ≤ n) :
    forkGen hn = signedRevRange (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := rfl

@[simp, grind =] lemma forkGen_perm (hn : 2 ≤ n) :
    (forkGen hn).perm = revRangePerm (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := rfl

/-- The underlying permutation of `forkGen hn` is `Equiv.swap ⟨0, _⟩ ⟨1, _⟩`. -/
theorem forkGen_perm_eq_swap (hn : 2 ≤ n) :
    (forkGen hn).perm = Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ := by
  ext k
  rw [forkGen_perm, val_revRangePerm, Equiv.swap_apply_def]
  by_cases h0 : k = ⟨0, by omega⟩
  · subst h0; simp
  · by_cases h1 : k = ⟨1, by omega⟩
    · subst h1; simp
    · simp only [h0, h1, ↓reduceIte, Fin.le_def]
      simp only [Fin.ext_iff] at h0 h1
      change k.val ≠ 0 at h0
      change k.val ≠ 1 at h1
      split_ifs <;> omega

@[simp, grind =] lemma forkGen_sign (hn : 2 ≤ n) (k : Fin n) :
    (forkGen hn).sign k = decide (k.val ≤ 1) := by
  rw [forkGen_def, signedRevRange_sign]; simp [Fin.le_def]

/-- Decomposition of the fork reflection as `swapGen 0 * flipGen 0 * flipGen 1`. -/
theorem forkGen_eq_swapGen_mul_flipGen_mul_flipGen (hn : 2 ≤ n) :
    forkGen hn = swapGen ⟨0, by omega⟩ * flipGen ⟨0, by omega⟩ * flipGen ⟨1, by omega⟩ := by
  refine SignedPerm.ext (by rw [forkGen_perm_eq_swap]; simp) (funext fun k ↦ ?_)
  simp only [forkGen_sign, mul_sign, flipGen_perm, Equiv.Perm.one_apply, swapGen_sign,
    Bool.false_xor, flipGen_sign, Fin.ext_iff]
  (by_cases hk0 : k.val = 0 <;> by_cases hk1 : k.val = 1 <;> simp [hk0, hk1]); omega

/-- The fork reflection `forkGen hn` is an involution. -/
@[simp, grind =] theorem forkGen_mul_self (hn : 2 ≤ n) : forkGen hn * forkGen hn = 1 :=
  signedRevRange_mul_self _ _

@[simp, grind =] lemma forkGen_inv (hn : 2 ≤ n) : (forkGen hn)⁻¹ = forkGen hn :=
  inv_eq_iff_mul_eq_one.mpr (forkGen_mul_self hn)

@[simp, grind =] lemma mul_forkGen_mul_self (hn : 2 ≤ n) (w : SignedPerm n) :
    w * forkGen hn * forkGen hn = w := by
  rw [mul_assoc, forkGen_mul_self, mul_one]

/-- The fork reflection `forkGen hn` is distinct from the identity `1`. -/
@[simp] theorem forkGen_ne_one (hn : 2 ≤ n) : forkGen hn ≠ 1 := fun h ↦ by
  have hs := congrArg (fun x : SignedPerm n ↦ x.sign ⟨0, by omega⟩) h; simp at hs

/-- The fork reflection `forkGen hn` has exactly `2` negative coordinates. -/
@[simp, grind =] theorem negCount_forkGen (hn : 2 ≤ n) : (forkGen hn).negCount = 2 := by
  rw [forkGen_def, negCount_signedRevRange]; simp

/-- The fork reflection `forkGen hn` belongs to the even-signed subgroup `typeDSubgroup n`. -/
theorem forkGen_mem_typeDSubgroup (hn : 2 ≤ n) : forkGen hn ∈ typeDSubgroup n := by
  rw [mem_typeDSubgroup_iff, negCount_forkGen]; exact ⟨1, rfl⟩

/-- Signed values of `forkGen hn`: `[-2, -1, 3, ..., n]`. -/
theorem signedVal_forkGen (hn : 2 ≤ n) (k : Fin n) :
    (forkGen hn).signedVal k =
      if k.val = 0 then -2 else if k.val = 1 then -1 else (k.val : ℤ) + 1 := by
  rw [signedVal_def, forkGen_sign, forkGen_perm, val_revRangePerm]
  simp only [Fin.le_def, decide_eq_true_eq]
  (by_cases h0 : k.val = 0 <;> by_cases h1 : k.val = 1 <;>
    by_cases hle : k.val ≤ 1 <;> simp [h0, h1, hle]); omega

/-- Right multiplication by `forkGen hn` swaps coordinates `0` and `1` and negates both, while
preserving all coordinates `k ≥ 2`. -/
theorem signedVal_mul_forkGen (hn : 2 ≤ n) (w : SignedPerm n) (k : Fin n) :
    (w * forkGen hn).signedVal k =
      if k.val = 0 then -w.signedVal ⟨1, by omega⟩
      else if k.val = 1 then -w.signedVal ⟨0, by omega⟩
      else w.signedVal k := by
  rw [signedVal_mul, forkGen_sign]
  have hp : (forkGen hn).perm k =
      if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then ⟨0, by omega⟩ else k := by
    ext
    rw [forkGen_perm, val_revRangePerm]
    simp only [Fin.le_def]
    split_ifs <;> simp <;> omega
  rw [hp]
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases h1 : k.val = 1
    · simp [h1]
    · have hge : ¬ k.val ≤ 1 := by omega
      simp [h0, h1, hge]

/-- Right multiplication by an adjacent swap `swapGen i` preserves `negCount`. -/
@[simp, grind =] theorem negCount_mul_swapGen (w : SignedPerm n) (i : Fin (n - 1)) :
    (w * swapGen i).negCount = w.negCount := by
  rw [negCount_def, negCount_def]
  exact Finset.card_equiv (swapGen i).perm fun k ↦ by simp [isNegative_iff]

/-- Every adjacent swap `swapGen i` has `0` negative coordinates. -/
@[simp, grind =] theorem negCount_swapGen (i : Fin (n - 1)) : (swapGen i).negCount = 0 := by
  simpa using negCount_mul_swapGen (1 : SignedPerm n) i

/-- Every adjacent swap `swapGen i` belongs to `typeDSubgroup n`. -/
theorem swapGen_mem_typeDSubgroup (i : Fin (n - 1)) : swapGen i ∈ typeDSubgroup n := by
  rw [mem_typeDSubgroup_iff, negCount_swapGen]; exact Even.zero

/-- In `SignedPerm n` (`2 ≤ n`), `forkGen hn` commutes with `swapGen k` whenever `k.val ≠ 1`
(i.e. at the other fork node `k = 0` and at all non-adjacent chain nodes `2 ≤ k`). -/
theorem forkGen_mul_swapGen_comm (hn : 2 ≤ n) {k : Fin (n - 1)} (hk : k.val ≠ 1) :
    forkGen hn * swapGen k = swapGen k * forkGen hn := by
  refine eq_of_forall_signedVal fun x ↦ ?_
  rw [signedVal_mul_swapGen, signedVal_mul_forkGen, signedVal_forkGen]
  have hp := val_swapGen_perm k x
  have hs0 : (swapGen k).signedVal ⟨0, by omega⟩ = if k.val = 0 then 2 else 1 := by
    rw [signedVal_def, swapGen_sign, val_swapGen_perm]
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · simp [hk0, Ne.symm hk0]
  have hs1 : (swapGen k).signedVal ⟨1, by omega⟩ = if k.val = 0 then 1 else 2 := by
    rw [signedVal_def, swapGen_sign, val_swapGen_perm]
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · simp [hk0, Ne.symm hk]
  have hsx : (swapGen k).signedVal x = (((swapGen k).perm x).val : ℤ) + 1 := by
    simp [signedVal_def]
  rw [hs0, hs1, hsx, hp]
  (by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;> by_cases hk0 : k.val = 0 <;>
    by_cases hxk : x.val = k.val <;> by_cases hxk1 : x.val = k.val + 1 <;>
    simp [hx0, hx1, hk0, hk, Ne.symm hk, hxk, hxk1])
  all_goals omega

/-- In `SignedPerm n` (`3 ≤ n`), `forkGen` and the branch transposition `swapGen 1` satisfy the
braid relation of order `3`. -/
theorem forkGen_swapGen_one_braid {n : ℕ} (hn3 : 3 ≤ n) :
    let hn : 2 ≤ n := by omega
    forkGen hn * swapGen ⟨1, by omega⟩ * forkGen hn =
      swapGen ⟨1, by omega⟩ * forkGen hn * swapGen ⟨1, by omega⟩ := by
  intro hn
  let j1 : Fin (n - 1) := ⟨1, by omega⟩
  refine eq_of_forall_signedVal fun x ↦ ?_
  change (forkGen hn * swapGen j1 * forkGen hn).signedVal x =
    (swapGen j1 * forkGen hn * swapGen j1).signedVal x
  have hp : ∀ y : Fin n, ((swapGen j1).perm y).val =
      if y.val = 1 then 2 else if y.val = 2 then 1 else y.val :=
    fun y ↦ val_swapGen_perm j1 y
  have hsv : ∀ y : Fin n, (swapGen j1).signedVal y = (((swapGen j1).perm y).val : ℤ) + 1 :=
    fun y ↦ by simp [signedVal_def]
  simp only [signedVal_mul_forkGen, signedVal_mul_swapGen, signedVal_forkGen, hsv, hp]
  by_cases hx0 : x.val = 0 <;> by_cases hx1 : x.val = 1 <;> by_cases hx2 : x.val = 2 <;>
    simp [hx0, hx1, hx2]

/-- Reversed-index simple reflections in `typeDSubgroup n` for `2 ≤ n`: index `0` is the fork
reflection `forkGen hn`, and index `k + 1` is `swapGen k`. -/
def typeDSimpleRev {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : typeDSubgroup n :=
  if _ : i.val = 0 then
    ⟨forkGen hn, forkGen_mem_typeDSubgroup hn⟩
  else
    ⟨swapGen ⟨i.val - 1, by omega⟩, swapGen_mem_typeDSubgroup _⟩

lemma typeDSimpleRev_def (hn : 2 ≤ n) (i : Fin n) :
    typeDSimpleRev hn i =
      if _ : i.val = 0 then
        ⟨forkGen hn, forkGen_mem_typeDSubgroup hn⟩
      else
        ⟨swapGen ⟨i.val - 1, by omega⟩, swapGen_mem_typeDSubgroup _⟩ := rfl

@[simp, grind =] lemma coe_typeDSimpleRev_zero (hn : 2 ≤ n) (h0 : 0 < n) :
    ((typeDSimpleRev hn ⟨0, h0⟩ : typeDSubgroup n) : SignedPerm n) = forkGen hn := rfl

@[simp, grind =] lemma coe_typeDSimpleRev_ofNat_zero {m : ℕ} (hn : 2 ≤ m + 1) :
    ((typeDSimpleRev hn 0 : typeDSubgroup (m + 1)) : SignedPerm (m + 1)) = forkGen hn := rfl

@[simp, grind =] lemma coe_typeDSimpleRev_succ (hn : 2 ≤ n) (k : ℕ) (hk : k + 1 < n) :
    ((typeDSimpleRev hn ⟨k + 1, hk⟩ : typeDSubgroup n) : SignedPerm n) =
      swapGen ⟨k, by omega⟩ := rfl

@[simp, grind =] lemma coe_typeDSimpleRev_succ_fin {m : ℕ} (hn : 2 ≤ m + 1) (k : Fin m) :
    ((typeDSimpleRev hn k.succ : typeDSubgroup (m + 1)) : SignedPerm (m + 1)) =
      swapGen (n := m + 1) k := rfl

lemma coe_typeDSimpleRev_of_val_eq_zero (hn : 2 ≤ n) {i : Fin n} (hi : i.val = 0) :
    ((typeDSimpleRev hn i : typeDSubgroup n) : SignedPerm n) = forkGen hn := by
  rw [typeDSimpleRev_def, dite_eq_left]; exact hi

lemma coe_typeDSimpleRev_of_val_ne_zero (hn : 2 ≤ n) {i : Fin n} (hi : i.val ≠ 0) :
    ((typeDSimpleRev hn i : typeDSubgroup n) : SignedPerm n) =
      swapGen ⟨i.val - 1, by omega⟩ := by
  rw [typeDSimpleRev_def, dite_eq_right]; exact hi

/-- Every reversed type-$D$ simple reflection is an involution in `typeDSubgroup n`. -/
@[simp, grind =] theorem typeDSimpleRev_mul_self (hn : 2 ≤ n) (i : Fin n) :
    typeDSimpleRev hn i * typeDSimpleRev hn i = 1 := by
  ext : 1
  by_cases hi : i.val = 0 <;>
    simp [coe_typeDSimpleRev_of_val_eq_zero, coe_typeDSimpleRev_of_val_ne_zero, hi]

@[simp, grind =] lemma typeDSimpleRev_inv (hn : 2 ≤ n) (i : Fin n) :
    (typeDSimpleRev hn i)⁻¹ = typeDSimpleRev hn i :=
  inv_eq_iff_mul_eq_one.mpr (typeDSimpleRev_mul_self hn i)

@[simp, grind =] lemma mul_typeDSimpleRev_mul_self (hn : 2 ≤ n) (w : typeDSubgroup n) (i : Fin n) :
    w * typeDSimpleRev hn i * typeDSimpleRev hn i = w := by
  rw [mul_assoc, typeDSimpleRev_mul_self, mul_one]

/-- No reversed type-$D$ simple reflection equals `1`. -/
@[simp] theorem typeDSimpleRev_ne_one (hn : 2 ≤ n) (i : Fin n) : typeDSimpleRev hn i ≠ 1 := by
  intro h
  have hc := congrArg (Subtype.val : typeDSubgroup n → SignedPerm n) h
  by_cases hi : i.val = 0
  · rw [coe_typeDSimpleRev_of_val_eq_zero hn hi] at hc; exact forkGen_ne_one hn hc
  · rw [coe_typeDSimpleRev_of_val_ne_zero hn hi] at hc; exact swapGen_ne_one _ hc

/-- Distinct indices yield distinct reversed type-$D$ simple reflections. -/
theorem typeDSimpleRev_injective (hn : 2 ≤ n) : Function.Injective (typeDSimpleRev hn) := by
  intro i j hij
  have hc := congrArg (Subtype.val : typeDSubgroup n → SignedPerm n) hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · rw [coe_typeDSimpleRev_of_val_eq_zero hn hi, coe_typeDSimpleRev_of_val_ne_zero hn hj] at hc
    have hs := congrArg (fun x : SignedPerm n ↦ x.sign ⟨0, by omega⟩) hc; simp at hs
  · rw [coe_typeDSimpleRev_of_val_ne_zero hn hi, coe_typeDSimpleRev_of_val_eq_zero hn hj] at hc
    have hs := congrArg (fun x : SignedPerm n ↦ x.sign ⟨0, by omega⟩) hc; simp at hs
  · rw [coe_typeDSimpleRev_of_val_ne_zero hn hi, coe_typeDSimpleRev_of_val_ne_zero hn hj] at hc
    have hk := congrArg Fin.val (swapGen_injective hc)
    dsimp only at hk; exact Fin.ext (by omega)

/-- Node-reindexing equivalence between `Fin (TauCeti.DynkinType.D n).rank`
(definitionally `Fin n`) and `Fin n` (the identity, matching `CartanMatrix.D`'s ordering with fork
nodes at `0, 1` joined to `2`). -/
abbrev typeDRevEquiv (n : ℕ) : Fin (TauCeti.DynkinType.D n).rank ≃ Fin n := Equiv.refl _

/-- Simple reflections in `typeDSubgroup n` (`2 ≤ n`), matching
`(TauCeti.DynkinType.D n).coxeterMatrix`: `0 ↦ forkGen hn` and `k + 1 ↦ swapGen k`. -/
def typeDSimple {n : ℕ} (hn : 2 ≤ n) (i : Fin (TauCeti.DynkinType.D n).rank) : typeDSubgroup n :=
  typeDSimpleRev hn (typeDRevEquiv n i)

lemma typeDSimple_def (hn : 2 ≤ n) (i : Fin n) : typeDSimple hn i = typeDSimpleRev hn i := rfl

@[grind =] lemma typeDSimple_rev (hn : 2 ≤ n) (i : Fin n) :
    typeDSimple hn ((typeDRevEquiv n).symm i) = typeDSimpleRev hn i := rfl

/-- Every type-$D$ simple reflection is an involution. -/
@[simp, grind =] theorem typeDSimple_mul_self (hn : 2 ≤ n)
    (i : Fin (TauCeti.DynkinType.D n).rank) :
    typeDSimple hn i * typeDSimple hn i = 1 :=
  typeDSimpleRev_mul_self hn (typeDRevEquiv n i)

@[simp, grind =] lemma typeDSimple_inv (hn : 2 ≤ n) (i : Fin (TauCeti.DynkinType.D n).rank) :
    (typeDSimple hn i)⁻¹ = typeDSimple hn i :=
  inv_eq_iff_mul_eq_one.mpr (typeDSimple_mul_self hn i)

/-- No type-$D$ simple reflection equals `1`. -/
@[simp] theorem typeDSimple_ne_one (hn : 2 ≤ n) (i : Fin (TauCeti.DynkinType.D n).rank) :
    typeDSimple hn i ≠ 1 :=
  typeDSimpleRev_ne_one hn (typeDRevEquiv n i)

/-- Distinct indices yield distinct type-$D$ simple reflections. -/
theorem typeDSimple_injective (hn : 2 ≤ n) : Function.Injective (typeDSimple hn) :=
  fun _ _ h ↦ (typeDRevEquiv n).injective (typeDSimpleRev_injective hn h)

private lemma orderOf_involution_mul_commD {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hcomm : a * b = b * a) (hne : a * b ≠ 1) :
    orderOf (a * b) = 2 := by
  refine orderOf_eq_prime ?_ hne
  calc (a * b) ^ 2 = a * (b * a) * b := by rw [pow_two]; simp only [mul_assoc]
    _ = (a * a) * (b * b) := by rw [← hcomm]; simp only [mul_assoc]
    _ = 1 := by rw [ha, hb, mul_one]

private lemma orderOf_involution_mul_braidD {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hbraid : a * b * a = b * a * b) (hne : a * b ≠ 1) :
    orderOf (a * b) = 3 := by
  refine orderOf_eq_prime ?_ hne
  calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (a * b * a) * (a * b * a) := by rw [hbraid]
    _ = a * b * ((a * a) * (b * a)) := by simp only [mul_assoc]
    _ = a * (b * b) * a := by rw [ha, one_mul]; simp only [mul_assoc]
    _ = 1 := by rw [hb, mul_one, ha]

private lemma coxeterMatrixD_reindex_revPerm_apply {n : ℕ} (a b : Fin n) :
    ((TauCeti.DynkinType.D n).coxeterMatrix).reindex (typeDRevEquiv n) a b =
      if a = b then 1
      else if (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
          (1 ≤ a.val ∧ 1 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
        then 3 else 2 := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  rw [CoxeterMatrix.reindex_apply]
  have hrev_ne : (typeDRevEquiv n).symm a ≠ (typeDRevEquiv n).symm b :=
    fun h ↦ hab ((typeDRevEquiv n).symm.injective h)
  rw [TauCeti.DynkinType.coxeterMatrix_D_apply n hrev_ne, ite_eq_right hab]
  have hcartan : CartanMatrix.D n ((typeDRevEquiv n).symm a) ((typeDRevEquiv n).symm b) =
      if a = b then 2
      else if n ≤ 2 then 0
      else if a.val = 2 ∧ b.val < 2 then -1
      else if b.val = 2 ∧ a.val < 2 then -1
      else if a.val + 1 = b.val ∧ a.val ≥ 2 then -1
      else if b.val + 1 = a.val ∧ b.val ≥ 2 then -1
      else 0 := rfl
  rw [hcartan, ite_eq_right hab]
  clear hrev_ne hcartan
  have ha := a.isLt; have hb := b.isLt
  have hab_val : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  suffices hiff : ((if n ≤ 2 then (0 : ℤ)
      else if a.val = 2 ∧ b.val < 2 then -1
      else if b.val = 2 ∧ a.val < 2 then -1
      else if a.val + 1 = b.val ∧ a.val ≥ 2 then -1
      else if b.val + 1 = a.val ∧ b.val ≥ 2 then -1
      else 0) = 0) ↔
      ¬ ((a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
        (1 ≤ a.val ∧ 1 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))) by
    by_cases hr : (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2) ∨
        (1 ≤ a.val ∧ 1 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val))
    · rw [ite_eq_left hr, ite_eq_right (fun hc ↦ hiff.mp hc hr)]
    · rw [ite_eq_right hr, ite_eq_left (hiff.mpr hr)]
  (split_ifs <;> simp); all_goals omega

private lemma orderOf_forkGen_mul_swapGen (hn : 2 ≤ n) (k : Fin (n - 1)) :
    orderOf (forkGen hn * swapGen k) = if k.val = 1 then 3 else 2 := by
  have hk_lt := k.isLt
  have hne : forkGen hn * swapGen k ≠ 1 := fun h ↦ by
    have hs := congrArg (fun x : SignedPerm n ↦ x.sign ⟨0, by omega⟩) h
    have hp0 : ((swapGen k).perm ⟨0, by omega⟩).val ≤ 1 := by
      rw [val_swapGen_perm]
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · simp [Ne.symm hk0]
    simp only [mul_sign, forkGen_sign, swapGen_sign, Bool.xor_false, one_sign,
      decide_eq_false_iff_not] at hs
    exact hs hp0
  by_cases hk1 : k.val = 1
  · rw [ite_eq_left hk1]
    have hn3 : 3 ≤ n := by omega
    have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
    rw [hk_eq] at hne ⊢
    exact orderOf_involution_mul_braidD (forkGen_mul_self hn) (swapGen_mul_self _)
      (forkGen_swapGen_one_braid hn3) hne
  · rw [ite_eq_right hk1]
    exact orderOf_involution_mul_commD (forkGen_mul_self hn) (swapGen_mul_self _)
      (forkGen_mul_swapGen_comm hn hk1) hne

/-- The product `typeDSimpleRev hn i * typeDSimpleRev hn j` has exact order equal to the `(i, j)`
entry of `((TauCeti.DynkinType.D n).coxeterMatrix).reindex (typeDRevEquiv n)`. -/
theorem orderOf_typeDSimpleRev_mul_typeDSimpleRev (hn : 2 ≤ n) (i j : Fin n) :
    orderOf (typeDSimpleRev hn i * typeDSimpleRev hn j) =
      ((TauCeti.DynkinType.D n).coxeterMatrix).reindex (typeDRevEquiv n) i j := by
  rw [coxeterMatrixD_reindex_revPerm_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hij_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  rw [ite_eq_right hij]
  rw [← orderOf_injective (typeDSubgroup n).subtype Subtype.coe_injective
    (typeDSimpleRev hn i * typeDSimpleRev hn j)]
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul]
  by_cases hi0 : i.val = 0
  · have hj0 : j.val ≠ 0 := fun h ↦ hij_val (hi0.trans h.symm)
    rw [coe_typeDSimpleRev_of_val_eq_zero hn hi0, coe_typeDSimpleRev_of_val_ne_zero hn hj0,
      orderOf_forkGen_mul_swapGen]
    dsimp only; split_ifs <;> omega
  · by_cases hj0 : j.val = 0
    · rw [coe_typeDSimpleRev_of_val_ne_zero hn hi0, coe_typeDSimpleRev_of_val_eq_zero hn hj0]
      have hinv : (swapGen (⟨i.val - 1, by omega⟩ : Fin (n - 1)) * forkGen hn)⁻¹ =
          forkGen hn * swapGen ⟨i.val - 1, by omega⟩ := by
        rw [mul_inv_rev, forkGen_inv, swapGen_inv]
      rw [← orderOf_inv, hinv, orderOf_forkGen_mul_swapGen]
      dsimp only; split_ifs <;> omega
    · rw [coe_typeDSimpleRev_of_val_ne_zero hn hi0, coe_typeDSimpleRev_of_val_ne_zero hn hj0]
      let a : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      let b : Fin (n - 1) := ⟨j.val - 1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hne_prod : swapGen a * swapGen b ≠ 1 := fun h ↦
        hab (swapGen_injective ((mul_eq_one_iff_eq_inv.mp h).trans (swapGen_inv b)))
      by_cases hadj : a.val + 1 = b.val ∨ b.val + 1 = a.val
      · have hcond : (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
            (1 ≤ i.val ∧ 1 ≤ j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
          dsimp [a, b] at hadj; omega
        rw [ite_eq_left hcond]
        exact orderOf_involution_mul_braidD (swapGen_mul_self a) (swapGen_mul_self b)
          (swapGen_braid hadj) hne_prod
      · have hcond' : ¬ ((i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
            (1 ≤ i.val ∧ 1 ≤ j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))) := by
          dsimp [a, b] at hadj; omega
        rw [ite_eq_right hcond']
        have h2 : a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val := by dsimp [a, b] at hadj ⊢; omega
        exact orderOf_involution_mul_commD (swapGen_mul_self a) (swapGen_mul_self b)
          (swapGen_comm h2) hne_prod

/-- The product `typeDSimple hn i * typeDSimple hn j` has exact order equal to
`(TauCeti.DynkinType.D n).coxeterMatrix i j`. -/
theorem orderOf_typeDSimple_mul_typeDSimple (hn : 2 ≤ n)
    (i j : Fin (TauCeti.DynkinType.D n).rank) :
    orderOf (typeDSimple hn i * typeDSimple hn j) = (TauCeti.DynkinType.D n).coxeterMatrix i j := by
  have h := orderOf_typeDSimpleRev_mul_typeDSimpleRev hn (typeDRevEquiv n i) (typeDRevEquiv n j)
  rw [CoxeterMatrix.reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact h

end Generators

section InversionCountD

variable {n : ℕ}

/-- Intrinsic type-$D$ inversion count of `w : SignedPerm n`: the number of strict pairs `i < j`
with `w.signedVal j < w.signedVal i`, plus the number of strict pairs `i < j` with
`w.signedVal i + w.signedVal j < 0`. -/
def invCountD {n : ℕ} (w : SignedPerm n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card

lemma invCountD_def (w : SignedPerm n) :
    w.invCountD =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0).card := rfl

/-- The type-$B$ inversion count decomposes as the type-$D$ inversion count plus the number of
negative coordinates (`w.invCount = w.invCountD + w.negCount`). -/
theorem invCount_eq_invCountD_add_negCount (w : SignedPerm n) :
    w.invCount = w.invCountD + w.negCount := by
  rw [invCount_def, invCountD_def, add_assoc]
  congr 1
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p.1 < p.2)
  have hlt : S.filter (fun p ↦ p.1 < p.2) =
      Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0 := by
    ext ⟨i, j⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hs⟩, hij⟩ ↦ ⟨hij, hs⟩, fun ⟨hij, hs⟩ ↦ ⟨⟨hij.le, hs⟩, hij⟩⟩
  have hdiag : (S.filter fun p ↦ ¬ p.1 < p.2).card = w.negCount := by
    rw [negCount_def]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain rfl : i = j := le_antisymm hp.1.1 (not_lt.mp hp.2)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (w.isNegative_iff_signedVal_lt_zero i).mpr (by omega)⟩
    · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ (rfl : i₁ = i₂)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain rfl : i₁ = j₁ := le_antisymm hp₁.1.1 (not_lt.mp hp₁.2)
      obtain rfl : i₁ = j₂ := le_antisymm hp₂.1.1 (not_lt.mp hp₂.2)
      rfl
    · intro k hk
      have hk_neg : w.signedVal k < 0 :=
        (w.isNegative_iff_signedVal_lt_zero k).mp (Finset.mem_filter.mp hk).2
      have hkk : (k, k) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, show w.signedVal k + w.signedVal k < 0 by omega⟩
      exact ⟨(k, k), Finset.mem_filter.mpr ⟨hkk, lt_irrefl k⟩, rfl⟩
  rw [← hsplit, hlt, hdiag]

/-- Subtraction form of `invCount_eq_invCountD_add_negCount`:
`w.invCountD = w.invCount - w.negCount`. -/
theorem invCountD_eq_invCount_sub_negCount (w : SignedPerm n) :
    w.invCountD = w.invCount - w.negCount := by
  have := invCount_eq_invCountD_add_negCount w; omega

/-- The identity signed permutation has type-$D$ inversion count `0`. -/
@[simp, grind =] theorem invCountD_one (n : ℕ) : (1 : SignedPerm n).invCountD = 0 := by
  have := invCount_eq_invCountD_add_negCount (1 : SignedPerm n)
  rw [invCount_one, negCount_one] at this; omega

/-- Björner–Brenti formula for `invCountD`: the signed-value inversion count plus the sum over
negative coordinates `k` of `(w.perm k).val` (`= |v_w(k)| - 1`). -/
theorem invCountD_eq_card_inversions_add_sum_perm_val (w : SignedPerm n) :
    w.invCountD =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1).card +
      ∑ k ∈ Finset.univ.filter w.IsNegative, (w.perm k).val := by
  have hB := invCount_eq_card_inversions_add_sum_natAbs w
  have hsum : (∑ k ∈ Finset.univ.filter w.IsNegative, (w.signedVal k).natAbs) =
      (∑ k ∈ Finset.univ.filter w.IsNegative, (w.perm k).val) + w.negCount := by
    simp only [natAbs_signedVal, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      negCount_def]
  rw [invCount_eq_invCountD_add_negCount, hsum] at hB; omega

private lemma negCount_le_one_of_invCountD_eq_zero {w : SignedPerm n} (h0 : w.invCountD = 0) :
    w.negCount ≤ 1 := by
  by_contra hgt1
  have hcard : 1 < (Finset.univ.filter w.IsNegative).card := by rw [← negCount_def w]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have ha' : w.signedVal a < 0 :=
    (w.isNegative_iff_signedVal_lt_zero a).mp (Finset.mem_filter.mp ha).2
  have hb' : w.signedVal b < 0 :=
    (w.isNegative_iff_signedVal_lt_zero b).mp (Finset.mem_filter.mp hb).2
  let T : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0
  have hT : T = ∅ := by
    rw [invCountD_def, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero] at h0
    exact h0.2
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hm : (a, b) ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt, show w.signedVal a + w.signedVal b < 0 by omega⟩
    rw [hT] at hm; simp at hm
  · have hm : (b, a) ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt, show w.signedVal b + w.signedVal a < 0 by omega⟩
    rw [hT] at hm; simp at hm

/-- Within `typeDSubgroup n`, an element has `invCountD = 0` if and only if it is `1`. -/
theorem invCountD_eq_zero_iff_of_mem_typeDSubgroup {w : SignedPerm n}
    (hw : w ∈ typeDSubgroup n) : w.invCountD = 0 ↔ w = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ invCountD_one n⟩
  have hle1 := negCount_le_one_of_invCountD_eq_zero h0
  rcases (mem_typeDSubgroup_iff w).mp hw with ⟨m, hm⟩
  have hneg0 : w.negCount = 0 := by omega
  have hB : w.invCount = 0 := by rw [invCount_eq_invCountD_add_negCount, h0, hneg0]
  exact (invCount_eq_zero_iff w).mp hB

@[simp, grind =] theorem invCountD_coe_eq_zero_iff (w : typeDSubgroup n) :
    (w : SignedPerm n).invCountD = 0 ↔ w = 1 := by
  rw [invCountD_eq_zero_iff_of_mem_typeDSubgroup w.prop, Subtype.ext_iff, Subgroup.coe_one]

/-- Right-multiplying `w : SignedPerm n` by `swapGen i` decreases `invCountD` by `1` when
`w.signedVal (i + 1) < w.signedVal i` and increases it by `1` otherwise. -/
theorem invCountD_mul_swapGen (w : SignedPerm n) (i : Fin (n - 1)) :
    (w * swapGen i).invCountD =
      if w.signedVal ⟨i.val + 1, by omega⟩ < w.signedVal ⟨i.val, by omega⟩
      then w.invCountD - 1 else w.invCountD + 1 := by
  have h1 := invCount_eq_invCountD_add_negCount w
  have h2 := invCount_eq_invCountD_add_negCount (w * swapGen i)
  rw [negCount_mul_swapGen, invCount_mul_swapGen] at h2
  split_ifs at h2 ⊢ with hlt
  · have hpos : 0 < w.invCountD := by
      rw [invCountD_def]
      refine Nat.add_pos_left
        (Finset.card_pos.mpr ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), ?_⟩) _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨by omega, hlt⟩
    omega
  · omega

theorem invCountD_mul_swapGen_of_gt {w : SignedPerm n} {i : Fin (n - 1)}
    (h : w.signedVal ⟨i.val + 1, by omega⟩ < w.signedVal ⟨i.val, by omega⟩) :
    (w * swapGen i).invCountD + 1 = w.invCountD := by
  have hpos : 0 < w.invCountD := by
    rw [invCountD_def]
    refine Nat.add_pos_left
      (Finset.card_pos.mpr ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), ?_⟩) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨by omega, h⟩
  rw [invCountD_mul_swapGen, ite_eq_left h]; omega

private lemma signedVal_ne_and_ne_neg {w : SignedPerm n} {a b : Fin n} (hab : a ≠ b) :
    w.signedVal a ≠ w.signedVal b ∧ w.signedVal a ≠ -w.signedVal b := by
  have hnat : (w.signedVal a).natAbs ≠ (w.signedVal b).natAbs := fun h ↦ by
    simp only [natAbs_signedVal] at h
    exact hab (w.perm.injective (Fin.ext (Nat.succ.inj h)))
  exact ⟨fun h ↦ hnat (by rw [h]), fun h ↦ hnat (by rw [h, Int.natAbs_neg])⟩

/-- Right-multiplying `w : SignedPerm n` (`2 ≤ n`) by `forkGen hn` decreases `invCountD` by `1`
when `w.signedVal 0 + w.signedVal 1 < 0` and increases it by `1` otherwise. -/
theorem invCountD_mul_forkGen (hn : 2 ≤ n) (w : SignedPerm n) :
    (w * forkGen hn).invCountD =
      if w.signedVal ⟨0, by omega⟩ + w.signedVal ⟨1, by omega⟩ < 0
      then w.invCountD - 1 else w.invCountD + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let u := w * forkGen hn
  have hu0 : u.signedVal 0 = -w.signedVal 1 := by simpa [u] using signedVal_mul_forkGen hn w 0
  have hu1 : u.signedVal 1 = -w.signedVal 0 := by simpa [u] using signedVal_mul_forkGen hn w 1
  have huss : ∀ j : Fin m, u.signedVal j.succ.succ = w.signedVal j.succ.succ := fun j ↦ by
    have hv := signedVal_mul_forkGen hn w j.succ.succ
    simp only [Fin.val_succ] at hv
    have h0 : ¬ (j.val + 1 + 1 = 0) := by omega
    have h1 : ¬ (j.val + 1 + 1 = 1) := by omega
    simpa [u, h0, h1] using hv
  have hcard : ∀ (v : SignedPerm (m + 2)) (P : ℤ → ℤ → Prop) [DecidableRel P],
      (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) ↦
        p.1 < p.2 ∧ P (v.signedVal p.1) (v.signedVal p.2)).card =
      (if P (v.signedVal 0) (v.signedVal 1) then 1 else 0) +
      (∑ j : Fin m, if P (v.signedVal 0) (v.signedVal j.succ.succ) then 1 else 0) +
      (∑ j : Fin m, if P (v.signedVal 1) (v.signedVal j.succ.succ) then 1 else 0) +
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j ∧ P (v.signedVal i.succ.succ) (v.signedVal j.succ.succ) then 1 else 0 := by
    intro v P _
    rw [Finset.card_filter, Fintype.sum_prod_type]
    dsimp only
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦
      ∑ x : Fin (m + 2), if i.succ < x ∧ P (v.signedVal i.succ) (v.signedVal x) then 1 else 0)]
    have h01 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
    rw [h01]
    have hrow0 : (∑ x : Fin (m + 2), if (0 : Fin (m + 2)) < x ∧
        P (v.signedVal 0) (v.signedVal x) then 1 else 0) =
        (if P (v.signedVal 0) (v.signedVal 1) then 1 else 0) +
        ∑ j : Fin m, if P (v.signedVal 0) (v.signedVal j.succ.succ) then 1 else 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [Fin.succ_pos]
    have hrow1 : (∑ x : Fin (m + 2), if (1 : Fin (m + 2)) < x ∧
        P (v.signedVal 1) (v.signedVal x) then 1 else 0) =
        ∑ j : Fin m, if P (v.signedVal 1) (v.signedVal j.succ.succ) then 1 else 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h10 : ¬ ((1 : Fin (m + 2)) < 0) := Fin.not_lt_zero _
      have h1s : ∀ j : Fin m, (1 : Fin (m + 2)) < j.succ.succ := fun j ↦ Fin.lt_def.mpr (by simp)
      simp [h10, h1s]
    have htail : (∑ i : Fin m, ∑ x : Fin (m + 2),
        if i.succ.succ < x ∧ P (v.signedVal i.succ.succ) (v.signedVal x) then 1 else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if i < j ∧ P (v.signedVal i.succ.succ) (v.signedVal j.succ.succ) then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hs0 : ¬ (i.succ.succ < (0 : Fin (m + 2))) := Fin.not_lt_zero _
      have hs1 : ¬ (i.succ.succ < (1 : Fin (m + 2))) := by rw [Fin.lt_def]; simp
      simp [hs0, hs1]
    rw [hrow0, hrow1, htail]; omega
  have hcross : (∑ j : Fin m, if w.signedVal j.succ.succ < -w.signedVal 1 then 1 else 0) +
      (∑ j : Fin m, if w.signedVal j.succ.succ < -w.signedVal 0 then 1 else 0) +
      (∑ j : Fin m, if -w.signedVal 1 + w.signedVal j.succ.succ < 0 then 1 else 0) +
      (∑ j : Fin m, if -w.signedVal 0 + w.signedVal j.succ.succ < 0 then 1 else 0) =
      (∑ j : Fin m, if w.signedVal j.succ.succ < w.signedVal 0 then 1 else 0) +
      (∑ j : Fin m, if w.signedVal j.succ.succ < w.signedVal 1 then 1 else 0) +
      (∑ j : Fin m, if w.signedVal 0 + w.signedVal j.succ.succ < 0 then 1 else 0) +
      (∑ j : Fin m, if w.signedVal 1 + w.signedVal j.succ.succ < 0 then 1 else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
  have hp01_inv : (if -w.signedVal 0 < -w.signedVal 1 then 1 else 0) =
      (if w.signedVal 1 < w.signedVal 0 then 1 else 0) := by split_ifs <;> omega
  have hsum_ne : w.signedVal 0 + w.signedVal 1 ≠ 0 := by
    have := (signedVal_ne_and_ne_neg (w := w) Fin.zero_ne_one).2; omega
  change u.invCountD =
    if w.signedVal 0 + w.signedVal 1 < 0 then w.invCountD - 1 else w.invCountD + 1
  rw [invCountD_def u, invCountD_def w,
    hcard u (fun a b ↦ b < a), hcard u (fun a b ↦ a + b < 0),
    hcard w (fun a b ↦ b < a), hcard w (fun a b ↦ a + b < 0)]
  simp only [hu0, hu1, huss, hp01_inv]
  by_cases hlt : w.signedVal 0 + w.signedVal 1 < 0
  · have hnot : ¬ (-w.signedVal 1 + -w.signedVal 0 < 0) := by omega
    simp only [hlt, hnot, ↓reduceIte]; omega
  · have hpos : -w.signedVal 1 + -w.signedVal 0 < 0 := by omega
    simp only [hlt, hpos, ↓reduceIte]; omega

theorem invCountD_mul_forkGen_of_sum_lt_zero (hn : 2 ≤ n) {w : SignedPerm n}
    (h : w.signedVal ⟨0, by omega⟩ + w.signedVal ⟨1, by omega⟩ < 0) :
    (w * forkGen hn).invCountD + 1 = w.invCountD := by
  have hpos : 0 < w.invCountD := by
    rw [invCountD_def]
    refine Nat.add_pos_right _ (Finset.card_pos.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨by omega, h⟩
  rw [invCountD_mul_forkGen hn, ite_eq_left h]; omega

private theorem negCount_longestElement_mul_add (w : SignedPerm n) :
    (longestElement n * w).negCount + w.negCount = n := by
  rw [negCount_def, negCount_def]
  have hcomp : Finset.univ.filter (longestElement n * w).IsNegative =
      Finset.univ.filter (fun k : Fin n ↦ ¬ w.IsNegative k) := by ext k; simp [isNegative_iff]
  rw [hcomp, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Left multiplication by `longestElement n` complements `invCountD` in `n * (n - 1)`. -/
theorem invCountD_longestElement_mul_add (w : SignedPerm n) :
    (longestElement n * w).invCountD + w.invCountD = n * (n - 1) := by
  have hB1 := invCount_longestElement_mul w
  have hle := invCount_le_sq w
  have hB : (longestElement n * w).invCount + w.invCount = n ^ 2 := by omega
  rw [invCount_eq_invCountD_add_negCount, invCount_eq_invCountD_add_negCount] at hB
  have hN := negCount_longestElement_mul_add w
  have hsq : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

/-- Every signed permutation in `SignedPerm n` has type-$D$ inversion count at most `n * (n - 1)`.
-/
theorem invCountD_le (w : SignedPerm n) : w.invCountD ≤ n * (n - 1) := by
  have := invCountD_longestElement_mul_add w; omega

/-- Multiplying on the left by `longestElement n` maps `w.invCountD` to `n * (n - 1) - w.invCountD`.
-/
theorem invCountD_longestElement_mul (w : SignedPerm n) :
    (longestElement n * w).invCountD = n * (n - 1) - w.invCountD := by
  have := invCountD_longestElement_mul_add w; omega

/-- The type-$B$ longest element `-I` has type-$D$ inversion count `n * (n - 1)`. -/
@[simp, grind =] theorem invCountD_longestElement (n : ℕ) :
    (longestElement n).invCountD = n * (n - 1) := by
  simpa using invCountD_longestElement_mul (1 : SignedPerm n)

private lemma longestElement_mem_or_mul_flipGen_mem (hn : 2 ≤ n) :
    if Even n then longestElement n ∈ typeDSubgroup n
    else longestElement n * flipGen ⟨0, by omega⟩ ∈ typeDSubgroup n := by
  have hneg : (longestElement n).negCount = n := by
    simpa using negCount_longestElement_mul_add (1 : SignedPerm n)
  split_ifs with he
  · rw [mem_typeDSubgroup_iff, hneg]; exact he
  · rw [mem_typeDSubgroup_iff]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hf : longestElement (m + 1) * flipGen 0 =
        (longestElement (m + 1)).reverseInterval 0 0 := by
      rw [reverseInterval_eq_mul_signedRevRange]
      exact congrArg _ (SignedPerm.ext (by simp) (funext fun k ↦ by simp))
    change Even (longestElement (m + 1) * flipGen 0).negCount
    rw [hf, even_negCount_reverseInterval_self_iff, hneg]; exact he

/-- The longest element of `typeDSubgroup n` (`2 ≤ n`): `-I` when `n` is even, and
`-I * flipGen 0` (`[+1, -2, -3, ..., -n]`) when `n` is odd. -/
def typeDLongestElement {n : ℕ} (hn : 2 ≤ n) : typeDSubgroup n :=
  if he : Even n then
    ⟨longestElement n, by simpa [he] using longestElement_mem_or_mul_flipGen_mem hn⟩
  else
    ⟨longestElement n * flipGen ⟨0, by omega⟩,
      by simpa [he] using longestElement_mem_or_mul_flipGen_mem hn⟩

lemma coe_typeDLongestElement (hn : 2 ≤ n) :
    ((typeDLongestElement hn : typeDSubgroup n) : SignedPerm n) =
      if Even n then longestElement n else longestElement n * flipGen ⟨0, by omega⟩ := by
  unfold typeDLongestElement; split_ifs <;> rfl

/-- The longest element `typeDLongestElement hn` attains the maximal type-$D$ inversion count
`n * (n - 1)`. -/
@[simp, grind =] theorem invCountD_typeDLongestElement (hn : 2 ≤ n) :
    (typeDLongestElement hn : SignedPerm n).invCountD = n * (n - 1) := by
  rw [coe_typeDLongestElement]
  split_ifs with he
  · exact invCountD_longestElement n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    change (longestElement (m + 2) * flipGen 0).invCountD = (m + 2) * (m + 1)
    have hB : (longestElement (m + 2) * flipGen 0).invCount = (m + 2) ^ 2 - 1 := by
      rw [invCount_mul_flipGen_zero]
      have hneg0 : (longestElement (m + 2)).IsNegative 0 := by simp [isNegative_iff]
      rw [ite_eq_left hneg0, invCount_longestElement]
    have hN : (longestElement (m + 2) * flipGen 0).negCount = m + 1 := by
      have hf : longestElement (m + 2) * flipGen 0 =
          (longestElement (m + 2)).reverseInterval 0 0 := by
        rw [reverseInterval_eq_mul_signedRevRange]
        exact congrArg _ (SignedPerm.ext (by simp) (funext fun k ↦ by simp))
      have hnl : (longestElement (m + 2)).negCount = m + 2 := by
        simpa using negCount_longestElement_mul_add (1 : SignedPerm (m + 2))
      have hneg0 : (longestElement (m + 2)).IsNegative 0 := by simp [isNegative_iff]
      rw [hf, negCount_reverseInterval_self, ite_eq_left hneg0, hnl]; omega
    have hrel := invCount_eq_invCountD_add_negCount (longestElement (m + 2) * flipGen 0)
    rw [hB, hN] at hrel
    have hsq : (m + 2) ^ 2 = (m + 2) * (m + 1) + (m + 1) + 1 := by ring
    omega

/-- `typeDLongestElement hn` is the unique element of `typeDSubgroup n` (`2 ≤ n`) of type-$D$
inversion count `n * (n - 1)`. -/
theorem eq_typeDLongestElement_of_invCountD_eq (hn : 2 ≤ n) {w : typeDSubgroup n}
    (hw : (w : SignedPerm n).invCountD = n * (n - 1)) : w = typeDLongestElement hn := by
  ext : 1
  rw [coe_typeDLongestElement]
  have hu0 : (longestElement n * (w : SignedPerm n)).invCountD = 0 := by
    have := invCountD_longestElement_mul_add (w : SignedPerm n); omega
  split_ifs with he
  · have hul : longestElement n ∈ typeDSubgroup n := by
      simpa [he] using longestElement_mem_or_mul_flipGen_mem hn
    have hu_mem : longestElement n * (w : SignedPerm n) ∈ typeDSubgroup n :=
      (typeDSubgroup n).mul_mem hul w.prop
    have hu1 : longestElement n * (w : SignedPerm n) = 1 :=
      (invCountD_eq_zero_iff_of_mem_typeDSubgroup hu_mem).mp hu0
    calc (w : SignedPerm n) = longestElement n * (longestElement n * (w : SignedPerm n)) := by
          simp [← mul_assoc]
      _ = longestElement n := by rw [hu1, mul_one]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let u := longestElement (m + 2) * (w : SignedPerm (m + 2))
    change u.invCountD = 0 at hu0
    change (w : SignedPerm (m + 2)) = longestElement (m + 2) * flipGen 0
    have hu_neg0 : u.IsNegative 0 := by
      by_contra hpos0
      have hnot_mem : u ∉ typeDSubgroup (m + 2) := fun hum ↦ by
        rw [mem_typeDSubgroup_mul_iff] at hum
        have hl_mem := (mem_typeDSubgroup_iff _).mp (hum.mpr w.prop)
        have hnl : (longestElement (m + 2)).negCount = m + 2 := by
          simpa using negCount_longestElement_mul_add (1 : SignedPerm (m + 2))
        exact he (hnl ▸ hl_mem)
      have hu_odd : ¬ Even u.negCount := by rwa [mem_typeDSubgroup_iff] at hnot_mem
      have hk_exists : ∃ k : Fin (m + 2), u.IsNegative k := by
        by_contra hall
        push Not at hall
        have h0c : u.negCount = 0 := by
          rw [negCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun k _ ↦ hall k
        exact hu_odd (h0c ▸ Even.zero)
      obtain ⟨k, hk⟩ := hk_exists
      have hk_ne0 : k ≠ 0 := fun h ↦ hpos0 (h ▸ hk)
      have hb := invCountD_eq_card_inversions_add_sum_perm_val u
      rw [hu0] at hb
      have hk_mem : k ∈ Finset.univ.filter u.IsNegative :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      have hpk0 : (u.perm k).val = 0 := by
        have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (u.perm x).val) hk_mem; omega
      have huk : u.signedVal k = -1 := by
        rw [signedVal_def, (u.isNegative_iff k).mp hk, hpk0]; simp
      have hu0_pos : 0 < u.signedVal 0 := by
        have := (u.isNegative_iff_signedVal_lt_zero 0).not.mp hpos0
        have := u.signedVal_ne_zero 0; omega
      have h0k : (0 : Fin (m + 2)) < k := Fin.pos_iff_ne_zero.mpr hk_ne0
      let Inv : Finset (Fin (m + 2) × Fin (m + 2)) :=
        Finset.univ.filter fun p ↦ p.1 < p.2 ∧ u.signedVal p.2 < u.signedVal p.1
      have hinv_mem : ((0 : Fin (m + 2)), k) ∈ Inv :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0k, show u.signedVal k < u.signedVal 0 by omega⟩
      have hpos_card : 0 < Inv.card := Finset.card_pos.mpr ⟨(0, k), hinv_mem⟩
      change 0 = Inv.card + _ at hb
      omega
    have huf_B : (u * flipGen 0).invCount = 0 := by
      have h1 := invCount_mul_flipGen_zero_of_isNegative hu_neg0
      have hu_B := invCount_eq_invCountD_add_negCount u
      rw [hu0, zero_add] at hu_B
      have hneg1 := negCount_le_one_of_invCountD_eq_zero hu0
      omega
    have huf1 : u * flipGen 0 = 1 := (invCount_eq_zero_iff _).mp huf_B
    have hu_eq : u = flipGen 0 := by
      calc u = (u * flipGen 0) * flipGen 0 := by simp
        _ = flipGen 0 := by rw [huf1, one_mul]
    calc (w : SignedPerm (m + 2))
        = longestElement (m + 2) * u := by simp [u, ← mul_assoc]
      _ = longestElement (m + 2) * flipGen 0 := by rw [hu_eq]

end InversionCountD

section CoxeterSystemD

private lemma signedVal_forkGen_mul {n : ℕ} (hn : 2 ≤ n) (τ : SignedPerm n) (m : Fin n) :
    (forkGen hn * τ).signedVal m =
      let v := τ.signedVal m
      if v = 1 then -2 else if v = -1 then 2
      else if v = 2 then -1 else if v = -2 then 1 else v := by
  rw [signedVal_mul, signedVal_forkGen, signedVal_def]
  by_cases hp0 : (τ.perm m).val = 0 <;> by_cases hp1 : (τ.perm m).val = 1 <;>
    by_cases hs : τ.sign m = true <;> simp [hp0, hp1, hs] <;> omega

private lemma signedVal_swapGen_mul {n : ℕ} (k : Fin (n - 1)) (τ : SignedPerm n) (m : Fin n) :
    (swapGen k * τ).signedVal m =
      let v := τ.signedVal m
      let c : ℤ := (k.val : ℤ) + 1
      if v = c then c + 1 else if v = c + 1 then c
      else if v = -c then -(c + 1) else if v = -(c + 1) then -c else v := by
  rw [signedVal_mul, signedVal_def, swapGen_sign, val_swapGen_perm, τ.signedVal_def]
  by_cases hp0 : (τ.perm m).val = k.val <;> by_cases hp1 : (τ.perm m).val = k.val + 1 <;>
    by_cases hs : τ.sign m = true <;> simp [hp0, hp1, hs] <;> omega

private lemma exists_prod_eraseIdx_eq_mul_forkGen {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n))
    (h : (ω.map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod.signedVal ⟨0, by omega⟩ +
      (ω.map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod.signedVal ⟨1, by omega⟩ < 0) :
    ∃ j < ω.length,
      ((ω.eraseIdx j).map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod =
        (ω.map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod * forkGen hn := by
  let f : Fin n → SignedPerm n := fun a ↦ (typeDSimpleRev hn a : SignedPerm n)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  change (ω.map f).prod.signedVal i₀ + (ω.map f).prod.signedVal i₁ < 0 at h
  change ∃ j < ω.length, ((ω.eraseIdx j).map f).prod = (ω.map f).prod * forkGen hn
  induction ω with
  | nil => simp only [List.map_nil, List.prod_nil, signedVal_one, i₀, i₁] at h; omega
  | cons a ω ih =>
    simp only [List.map_cons, List.prod_cons] at h ⊢
    set τ := (ω.map f).prod
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    by_cases hτ : τ.signedVal i₀ + τ.signedVal i₁ < 0
    · obtain ⟨j, hj, he⟩ := ih hτ
      exact ⟨j + 1, by simpa using hj, by simp [he, mul_assoc]⟩
    · have hne01 := signedVal_ne_and_ne_neg (w := τ) hi01
      have hpos : 0 < τ.signedVal i₀ + τ.signedVal i₁ := by omega
      have hnz0 := τ.signedVal_ne_zero i₀
      have hnz1 := τ.signedVal_ne_zero i₁
      have hcomm : τ * forkGen hn = f a * τ := by
        by_cases ha0 : a.val = 0
        · have hfa : f a = forkGen hn := coe_typeDSimpleRev_of_val_eq_zero hn ha0
          rw [hfa] at h ⊢
          have hxy : (τ.signedVal i₀ = 1 ∧ τ.signedVal i₁ = 2) ∨
              (τ.signedVal i₀ = 2 ∧ τ.signedVal i₁ = 1) := by
            rw [signedVal_forkGen_mul, signedVal_forkGen_mul] at h
            dsimp only at h; split_ifs at h <;> omega
          refine eq_of_forall_signedVal fun m ↦ ?_
          rw [signedVal_mul_forkGen, signedVal_forkGen_mul]; dsimp only
          change (if m.val = 0 then -τ.signedVal i₁ else if m.val = 1 then -τ.signedVal i₀
            else τ.signedVal m) = _
          by_cases hm0 : m.val = 0
          · have hm : m = i₀ := Fin.ext hm0
            rw [hm]; rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [i₀, hx, hy]
          · by_cases hm1 : m.val = 1
            · have hm : m = i₁ := Fin.ext hm1
              rw [hm]; rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [i₁, hx, hy]
            · have hne_m0 := signedVal_ne_and_ne_neg (w := τ)
                (fun he : m = i₀ ↦ hm0 (congrArg Fin.val he))
              have hne_m1 := signedVal_ne_and_ne_neg (w := τ)
                (fun he : m = i₁ ↦ hm1 (congrArg Fin.val he))
              simp only [hm0, hm1, ↓reduceIte]; split_ifs <;> omega
        · let k : Fin (n - 1) := ⟨a.val - 1, by omega⟩
          have hfa : f a = swapGen k := coe_typeDSimpleRev_of_val_ne_zero hn ha0
          rw [hfa] at h ⊢
          let c : ℤ := (k.val : ℤ) + 1
          have hc_pos : 1 ≤ c := by dsimp [c]; omega
          have hxy : (τ.signedVal i₀ = c + 1 ∧ τ.signedVal i₁ = -c) ∨
              (τ.signedVal i₀ = -c ∧ τ.signedVal i₁ = c + 1) := by
            rw [signedVal_swapGen_mul, signedVal_swapGen_mul] at h; dsimp only at h
            change (if τ.signedVal i₀ = c then c + 1 else _) +
              (if τ.signedVal i₁ = c then c + 1 else _) < 0 at h
            split_ifs at h <;> omega
          refine eq_of_forall_signedVal fun m ↦ ?_
          rw [signedVal_mul_forkGen, signedVal_swapGen_mul]; dsimp only
          change (if m.val = 0 then -τ.signedVal i₁ else if m.val = 1 then -τ.signedVal i₀
            else τ.signedVal m) =
            if τ.signedVal m = c then c + 1 else if τ.signedVal m = c + 1 then c
            else if τ.signedVal m = -c then -(c + 1) else if τ.signedVal m = -(c + 1) then -c
            else τ.signedVal m
          by_cases hm0 : m.val = 0
          · have hm : m = i₀ := Fin.ext hm0
            rw [ite_eq_left hm0, hm]
            rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (rw [hx, hy]; split_ifs <;> omega)
          · by_cases hm1 : m.val = 1
            · have hm : m = i₁ := Fin.ext hm1
              rw [ite_eq_right hm0, ite_eq_left hm1, hm]
              rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (rw [hx, hy]; split_ifs <;> omega)
            · have hne_m0 := signedVal_ne_and_ne_neg (w := τ)
                (fun he : m = i₀ ↦ hm0 (congrArg Fin.val he))
              have hne_m1 := signedVal_ne_and_ne_neg (w := τ)
                (fun he : m = i₁ ↦ hm1 (congrArg Fin.val he))
              rw [ite_eq_right hm0, ite_eq_right hm1]; split_ifs <;> omega
      refine ⟨0, by simp, ?_⟩
      rw [List.eraseIdx_cons_zero, mul_assoc, hcomm, ← mul_assoc]
      have hsq : f a * f a = 1 := by
        have hc := congrArg (Subtype.val : typeDSubgroup n → SignedPerm n)
          (typeDSimpleRev_mul_self hn a)
        rwa [Subgroup.coe_mul, Subgroup.coe_one] at hc
      rw [hsq, one_mul]

private lemma exists_prod_eraseIdx_eq_mul_swapGenD {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n))
    (i : Fin (n - 1))
    (h : (ω.map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod.signedVal
        ⟨i.val + 1, by omega⟩ <
      (ω.map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod.signedVal ⟨i.val, by omega⟩) :
    ∃ j < ω.length,
      ((ω.eraseIdx j).map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod =
        (ω.map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod * swapGen i := by
  let f : Fin n → SignedPerm n := fun a ↦ (typeDSimpleRev hn a : SignedPerm n)
  let i₀ : Fin n := ⟨i.val, by omega⟩
  let i₁ : Fin n := ⟨i.val + 1, by omega⟩
  change (ω.map f).prod.signedVal i₁ < (ω.map f).prod.signedVal i₀ at h
  change ∃ j < ω.length, ((ω.eraseIdx j).map f).prod = (ω.map f).prod * swapGen i
  induction ω with
  | nil => simp only [List.map_nil, List.prod_nil, signedVal_one, i₀, i₁] at h; omega
  | cons a ω ih =>
    simp only [List.map_cons, List.prod_cons] at h ⊢
    set τ := (ω.map f).prod
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hne01 := signedVal_ne_and_ne_neg (w := τ) hi01
    rcases lt_or_gt_of_ne hne01.1 with hτ | hτ
    · have hnz0 := τ.signedVal_ne_zero i₀
      have hnz1 := τ.signedVal_ne_zero i₁
      have hcomm : τ * swapGen i = f a * τ := by
        by_cases ha0 : a.val = 0
        · have hfa : f a = forkGen hn := coe_typeDSimpleRev_of_val_eq_zero hn ha0
          rw [hfa] at h ⊢
          have hxy : (τ.signedVal i₀ = -2 ∧ τ.signedVal i₁ = 1) ∨
              (τ.signedVal i₀ = -1 ∧ τ.signedVal i₁ = 2) := by
            rw [signedVal_forkGen_mul, signedVal_forkGen_mul] at h
            dsimp only at h; split_ifs at h <;> omega
          refine eq_of_forall_signedVal fun m ↦ ?_
          rw [signedVal_mul_swapGen, signedVal_forkGen_mul]; dsimp only
          by_cases hm0 : m = i₀
          · have hp : (swapGen i).perm i₀ = i₁ := by ext; simp [i₀, i₁]
            rw [hm0, hp]; rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
          · by_cases hm1 : m = i₁
            · have hp : (swapGen i).perm i₁ = i₀ := by ext; simp [i₀, i₁]
              rw [hm1, hp]; rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]
            · have hp : (swapGen i).perm m = m := by
                ext; rw [val_swapGen_perm]
                have hmv0 : m.val ≠ i.val := fun hv ↦ hm0 (Fin.ext hv)
                have hmv1 : m.val ≠ i.val + 1 := fun hv ↦ hm1 (Fin.ext hv)
                simp [hmv0, hmv1]
              have hne_m0 := signedVal_ne_and_ne_neg (w := τ) hm0
              have hne_m1 := signedVal_ne_and_ne_neg (w := τ) hm1
              rw [hp]; split_ifs <;> omega
        · let k : Fin (n - 1) := ⟨a.val - 1, by omega⟩
          have hfa : f a = swapGen k := coe_typeDSimpleRev_of_val_ne_zero hn ha0
          rw [hfa] at h ⊢
          let c : ℤ := (k.val : ℤ) + 1
          have hc_pos : 1 ≤ c := by dsimp [c]; omega
          have hxy : (τ.signedVal i₀ = c ∧ τ.signedVal i₁ = c + 1) ∨
              (τ.signedVal i₀ = -(c + 1) ∧ τ.signedVal i₁ = -c) := by
            rw [signedVal_swapGen_mul, signedVal_swapGen_mul] at h; dsimp only at h
            change (if τ.signedVal i₁ = c then c + 1 else _) <
              (if τ.signedVal i₀ = c then c + 1 else _) at h
            split_ifs at h <;> omega
          refine eq_of_forall_signedVal fun m ↦ ?_
          rw [signedVal_mul_swapGen, signedVal_swapGen_mul]; dsimp only
          change τ.signedVal ((swapGen i).perm m) =
            if τ.signedVal m = c then c + 1 else if τ.signedVal m = c + 1 then c
            else if τ.signedVal m = -c then -(c + 1) else if τ.signedVal m = -(c + 1) then -c
            else τ.signedVal m
          by_cases hm0 : m = i₀
          · have hp : (swapGen i).perm i₀ = i₁ := by ext; simp [i₀, i₁]
            rw [hm0, hp]
            rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (rw [hx, hy]; split_ifs <;> omega)
          · by_cases hm1 : m = i₁
            · have hp : (swapGen i).perm i₁ = i₀ := by ext; simp [i₀, i₁]
              rw [hm1, hp]
              rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (rw [hx, hy]; split_ifs <;> omega)
            · have hp : (swapGen i).perm m = m := by
                ext; rw [val_swapGen_perm]
                have hmv0 : m.val ≠ i.val := fun hv ↦ hm0 (Fin.ext hv)
                have hmv1 : m.val ≠ i.val + 1 := fun hv ↦ hm1 (Fin.ext hv)
                simp [hmv0, hmv1]
              have hne_m0 := signedVal_ne_and_ne_neg (w := τ) hm0
              have hne_m1 := signedVal_ne_and_ne_neg (w := τ) hm1
              rw [hp]; split_ifs <;> omega
      refine ⟨0, by simp, ?_⟩
      rw [List.eraseIdx_cons_zero, mul_assoc, hcomm, ← mul_assoc]
      have hsq : f a * f a = 1 := by
        have hc := congrArg (Subtype.val : typeDSubgroup n → SignedPerm n)
          (typeDSimpleRev_mul_self hn a)
        rwa [Subgroup.coe_mul, Subgroup.coe_one] at hc
      rw [hsq, one_mul]
    · obtain ⟨j, hj, he⟩ := ih hτ
      exact ⟨j + 1, by simpa using hj, by simp [he, mul_assoc]⟩

private noncomputable def toTypeDSubgroup {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.DynkinType.D n).coxeterMatrix.Group →* typeDSubgroup n :=
  (TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.lift
    ⟨typeDSimple hn, fun i j ↦ by
      rw [← orderOf_typeDSimple_mul_typeDSimple hn]; exact pow_orderOf_eq_one _⟩

private lemma toTypeDSubgroup_simple {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (TauCeti.DynkinType.D n).rank) :
    toTypeDSubgroup hn ((TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.simple i) =
      typeDSimple hn i :=
  CoxeterSystem.lift_apply_simple _ _ i

private lemma toTypeDSubgroup_wordProd {n : ℕ} (hn : 2 ≤ n)
    (ω : List (Fin (TauCeti.DynkinType.D n).rank)) :
    toTypeDSubgroup hn ((TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.wordProd ω) =
      (ω.map (typeDSimple hn)).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ toTypeDSubgroup_simple hn i)

private lemma exists_descent_of_invCountD_ne_zero {n : ℕ} (hn : 2 ≤ n) {w : SignedPerm n}
    (hw : w.invCountD ≠ 0) :
    w.signedVal ⟨0, by omega⟩ + w.signedVal ⟨1, by omega⟩ < 0 ∨
      ∃ i : Fin (n - 1), w.signedVal ⟨i.val + 1, by omega⟩ < w.signedVal ⟨i.val, by omega⟩ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  change w.signedVal i₀ + w.signedVal i₁ < 0 ∨ _
  by_contra h
  push Not at h
  rcases h with ⟨hsum01, hle_step⟩
  have hmono : ∀ a b : Fin n, a ≤ b → w.signedVal a ≤ w.signedVal b := by
    intro a b hab
    induction hb : b.val using Nat.strong_induction_on generalizing b with
    | _ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · rcases k with _ | k
        · have : a.val < b.val := hlt; omega
        · let b' : Fin n := ⟨k, by omega⟩
          have hab' : a ≤ b' := Fin.le_def.mpr (by have : a.val < b.val := hlt; simp [b']; omega)
          have h1 := ih k (Nat.lt_succ_self k) b' hab' rfl
          have hstep' := hle_step ⟨k, by omega⟩
          have hb_eq : (⟨k + 1, by omega⟩ : Fin n) = b := Fin.ext (by simp [hb])
          rw [hb_eq] at hstep'
          exact h1.trans hstep'
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ w.signedVal p.2 < w.signedVal p.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro p - ⟨hp, hv⟩
    exact absurd (hmono p.1 p.2 hp.le) (not_le.mpr hv)
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ w.signedVal p.1 + w.signedVal p.2 < 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro p - ⟨hp, hv⟩
    have hp0 : i₀ ≤ p.1 := Fin.le_def.mpr (Nat.zero_le _)
    have hp1 : i₁ ≤ p.2 := Fin.le_def.mpr (by
      have : p.1.val < p.2.val := hp; simp only [i₁]; omega)
    have ha := hmono _ p.1 hp0
    have hb := hmono _ p.2 hp1
    omega
  apply hw; rw [invCountD_def, h1, h2]; simp

private lemma exists_word_rev_of_invCountD {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∀ w : typeDSubgroup n, (w : SignedPerm n).invCountD = k →
      ∃ ω : List (Fin n), (ω.map (typeDSimpleRev hn)).prod = w ∧ ω.length = k := by
  induction k with
  | zero =>
    intro w hw; obtain rfl : w = 1 := (invCountD_coe_eq_zero_iff w).mp hw; exact ⟨[], by simp, rfl⟩
  | succ k ih =>
    intro w hw
    rcases exists_descent_of_invCountD_ne_zero hn (by omega : (w : SignedPerm n).invCountD ≠ 0)
      with h01 | ⟨i, hi⟩
    · let g : typeDSubgroup n := typeDSimpleRev hn ⟨0, by omega⟩
      have hg : (g : SignedPerm n) = forkGen hn := rfl
      have hw' : ((w * g : typeDSubgroup n) : SignedPerm n).invCountD = k := by
        simp only [Subgroup.coe_mul, hg]
        have := invCountD_mul_forkGen_of_sum_lt_zero hn h01; omega
      obtain ⟨ω, hω, hlen⟩ := ih (w * g) hw'
      refine ⟨ω ++ [⟨0, by omega⟩], ?_, by simp [hlen]⟩
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hω]
      exact mul_typeDSimpleRev_mul_self hn w ⟨0, by omega⟩
    · let g : typeDSubgroup n := typeDSimpleRev hn ⟨i.val + 1, by omega⟩
      have hg : (g : SignedPerm n) = swapGen i := rfl
      have hw' : ((w * g : typeDSubgroup n) : SignedPerm n).invCountD = k := by
        simp only [Subgroup.coe_mul, hg]
        have := invCountD_mul_swapGen_of_gt (w := (w : SignedPerm n)) (i := i) hi; omega
      obtain ⟨ω, hω, hlen⟩ := ih (w * g) hw'
      refine ⟨ω ++ [⟨i.val + 1, by omega⟩], ?_, by simp [hlen]⟩
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hω]
      exact mul_typeDSimpleRev_mul_self hn w ⟨i.val + 1, by omega⟩

private lemma invCountD_prod_typeDSimpleRev_le {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) :
    ((ω.map (typeDSimpleRev hn)).prod : SignedPerm n).invCountD ≤ ω.length := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω a ih =>
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.length_append, List.length_singleton, Subgroup.coe_mul]
    by_cases ha0 : a.val = 0
    · rw [coe_typeDSimpleRev_of_val_eq_zero hn ha0, invCountD_mul_forkGen hn]
      split_ifs <;> omega
    · rw [coe_typeDSimpleRev_of_val_ne_zero hn ha0, invCountD_mul_swapGen]
      split_ifs <;> omega

private lemma isLeast_invCountD {n : ℕ} (hn : 2 ≤ n) (w : typeDSubgroup n) :
    IsLeast {k | ∃ ω : List (Fin (TauCeti.DynkinType.D n).rank),
      toTypeDSubgroup hn ((TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.wordProd ω) = w ∧
        ω.length = k}
      (w : SignedPerm n).invCountD := by
  constructor
  · obtain ⟨ω, hω, hlen⟩ := exists_word_rev_of_invCountD hn (w : SignedPerm n).invCountD w rfl
    refine ⟨ω.map (typeDRevEquiv n).symm, ?_, (List.length_map _).trans hlen⟩
    rw [toTypeDSubgroup_wordProd, List.map_map]
    have hcomp : (typeDSimple hn) ∘ (typeDRevEquiv n).symm = typeDSimpleRev hn :=
      funext fun i ↦ typeDSimple_rev hn i
    rwa [hcomp]
  · rintro k ⟨ω, rfl, rfl⟩
    rw [toTypeDSubgroup_wordProd]
    have hmap : (ω.map (typeDSimple hn)).prod =
        ((ω.map (typeDRevEquiv n)).map (typeDSimpleRev hn)).prod := by rw [List.map_map]; rfl
    rw [hmap]
    exact (invCountD_prod_typeDSimpleRev_le hn (ω.map (typeDRevEquiv n))).trans_eq
      (List.length_map _)

private lemma coe_list_prod_typeDSubgroup {n : ℕ} {α : Type*} (l : List α)
    (g : α → typeDSubgroup n) :
    ((l.map g).prod : SignedPerm n) = (l.map fun a ↦ (g a : SignedPerm n)).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]

private lemma exchange_toTypeDSubgroup {n : ℕ} (hn : 2 ≤ n)
    (ω : List (Fin (TauCeti.DynkinType.D n).rank)) (i : Fin (TauCeti.DynkinType.D n).rank)
    (hω : (toTypeDSubgroup hn
      ((TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.wordProd ω) :
        SignedPerm n).invCountD = ω.length)
    (hi : (toTypeDSubgroup hn
      ((TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.wordProd ω *
        (TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.simple i) :
          SignedPerm n).invCountD ≤ ω.length) :
    ∃ j < ω.length,
      toTypeDSubgroup hn
        ((TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.wordProd (ω.eraseIdx j)) =
      toTypeDSubgroup hn
        ((TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.wordProd ω *
          (TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.simple i) := by
  simp only [map_mul, toTypeDSubgroup_simple, toTypeDSubgroup_wordProd, Subgroup.coe_mul]
    at hω hi ⊢
  let ω' : List (Fin n) := ω.map (typeDRevEquiv n)
  let r : Fin n := typeDRevEquiv n i
  have hmap_eq : (ω.map (typeDSimple hn)).prod = (ω'.map (typeDSimpleRev hn)).prod := by
    simp only [ω', List.map_map]; rfl
  have hlen' : ω'.length = ω.length := List.length_map _
  have hsi : typeDSimple hn i = typeDSimpleRev hn r := rfl
  rw [hmap_eq] at hω hi ⊢
  rw [hsi] at hi ⊢
  rw [coe_list_prod_typeDSubgroup] at hω hi
  set w := (ω'.map fun a ↦ (typeDSimpleRev hn a : SignedPerm n)).prod
  by_cases hr0 : r.val = 0
  · rw [coe_typeDSimpleRev_of_val_eq_zero hn hr0] at hi
    have hdesc : w.signedVal ⟨0, by omega⟩ + w.signedVal ⟨1, by omega⟩ < 0 := by
      rw [invCountD_mul_forkGen hn] at hi
      by_contra hnot; rw [ite_eq_right hnot, hω] at hi; omega
    obtain ⟨j, hj, he⟩ := exists_prod_eraseIdx_eq_mul_forkGen hn ω' hdesc
    refine ⟨j, hlen' ▸ hj, Subtype.ext ?_⟩
    have he_map : ((ω.eraseIdx j).map (typeDSimple hn)).prod =
        ((ω'.eraseIdx j).map (typeDSimpleRev hn)).prod := by
      simp only [ω', List.eraseIdx_map, List.map_map]; rfl
    rw [he_map, coe_list_prod_typeDSubgroup, Subgroup.coe_mul, coe_list_prod_typeDSubgroup,
      coe_typeDSimpleRev_of_val_eq_zero hn hr0, he]
  · rw [coe_typeDSimpleRev_of_val_ne_zero hn hr0] at hi
    let k : Fin (n - 1) := ⟨r.val - 1, by omega⟩
    have hdesc : w.signedVal ⟨k.val + 1, by omega⟩ < w.signedVal ⟨k.val, by omega⟩ := by
      rw [invCountD_mul_swapGen] at hi
      by_contra hnot; rw [ite_eq_right hnot, hω] at hi; omega
    obtain ⟨j, hj, he⟩ := exists_prod_eraseIdx_eq_mul_swapGenD hn ω' k hdesc
    refine ⟨j, hlen' ▸ hj, Subtype.ext ?_⟩
    have he_map : ((ω.eraseIdx j).map (typeDSimple hn)).prod =
        ((ω'.eraseIdx j).map (typeDSimpleRev hn)).prod := by
      simp only [ω', List.eraseIdx_map, List.map_map]; rfl
    rw [he_map, coe_list_prod_typeDSubgroup, Subgroup.coe_mul, coe_list_prod_typeDSubgroup,
      coe_typeDSimpleRev_of_val_ne_zero hn hr0, he]

/-- The even-signed subgroup `typeDSubgroup n` (`2 ≤ n`) as the Coxeter group of type $D_n$
over `(TauCeti.DynkinType.D n).coxeterMatrix`, with Bourbaki-indexed simple reflections
`typeDSimple hn`. -/
@[no_expose] noncomputable def typeDCoxeterSystem {n : ℕ} (hn : 2 ≤ n) :
    CoxeterSystem (TauCeti.DynkinType.D n).coxeterMatrix (typeDSubgroup n) :=
  (TauCeti.DynkinType.D n).coxeterMatrix.toCoxeterSystem.ofExchange (toTypeDSubgroup hn)
    (fun w ↦ (w : SignedPerm n).invCountD)
    (fun i j ↦ by
      rw [toTypeDSubgroup_simple, toTypeDSubgroup_simple]
      exact orderOf_typeDSimple_mul_typeDSimple hn i j)
    (isLeast_invCountD hn) (exchange_toTypeDSubgroup hn)

/-- The simple reflections of `typeDCoxeterSystem hn` are `typeDSimple hn`. -/
@[simp] theorem typeDCoxeterSystem_simple {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (TauCeti.DynkinType.D n).rank) :
    (typeDCoxeterSystem hn).simple i = typeDSimple hn i := by
  rw [typeDCoxeterSystem, CoxeterSystem.ofExchange_simple, toTypeDSubgroup_simple]

/-- Word evaluation in `typeDCoxeterSystem hn`. -/
@[simp] theorem typeDCoxeterSystem_wordProd {n : ℕ} (hn : 2 ≤ n)
    (ω : List (Fin (TauCeti.DynkinType.D n).rank)) :
    (typeDCoxeterSystem hn).wordProd ω = (ω.map (typeDSimple hn)).prod := by
  rw [CoxeterSystem.wordProd, funext (typeDCoxeterSystem_simple hn)]

/-- Reversed-index type-$D_n$ Coxeter system on `typeDSubgroup n` (`2 ≤ n`), indexed by `Fin n`
so that `0 ↦ forkGen hn` and `k + 1 ↦ swapGen k`. -/
@[no_expose] noncomputable def typeDCoxeterSystemRev {n : ℕ} (hn : 2 ≤ n) :
    CoxeterSystem (((TauCeti.DynkinType.D n).coxeterMatrix).reindex (typeDRevEquiv n))
      (typeDSubgroup n) :=
  (typeDCoxeterSystem hn).reindex (typeDRevEquiv n)

/-- The simple reflections of `typeDCoxeterSystemRev hn` are `typeDSimpleRev hn`. -/
@[simp] theorem typeDCoxeterSystemRev_simple {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (typeDCoxeterSystemRev hn).simple i = typeDSimpleRev hn i := by
  rw [typeDCoxeterSystemRev, CoxeterSystem.reindex_simple, typeDCoxeterSystem_simple,
    typeDSimple_rev]

/-- Word evaluation in `typeDCoxeterSystemRev hn`. -/
@[simp] theorem typeDCoxeterSystemRev_wordProd {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) :
    (typeDCoxeterSystemRev hn).wordProd ω = (ω.map (typeDSimpleRev hn)).prod := by
  rw [CoxeterSystem.wordProd, funext (typeDCoxeterSystemRev_simple hn)]

/-- The Coxeter length of `w : typeDSubgroup n` in `typeDCoxeterSystem hn` equals its intrinsic
type-$D$ inversion count `(w : SignedPerm n).invCountD`. -/
@[simp] theorem typeDCoxeterSystem_length_eq_invCountD {n : ℕ} (hn : 2 ≤ n) (w : typeDSubgroup n) :
    (typeDCoxeterSystem hn).length w = (w : SignedPerm n).invCountD := by
  rw [typeDCoxeterSystem, CoxeterSystem.length_ofExchange]

/-- The Coxeter length of `w : typeDSubgroup n` in `typeDCoxeterSystemRev hn` equals
`(w : SignedPerm n).invCountD`. -/
@[simp] theorem typeDCoxeterSystemRev_length_eq_invCountD {n : ℕ} (hn : 2 ≤ n)
    (w : typeDSubgroup n) :
    (typeDCoxeterSystemRev hn).length w = (w : SignedPerm n).invCountD := by
  rw [typeDCoxeterSystemRev, CoxeterSystem.length_reindex, typeDCoxeterSystem_length_eq_invCountD]

/-- Index `0` (the fork reflection `forkGen hn`) is a right descent of `w` in
`typeDCoxeterSystemRev hn` if and only if `w.signedVal 0 + w.signedVal 1 < 0`. -/
theorem isRightDescent_typeDCoxeterSystemRev_zero_iff {n : ℕ} (hn : 2 ≤ n) (w : typeDSubgroup n) :
    (typeDCoxeterSystemRev hn).IsRightDescent w ⟨0, by omega⟩ ↔
      (w : SignedPerm n).signedVal ⟨0, by omega⟩ +
        (w : SignedPerm n).signedVal ⟨1, by omega⟩ < 0 := by
  rw [CoxeterSystem.IsRightDescent, typeDCoxeterSystemRev_simple,
    typeDCoxeterSystemRev_length_eq_invCountD, typeDCoxeterSystemRev_length_eq_invCountD,
    Subgroup.coe_mul, coe_typeDSimpleRev_zero, invCountD_mul_forkGen hn]
  by_cases hlt : (w : SignedPerm n).signedVal ⟨0, by omega⟩ +
      (w : SignedPerm n).signedVal ⟨1, by omega⟩ < 0
  · have hpos : 0 < (w : SignedPerm n).invCountD := by
      have := invCountD_mul_forkGen_of_sum_lt_zero hn hlt; omega
    rw [ite_eq_left hlt]; constructor <;> intro <;> [exact hlt; omega]
  · rw [ite_eq_right hlt]; constructor <;> intro h <;> [omega; exact absurd h hlt]

/-- Index `i + 1` (the adjacent swap `swapGen i`) is a right descent of `w` in
`typeDCoxeterSystemRev hn` if and only if `w.signedVal (i + 1) < w.signedVal i`. -/
theorem isRightDescent_typeDCoxeterSystemRev_succ_iff {n : ℕ} (hn : 2 ≤ n) (w : typeDSubgroup n)
    (i : Fin (n - 1)) :
    (typeDCoxeterSystemRev hn).IsRightDescent w ⟨i.val + 1, by omega⟩ ↔
      (w : SignedPerm n).signedVal ⟨i.val + 1, by omega⟩ <
        (w : SignedPerm n).signedVal ⟨i.val, by omega⟩ := by
  rw [CoxeterSystem.IsRightDescent, typeDCoxeterSystemRev_simple,
    typeDCoxeterSystemRev_length_eq_invCountD, typeDCoxeterSystemRev_length_eq_invCountD,
    Subgroup.coe_mul, coe_typeDSimpleRev_succ, invCountD_mul_swapGen]
  by_cases hlt : (w : SignedPerm n).signedVal ⟨i.val + 1, by omega⟩ <
      (w : SignedPerm n).signedVal ⟨i.val, by omega⟩
  · have hpos : 0 < (w : SignedPerm n).invCountD := by
      have := invCountD_mul_swapGen_of_gt (w := (w : SignedPerm n)) (i := i) hlt; omega
    rw [ite_eq_left hlt]; constructor <;> intro <;> [exact hlt; omega]
  · rw [ite_eq_right hlt]; constructor <;> intro h <;> [omega; exact absurd h hlt]

/-- The Poincaré polynomial of `typeDCoxeterSystemRev hn` agrees with that of
`typeDCoxeterSystem hn`. -/
theorem poincarePolynomial_typeDCoxeterSystemRev {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.poincarePolynomial (typeDCoxeterSystemRev hn) =
      TauCeti.poincarePolynomial (typeDCoxeterSystem hn) := by
  rw [typeDCoxeterSystemRev, TauCeti.poincarePolynomial_reindex]

/-- The Poincaré polynomial of `typeDCoxeterSystem hn` (`2 ≤ n`) has degree `n * (n - 1)`. -/
theorem natDegree_poincarePolynomial_typeDCoxeterSystem {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.poincarePolynomial (typeDCoxeterSystem hn)).natDegree = n * (n - 1) := by
  have hmax := TauCeti.natDegree_poincarePolynomial (typeDCoxeterSystem hn)
  refine le_antisymm ?_ (hmax.2 ⟨typeDLongestElement hn, by
    rw [typeDCoxeterSystem_length_eq_invCountD, invCountD_typeDLongestElement]⟩)
  obtain ⟨w, hw⟩ := hmax.1
  rw [← hw, typeDCoxeterSystem_length_eq_invCountD]
  exact invCountD_le (w : SignedPerm n)

/-- The Poincaré polynomial of `typeDCoxeterSystem hn` (`2 ≤ n`) is monic (`leadingCoeff = 1`),
as `typeDLongestElement hn` is the unique element of maximal length `n * (n - 1)`. -/
theorem leadingCoeff_poincarePolynomial_typeDCoxeterSystem {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.poincarePolynomial (typeDCoxeterSystem hn)).leadingCoeff = 1 := by
  rw [TauCeti.leadingCoeff_poincarePolynomial, natDegree_poincarePolynomial_typeDCoxeterSystem]
  norm_cast
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨typeDLongestElement hn, by
    rw [typeDCoxeterSystem_length_eq_invCountD, invCountD_typeDLongestElement]⟩⟩⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  rw [typeDCoxeterSystem_length_eq_invCountD] at hu hv
  exact Subtype.ext ((eq_typeDLongestElement_of_invCountD_eq hn hu).trans
    (eq_typeDLongestElement_of_invCountD_eq hn hv).symm)

end CoxeterSystemD

section BoundaryAndWitnesses

/-- Boundary sharpness at `n = 1`: `typeDSubgroup 1` has cardinality `1` and therefore admits no
Coxeter system over `(TauCeti.DynkinType.D 1).coxeterMatrix` (which has rank `1` and requires a
non-identity simple reflection). -/
theorem isEmpty_coxeterSystem_typeDSubgroup_one :
    IsEmpty (CoxeterSystem (TauCeti.DynkinType.D 1).coxeterMatrix (typeDSubgroup 1)) := by
  refine ⟨fun cs ↦ ?_⟩
  have hcard : Fintype.card (typeDSubgroup 1) ≤ 1 := by
    rw [card_typeDSubgroup (le_refl 1)]; decide
  have hsub : Subsingleton (typeDSubgroup 1) := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact cs.simple_ne_one (0 : Fin 1) (Subsingleton.elim _ _)

instance instIsEmptyCoxeterSystemTypeDOne :
    IsEmpty (CoxeterSystem (TauCeti.DynkinType.D 1).coxeterMatrix (typeDSubgroup 1)) :=
  isEmpty_coxeterSystem_typeDSubgroup_one

/-- Sharpness of the `typeDSubgroup` hypothesis in `invCountD_eq_zero_iff_of_mem_typeDSubgroup`:
on `SignedPerm 1`, `flipGen 0` has `invCountD = 0` despite `flipGen 0 ≠ 1`. -/
theorem invCountD_flipGen_finOne :
    (flipGen (0 : Fin 1)).invCountD = 0 ∧ flipGen (0 : Fin 1) ≠ 1 :=
  ⟨by decide, flipGen_ne_one 0⟩

/-- Concrete witnesses on `typeDSubgroup 3`: `forkGen` has `invCountD = 1` while `invCount = 3`,
commutes with `swapGen 0` (product of `invCountD = 2`), satisfies `(forkGen * swapGen 1) ^ 3 = 1`
without commuting with `swapGen 1`, and `typeDLongestElement` (`[+1, -2, -3]`) has length `6`. -/
theorem typeD_finThree_witness :
    let hn : 2 ≤ 3 := by decide
    (forkGen hn).invCountD = 1 ∧
      (forkGen hn).invCount = 3 ∧
      forkGen hn * swapGen 0 = swapGen 0 * forkGen hn ∧
      (forkGen hn * swapGen 0).invCountD = 2 ∧
      forkGen hn * swapGen 1 ≠ swapGen 1 * forkGen hn ∧
      (typeDCoxeterSystem hn).length (typeDLongestElement hn) = 6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [typeDCoxeterSystem_length_eq_invCountD, invCountD_typeDLongestElement]

/-- Right-descent witness in `typeDCoxeterSystemRev` on `typeDSubgroup 3`: for `w = forkGen *
swapGen 1` (`[-2, +3, -1]`), index `2` (`swapGen 1`) is a right descent while indices `0`
(`forkGen`) and `1` (`swapGen 0`) are not. -/
theorem isRightDescent_typeD_finThree_witness :
    let hn : 2 ≤ 3 := by decide
    let w : typeDSubgroup 3 := typeDSimpleRev hn 0 * typeDSimpleRev hn 2
    (typeDCoxeterSystemRev hn).IsRightDescent w ⟨2, by omega⟩ ∧
      ¬ (typeDCoxeterSystemRev hn).IsRightDescent w ⟨0, by omega⟩ ∧
      ¬ (typeDCoxeterSystemRev hn).IsRightDescent w ⟨1, by omega⟩ := by
  dsimp only
  rw [show (⟨2, _⟩ : Fin 3) = ⟨(1 : Fin 2).val + 1, by omega⟩ from rfl,
    show (⟨1, _⟩ : Fin 3) = ⟨(0 : Fin 2).val + 1, by omega⟩ from rfl,
    isRightDescent_typeDCoxeterSystemRev_succ_iff (by decide) _ 1,
    isRightDescent_typeDCoxeterSystemRev_zero_iff (by decide) _,
    isRightDescent_typeDCoxeterSystemRev_succ_iff (by decide) _ 0]
  decide

/-- Concrete $D_4$ three-leaf star witness on `typeDSubgroup 4`: the three leaf reflections
`forkGen`, `swapGen 0`, and `swapGen 2` commute pairwise, none of them commutes with the central
branch reflection `swapGen 1`, and `typeDLongestElement` (`= longestElement 4`) has length `12`.
-/
theorem typeD_finFour_star_witness :
    let hn : 2 ≤ 4 := by decide
    forkGen hn * swapGen 0 = swapGen 0 * forkGen hn ∧
      forkGen hn * swapGen 2 = swapGen 2 * forkGen hn ∧
      swapGen (n := 4) 0 * swapGen 2 = swapGen 2 * swapGen 0 ∧
      forkGen hn * swapGen 1 ≠ swapGen 1 * forkGen hn ∧
      swapGen (n := 4) 0 * swapGen 1 ≠ swapGen 1 * swapGen 0 ∧
      swapGen (n := 4) 2 * swapGen 1 ≠ swapGen 1 * swapGen 2 ∧
      (typeDCoxeterSystem hn).length (typeDLongestElement hn) = 12 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [typeDCoxeterSystem_length_eq_invCountD, invCountD_typeDLongestElement]

end BoundaryAndWitnesses

end SignedPerm
