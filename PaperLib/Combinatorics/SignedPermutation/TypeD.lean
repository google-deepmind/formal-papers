module

public import PaperLib.Combinatorics.SignedPermutation.Basic

/-!
# Even-Signed Permutations and the Type D Subgroup

This module develops the even-signed subgroup $D_n \trianglelefteq B_n$ of the hyperoctahedral
group `SignedPerm n`. It defines the negative-coordinate count `SignedPerm.negCount`, the
sign-product homomorphism `SignedPerm.signProdHom : SignedPerm n →* ℤˣ`, the Type $D$ subgroup
`SignedPerm.typeDSubgroup n` as its kernel, and the positive embedding
`SignedPerm.permEmbedHom : Equiv.Perm (Fin n) →* SignedPerm n`, proving normality, index $2$ and
cardinality $2^{n-1} n!$ for $n \ge 1$, the index-$2$ multiplication parity law, interval-reversal
parity laws, and boundary/nontrivial witnesses.

## Main declarations

- `SignedPerm.negCount`, `SignedPerm.negCount_def`, `SignedPerm.negCount_one`,
  `SignedPerm.negCount_zero`, `SignedPerm.negCount_eq_card_signedVal_lt_zero`,
  `SignedPerm.negCount_inv`, `SignedPerm.negCount_reverseInterval_self`,
  `SignedPerm.even_negCount_reverseInterval_self_iff`, `SignedPerm.negCount_signedRevRange`:
  count of negative coordinates, inversion invariance, and reversal counts.
- `SignedPerm.signProdHom`, `SignedPerm.signProdHom_def`, `SignedPerm.signProdHom_eq_neg_one_pow`,
  `SignedPerm.signProdHom_eq_one_iff_even_negCount`, `SignedPerm.signProdHom_surjective`,
  `SignedPerm.not_surjective_signProdHom_zero`: sign-product homomorphism into `ℤˣ` and
  surjectivity for `1 ≤ n` (with boundary failure at `n = 0`).
- `SignedPerm.typeDSubgroup`, `SignedPerm.typeDSubgroup_def`,
  `SignedPerm.mem_typeDSubgroup_iff`, `SignedPerm.instDecidableMemTypeDSubgroup`,
  `SignedPerm.instNormalTypeDSubgroup`, `SignedPerm.typeDSubgroup_normal`,
  `SignedPerm.typeDSubgroup_zero`, `SignedPerm.index_typeDSubgroup`,
  `SignedPerm.natCard_typeDSubgroup`, `SignedPerm.card_typeDSubgroup`,
  `SignedPerm.mem_typeDSubgroup_mul_iff`, `SignedPerm.mem_typeDSubgroup_signedRevRange_iff`,
  `SignedPerm.mem_typeDSubgroup_reverseInterval_iff`,
  `SignedPerm.mem_typeDSubgroup_reverseInterval_self_iff`: Type $D$ subgroup $D_n$, index $2$ and
  cardinality $2^{n-1} n!$ for $n \ge 1$, multiplication parity, and reversal parity criteria.
- `SignedPerm.permEmbedHom`, `SignedPerm.permEmbedHom_def`, `SignedPerm.permEmbedHom_perm`,
  `SignedPerm.permEmbedHom_sign`, `SignedPerm.permEmbedHom_injective`,
  `SignedPerm.signedVal_permEmbedHom`, `SignedPerm.permEmbedHom_mem_typeDSubgroup`,
  `SignedPerm.permHom_comp_permEmbedHom`: injective section embedding of `Equiv.Perm (Fin n)`
  into `typeDSubgroup n`.
- `SignedPerm.exists_mem_typeDSubgroup_finTwo`, `SignedPerm.exists_notMem_typeDSubgroup_finTwo`:
  nontrivial `SignedPerm 2` membership and non-membership witnesses.

## References

* Nicolle González, Pamela E. Harris, Gordon Rojas Kirby, Mariana Smit Vega Garcia, Bridget
  Eileen Tenner, *Pinnacle sets of signed permutations*, arXiv:2301.02628 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SignedPerm

section NegCount

variable {n : ℕ}

/-- The number of negative coordinates of a signed permutation `a : SignedPerm n`. -/
def negCount (a : SignedPerm n) : ℕ :=
  (Finset.univ.filter a.IsNegative).card

lemma negCount_def (a : SignedPerm n) :
    a.negCount = (Finset.univ.filter a.IsNegative).card := rfl

/-- The identity signed permutation has zero negative coordinates. -/
@[simp, grind =] theorem negCount_one (n : ℕ) : (1 : SignedPerm n).negCount = 0 := by
  rw [negCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  exact not_isNegative_one n k

/-- Every signed permutation on `Fin 0` has zero negative coordinates. -/
@[simp, grind =] theorem negCount_zero (a : SignedPerm 0) : a.negCount = 0 := by
  rw [negCount_def, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]

/-- The negative-sign count `a.negCount` equals the number of negative entries in `a.signedVal`. -/
theorem negCount_eq_card_signedVal_lt_zero (a : SignedPerm n) :
    a.negCount = (Finset.univ.filter (fun k ↦ a.signedVal k < 0)).card := by
  simp only [negCount_def, isNegative_iff_signedVal_lt_zero]

/-- Inversion preserves the number of negative coordinates of a signed permutation. -/
@[simp, grind =] theorem negCount_inv (a : SignedPerm n) : a⁻¹.negCount = a.negCount := by
  rw [negCount_def, negCount_def]
  refine Finset.card_bij (fun k _ ↦ a.perm⁻¹ k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNegative_iff, inv_sign] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h
    exact (a.perm⁻¹).injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNegative_iff] at hj
    refine ⟨a.perm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isNegative_iff, inv_sign]
    simpa using hj

private lemma isNegative_reverseInterval_self_iff (a : SignedPerm n) (k j : Fin n) :
    (a.reverseInterval k k).IsNegative j ↔
      if j = k then ¬ a.IsNegative k else a.IsNegative j := by
  rw [isNegative_iff, reverseInterval_sign, revRangePerm_self, Equiv.Perm.one_apply]
  by_cases hj : j = k
  · subst hj
    simp only [le_rfl, and_self, ↓reduceIte, isNegative_iff]
    cases a.sign j <;> simp
  · have hnot : ¬ (k ≤ j ∧ j ≤ k) := fun h ↦ hj (le_antisymm h.2 h.1)
    simp [hj, hnot, isNegative_iff]

/-- Reversing the singleton interval `[k, k]` decrements `a.negCount` when coordinate `k` is
negative and increments `a.negCount` otherwise. -/
theorem negCount_reverseInterval_self (a : SignedPerm n) (k : Fin n) :
    (a.reverseInterval k k).negCount =
      if a.IsNegative k then a.negCount - 1 else a.negCount + 1 := by
  rw [negCount_def, negCount_def]
  by_cases hk : a.IsNegative k
  · have hsk : a.sign k = true := (isNegative_iff a k).mp hk
    have hfilt : Finset.univ.filter (a.reverseInterval k k).IsNegative =
        (Finset.univ.filter a.IsNegative).erase k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        isNegative_reverseInterval_self_iff]
      by_cases hj : j = k
      · subst hj; simp [isNegative_iff, hsk]
      · simp [hj]
    have hmem : k ∈ Finset.univ.filter a.IsNegative :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    simp only [hk, ↓reduceIte, hfilt, Finset.card_erase_of_mem hmem]
  · have hsk : a.sign k = false := Bool.eq_false_iff.mpr (fun h ↦ hk ((isNegative_iff a k).mpr h))
    have hfilt : Finset.univ.filter (a.reverseInterval k k).IsNegative =
        insert k (Finset.univ.filter a.IsNegative) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        isNegative_reverseInterval_self_iff]
      by_cases hj : j = k
      · subst hj; simp [isNegative_iff, hsk]
      · simp [hj]
    have hnot : k ∉ Finset.univ.filter a.IsNegative :=
      fun h ↦ hk (Finset.mem_filter.mp h).2
    simp only [hk, ↓reduceIte, hfilt, Finset.card_insert_of_notMem hnot]

/-- Reversing any singleton interval `[k, k]` flips the parity of `a.negCount`. -/
theorem even_negCount_reverseInterval_self_iff (a : SignedPerm n) (k : Fin n) :
    Even (a.reverseInterval k k).negCount ↔ ¬ Even a.negCount := by
  rw [negCount_reverseInterval_self]
  by_cases hk : a.IsNegative k
  · have hpos : 1 ≤ a.negCount := by
      rw [negCount_def]
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    simp only [hk, ↓reduceIte]
    have hsucc : (a.negCount - 1) + 1 = a.negCount := Nat.sub_add_cancel hpos
    nth_rw 2 [← hsucc]
    simp [Nat.even_add_one]
  · simp only [hk, ↓reduceIte]
    exact Nat.even_add_one

/-- The signed interval reversal element `signedRevRange i j` has `j.val + 1 - i.val` negative
coordinates (equal to the cardinality of `[i, j]` when `i ≤ j`, and `0` when `j < i`). -/
theorem negCount_signedRevRange (i j : Fin n) :
    (signedRevRange i j).negCount = j.val + 1 - i.val := by
  rw [negCount_def]
  have hfilt : Finset.univ.filter (signedRevRange i j).IsNegative = Finset.Icc i j := by
    ext k
    simp [isNegative_iff, signedRevRange_sign, Finset.mem_Icc]
  rw [hfilt, Fin.card_Icc]

end NegCount

section SignProductAndTypeD

variable {n : ℕ}

private lemma bool_sign_xor (s t : Bool) :
    (if xor s t = true then (-1 : ℤˣ) else 1) =
      (if s = true then (-1 : ℤˣ) else 1) * (if t = true then (-1 : ℤˣ) else 1) := by
  cases s <;> cases t <;> rfl

/-- The sign-product homomorphism `SignedPerm n →* ℤˣ`, mapping `a` to the product over
`k : Fin n` of `-1` at negative coordinates and `1` at positive coordinates. -/
def signProdHom (n : ℕ) : SignedPerm n →* ℤˣ where
  toFun a := ∏ k : Fin n, if a.IsNegative k then (-1 : ℤˣ) else 1
  map_one' := by
    simp only [not_isNegative_one, ↓reduceIte, Finset.prod_const_one]
  map_mul' a b := by
    simp only [isNegative_iff, mul_sign, bool_sign_xor, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp b.perm (fun k ↦ if a.sign k = true then (-1 : ℤˣ) else 1)

lemma signProdHom_def (a : SignedPerm n) :
    signProdHom n a = ∏ k : Fin n, if a.IsNegative k then (-1 : ℤˣ) else 1 := rfl

/-- The sign product of `a : SignedPerm n` equals `(-1 : ℤˣ) ^ a.negCount`. -/
theorem signProdHom_eq_neg_one_pow (a : SignedPerm n) :
    signProdHom n a = (-1 : ℤˣ) ^ a.negCount := by
  rw [signProdHom_def, negCount_def, Finset.prod_ite]
  simp

/-- The sign product of `a : SignedPerm n` equals `1` if and only if `a.negCount` is even. -/
theorem signProdHom_eq_one_iff_even_negCount (a : SignedPerm n) :
    signProdHom n a = 1 ↔ Even a.negCount := by
  rw [signProdHom_eq_neg_one_pow]
  rcases Nat.even_or_odd a.negCount with he | ho
  · simp [he]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp [ho.neg_one_pow, hne, Nat.not_even_iff_odd.mpr ho]

/-- For `1 ≤ n`, the sign-product homomorphism `signProdHom n : SignedPerm n →* ℤˣ` is
surjective. -/
theorem signProdHom_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (signProdHom n) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one (signProdHom n)⟩
  · let k₀ : Fin n := ⟨0, hn⟩
    refine ⟨(1 : SignedPerm n).reverseInterval k₀ k₀, ?_⟩
    rw [signProdHom_eq_neg_one_pow, negCount_reverseInterval_self]
    simp

/-- Boundary sharpness at `n = 0`: `signProdHom 0 : SignedPerm 0 →* ℤˣ` is not surjective
because every element of `SignedPerm 0` has sign product `1`. -/
theorem not_surjective_signProdHom_zero : ¬ Function.Surjective (signProdHom 0) := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (-1 : ℤˣ)
  rw [signProdHom_eq_neg_one_pow, negCount_zero, pow_zero] at ha
  exact absurd ha (by decide)

/-- The Type $D$ subgroup $D_n \trianglelefteq B_n$ of even-signed permutations: the kernel of
`signProdHom n`, consisting of signed permutations with an even number of negative
coordinates. -/
def typeDSubgroup (n : ℕ) : Subgroup (SignedPerm n) :=
  (signProdHom n).ker

lemma typeDSubgroup_def (n : ℕ) : typeDSubgroup n = (signProdHom n).ker := rfl

/-- Membership characterization for `typeDSubgroup n`: `a ∈ typeDSubgroup n` if and only if
`a.negCount` is even. -/
@[simp, grind =] theorem mem_typeDSubgroup_iff (a : SignedPerm n) :
    a ∈ typeDSubgroup n ↔ Even a.negCount := by
  rw [typeDSubgroup_def, MonoidHom.mem_ker, signProdHom_eq_one_iff_even_negCount]

/-- Decidability of membership in the Type $D$ subgroup `typeDSubgroup n`. -/
instance instDecidableMemTypeDSubgroup (n : ℕ) : DecidablePred (· ∈ typeDSubgroup n) :=
  fun a ↦ decidable_of_iff (signProdHom n a = 1) (by
    dsimp only
    rw [typeDSubgroup_def, MonoidHom.mem_ker])

/-- Normal subgroup typeclass instance for `typeDSubgroup n` in `SignedPerm n`. -/
instance instNormalTypeDSubgroup (n : ℕ) : (typeDSubgroup n).Normal := by
  rw [typeDSubgroup_def]
  exact (signProdHom n).normal_ker

/-- The Type $D$ subgroup `typeDSubgroup n` is normal in `SignedPerm n`. -/
theorem typeDSubgroup_normal (n : ℕ) : (typeDSubgroup n).Normal :=
  instNormalTypeDSubgroup n

/-- At `n = 0`, every signed permutation lies in `typeDSubgroup 0`, so `typeDSubgroup 0 = ⊤`. -/
@[simp] theorem typeDSubgroup_zero : typeDSubgroup 0 = ⊤ := by
  ext a
  simp

/-- For `1 ≤ n`, the Type $D$ subgroup `typeDSubgroup n` has index `2` in `SignedPerm n`. -/
theorem index_typeDSubgroup {n : ℕ} (hn : 1 ≤ n) : (typeDSubgroup n).index = 2 := by
  rw [typeDSubgroup_def, Subgroup.index_eq_card]
  have hbij := QuotientGroup.quotientKerEquivOfSurjective (signProdHom n)
    (signProdHom_surjective hn)
  rw [Nat.card_congr hbij.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- For `1 ≤ n`, `Fintype.card (typeDSubgroup n) = 2 ^ (n - 1) * n!`. -/
theorem card_typeDSubgroup {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (typeDSubgroup n) = 2 ^ (n - 1) * n.factorial := by
  have hlag := Subgroup.card_mul_index (typeDSubgroup n)
  simp only [index_typeDSubgroup hn, Nat.card_eq_fintype_card, card_eq] at hlag
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    nth_rw 1 [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow, mul_right_comm] at hlag
  exact Nat.mul_right_cancel (by positivity) hlag

/-- For `1 ≤ n`, `Nat.card (typeDSubgroup n) = 2 ^ (n - 1) * n!`. -/
theorem natCard_typeDSubgroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (typeDSubgroup n) = 2 ^ (n - 1) * n.factorial := by
  rw [Nat.card_eq_fintype_card]
  exact card_typeDSubgroup hn

/-- Index-2 parity law for multiplication in `SignedPerm n`: `a * b ∈ typeDSubgroup n` if and
only if `a` and `b` have the same membership status in `typeDSubgroup n`. -/
theorem mem_typeDSubgroup_mul_iff (a b : SignedPerm n) :
    a * b ∈ typeDSubgroup n ↔ (a ∈ typeDSubgroup n ↔ b ∈ typeDSubgroup n) := by
  simp only [typeDSubgroup_def, MonoidHom.mem_ker, map_mul]
  rcases Int.units_eq_one_or (signProdHom n a) with ha | ha <;>
    rcases Int.units_eq_one_or (signProdHom n b) with hb | hb <;>
    simp [ha, hb]

/-- `signedRevRange i j ∈ typeDSubgroup n` if and only if `j.val + 1 - i.val` is even. -/
theorem mem_typeDSubgroup_signedRevRange_iff (i j : Fin n) :
    signedRevRange i j ∈ typeDSubgroup n ↔ Even (j.val + 1 - i.val) := by
  rw [mem_typeDSubgroup_iff, negCount_signedRevRange]

/-- Reversing an interval `[i, j]` preserves `typeDSubgroup n` membership if and only if
`j.val + 1 - i.val` is even. -/
theorem mem_typeDSubgroup_reverseInterval_iff (a : SignedPerm n) (i j : Fin n) :
    a.reverseInterval i j ∈ typeDSubgroup n ↔
      (a ∈ typeDSubgroup n ↔ Even (j.val + 1 - i.val)) := by
  rw [reverseInterval_eq_mul_signedRevRange, mem_typeDSubgroup_mul_iff,
    mem_typeDSubgroup_signedRevRange_iff]

/-- Reversing any singleton interval `[k, k]` toggles membership in `typeDSubgroup n`. -/
theorem mem_typeDSubgroup_reverseInterval_self_iff (a : SignedPerm n) (k : Fin n) :
    a.reverseInterval k k ∈ typeDSubgroup n ↔ a ∉ typeDSubgroup n := by
  simp only [mem_typeDSubgroup_iff, even_negCount_reverseInterval_self_iff]

end SignProductAndTypeD

section PermEmbedding

variable {n : ℕ}

/-- The canonical injective group homomorphism `Equiv.Perm (Fin n) →* SignedPerm n` embedding
ordinary permutations as positive signed permutations. -/
def permEmbedHom (n : ℕ) : Equiv.Perm (Fin n) →* SignedPerm n where
  toFun σ := ⟨σ, fun _ ↦ false⟩
  map_one' := SignedPerm.ext (by simp) (funext fun k ↦ by simp)
  map_mul' σ τ := SignedPerm.ext (by simp) (funext fun k ↦ by simp)

lemma permEmbedHom_def (σ : Equiv.Perm (Fin n)) :
    permEmbedHom n σ = ⟨σ, fun _ ↦ false⟩ := rfl

@[simp, grind =] lemma permEmbedHom_perm (σ : Equiv.Perm (Fin n)) :
    (permEmbedHom n σ).perm = σ := rfl

@[simp, grind =] lemma permEmbedHom_sign (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (permEmbedHom n σ).sign k = false := rfl

/-- The embedding `permEmbedHom n : Equiv.Perm (Fin n) →* SignedPerm n` is injective. -/
theorem permEmbedHom_injective (n : ℕ) : Function.Injective (permEmbedHom n) := by
  intro σ τ h
  have hp := congrArg SignedPerm.perm h
  simpa using hp

/-- Signed values of an embedded unsigned permutation `permEmbedHom n σ`. -/
theorem signedVal_permEmbedHom (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (permEmbedHom n σ).signedVal k = ((σ k).val : ℤ) + 1 := by
  simp [signedVal_def]

/-- Every unsigned permutation embedded via `permEmbedHom n` lies in `typeDSubgroup n`. -/
theorem permEmbedHom_mem_typeDSubgroup (σ : Equiv.Perm (Fin n)) :
    permEmbedHom n σ ∈ typeDSubgroup n := by
  rw [mem_typeDSubgroup_iff, negCount_def]
  have hzero : (Finset.univ.filter (permEmbedHom n σ).IsNegative).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    simp [isNegative_iff]
  rw [hzero]
  exact Even.zero

/-- The embedding `permEmbedHom n` is a group-homomorphic section of `permHom n`. -/
theorem permHom_comp_permEmbedHom (n : ℕ) :
    (permHom n).comp (permEmbedHom n) = MonoidHom.id (Equiv.Perm (Fin n)) := by
  ext σ k
  simp

end PermEmbedding

section Witnesses

/-- Nontrivial `SignedPerm 2` witness in `typeDSubgroup 2`: `(-1, -2)` is distinct from `1` and
has two negative coordinates. -/
theorem exists_mem_typeDSubgroup_finTwo :
    ∃ a : SignedPerm 2, a ≠ 1 ∧ a ∈ typeDSubgroup 2 := by
  refine ⟨⟨1, fun _ ↦ true⟩, ?_, ?_⟩
  · intro h
    have hs := congrArg (fun x : SignedPerm 2 ↦ x.sign 0) h
    simp at hs
  · rw [mem_typeDSubgroup_iff, negCount_def]
    have hfilt : Finset.univ.filter (⟨1, fun _ ↦ true⟩ : SignedPerm 2).IsNegative =
        Finset.univ := by
      ext k
      simp [isNegative_iff]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    exact ⟨1, rfl⟩

/-- Non-tautology `SignedPerm 2` witness outside `typeDSubgroup 2`: `(-1, +2)` has one negative
coordinate. -/
theorem exists_notMem_typeDSubgroup_finTwo :
    ∃ a : SignedPerm 2, a ∉ typeDSubgroup 2 := by
  refine ⟨⟨1, fun k ↦ k == 0⟩, ?_⟩
  rw [mem_typeDSubgroup_iff, negCount_def]
  have hfilt : Finset.univ.filter (⟨1, fun k ↦ k == 0⟩ : SignedPerm 2).IsNegative = {0} := by
    ext k
    fin_cases k <;> simp [isNegative_iff]
  rw [hfilt, Finset.card_singleton]
  decide

end Witnesses

end SignedPerm
