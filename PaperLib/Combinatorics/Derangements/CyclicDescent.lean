module

public import PaperLib.Algebra.MonoidAlgebra.EulerianIdempotent

import TauCeti.Data.Fin.Basic

/-!
# Cyclic Descents and Integer-Shift Conjugation Invariance

This module extends the canonical circular-descent API (`Equiv.Perm.IsCircDescentAt`,
`Equiv.Perm.circDescentSet`, `Equiv.Perm.circDescentCount`, and `Equiv.Perm.cyclePerm`) from
`PaperLib.Algebra.MonoidAlgebra.EulerianIdempotent` with:

1. Identity evaluations `circDescentSet_perm_one` and `circDescentCount_perm_one`, pointwise
   comparison with `Equiv.Perm.descentSet`, and sandwich bounds
   `σ.descentCount ≤ σ.circDescentCount ≤ σ.descentCount + 1`.
2. Extremal-value membership/exclusion (`inv_apply_last_mem_circDescentSet`,
   `inv_apply_zero_not_mem_circDescentSet`) and sharp general bounds `1 ≤ σ.circDescentCount`
   (for `2 ≤ n`) and `σ.circDescentCount ≤ n - 1` (for all `n : ℕ`).
3. Set-level left and right shift identities (`circDescentSet_mul_cyclePerm`,
   `circDescentSet_cyclePerm_mul`), integer-power rotation and conjugation invariance of
   `circDescentCount` under both `cyclePerm n` and `finRotate n`, and descent counts of powers
   `(finRotate n) ^ t` and `(finRotate n) ^ k`.

## Main declarations

* `Equiv.Perm.circDescentSet_perm_one`, `Equiv.Perm.circDescentCount_perm_one`,
  `Equiv.Perm.castSucc_mem_circDescentSet_iff`, `Equiv.Perm.last_mem_circDescentSet_iff`,
  `Equiv.Perm.circDescentSet_succ_eq_ite`, `Equiv.Perm.descentSet_subset_circDescentSet`,
  `Equiv.Perm.circDescentCount_eq_descentCount_add`, `Equiv.Perm.descentCount_le_circDescentCount`,
  `Equiv.Perm.circDescentCount_le_descentCount_add_one`: identity evaluation, linear comparison,
  and sandwich bounds on `Fin (n + 1)`.
* `Equiv.Perm.inv_apply_last_mem_circDescentSet`,
  `Equiv.Perm.inv_apply_zero_not_mem_circDescentSet`,
  `Equiv.Perm.one_le_circDescentCount`, `Equiv.Perm.circDescentCount_le_pred`: extremal-value
  membership/exclusion and sharp bounds on `circDescentCount`.
* `Equiv.Perm.circDescentSet_mul_cyclePerm`, `Equiv.Perm.circDescentSet_cyclePerm_mul`,
  `Equiv.Perm.circDescentCount_mul_cyclePerm_inv`,
  `Equiv.Perm.circDescentCount_mul_cyclePerm_zpow`,
  `Equiv.Perm.circDescentCount_cyclePerm_inv_mul`,
  `Equiv.Perm.circDescentCount_cyclePerm_zpow_mul`,
  `Equiv.Perm.circDescentCount_conj_cyclePerm`, `Equiv.Perm.circDescentCount_conj_cyclePerm_inv`,
  `Equiv.Perm.circDescentCount_conj_cyclePerm_zpow`,
  `Equiv.Perm.circDescentCount_conj_cyclePerm_zpow'`,
  `Equiv.Perm.circDescentCount_mul_finRotate_zpow`,
  `Equiv.Perm.circDescentCount_finRotate_zpow_mul`,
  `Equiv.Perm.circDescentCount_conj_finRotate_zpow`,
  `Equiv.Perm.circDescentCount_conj_finRotate_zpow'`: set-level shift laws and integer-power
  rotation and conjugation invariance.
* `Equiv.Perm.descentSet_finRotate_pow`, `Equiv.Perm.descentCount_finRotate_pow`,
  `Equiv.Perm.circDescentCount_finRotate_pow`: linear and cyclic descent evaluations on powers of
  `finRotate n`.
* `Equiv.Perm.circDescentCount_conj_witness_fin4`, `Equiv.Perm.circDescentCount_fin_one_sharpness`,
  `Equiv.Perm.descentCount_finRotate_pow_sharpness`: non-vacuity and sharpness witnesses.

## References

* Yisca Kares, *The range of the des statistic for conjugacy classes in $S_n$*, arXiv:2505.22828
  (2025) (source licensed under CC0 1.0).
-/

public section

namespace Equiv.Perm

/-! ### Identity evaluation, comparison with linear descents, and sandwich bounds -/

section CircDescentComparison

variable {n : ℕ}

variable (n) in
/-- On `Fin (n + 2)`, the circular descent finset of the identity permutation `1` is the
singleton `{Fin.last (n + 1)}`. -/
@[simp, grind =] theorem circDescentSet_perm_one :
    (1 : Perm (Fin (n + 2))).circDescentSet = {Fin.last (n + 1)} := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [cyclePerm_def, Fin.last_pos]
  · simp [cyclePerm_def, Fin.castSucc_lt_succ.not_gt, Fin.castSucc_ne_last]

variable (n) in
/-- On `Fin (n + 2)`, the identity permutation `1` has circular descent count `1`. -/
@[simp, grind =] theorem circDescentCount_perm_one :
    (1 : Perm (Fin (n + 2))).circDescentCount = 1 := by
  simp [circDescentCount_def]

/-- On `Fin (n + 1)` and for `j : Fin n`, `j.castSucc` belongs to `σ.circDescentSet` if and only
if it belongs to `σ.descentSet`. -/
theorem castSucc_mem_circDescentSet_iff (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ σ.circDescentSet ↔ j.castSucc ∈ σ.descentSet := by
  rw [descentSet_eq_circDescentSet_erase_last, Finset.mem_erase,
    and_iff_right (Fin.castSucc_ne_last j)]

/-- On `Fin (n + 1)`, the final index `Fin.last n` belongs to `σ.circDescentSet` if and only if
`σ 0 < σ (Fin.last n)`. -/
theorem last_mem_circDescentSet_iff (σ : Perm (Fin (n + 1))) :
    Fin.last n ∈ σ.circDescentSet ↔ σ 0 < σ (Fin.last n) := by
  rw [mem_circDescentSet_iff, cyclePerm_def, finRotate_last]

/-- On `Fin (n + 1)`, `σ.circDescentSet` equals `insert (Fin.last n) σ.descentSet` when
`σ 0 < σ (Fin.last n)` and equals `σ.descentSet` otherwise. -/
theorem circDescentSet_succ_eq_ite (σ : Perm (Fin (n + 1))) :
    σ.circDescentSet =
      if σ 0 < σ (Fin.last n) then insert (Fin.last n) σ.descentSet else σ.descentSet := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [last_mem_circDescentSet_iff]
    split_ifs with h <;> simp [h]
  · rw [castSucc_mem_circDescentSet_iff]
    split_ifs <;> simp [Fin.castSucc_ne_last]

/-- Every linear descent is a circular descent: `σ.descentSet ⊆ σ.circDescentSet`. -/
theorem descentSet_subset_circDescentSet (σ : Perm (Fin n)) :
    σ.descentSet ⊆ σ.circDescentSet := by
  rcases n with _ | m
  · simp
  · rw [descentSet_eq_circDescentSet_erase_last]
    exact Finset.erase_subset _ _

/-- On `Fin (n + 1)`, `σ.circDescentCount` equals `σ.descentCount` plus `1` if
`σ 0 < σ (Fin.last n)` and `0` otherwise. -/
theorem circDescentCount_eq_descentCount_add (σ : Perm (Fin (n + 1))) :
    σ.circDescentCount = σ.descentCount + if σ 0 < σ (Fin.last n) then 1 else 0 := by
  simp only [circDescentCount_eq_descentCount_add_ite, last_mem_circDescentSet_iff]

/-- The linear descent count is at most the circular descent count:
`σ.descentCount ≤ σ.circDescentCount`. -/
theorem descentCount_le_circDescentCount (σ : Perm (Fin n)) :
    σ.descentCount ≤ σ.circDescentCount :=
  Finset.card_le_card (descentSet_subset_circDescentSet σ)

/-- The circular descent count exceeds the linear descent count by at most `1`:
`σ.circDescentCount ≤ σ.descentCount + 1`. -/
theorem circDescentCount_le_descentCount_add_one (σ : Perm (Fin n)) :
    σ.circDescentCount ≤ σ.descentCount + 1 := by
  rcases n with _ | m
  · simp
  · rw [circDescentCount_eq_descentCount_add]
    split_ifs <;> omega

end CircDescentComparison

/-! ### Extremal-value membership and sharp bounds -/

section CircDescentBounds

variable {n : ℕ}

private lemma cyclePerm_ne_self {m : ℕ} (i : Fin (m + 2)) : cyclePerm (m + 2) i ≠ i := by
  rw [cyclePerm_def]
  exact mem_supportFinset_iff.mp (by rw [supportFinset_finRotate]; exact Finset.mem_univ i)

/-- On `Fin (n + 2)`, the preimage `σ⁻¹ (Fin.last (n + 1))` of the maximum value is always a
circular descent of `σ`. -/
theorem inv_apply_last_mem_circDescentSet (σ : Perm (Fin (n + 2))) :
    σ⁻¹ (Fin.last (n + 1)) ∈ σ.circDescentSet := by
  have hinv : σ (σ⁻¹ (Fin.last (n + 1))) = Fin.last (n + 1) := by simp
  rw [mem_circDescentSet_iff, hinv, Fin.lt_last_iff_ne_last]
  intro h
  exact cyclePerm_ne_self (σ⁻¹ (Fin.last (n + 1))) (σ.injective (h.trans hinv.symm))

/-- On `Fin (n + 1)`, the preimage `σ⁻¹ 0` of the minimum value is never a circular descent
of `σ`. -/
theorem inv_apply_zero_not_mem_circDescentSet (σ : Perm (Fin (n + 1))) :
    σ⁻¹ 0 ∉ σ.circDescentSet := by
  have hinv : σ (σ⁻¹ 0) = 0 := by simp
  rw [mem_circDescentSet_iff, hinv]
  exact not_lt_of_ge (Fin.zero_le _)

/-- For `2 ≤ n`, every permutation `σ : Perm (Fin n)` has at least one circular descent:
`1 ≤ σ.circDescentCount`. -/
theorem one_le_circDescentCount (hn : 2 ≤ n) (σ : Perm (Fin n)) :
    1 ≤ σ.circDescentCount := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact (one_le_circDescentCount_and_le (Nat.succ_pos m) σ).1

/-- Every permutation $\sigma \in \mathfrak{S}_n$ has at most $n - 1$ circular descents. -/
theorem circDescentCount_le_pred (σ : Perm (Fin n)) : σ.circDescentCount ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · have hsub : σ.circDescentSet ⊆ (Finset.univ : Finset (Fin (m + 1))).erase (σ⁻¹ 0) := by
      intro i hi
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ inv_apply_zero_not_mem_circDescentSet σ (h ▸ hi), Finset.mem_univ i⟩
    calc
      σ.circDescentCount ≤ ((Finset.univ : Finset (Fin (m + 1))).erase (σ⁻¹ 0)).card :=
        Finset.card_le_card hsub
      _ = m := by simp

end CircDescentBounds

/-! ### Set-level shift laws and integer-power rotation/conjugation invariance -/

section CircDescentRotation

variable {n : ℕ}

/-- Right multiplication by `cyclePerm n` maps the circular descent finset by
`(cyclePerm n)⁻¹`. -/
theorem circDescentSet_mul_cyclePerm (σ : Perm (Fin n)) :
    (σ * cyclePerm n).circDescentSet = σ.circDescentSet.map (cyclePerm n)⁻¹.toEmbedding := by
  ext i
  rw [mem_circDescentSet_mul_cyclePerm_iff, Finset.mem_map]
  refine ⟨fun h ↦ ⟨cyclePerm n i, h, ?_⟩, ?_⟩
  · exact (cyclePerm n).symm_apply_apply i
  · rintro ⟨j, hj, rfl⟩
    change (cyclePerm n ((cyclePerm n).symm j)) ∈ σ.circDescentSet
    rwa [(cyclePerm n).apply_symm_apply j]

/-- On `Fin (n + 2)`, left multiplication by `cyclePerm (n + 2)` removes `σ⁻¹ (Fin.last (n + 1))`
from `σ.circDescentSet` and inserts `(cyclePerm (n + 2))⁻¹ (σ⁻¹ (Fin.last (n + 1)))`. -/
theorem circDescentSet_cyclePerm_mul (σ : Perm (Fin (n + 2))) :
    (cyclePerm (n + 2) * σ).circDescentSet =
      insert ((cyclePerm (n + 2))⁻¹ (σ⁻¹ (Fin.last (n + 1))))
        (σ.circDescentSet.erase (σ⁻¹ (Fin.last (n + 1)))) := by
  let r := cyclePerm (n + 2)
  let k := σ⁻¹ (Fin.last (n + 1))
  have hrk : r k ≠ k := cyclePerm_ne_self k
  have hk_ne : k ≠ r⁻¹ k := fun h ↦ hrk (by simpa [r] using congrArg r h.symm)
  ext i
  rw [mem_circDescentSet_iff, Perm.mul_apply, Perm.mul_apply, Finset.mem_insert, Finset.mem_erase]
  by_cases hik : i = k
  · have hfalse : ¬ r (σ (r i)) < r (σ i) := by
      have hsi : σ i = Fin.last (n + 1) := by
        rw [hik]
        exact σ.apply_symm_apply _
      rw [hsi]
      change ¬ finRotate (n + 2) (σ (r i)) < cyclePerm (n + 2) (Fin.last (n + 1))
      rw [cyclePerm_def, finRotate_last]
      exact not_lt_of_ge (Fin.zero_le _)
    have hfalse_rhs : ¬ (i = r⁻¹ k ∨ i ≠ k ∧ i ∈ σ.circDescentSet) := by
      rintro (h | ⟨hne, _⟩)
      · exact hk_ne (hik.symm.trans h)
      · exact hne hik
    exact iff_of_false hfalse hfalse_rhs
  · by_cases hirk : i = r⁻¹ k
    · have hri : r i = k := by
        rw [hirk]
        exact r.apply_symm_apply k
      have hne_last : σ i ≠ Fin.last (n + 1) := by
        intro h
        exact hik (σ.injective (h.trans (σ.apply_symm_apply _).symm))
      have htrue_lhs : r (σ (r i)) < r (σ i) := by
        rw [hri]
        change cyclePerm (n + 2) (σ (σ.symm (Fin.last (n + 1)))) < cyclePerm (n + 2) (σ i)
        rw [σ.apply_symm_apply, cyclePerm_def, finRotate_last]
        exact Fin.pos_iff_ne_zero.mpr fun h0 ↦
          hne_last ((finRotate (n + 2)).injective (h0.trans finRotate_last.symm))
      exact iff_of_true htrue_lhs (Or.inl hirk)
    · have h1 : σ (r i) ≠ Fin.last (n + 1) := by
        intro h
        apply hirk
        have hri : r i = k := σ.injective (h.trans (σ.apply_symm_apply _).symm)
        exact (r.symm_apply_eq.mpr hri.symm).symm
      have h2 : σ i ≠ Fin.last (n + 1) := by
        intro h
        exact hik (σ.injective (h.trans (σ.apply_symm_apply _).symm))
      have hlt_iff : r (σ (r i)) < r (σ i) ↔ σ (r i) < σ i := by
        change finRotate (n + 2) (σ (r i)) < finRotate (n + 2) (σ i) ↔ σ (r i) < σ i
        rw [Fin.lt_def, Fin.lt_def, coe_finRotate_of_ne_last h1, coe_finRotate_of_ne_last h2,
          Nat.add_lt_add_iff_right]
      rw [hlt_iff, ← mem_circDescentSet_iff]
      exact ⟨fun hi ↦ Or.inr ⟨hik, hi⟩,
        fun h ↦ h.elim (fun h' ↦ absurd h' hirk) (fun h' ↦ h'.2)⟩

/-- Right multiplication by `(cyclePerm n)⁻¹` preserves `circDescentCount`. -/
@[simp] theorem circDescentCount_mul_cyclePerm_inv (σ : Perm (Fin n)) :
    (σ * (cyclePerm n)⁻¹).circDescentCount = σ.circDescentCount := by
  calc
    (σ * (cyclePerm n)⁻¹).circDescentCount
      = ((σ * (cyclePerm n)⁻¹) * cyclePerm n).circDescentCount :=
        (circDescentCount_mul_cyclePerm _).symm
    _ = σ.circDescentCount := by simp

/-- Right multiplication by any integer power `cyclePerm n ^ k` preserves `circDescentCount`. -/
@[simp] theorem circDescentCount_mul_cyclePerm_zpow (σ : Perm (Fin n)) (k : ℤ) :
    (σ * cyclePerm n ^ k).circDescentCount = σ.circDescentCount := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, ← mul_assoc, circDescentCount_mul_cyclePerm, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ← mul_assoc, circDescentCount_mul_cyclePerm_inv, ih]

/-- Left multiplication by `(cyclePerm n)⁻¹` preserves `circDescentCount`. -/
@[simp] theorem circDescentCount_cyclePerm_inv_mul (σ : Perm (Fin n)) :
    ((cyclePerm n)⁻¹ * σ).circDescentCount = σ.circDescentCount := by
  calc
    ((cyclePerm n)⁻¹ * σ).circDescentCount
      = (cyclePerm n * ((cyclePerm n)⁻¹ * σ)).circDescentCount :=
        (circDescentCount_cyclePerm_mul _).symm
    _ = σ.circDescentCount := by simp

/-- Left multiplication by any integer power `cyclePerm n ^ k` preserves `circDescentCount`. -/
@[simp] theorem circDescentCount_cyclePerm_zpow_mul (σ : Perm (Fin n)) (k : ℤ) :
    (cyclePerm n ^ k * σ).circDescentCount = σ.circDescentCount := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, mul_assoc, circDescentCount_cyclePerm_mul, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, mul_assoc,
      circDescentCount_cyclePerm_inv_mul, ih]

/-- Conjugation by `cyclePerm n` preserves `circDescentCount`. -/
theorem circDescentCount_conj_cyclePerm (σ : Perm (Fin n)) :
    (cyclePerm n * σ * (cyclePerm n)⁻¹).circDescentCount = σ.circDescentCount := by
  rw [circDescentCount_mul_cyclePerm_inv, circDescentCount_cyclePerm_mul]

/-- Conjugation by `(cyclePerm n)⁻¹` preserves `circDescentCount`. -/
theorem circDescentCount_conj_cyclePerm_inv (σ : Perm (Fin n)) :
    ((cyclePerm n)⁻¹ * σ * cyclePerm n).circDescentCount = σ.circDescentCount := by
  rw [circDescentCount_mul_cyclePerm, circDescentCount_cyclePerm_inv_mul]

/-- Conjugation by `cyclePerm n ^ k` preserves `circDescentCount` for every `k : ℤ`. -/
theorem circDescentCount_conj_cyclePerm_zpow (σ : Perm (Fin n)) (k : ℤ) :
    (cyclePerm n ^ (-k) * σ * cyclePerm n ^ k).circDescentCount = σ.circDescentCount := by
  rw [circDescentCount_mul_cyclePerm_zpow, circDescentCount_cyclePerm_zpow_mul]

/-- Conjugation by `cyclePerm n ^ (-k)` preserves `circDescentCount` for every `k : ℤ`. -/
theorem circDescentCount_conj_cyclePerm_zpow' (σ : Perm (Fin n)) (k : ℤ) :
    (cyclePerm n ^ k * σ * cyclePerm n ^ (-k)).circDescentCount = σ.circDescentCount := by
  rw [circDescentCount_mul_cyclePerm_zpow, circDescentCount_cyclePerm_zpow_mul]

/-- Right multiplication by any integer power `(finRotate n) ^ k` preserves `circDescentCount`. -/
@[simp] theorem circDescentCount_mul_finRotate_zpow (σ : Perm (Fin n)) (k : ℤ) :
    (σ * (finRotate n) ^ k).circDescentCount = σ.circDescentCount := by
  rw [← cyclePerm_def, circDescentCount_mul_cyclePerm_zpow]

/-- Left multiplication by any integer power `(finRotate n) ^ k` preserves `circDescentCount`. -/
@[simp] theorem circDescentCount_finRotate_zpow_mul (σ : Perm (Fin n)) (k : ℤ) :
    ((finRotate n) ^ k * σ).circDescentCount = σ.circDescentCount := by
  rw [← cyclePerm_def, circDescentCount_cyclePerm_zpow_mul]

/-- Conjugation by `(finRotate n) ^ k` preserves `circDescentCount` for every `k : ℤ`. -/
theorem circDescentCount_conj_finRotate_zpow (σ : Perm (Fin n)) (k : ℤ) :
    ((finRotate n) ^ (-k) * σ * (finRotate n) ^ k).circDescentCount = σ.circDescentCount := by
  rw [← cyclePerm_def, circDescentCount_conj_cyclePerm_zpow]

/-- Conjugation by `(finRotate n) ^ (-k)` preserves `circDescentCount` for every `k : ℤ`. -/
theorem circDescentCount_conj_finRotate_zpow' (σ : Perm (Fin n)) (k : ℤ) :
    ((finRotate n) ^ k * σ * (finRotate n) ^ (-k)).circDescentCount = σ.circDescentCount := by
  rw [← cyclePerm_def, circDescentCount_conj_cyclePerm_zpow']

end CircDescentRotation

/-! ### Linear and circular descents of powers of `finRotate` -/

section FinRotatePowers

/-- For `2 ≤ n` and `1 ≤ t < n`, the linear descent finset of `(finRotate n) ^ t` is the
singleton `{⟨n - 1 - t, _⟩}`. -/
theorem descentSet_finRotate_pow {n : ℕ} (hn : 2 ≤ n) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < n) :
    ((finRotate n) ^ t).descentSet = {⟨n - 1 - t, by omega⟩} := by
  ext i
  rw [mem_descentSet_iff, isDescentAt_iff, Finset.mem_singleton, Fin.ext_iff]
  dsimp only
  constructor
  · rintro ⟨hlt, hlt_val⟩
    rw [Fin.lt_def, Fin.coe_finRotate_pow, Fin.coe_finRotate_pow] at hlt_val
    dsimp only at hlt_val
    rcases lt_trichotomy ((i : ℕ) + 1 + t) n with hlt1 | heq | hgt
    · have hm1 : ((i : ℕ) + 1 + t) % n = (i : ℕ) + 1 + t := Nat.mod_eq_of_lt hlt1
      have hm2 : ((i : ℕ) + t) % n = (i : ℕ) + t := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hm2] at hlt_val
      omega
    · omega
    · have hm1 : ((i : ℕ) + 1 + t) % n = (i : ℕ) + 1 + t - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hm2 : ((i : ℕ) + t) % n = (i : ℕ) + t - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at hlt_val
      omega
  · intro heq
    have hi_lt : (i : ℕ) + 1 < n := by omega
    refine ⟨hi_lt, ?_⟩
    rw [Fin.lt_def, Fin.coe_finRotate_pow, Fin.coe_finRotate_pow]
    dsimp only
    rw [show (i : ℕ) + 1 + t = n by omega, show (i : ℕ) + t = n - 1 by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- For `2 ≤ n` and `1 ≤ t < n`, the power `(finRotate n) ^ t` has linear descent count `1`. -/
theorem descentCount_finRotate_pow {n : ℕ} (hn : 2 ≤ n) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < n) :
    ((finRotate n) ^ t).descentCount = 1 := by
  rw [descentCount_def, descentSet_finRotate_pow hn ht1 ht2, Finset.card_singleton]

/-- For `2 ≤ n` and every `k : ℤ`, the power `(finRotate n) ^ k` has circular descent count `1`. -/
theorem circDescentCount_finRotate_pow {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    ((finRotate n) ^ k).circDescentCount = 1 := by
  rcases n with _ | _ | m
  · omega
  · omega
  · rw [← mul_one ((finRotate (m + 2)) ^ k), circDescentCount_finRotate_zpow_mul,
      circDescentCount_perm_one]

end FinRotatePowers

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness on `Fin 4`: the 4-cycle `σ = (0 1 3 2)` (one-line word `[1, 3, 0, 2]`) has
`σ.descentCount = 1` and `σ.circDescentCount = 2`, retains
`((finRotate 4) ^ (-k) * σ * (finRotate 4) ^ k).circDescentCount = 2` for every `k : ℤ`, while its
conjugate by `finRotate 4` increases `descentCount` to `2` (`![2, 3, 1, 0]`). -/
theorem circDescentCount_conj_witness_fin4 :
    let σ : Perm (Fin 4) := ([0, 1, 3, 2] : List (Fin 4)).formPerm
    (σ 0 = 1 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 2) ∧
      σ.descentCount = 1 ∧
      σ.circDescentCount = 2 ∧
      (∀ k : ℤ, ((finRotate 4) ^ (-k) * σ * (finRotate 4) ^ k).circDescentCount = 2) ∧
      ((finRotate 4) ^ (-1 : ℤ) * σ * (finRotate 4) ^ (1 : ℤ)).descentCount = 2 := by
  intro σ
  have hvals : σ 0 = 1 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 2 := by decide
  have hdes : σ.descentCount = 1 := by
    rw [descentCount_succ_eq_card_filter]; decide
  have hcdes : σ.circDescentCount = 2 := by
    rw [circDescentCount_eq_descentCount_add, hdes]; decide
  have hconj : ∀ k : ℤ, ((finRotate 4) ^ (-k) * σ * (finRotate 4) ^ k).circDescentCount = 2 :=
    fun k ↦ (circDescentCount_conj_finRotate_zpow σ k).trans hcdes
  have hlin : ((finRotate 4) ^ (-1 : ℤ) * σ * (finRotate 4) ^ (1 : ℤ)).descentCount = 2 := by
    rw [descentCount_succ_eq_card_filter]; decide
  exact ⟨hvals, hdes, hcdes, hconj, hlin⟩

/-- Sharpness at `Fin 1`: every permutation on `Fin 1` has circular descent count `0` (so `2 ≤ n`
in `one_le_circDescentCount` and `circDescentCount_finRotate_pow` is sharp), whereas on `Fin 2`
the identity permutation attains `1`. -/
theorem circDescentCount_fin_one_sharpness :
    (∀ (σ : Perm (Fin 1)) (k : ℤ),
        σ.circDescentCount = 0 ∧ ((finRotate 1) ^ k).circDescentCount = 0) ∧
      (1 : Perm (Fin 2)).circDescentCount = 1 := by
  refine ⟨fun σ k ↦ ⟨circDescentCount_one σ, circDescentCount_one _⟩, circDescentCount_perm_one 0⟩

/-- Sharpness of `1 ≤ t` and `t < n` in `descentCount_finRotate_pow`: on `Fin 3`,
`(finRotate 3) ^ 0` and `(finRotate 3) ^ 3` both equal `1` and have linear descent count `0`,
whereas `t = 1` and `t = 2` have linear descent count `1` and every integer power has circular
descent count `1`. -/
theorem descentCount_finRotate_pow_sharpness :
    ((finRotate 3) ^ 0).descentCount = 0 ∧
      ((finRotate 3) ^ 3).descentCount = 0 ∧
      ((finRotate 3) ^ 1).descentCount = 1 ∧
      ((finRotate 3) ^ 2).descentCount = 1 ∧
      ∀ k : ℤ, ((finRotate 3) ^ k).circDescentCount = 1 := by
  refine ⟨?_, ?_, descentCount_finRotate_pow (by decide) (by decide) (by decide),
    descentCount_finRotate_pow (by decide) (by decide) (by decide),
    circDescentCount_finRotate_pow (by decide)⟩
  · rw [pow_zero, descentCount_perm_one]
  · have h3 : (finRotate 3) ^ 3 = 1 := by decide
    rw [h3, descentCount_perm_one]

end Witnesses

end Equiv.Perm
