module

public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Odd Super-Inversions and the Symmetric Group One-Cocycle

For a degree $r \in \mathbb{N}$, a type $\alpha$ equipped with a parity indicator
$\mathrm{isOdd} : \alpha \to \mathrm{Bool}$, and a multiindex $j : \mathrm{Fin}\, r \to \alpha$,
permuting an $r$-fold super-tensor product along $\pi \in \Sigma_r$ introduces a Koszul sign $-1$
for each strictly upper-triangular index pair $(a, b)$ ($a < b$) such that $\pi(b) < \pi(a)$ and
both $j(\pi(a))$ and $j(\pi(b))$ have odd parity. This module develops:

- Strictly upper-triangular index pairs (`SchurSuperalgebra.upperTriPairs`), the ordered pair map
  (`SchurSuperalgebra.upperTriBij`) and bundled equivalence (`SchurSuperalgebra.upperTriEquiv`)
  induced by a permutation $\pi \in \Sigma_r$, boundary-degree vanishing for $r \le 1$, and product
  reindexing invariance (`SchurSuperalgebra.prod_upperTriPairs_comp`).
- Pairwise odd super-inversion bits (`SchurSuperalgebra.superInvPairBit`), the odd super-inversion
  set (`SchurSuperalgebra.superInvSet`), count (`SchurSuperalgebra.superInvCount`), and sign
  (`SchurSuperalgebra.superInvSign`), satisfying the multiplicative $1$-cocycle identity
  `SchurSuperalgebra.superInvSign_mul` and inverse symmetry
  `SchurSuperalgebra.superInvSign_comp_symm`.
- Permutations supported on even positions (`SchurSuperalgebra.IsSupportedOnEven`), triviality of
  their odd super-inversion count and sign, transposition signs and counts for equal even entries
  (`SchurSuperalgebra.superInvSign_swap_of_eq_of_isEven`) and equal odd entries
  (`SchurSuperalgebra.superInvSet_swap_of_eq_of_isOdd`,
  `SchurSuperalgebra.superInvCount_swap_of_eq_of_isOdd`,
  `SchurSuperalgebra.superInvSign_swap_of_eq_of_isOdd`), extreme purely even and purely odd parity
  specializations (`SchurSuperalgebra.superInvSign_false`, `SchurSuperalgebra.superInvSign_true`),
  and nontrivial separation witnesses.

## Main declarations

- `SchurSuperalgebra.upperTriPairs`, `SchurSuperalgebra.upperTriBij`,
  `SchurSuperalgebra.upperTriEquiv`, `SchurSuperalgebra.prod_upperTriPairs_comp`: strictly
  upper-triangular pairs in `Fin r × Fin r` and their permutation-induced bijection.
- `SchurSuperalgebra.superInvPairBit`, `SchurSuperalgebra.superInvSet`,
  `SchurSuperalgebra.superInvCount`, `SchurSuperalgebra.superInvSign`: odd super-inversion
  indicator, finite set, cardinality, and $\{\pm 1\}$-valued sign.
- `SchurSuperalgebra.superInvSign_mul`, `SchurSuperalgebra.superInvSign_comp_symm`: the
  $1$-cocycle law $\varepsilon(j, \sigma \tau) = \varepsilon(j, \sigma) \varepsilon(j \circ \sigma,
  \tau)$ and inverse symmetry $\varepsilon(j \circ \sigma, \sigma^{-1}) = \varepsilon(j, \sigma)$.
- `SchurSuperalgebra.IsSupportedOnEven`, `SchurSuperalgebra.superInvCount_of_isSupportedOnEven`,
  `SchurSuperalgebra.superInvSign_of_isSupportedOnEven`: permutations moving only even positions
  and vanishing of their odd super-inversions.
- `SchurSuperalgebra.superInvSign_swap_of_eq_of_isEven`,
  `SchurSuperalgebra.superInvSet_swap_of_eq_of_isOdd`,
  `SchurSuperalgebra.superInvCount_swap_of_eq_of_isOdd`,
  `SchurSuperalgebra.superInvSign_swap_of_eq_of_isOdd`: transposition signs $+1$ and $-1$ (and odd
  inversion count $2\lvert M \rvert + 1$) on repeated even and repeated odd entries.
- `SchurSuperalgebra.superInvSet_false`, `SchurSuperalgebra.superInvCount_false`,
  `SchurSuperalgebra.superInvSign_false`, `SchurSuperalgebra.superInvSet_true`,
  `SchurSuperalgebra.superInvSign_true`, `SchurSuperalgebra.upperTriPairs_eq_empty_of_le_one`,
  `SchurSuperalgebra.superInvSign_eq_one_of_le_one`: purely even, purely odd, and $r \le 1$
  specializations.

## References

* Di Wang, *Levi-type Schur-Sergeev duality for general linear super groups*, arXiv:2206.15213
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SchurSuperalgebra

open Finset

section SuperInversions

variable {α : Type*} {r : ℕ}

variable (r) in
/-- The finite set of strictly upper-triangular index pairs
$(a, b) \in \mathrm{Fin}\, r \times \mathrm{Fin}\, r$ satisfying $a < b$. -/
def upperTriPairs : Finset (Fin r × Fin r) :=
  univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2)

/-- Definitional expansion of `SchurSuperalgebra.upperTriPairs`. -/
lemma upperTriPairs_def (r : ℕ) :
    upperTriPairs r = univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2) :=
  rfl

/-- A pair $p \in \mathrm{Fin}\, r \times \mathrm{Fin}\, r$ belongs to
`SchurSuperalgebra.upperTriPairs` if and only if $p_1 < p_2$. -/
@[simp, grind =]
lemma mem_upperTriPairs {p : Fin r × Fin r} : p ∈ upperTriPairs r ↔ p.1 < p.2 := by
  simp [upperTriPairs]

/-- For boundary degrees $r \le 1$, `SchurSuperalgebra.upperTriPairs` is empty. -/
theorem upperTriPairs_eq_empty_of_le_one {r : ℕ} (hr : r ≤ 1) : upperTriPairs r = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hp
  rw [mem_upperTriPairs, Fin.lt_def] at hp
  omega

/-- At degree $r = 0$, `SchurSuperalgebra.upperTriPairs` is empty. -/
@[simp, grind =]
lemma upperTriPairs_zero : upperTriPairs 0 = ∅ :=
  upperTriPairs_eq_empty_of_le_one (Nat.zero_le 1)

/-- At degree $r = 1$, `SchurSuperalgebra.upperTriPairs` is empty. -/
@[simp, grind =]
lemma upperTriPairs_one : upperTriPairs 1 = ∅ :=
  upperTriPairs_eq_empty_of_le_one le_rfl

/-- The ordered pair image of $p = (a, b) \in \mathrm{Fin}\, r \times \mathrm{Fin}\, r$ under a
permutation $\pi \in \Sigma_r$, returning $(\pi(a), \pi(b))$ if $\pi(a) < \pi(b)$ and
$(\pi(b), \pi(a))$ otherwise. -/
def upperTriBij (π : Equiv.Perm (Fin r)) (p : Fin r × Fin r) : Fin r × Fin r :=
  if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1)

/-- Definitional expansion of `SchurSuperalgebra.upperTriBij`. -/
lemma upperTriBij_def (π : Equiv.Perm (Fin r)) (p : Fin r × Fin r) :
    upperTriBij π p = if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1) :=
  rfl

/-- When $\pi(p_1) < \pi(p_2)$, `SchurSuperalgebra.upperTriBij` preserves pair order. -/
@[simp, grind =]
lemma upperTriBij_of_lt {π : Equiv.Perm (Fin r)} {p : Fin r × Fin r} (h : π p.1 < π p.2) :
    upperTriBij π p = (π p.1, π p.2) :=
  ite_eq_left h

/-- When $\neg (\pi(p_1) < \pi(p_2))$, `SchurSuperalgebra.upperTriBij` reverses pair order. -/
@[simp, grind =]
lemma upperTriBij_of_not_lt {π : Equiv.Perm (Fin r)} {p : Fin r × Fin r} (h : ¬ π p.1 < π p.2) :
    upperTriBij π p = (π p.2, π p.1) :=
  ite_eq_right h

/-- The ordered pair action `SchurSuperalgebra.upperTriBij` maps strictly upper-triangular pairs
into `SchurSuperalgebra.upperTriPairs`. -/
theorem upperTriBij_mem (π : Equiv.Perm (Fin r)) {p : Fin r × Fin r}
    (hp : p ∈ upperTriPairs r) :
    upperTriBij π p ∈ upperTriPairs r := by
  rw [mem_upperTriPairs] at hp ⊢
  by_cases h : π p.1 < π p.2
  · rw [upperTriBij_of_lt h]
    exact h
  · rw [upperTriBij_of_not_lt h]
    exact (le_of_not_gt h).lt_of_ne (fun heq ↦ hp.ne (π.injective heq.symm))

/-- Applying `SchurSuperalgebra.upperTriBij` for $\pi^{-1}$ inverts `SchurSuperalgebra.upperTriBij`
for $\pi$ on `SchurSuperalgebra.upperTriPairs`. -/
theorem upperTriBij_symm_eq (π : Equiv.Perm (Fin r)) {p : Fin r × Fin r}
    (hp : p ∈ upperTriPairs r) :
    upperTriBij π.symm (upperTriBij π p) = p := by
  rw [mem_upperTriPairs] at hp
  by_cases h : π p.1 < π p.2
  · rw [upperTriBij_of_lt h]
    have h' : π.symm (π p.1) < π.symm (π p.2) := by simpa using hp
    rw [upperTriBij_of_lt h', π.symm_apply_apply, π.symm_apply_apply]
  · rw [upperTriBij_of_not_lt h]
    have h' : ¬ π.symm (π p.2) < π.symm (π p.1) := by simpa using hp.asymm
    rw [upperTriBij_of_not_lt h', π.symm_apply_apply, π.symm_apply_apply]

/-- Bundled bijection on `SchurSuperalgebra.upperTriPairs` induced by a permutation
$\pi \in \Sigma_r$ via `SchurSuperalgebra.upperTriBij`. -/
def upperTriEquiv (π : Equiv.Perm (Fin r)) : upperTriPairs r ≃ upperTriPairs r where
  toFun p := ⟨upperTriBij π p.val, upperTriBij_mem π p.property⟩
  invFun p := ⟨upperTriBij π.symm p.val, upperTriBij_mem π.symm p.property⟩
  left_inv p := Subtype.ext (upperTriBij_symm_eq π p.property)
  right_inv p := Subtype.ext (by simpa using upperTriBij_symm_eq π.symm p.property)

/-- Definitional expansion of `SchurSuperalgebra.upperTriEquiv`. -/
lemma upperTriEquiv_def (π : Equiv.Perm (Fin r)) :
    upperTriEquiv π =
      { toFun := fun p ↦ ⟨upperTriBij π p.val, upperTriBij_mem π p.property⟩
        invFun := fun p ↦ ⟨upperTriBij π.symm p.val, upperTriBij_mem π.symm p.property⟩
        left_inv := fun p ↦ Subtype.ext (upperTriBij_symm_eq π p.property)
        right_inv := fun p ↦ Subtype.ext (by simpa using upperTriBij_symm_eq π.symm p.property) } :=
  rfl

/-- Underlying pair of `SchurSuperalgebra.upperTriEquiv` applied to $p$. -/
@[simp, grind =]
lemma coe_upperTriEquiv_apply (π : Equiv.Perm (Fin r)) (p : upperTriPairs r) :
    ((upperTriEquiv π p : upperTriPairs r) : Fin r × Fin r) = upperTriBij π p.val :=
  rfl

/-- Underlying pair of `(SchurSuperalgebra.upperTriEquiv π).symm` applied to $p$. -/
@[simp, grind =]
lemma coe_upperTriEquiv_symm_apply (π : Equiv.Perm (Fin r)) (p : upperTriPairs r) :
    (((upperTriEquiv π).symm p : upperTriPairs r) : Fin r × Fin r) = upperTriBij π.symm p.val :=
  rfl

/-- Finite commutative-monoid products over `SchurSuperalgebra.upperTriPairs` are invariant under
reindexing by `SchurSuperalgebra.upperTriBij`. -/
theorem prod_upperTriPairs_comp {M : Type*} [CommMonoid M] (π : Equiv.Perm (Fin r))
    (f : Fin r × Fin r → M) :
    ∏ p ∈ upperTriPairs r, f (upperTriBij π p) = ∏ q ∈ upperTriPairs r, f q :=
  prod_bij (fun p _ ↦ upperTriBij π p) (fun _ hp ↦ upperTriBij_mem π hp)
    (fun _ hp₁ _ hp₂ h ↦ by
      have h' := congr_arg (upperTriBij π.symm) h
      rwa [upperTriBij_symm_eq π hp₁, upperTriBij_symm_eq π hp₂] at h')
    (fun q hq ↦ ⟨upperTriBij π.symm q, upperTriBij_mem π.symm hq,
      by simpa using upperTriBij_symm_eq π.symm hq⟩)
    (fun _ _ ↦ rfl)

/-- The pairwise odd super-inversion indicator of $\pi \in \Sigma_r$ relative to
$j : \mathrm{Fin}\, r \to \alpha$ at $p \in \mathrm{Fin}\, r \times \mathrm{Fin}\, r$: equal to
`true` precisely when $\pi(p_2) < \pi(p_1)$ and both $j(\pi(p_1))$ and $j(\pi(p_2))$ are odd. -/
def superInvPairBit (isOdd : α → Bool) (j : Fin r → α)
    (π : Equiv.Perm (Fin r)) (p : Fin r × Fin r) : Bool :=
  decide (π p.2 < π p.1) && isOdd (j (π p.1)) && isOdd (j (π p.2))

/-- Definitional expansion of `SchurSuperalgebra.superInvPairBit`. -/
lemma superInvPairBit_def (isOdd : α → Bool) (j : Fin r → α)
    (π : Equiv.Perm (Fin r)) (p : Fin r × Fin r) :
    superInvPairBit isOdd j π p =
      (decide (π p.2 < π p.1) && isOdd (j (π p.1)) && isOdd (j (π p.2))) :=
  rfl

/-- Characterization of when `SchurSuperalgebra.superInvPairBit` evaluates to `true`. -/
@[simp, grind =]
lemma superInvPairBit_eq_true {isOdd : α → Bool} {j : Fin r → α}
    {π : Equiv.Perm (Fin r)} {p : Fin r × Fin r} :
    superInvPairBit isOdd j π p = true ↔
      π p.2 < π p.1 ∧ isOdd (j (π p.1)) = true ∧ isOdd (j (π p.2)) = true := by
  simp [superInvPairBit, and_assoc]

/-- The odd super-inversion set $\mathrm{Inv}_{\mathrm{odd}}(j, \pi)$ of a permutation
$\pi \in \Sigma_r$ relative to $j : \mathrm{Fin}\, r \to \alpha$ and parity indicator `isOdd`,
consisting of all pairs $(a, b)$ with $a < b$, $\pi(b) < \pi(a)$, and both $j(\pi(a))$ and
$j(\pi(b))$ odd. -/
def superInvSet (isOdd : α → Bool) (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    Finset (Fin r × Fin r) :=
  (upperTriPairs r).filter (fun p : Fin r × Fin r ↦ superInvPairBit isOdd j π p = true)

/-- Definitional expansion of `SchurSuperalgebra.superInvSet`. -/
lemma superInvSet_def (isOdd : α → Bool) (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvSet isOdd j π =
      (upperTriPairs r).filter (fun p : Fin r × Fin r ↦ superInvPairBit isOdd j π p = true) :=
  rfl

/-- Membership characterization for `SchurSuperalgebra.superInvSet`. -/
@[simp, grind =]
lemma mem_superInvSet {isOdd : α → Bool} {j : Fin r → α} {π : Equiv.Perm (Fin r)}
    {p : Fin r × Fin r} :
    p ∈ superInvSet isOdd j π ↔
      p.1 < p.2 ∧ π p.2 < π p.1 ∧ isOdd (j (π p.1)) = true ∧ isOdd (j (π p.2)) = true := by
  simp [superInvSet]

/-- The odd super-inversion set of the identity permutation $1 \in \Sigma_r$ is empty. -/
@[simp, grind =]
lemma superInvSet_one (isOdd : α → Bool) (j : Fin r → α) :
    superInvSet isOdd j 1 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun _ hp ↦ (mem_superInvSet.mp hp).1.asymm (mem_superInvSet.mp hp).2.1

/-- The odd super-inversion count $s(j, \pi)$ of $\pi \in \Sigma_r$ relative to
$j : \mathrm{Fin}\, r \to \alpha$, defined as the cardinality of
`SchurSuperalgebra.superInvSet`. -/
def superInvCount (isOdd : α → Bool) (j : Fin r → α) (π : Equiv.Perm (Fin r)) : ℕ :=
  (superInvSet isOdd j π).card

/-- Definitional expansion of `SchurSuperalgebra.superInvCount`. -/
lemma superInvCount_def (isOdd : α → Bool) (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvCount isOdd j π = (superInvSet isOdd j π).card :=
  rfl

/-- The odd super-inversion count of the identity permutation $1 \in \Sigma_r$ is $0$. -/
@[simp, grind =]
lemma superInvCount_one (isOdd : α → Bool) (j : Fin r → α) : superInvCount isOdd j 1 = 0 := by
  rw [superInvCount_def, superInvSet_one, card_empty]

/-- The odd super-inversion sign $\varepsilon(j, \pi) = (-1)^{s(j, \pi)} \in \mathbb{Z}$ of
$\pi \in \Sigma_r$ relative to $j : \mathrm{Fin}\, r \to \alpha$. -/
def superInvSign (isOdd : α → Bool) (j : Fin r → α) (π : Equiv.Perm (Fin r)) : ℤ :=
  (-1 : ℤ) ^ superInvCount isOdd j π

/-- Definitional expansion of `SchurSuperalgebra.superInvSign`. -/
lemma superInvSign_def (isOdd : α → Bool) (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvSign isOdd j π = (-1 : ℤ) ^ superInvCount isOdd j π :=
  rfl

/-- Product expansion of `SchurSuperalgebra.superInvSign` over
`SchurSuperalgebra.upperTriPairs`. -/
theorem superInvSign_eq_prod (isOdd : α → Bool) (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvSign isOdd j π =
      ∏ p ∈ upperTriPairs r, if superInvPairBit isOdd j π p = true then (-1 : ℤ) else 1 := by
  rw [superInvSign_def, superInvCount_def, superInvSet_def, prod_ite, prod_const_one, mul_one,
    prod_const]

/-- The odd super-inversion sign of the identity permutation $1 \in \Sigma_r$ is $1$. -/
@[simp, grind =]
lemma superInvSign_one (isOdd : α → Bool) (j : Fin r → α) : superInvSign isOdd j 1 = 1 := by
  rw [superInvSign_def, superInvCount_one, pow_zero]

/-- For boundary degrees $r \le 1$, `SchurSuperalgebra.superInvSign` equals $1$ identically. -/
theorem superInvSign_eq_one_of_le_one {r : ℕ} (hr : r ≤ 1) (isOdd : α → Bool) (j : Fin r → α)
    (π : Equiv.Perm (Fin r)) :
    superInvSign isOdd j π = 1 := by
  rw [superInvSign_def, superInvCount_def, superInvSet_def, upperTriPairs_eq_empty_of_le_one hr,
    filter_empty, card_empty, pow_zero]

/-- When every element of $\alpha$ is even, `SchurSuperalgebra.superInvSet` is empty. -/
@[simp, grind =]
theorem superInvSet_false (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvSet (fun _ ↦ false) j π = ∅ := by
  ext p
  simp

/-- When every element of $\alpha$ is even, `SchurSuperalgebra.superInvCount` vanishes. -/
@[simp, grind =]
theorem superInvCount_false (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvCount (fun _ ↦ false) j π = 0 := by
  rw [superInvCount_def, superInvSet_false, card_empty]

/-- When every element of $\alpha$ is even, `SchurSuperalgebra.superInvSign` equals $1$. -/
@[simp, grind =]
theorem superInvSign_false (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvSign (fun _ ↦ false) j π = 1 := by
  rw [superInvSign_def, superInvCount_false, pow_zero]

/-- When every element of $\alpha$ is odd, `SchurSuperalgebra.superInvSet` coincides with the
classical inversion set $\{(a, b) \in \Delta_r^+ \mid \pi(b) < \pi(a)\}$ of $\pi$. -/
theorem superInvSet_true (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvSet (fun _ ↦ true) j π = (upperTriPairs r).filter (fun p ↦ π p.2 < π p.1) := by
  ext p
  simp

/-- The odd super-inversion sign squares to $1$ in $\mathbb{Z}$. -/
@[simp, grind =]
lemma superInvSign_mul_self (isOdd : α → Bool) (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvSign isOdd j π * superInvSign isOdd j π = 1 := by
  rw [superInvSign_def, ← pow_add, ← Nat.two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 from rfl, one_pow]

/-- Multiplicative $1$-cocycle law for `SchurSuperalgebra.superInvSign` under permutation
composition: $\varepsilon(j, \sigma \tau) = \varepsilon(j, \sigma) \cdot \varepsilon(j \circ \sigma,
\tau)$. -/
theorem superInvSign_mul (isOdd : α → Bool) (j : Fin r → α)
    (σ τ : Equiv.Perm (Fin r)) :
    superInvSign isOdd j (σ * τ) =
      superInvSign isOdd j σ * superInvSign isOdd (j ∘ σ) τ := by
  have hσ_prod : superInvSign isOdd j σ =
      ∏ p ∈ upperTriPairs r,
        if superInvPairBit isOdd j σ (upperTriBij τ p) = true then (-1 : ℤ) else 1 := by
    rw [superInvSign_eq_prod, ← prod_upperTriPairs_comp τ]
  rw [hσ_prod, superInvSign_eq_prod, superInvSign_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl (fun p hp ↦ ?_)
  rw [mem_upperTriPairs] at hp
  have hbool (b₁ b₂ : Bool) :
      (if b₁ = true then (-1 : ℤ) else 1) * (if b₂ = true then (-1 : ℤ) else 1) =
        if Bool.xor b₁ b₂ = true then (-1 : ℤ) else 1 := by
    cases b₁ <;> cases b₂ <;> rfl
  rw [hbool]
  apply congr_arg (fun b : Bool ↦ if b = true then (-1 : ℤ) else 1)
  have hdec : decide ((σ * τ) p.2 < (σ * τ) p.1) = decide (σ (τ p.2) < σ (τ p.1)) :=
    decide_eq_decide.mpr Iff.rfl
  rw [superInvPairBit_def, hdec]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hτ : τ p.1 < τ p.2
  · rw [upperTriBij_of_lt hτ]
    have hnot : decide (τ p.2 < τ p.1) = false := decide_eq_false (not_lt_of_gt hτ)
    simp [superInvPairBit_def, hnot]
  · rw [upperTriBij_of_not_lt hτ]
    have hτ' : τ p.2 < τ p.1 :=
      (le_of_not_gt hτ).lt_of_ne (fun heq ↦ hp.ne (τ.injective heq.symm))
    have hdecτ : decide (τ p.2 < τ p.1) = true := decide_eq_true hτ'
    have hσ_swap : decide (σ (τ p.1) < σ (τ p.2)) = !decide (σ (τ p.2) < σ (τ p.1)) := by
      rcases lt_trichotomy (σ (τ p.1)) (σ (τ p.2)) with h1 | h1 | h1
      · simp [h1, not_lt_of_gt h1]
      · exact False.elim (hτ'.ne (σ.injective h1.symm))
      · simp [h1, not_lt_of_gt h1]
    simp only [superInvPairBit_def, Function.comp_apply, hdecτ, Bool.true_and, hσ_swap]
    generalize decide (σ (τ p.2) < σ (τ p.1)) = d, isOdd (j (σ (τ p.1))) = b₁
    generalize isOdd (j (σ (τ p.2))) = b₂
    cases d <;> cases b₁ <;> cases b₂ <;> rfl

/-- Evaluating `SchurSuperalgebra.superInvSign` on $\sigma^{-1}$ at $j \circ \sigma$ yields the
same sign as $\sigma$ at $j$. -/
@[simp, grind =]
theorem superInvSign_comp_symm (isOdd : α → Bool) (j : Fin r → α) (σ : Equiv.Perm (Fin r)) :
    superInvSign isOdd (j ∘ σ) σ.symm = superInvSign isOdd j σ := by
  have h := superInvSign_mul isOdd j σ σ.symm
  rw [(by ext x; simp : σ * σ.symm = 1), superInvSign_one] at h
  calc superInvSign isOdd (j ∘ σ) σ.symm
    _ = (superInvSign isOdd j σ * superInvSign isOdd j σ) *
          superInvSign isOdd (j ∘ σ) σ.symm := by
        rw [superInvSign_mul_self, one_mul]
    _ = superInvSign isOdd j σ := by rw [mul_assoc, ← h, mul_one]

/-- A permutation $\sigma \in \Sigma_r$ is supported on the even positions of
$j : \mathrm{Fin}\, r \to \alpha$ if every moved index $x \in \mathrm{Fin}\, r$ ($\sigma(x) \neq x$)
satisfies $\mathrm{isOdd}(j(x)) = \mathrm{false}$. -/
def IsSupportedOnEven (isOdd : α → Bool) (j : Fin r → α) (σ : Equiv.Perm (Fin r)) : Prop :=
  ∀ x : Fin r, σ x ≠ x → isOdd (j x) = false

/-- Definitional expansion of `SchurSuperalgebra.IsSupportedOnEven`. -/
lemma isSupportedOnEven_def (isOdd : α → Bool) (j : Fin r → α) (σ : Equiv.Perm (Fin r)) :
    IsSupportedOnEven isOdd j σ = (∀ x : Fin r, σ x ≠ x → isOdd (j x) = false) :=
  rfl

/-- Unfolding equivalence for `SchurSuperalgebra.IsSupportedOnEven`. -/
@[simp, grind =]
lemma isSupportedOnEven_iff {isOdd : α → Bool} {j : Fin r → α} {σ : Equiv.Perm (Fin r)} :
    IsSupportedOnEven isOdd j σ ↔ ∀ x : Fin r, σ x ≠ x → isOdd (j x) = false :=
  Iff.rfl

/-- The identity permutation $1 \in \Sigma_r$ is supported on the even positions of any
multiindex $j$. -/
lemma isSupportedOnEven_one (isOdd : α → Bool) (j : Fin r → α) :
    IsSupportedOnEven isOdd j 1 :=
  fun _ hx ↦ (hx rfl).elim

/-- If $\sigma \in \Sigma_r$ is supported on the even positions of $j$, then its odd
super-inversion count $s(j, \sigma)$ vanishes. -/
theorem superInvCount_of_isSupportedOnEven {isOdd : α → Bool} {j : Fin r → α}
    {σ : Equiv.Perm (Fin r)} (hσ : IsSupportedOnEven isOdd j σ) :
    superInvCount isOdd j σ = 0 := by
  rw [isSupportedOnEven_iff] at hσ
  rw [superInvCount_def, card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hp
  rcases mem_superInvSet.mp hp with ⟨hab, hinv, hoa, hob⟩
  by_cases ha : σ a = a
  · by_cases hb : σ b = b
    · rw [ha, hb] at hinv
      exact hab.asymm hinv
    · exact Bool.false_ne_true ((hσ (σ b) (fun h ↦ hb (σ.injective h))).symm.trans hob)
  · exact Bool.false_ne_true ((hσ (σ a) (fun h ↦ ha (σ.injective h))).symm.trans hoa)

/-- If $\sigma \in \Sigma_r$ is supported on the even positions of $j$, then its odd
super-inversion sign $\varepsilon(j, \sigma)$ equals $1$. -/
theorem superInvSign_of_isSupportedOnEven {isOdd : α → Bool} {j : Fin r → α}
    {σ : Equiv.Perm (Fin r)} (hσ : IsSupportedOnEven isOdd j σ) :
    superInvSign isOdd j σ = 1 := by
  rw [superInvSign_def, superInvCount_of_isSupportedOnEven hσ, pow_zero]

/-- For indices $a, b \in \mathrm{Fin}\, r$ with $j(a) = j(b)$ and $\mathrm{isOdd}(j(a)) =
\mathrm{false}$, the transposition $\mathrm{swap}(a, b)$ has odd super-inversion sign $1$. -/
theorem superInvSign_swap_of_eq_of_isEven {isOdd : α → Bool} {j : Fin r → α}
    {a b : Fin r} (hj : j a = j b) (heven : isOdd (j a) = false) :
    superInvSign isOdd j (Equiv.swap a b) = 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Equiv.swap_self]
    exact superInvSign_one isOdd j
  · refine superInvSign_of_isSupportedOnEven (fun x hx ↦ ?_)
    rcases Equiv.swap_apply_ne_self_iff.mp hx with ⟨_, rfl | rfl⟩
    · exact heven
    · rwa [← hj]

/-- Precomposing $j : \mathrm{Fin}\, r \to \alpha$ with $\mathrm{swap}(a, b)$ leaves $j$ unchanged
whenever $j(a) = j(b)$. -/
theorem comp_swap_of_eq {j : Fin r → α} {a b : Fin r} (hj : j a = j b) :
    j ∘ Equiv.swap a b = j := by
  ext x
  rcases eq_or_ne x a with rfl | hxa
  · simp [hj]
  · rcases eq_or_ne x b with rfl | hxb
    · simp [hj]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- If $a < b$ in $\mathrm{Fin}\, r$ satisfy $j(a) = j(b)$ and $\mathrm{isOdd}(j(a)) =
\mathrm{true}$, then $\mathrm{Inv}_{\mathrm{odd}}(j, \mathrm{swap}(a, b))$ decomposes into $(a, b)$
together with $(a, c)$ and $(c, b)$ for all odd intermediate indices $a < c < b$. -/
theorem superInvSet_swap_of_eq_of_isOdd {isOdd : α → Bool} {j : Fin r → α}
    {a b : Fin r} (hab : a < b) (hj : j a = j b) (hodd : isOdd (j a) = true) :
    superInvSet isOdd j (Equiv.swap a b) = insert (a, b)
      (((univ.filter fun c ↦ a < c ∧ c < b ∧ isOdd (j c) = true).image (fun c ↦ (a, c))) ∪
        ((univ.filter fun c ↦ a < c ∧ c < b ∧ isOdd (j c) = true).image (fun c ↦ (c, b)))) := by
  have hj_swap : ∀ x : Fin r, j (Equiv.swap a b x) = j x := congr_fun (comp_swap_of_eq hj)
  have hodd_b : isOdd (j b) = true := hj ▸ hodd
  ext ⟨x, y⟩
  simp only [mem_superInvSet, hj_swap, mem_insert, mem_union, mem_image, mem_filter, mem_univ,
    true_and, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hxy, hswap, hox, hoy⟩
    rcases eq_or_ne x a with rfl | hxa
    · rcases eq_or_ne y b with rfl | hyb
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨y, ⟨hxy, by rwa [Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hxy.ne' hyb] at hswap, hoy⟩, rfl, rfl⟩)
    · rcases eq_or_ne y b with rfl | hyb
      · exact Or.inr (Or.inr ⟨x, ⟨by rwa [Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hxa hxy.ne] at hswap, hxy, hox⟩, rfl, rfl⟩)
      · exfalso
        rcases eq_or_ne x b with rfl | hxb
        · rw [Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (hab.trans hxy).ne' hyb] at hswap
          exact (hab.trans hxy).asymm hswap
        · rcases eq_or_ne y a with rfl | hya
          · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxb] at hswap
            exact (hxy.trans hab).asymm hswap
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
              Equiv.swap_apply_of_ne_of_ne hya hyb] at hswap
            exact hxy.asymm hswap
  · rintro (⟨rfl, rfl⟩ | ⟨c, ⟨hac, hcb, hoc⟩, rfl, rfl⟩ | ⟨c, ⟨hac, hcb, hoc⟩, rfl, rfl⟩)
    · exact ⟨hab, by simp [hab], hodd, hodd_b⟩
    · refine ⟨hac, ?_, hodd, hoc⟩
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.ne' hcb.ne]
      exact hcb
    · refine ⟨hcb, ?_, hoc, hodd_b⟩
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.ne' hcb.ne]
      exact hac

/-- If $a < b$ in $\mathrm{Fin}\, r$ satisfy $j(a) = j(b)$ and $\mathrm{isOdd}(j(a)) =
\mathrm{true}$, then the transposition $\mathrm{swap}(a, b)$ has odd super-inversion count
$2\lvert M \rvert + 1$, where $M = \{c \in \mathrm{Fin}\, r \mid a < c < b \text{ and }
\mathrm{isOdd}(j(c)) = \mathrm{true}\}$. -/
theorem superInvCount_swap_of_eq_of_isOdd {isOdd : α → Bool} {j : Fin r → α}
    {a b : Fin r} (hab : a < b) (hj : j a = j b) (hodd : isOdd (j a) = true) :
    superInvCount isOdd j (Equiv.swap a b) =
      2 * (univ.filter fun c ↦ a < c ∧ c < b ∧ isOdd (j c) = true).card + 1 := by
  let mid : Finset (Fin r) := univ.filter fun c ↦ a < c ∧ c < b ∧ isOdd (j c) = true
  have hnotmem : (a, b) ∉ mid.image (fun c ↦ (a, c)) ∪ mid.image (fun c ↦ (c, b)) := by simp [mid]
  have hdisj : Disjoint (mid.image (fun c ↦ (a, c))) (mid.image (fun c ↦ (c, b))) := by
    rw [disjoint_left]
    simp only [mem_image, mid, mem_filter, mem_univ, true_and, forall_exists_index, and_imp]
    rintro ⟨x, y⟩ c₁ _ hc₁b _ h1 ⟨c₂, _, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨_, rfl⟩
    exact hc₁b.ne rfl
  have hinj₁ : Function.Injective (fun c : Fin r ↦ (a, c)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hinj₂ : Function.Injective (fun c : Fin r ↦ (c, b)) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [superInvCount_def, superInvSet_swap_of_eq_of_isOdd hab hj hodd,
    card_insert_of_notMem hnotmem, card_union_of_disjoint hdisj, card_image_of_injective mid hinj₁,
    card_image_of_injective mid hinj₂, ← Nat.two_mul, add_comm]

/-- If $a < b$ in $\mathrm{Fin}\, r$ satisfy $j(a) = j(b)$ and $\mathrm{isOdd}(j(a)) =
\mathrm{true}$, then the transposition $\mathrm{swap}(a, b)$ has odd super-inversion sign $-1$. -/
theorem superInvSign_swap_of_eq_of_isOdd {isOdd : α → Bool} {j : Fin r → α}
    {a b : Fin r} (hab : a < b) (hj : j a = j b) (hodd : isOdd (j a) = true) :
    superInvSign isOdd j (Equiv.swap a b) = -1 := by
  rw [superInvSign_def, superInvCount_swap_of_eq_of_isOdd hab hj hodd, pow_add, pow_mul,
    show (-1 : ℤ) ^ 2 = 1 from rfl, one_pow, pow_one, one_mul]

/-- When every element of $\alpha$ is odd, `SchurSuperalgebra.superInvSign` coincides with the
alternating sign character $\mathrm{sgn}(\pi) \in \mathbb{Z}$. -/
theorem superInvSign_true (j : Fin r → α) (π : Equiv.Perm (Fin r)) :
    superInvSign (fun _ ↦ true) j π = Equiv.Perm.sign π := by
  have hindep (π' : Equiv.Perm (Fin r)) :
      superInvSign (fun _ ↦ true) j π' = superInvSign (fun _ : Unit ↦ true) (fun _ ↦ ()) π' :=
    by rw [superInvSign_def, superInvSign_def, superInvCount_def, superInvCount_def,
      superInvSet_true, superInvSet_true]
  rw [hindep π]
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ a b hab ih =>
    have hswap : superInvSign (fun _ : Unit ↦ true) (fun _ ↦ ()) (Equiv.swap a b) = -1 := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact superInvSign_swap_of_eq_of_isOdd hlt rfl rfl
      · rw [Equiv.swap_comm]
        exact superInvSign_swap_of_eq_of_isOdd hgt rfl rfl
    rw [superInvSign_mul, show (fun _ : Fin r ↦ ()) ∘ Equiv.swap a b = fun _ ↦ () from rfl,
      hswap, ih, map_mul, Units.val_mul, Equiv.Perm.sign_swap hab, Units.val_neg, Units.val_one]

end SuperInversions

section PredicateWitnesses

/-- Non-vacuity witness for `SchurSuperalgebra.IsSupportedOnEven` on a nontrivial carrier with an
odd element and a non-identity permutation on $\mathrm{Fin}\, 2$. -/
theorem exists_isSupportedOnEven :
    ∃ (α : Type) (isOdd : α → Bool) (j : Fin 2 → α) (σ : Equiv.Perm (Fin 2)),
      Nontrivial α ∧ (∃ a, isOdd a = true) ∧ σ ≠ 1 ∧ IsSupportedOnEven isOdd j σ :=
  ⟨Fin 2, (· == 1), fun _ ↦ 0, Equiv.swap 0 1, inferInstance, ⟨1, rfl⟩, by decide, fun _ _ ↦ rfl⟩

/-- Non-tautology witness for `SchurSuperalgebra.IsSupportedOnEven` on a nontrivial carrier and
$\mathrm{Fin}\, 2$. -/
theorem exists_not_isSupportedOnEven :
    ∃ (α : Type) (isOdd : α → Bool) (j : Fin 2 → α) (σ : Equiv.Perm (Fin 2)),
      Nontrivial α ∧ ¬ IsSupportedOnEven isOdd j σ :=
  ⟨Fin 2, (· == 1), fun _ ↦ 1, Equiv.swap 0 1, inferInstance,
    fun h ↦ Bool.false_ne_true (h 0 (by decide)).symm⟩

end PredicateWitnesses

end SchurSuperalgebra
