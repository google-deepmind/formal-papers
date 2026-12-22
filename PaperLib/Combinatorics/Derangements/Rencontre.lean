module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Support.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Fixed-Point Sets, Rencontre Numbers, and Subfactorial Enumerations

This module develops the theory of fixed points (rencontres) of permutations on a finite type,
derangement closure under inversion and conjugation, and the rencontre numbers $e_p(n)$ counting
permutations in $\mathfrak{S}_n$ with exactly $p$ fixed points:

1. **Derangement algebra and finite-type fixed-point sets**: Over an arbitrary type $\alpha$, we
   record membership in `derangements` (`Equiv.Perm.mem_derangements`) and invariance under group
   inversion (`Equiv.Perm.inv_mem_derangements_iff`) and conjugation
   (`Equiv.Perm.conj_mem_derangements`, `Equiv.Perm.conj_mem_derangements_iff`), together with
   finite evaluations on `Fin 0`, `Fin 1`, and `Fin n`. Over a finite type $\alpha$, we define
   `Equiv.Perm.fixedPointFinset` and `Equiv.Perm.fixedPointCount`, relate them to
   `Function.fixedPoints` and `Equiv.Perm.supportFinset` via complementation, prove their behavior
   under the identity, inversion, and conjugation, establish sharp cardinality bounds, and
   characterize `derangements` via fixed-point sets, fixed-point counts, and full permutation
   support.
2. **Rencontre finsets and complement-restriction equivalence**: We define `Equiv.Perm.rencontres`
   for permutations with prescribed fixed-point count, establish boundary values and the fiberwise
   partition identity summing to $|\alpha|!$, exhibit non-vacuity and non-tautology witnesses on
   `Fin 3`, and construct the canonical equivalence `Equiv.Perm.fixedPointFinsetEquivDerangements`
   between permutations fixing $s$ and derangements of $\{x : \alpha \mid x \notin s\}$, deducing
   `Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements`.
3. **Rencontre numbers, binomial-derangement sums, and alternating-sum formulas**: In
   `namespace Nat`, we define `Nat.rencontreNumber` ($e_p(n)$), prove boundary evaluations, the
   binomial-derangement decomposition $e_p(n) = \binom{n}{p} d_{n-p}$, the binomial convolution
   identities $\sum_{p=0}^n \binom{n}{p} d_{n-p} = \sum_{p=0}^n \binom{n}{p} d_p = n!$, the
   alternating-sum formulas for $d_n$ and $e_p(n)$ over any characteristic-zero field $K$ (and
   specialized to $\mathbb{Q}$ and $\mathbb{R}$), the vanishing of $e_{n-1}(n)$ for $n \ge 1$, and
   explicit evaluations for $n = 2$ and $n = 3$.

## Main declarations

- `Equiv.Perm.mem_derangements`, `Equiv.Perm.inv_mem_derangements_iff`,
  `Equiv.Perm.conj_mem_derangements`, `Equiv.Perm.conj_mem_derangements_iff`,
  `Equiv.Perm.card_toFinset_derangements_fin`: membership, inversion and conjugation invariance,
  and `Fin n` cardinality for `derangements`.
- `Equiv.Perm.fixedPointFinset`, `Equiv.Perm.fixedPointCount`,
  `Equiv.Perm.fixedPointFinset_eq_compl_support`, `Equiv.Perm.fixedPointCount_add_card_support`,
  `Equiv.Perm.fixedPointCount_conj`, `Equiv.Perm.fixedPointCount_lt_card_sub_one_of_ne_one`,
  `Equiv.Perm.mem_derangements_iff_fixedPointFinset_eq_empty`,
  `Equiv.Perm.mem_derangements_iff_fixedPointCount_eq_zero`,
  `Equiv.Perm.mem_derangements_iff_support_eq_univ`,
  `Equiv.Perm.mem_derangements_iff_card_support_eq_card`: fixed-point finset and count of a
  permutation, support complementation, conjugation invariance, and characterizations of
  derangements.
- `Equiv.Perm.rencontres`, `Equiv.Perm.sum_card_rencontres`,
  `Equiv.Perm.fixedPointFinsetEquivDerangements`,
  `Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements`: $p$-rencontre finsets, total sum
  $|\alpha|!$, canonical complement-restriction equivalence, and cardinality formula
  $\binom{|\alpha|}{p} d_{|\alpha| - p}$.
- `Nat.rencontreNumber`, `Nat.sum_rencontreNumber`,
  `Nat.rencontreNumber_eq_choose_mul_numDerangements`, `Nat.sum_choose_mul_numDerangements_sub`,
  `Nat.sum_choose_mul_numDerangements`: rencontre numbers $e_p(n)$ and binomial-subfactorial
  partition identities.
- `Nat.numDerangements_eq_factorial_mul_altSum_of_charZero`,
  `Nat.numDerangements_eq_factorial_mul_altSum_rat`,
  `Nat.numDerangements_eq_factorial_mul_altSum_real`,
  `Nat.rencontreNumber_eq_factorial_div_mul_altSum_of_charZero`,
  `Nat.rencontreNumber_eq_factorial_div_mul_altSum_rat`,
  `Nat.rencontreNumber_eq_factorial_div_mul_altSum_real`: alternating-sum formulas for $d_n$ and
  $e_p(n)$ over characteristic-zero fields, $\mathbb{Q}$, and $\mathbb{R}$.
- `Equiv.Perm.rencontres_sub_one_eq_empty`, `Equiv.Perm.fixedPointCount_ne_sub_one`,
  `Equiv.Perm.mem_derangements_or_eq_one_fin_two`, `Nat.rencontreNumber_sub_one`: vanishing of
  $(n - 1)$-rencontres for $n \ge 1$ and small-$n$ evaluations.
-/

@[expose] public section

namespace Equiv.Perm

section DerangementAlgebra

variable {α : Type*}

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ belongs to `derangements α` if and only if
$\sigma(x) \neq x$ for every $x \in \alpha$. -/
theorem mem_derangements {σ : Perm α} :
    σ ∈ derangements α ↔ ∀ x : α, σ x ≠ x :=
  Iff.rfl

/-- A permutation's inverse belongs to `derangements α` if and only if the permutation does. -/
@[simp]
theorem inv_mem_derangements_iff (σ : Perm α) :
    σ⁻¹ ∈ derangements α ↔ σ ∈ derangements α :=
  ⟨fun h x hx ↦ h x (by simpa using (congrArg (⇑σ⁻¹) hx).symm),
    fun h x hx ↦ h x (by simpa using (congrArg (⇑σ) hx).symm)⟩

/-- Any conjugate $\tau \sigma \tau^{-1}$ of a derangement $\sigma \in \mathrm{Perm}(\alpha)$ is a
derangement. -/
theorem conj_mem_derangements {σ : Perm α} (hσ : σ ∈ derangements α) (τ : Perm α) :
    τ * σ * τ⁻¹ ∈ derangements α := by
  intro x hx
  apply hσ (τ⁻¹ x)
  apply τ.injective
  simpa [mul_apply] using hx

/-- Conjugating $\sigma \in \mathrm{Perm}(\alpha)$ by $\tau \in \mathrm{Perm}(\alpha)$ preserves
membership in `derangements α`. -/
@[simp]
theorem conj_mem_derangements_iff (τ σ : Perm α) :
    τ * σ * τ⁻¹ ∈ derangements α ↔ σ ∈ derangements α :=
  ⟨fun h ↦ by simpa [mul_assoc] using conj_mem_derangements h τ⁻¹,
    fun h ↦ conj_mem_derangements h τ⟩

end DerangementAlgebra

section DerangementsFin

/-- On `Fin 0`, the unique permutation is vacuously a derangement. -/
@[simp]
theorem toFinset_derangements_zero : (derangements (Fin 0)).toFinset = {1} := by
  ext σ
  simp [mem_derangements, Subsingleton.elim σ 1]

/-- On `Fin 1`, there are no derangements. -/
@[simp]
theorem toFinset_derangements_one : (derangements (Fin 1)).toFinset = ∅ := by
  ext σ
  simp [mem_derangements, Subsingleton.elim (σ 0) 0]

/-- The cardinality of `(derangements (Fin n)).toFinset` equals `numDerangements n`. -/
theorem card_toFinset_derangements_fin (n : ℕ) :
    (derangements (Fin n)).toFinset.card = numDerangements n := by
  rw [Set.toFinset_card, card_derangements_fin_eq_numDerangements]

end DerangementsFin

section FixedPoints

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite set of fixed points (rencontres) $\{x \in \alpha \mid \sigma(x) = x\}$ of a
permutation $\sigma \in \mathrm{Perm}(\alpha)$ on a finite type $\alpha$. -/
def fixedPointFinset (σ : Perm α) : Finset α :=
  Finset.univ.filter (fun x ↦ σ x = x)

/-- Definitional unfolding of `Equiv.Perm.fixedPointFinset`. -/
theorem fixedPointFinset_def (σ : Perm α) :
    σ.fixedPointFinset = Finset.univ.filter (fun x ↦ σ x = x) :=
  rfl

/-- An element $x \in \alpha$ belongs to `σ.fixedPointFinset` if and only if $\sigma(x) = x$. -/
@[simp, grind =]
theorem mem_fixedPointFinset_iff {σ : Perm α} {x : α} :
    x ∈ σ.fixedPointFinset ↔ σ x = x := by
  simp [fixedPointFinset_def]

/-- Coercing `σ.fixedPointFinset` to `Set α` yields `Function.fixedPoints σ`. -/
@[simp]
theorem coe_fixedPointFinset (σ : Perm α) :
    (σ.fixedPointFinset : Set α) = Function.fixedPoints σ := by
  ext x
  simp [Function.IsFixedPt]

/-- The fixed-point finset `σ.fixedPointFinset` is the complement of `σ.supportFinset`. -/
theorem fixedPointFinset_eq_compl_support (σ : Perm α) :
    σ.fixedPointFinset = σ.supportFinsetᶜ := by
  ext x
  simp

/-- The support `σ.supportFinset` of a permutation is the complement of `σ.fixedPointFinset`. -/
theorem support_eq_compl_fixedPointFinset (σ : Perm α) :
    σ.supportFinset = σ.fixedPointFinsetᶜ := by
  rw [fixedPointFinset_eq_compl_support, compl_compl]

/-- The fixed-point finset `σ.fixedPointFinset` and `σ.supportFinset` are disjoint. -/
theorem disjoint_fixedPointFinset_support (σ : Perm α) :
    _root_.Disjoint σ.fixedPointFinset σ.supportFinset := by
  rw [fixedPointFinset_eq_compl_support]
  exact disjoint_compl_left

/-- The number of fixed points (rencontres) $|\{x \in \alpha \mid \sigma(x) = x\}|$ of a
permutation $\sigma \in \mathrm{Perm}(\alpha)$ on a finite type $\alpha$. -/
def fixedPointCount (σ : Perm α) : ℕ :=
  σ.fixedPointFinset.card

/-- Definitional unfolding of `Equiv.Perm.fixedPointCount` as `σ.fixedPointFinset.card`. -/
theorem fixedPointCount_def (σ : Perm α) :
    σ.fixedPointCount = σ.fixedPointFinset.card :=
  rfl

/-- The fixed-point count `σ.fixedPointCount` equals the cardinality of
$\{x \in \alpha \mid \sigma(x) = x\}$. -/
theorem fixedPointCount_eq_card_filter (σ : Perm α) :
    σ.fixedPointCount = (Finset.univ.filter (fun x : α ↦ σ x = x)).card :=
  rfl

/-- For any permutation $\sigma \in \mathrm{Perm}(\alpha)$, the fixed-point count and support
cardinality sum to $|\alpha|$. -/
theorem fixedPointCount_add_card_support (σ : Perm α) :
    σ.fixedPointCount + σ.supportFinset.card = Fintype.card α := by
  rw [fixedPointCount_def, fixedPointFinset_eq_compl_support,
    Finset.card_compl_add_card]

/-- The fixed-point count `σ.fixedPointCount` equals $|\alpha| - |\mathrm{supp}(\sigma)|$. -/
theorem fixedPointCount_eq_card_sub_card_support (σ : Perm α) :
    σ.fixedPointCount = Fintype.card α - σ.supportFinset.card := by
  rw [fixedPointCount_def, fixedPointFinset_eq_compl_support, Finset.card_compl]

variable (α) in
/-- Every element of $\alpha$ is fixed by the identity permutation $1 \in \mathrm{Perm}(\alpha)$. -/
@[simp]
theorem fixedPointFinset_one : (1 : Perm α).fixedPointFinset = Finset.univ := by
  ext x
  simp

variable (α) in
/-- The identity permutation $1 \in \mathrm{Perm}(\alpha)$ has $|\alpha|$ fixed points. -/
@[simp]
theorem fixedPointCount_one : (1 : Perm α).fixedPointCount = Fintype.card α := by
  rw [fixedPointCount_def, fixedPointFinset_one, Finset.card_univ]

/-- The inverse permutation $\sigma^{-1}$ has the same fixed-point finset as $\sigma$. -/
@[simp]
theorem fixedPointFinset_inv (σ : Perm α) :
    σ⁻¹.fixedPointFinset = σ.fixedPointFinset := by
  rw [fixedPointFinset_eq_compl_support, supportFinset_inv, ← fixedPointFinset_eq_compl_support]

/-- The inverse permutation $\sigma^{-1}$ has the same number of fixed points as $\sigma$. -/
@[simp]
theorem fixedPointCount_inv (σ : Perm α) :
    σ⁻¹.fixedPointCount = σ.fixedPointCount := by
  rw [fixedPointCount_def, fixedPointFinset_inv, ← fixedPointCount_def]

/-- Conjugating $\sigma \in \mathrm{Perm}(\alpha)$ by $\tau \in \mathrm{Perm}(\alpha)$ maps the
fixed-point finset of $\sigma$ by $\tau$. -/
theorem fixedPointFinset_conj (τ σ : Perm α) :
    (τ * σ * τ⁻¹).fixedPointFinset = σ.fixedPointFinset.map τ.toEmbedding := by
  ext x
  simp only [mem_fixedPointFinset_iff, mul_apply, Finset.mem_map_equiv, coe_inv]
  exact ⟨fun h ↦ τ.injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Conjugation in $\mathrm{Perm}(\alpha)$ preserves the number of fixed points. -/
@[simp]
theorem fixedPointCount_conj (τ σ : Perm α) :
    (τ * σ * τ⁻¹).fixedPointCount = σ.fixedPointCount := by
  rw [fixedPointCount_def, fixedPointFinset_conj, Finset.card_map, ← fixedPointCount_def]

/-- The number of fixed points of any permutation $\sigma \in \mathrm{Perm}(\alpha)$ is at most
$|\alpha|$. -/
theorem fixedPointCount_le_card (σ : Perm α) :
    σ.fixedPointCount ≤ Fintype.card α := by
  rw [fixedPointCount_def]
  exact Finset.card_le_univ σ.fixedPointFinset

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ has $|\alpha|$ fixed points if and only if
$\sigma = 1$. -/
@[simp]
theorem fixedPointCount_eq_card_iff {σ : Perm α} :
    σ.fixedPointCount = Fintype.card α ↔ σ = 1 := by
  rw [fixedPointCount_def, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall, Perm.ext_iff]
  simp

/-- Any non-identity permutation $\sigma \neq 1$ on a finite type $\alpha$ has strictly fewer than
$|\alpha| - 1$ fixed points. -/
theorem fixedPointCount_lt_card_sub_one_of_ne_one {σ : Perm α} (h : σ ≠ 1) :
    σ.fixedPointCount < Fintype.card α - 1 :=
  fixed_point_card_lt_of_ne_one h

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ is a derangement if and only if its
fixed-point finset is empty. -/
theorem mem_derangements_iff_fixedPointFinset_eq_empty {σ : Perm α} :
    σ ∈ derangements α ↔ σ.fixedPointFinset = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp [mem_derangements]

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ is a derangement if and only if its
fixed-point count is zero. -/
theorem mem_derangements_iff_fixedPointCount_eq_zero {σ : Perm α} :
    σ ∈ derangements α ↔ σ.fixedPointCount = 0 := by
  rw [mem_derangements_iff_fixedPointFinset_eq_empty, fixedPointCount_def, Finset.card_eq_zero]

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ is a derangement if and only if its support is
the entire type $\alpha$. -/
theorem mem_derangements_iff_support_eq_univ {σ : Perm α} :
    σ ∈ derangements α ↔ σ.supportFinset = Finset.univ := by
  rw [mem_derangements_iff_fixedPointFinset_eq_empty, fixedPointFinset_eq_compl_support,
    Finset.compl_eq_empty_iff]

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ is a derangement if and only if its support has
cardinality $|\alpha|$. -/
theorem mem_derangements_iff_card_support_eq_card {σ : Perm α} :
    σ ∈ derangements α ↔ σ.supportFinset.card = Fintype.card α := by
  rw [mem_derangements_iff_support_eq_univ, Finset.card_eq_iff_eq_univ]

end FixedPoints

section Rencontres

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (α) in
/-- The finite set of permutations in $\mathrm{Perm}(\alpha)$ having exactly $p$ fixed points
(rencontres). -/
def rencontres (p : ℕ) : Finset (Perm α) :=
  Finset.univ.filter (fun σ ↦ σ.fixedPointCount = p)

variable (α) in
/-- Definitional unfolding of `Equiv.Perm.rencontres`. -/
theorem rencontres_def (p : ℕ) :
    rencontres α p = Finset.univ.filter (fun σ ↦ σ.fixedPointCount = p) :=
  rfl

/-- A permutation $\sigma \in \mathrm{Perm}(\alpha)$ belongs to `rencontres α p` if and only if
`σ.fixedPointCount = p`. -/
@[simp, grind =]
theorem mem_rencontres_iff {σ : Perm α} {p : ℕ} :
    σ ∈ rencontres α p ↔ σ.fixedPointCount = p := by
  simp [rencontres_def]

/-- If $|\alpha| < p$, no permutation in $\mathrm{Perm}(\alpha)$ has $p$ fixed points. -/
theorem rencontres_eq_empty_of_lt {p : ℕ} (h : Fintype.card α < p) :
    rencontres α p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_rencontres_iff] at hσ
  exact (not_le_of_gt h) (hσ ▸ fixedPointCount_le_card σ)

variable (α) in
/-- The only permutation in $\mathrm{Perm}(\alpha)$ fixing all $|\alpha|$ elements is the identity
permutation $1$. -/
@[simp]
theorem rencontres_card_self :
    rencontres α (Fintype.card α) = {1} := by
  ext σ
  rw [mem_rencontres_iff, Finset.mem_singleton, fixedPointCount_eq_card_iff]

variable (α) in
/-- Permutations in $\mathrm{Perm}(\alpha)$ with $0$ fixed points coincide with the finset of
derangements of $\alpha$. -/
theorem rencontres_zero :
    rencontres α 0 = (derangements α).toFinset := by
  ext σ
  rw [mem_rencontres_iff, Set.mem_toFinset, mem_derangements_iff_fixedPointCount_eq_zero]

variable (α) in
/-- The number of permutations in $\mathrm{Perm}(\alpha)$ with $0$ fixed points equals
`numDerangements (Fintype.card α)`. -/
@[simp]
theorem card_rencontres_zero :
    (rencontres α 0).card = numDerangements (Fintype.card α) := by
  rw [rencontres_zero, Set.toFinset_card, card_derangements_eq_numDerangements]

variable (α) in
/-- Partitioning $\mathrm{Perm}(\alpha)$ by fixed-point count shows that the cardinalities of
`rencontres α p` for $0 \le p \le |\alpha|$ sum to $|\alpha|!$. -/
theorem sum_card_rencontres :
    ∑ p ∈ Finset.range (Fintype.card α + 1), (rencontres α p).card =
      (Fintype.card α).factorial := by
  have hmap :
      Set.MapsTo (fun σ : Perm α ↦ σ.fixedPointCount)
        (Finset.univ : Finset (Perm α)) (Finset.range (Fintype.card α + 1)) := by
    intro σ _
    exact Finset.mem_range_succ_iff.mpr (fixedPointCount_le_card σ)
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.card_univ, Fintype.card_perm] at hsum
  exact hsum.symm

/-- Canonical equivalence between permutations in $\mathrm{Perm}(\alpha)$ whose fixed-point finset
is $s$ and derangements of the complement subtype $\{x : \alpha \mid x \notin s\}$. -/
def fixedPointFinsetEquivDerangements (s : Finset α) :
    {σ : Perm α // σ.fixedPointFinset = s} ≃ derangements {x : α // x ∉ s} :=
  (Equiv.subtypeEquivRight (fun σ : Perm α ↦ by
    rw [Finset.ext_iff]
    refine forall_congr' fun a ↦ ?_
    rw [mem_fixedPointFinset_iff, not_not, Function.mem_fixedPoints_iff]
    exact Iff.comm)).trans
    (derangements.subtypeEquiv (· ∉ s)).symm

/-- Definitional characterization of `Equiv.Perm.fixedPointFinsetEquivDerangements` via
`derangements.subtypeEquiv`. -/
theorem fixedPointFinsetEquivDerangements_def (s : Finset α) :
    fixedPointFinsetEquivDerangements s =
      (Equiv.subtypeEquivRight (fun σ : Perm α ↦ by
        rw [Finset.ext_iff]
        refine forall_congr' fun a ↦ ?_
        rw [mem_fixedPointFinset_iff, not_not, Function.mem_fixedPoints_iff]
        exact Iff.comm)).trans
        (derangements.subtypeEquiv (· ∉ s)).symm :=
  rfl

/-- The inverse of `fixedPointFinsetEquivDerangements` maps a derangement $\tau$ of
$\{x : \alpha \mid x \notin s\}$ to its identity extension on $s$ via `Equiv.Perm.ofSubtype`. -/
@[simp, grind =]
theorem fixedPointFinsetEquivDerangements_symm_apply_coe (s : Finset α)
    (τ : derangements {x : α // x ∉ s}) :
    ((fixedPointFinsetEquivDerangements s).symm τ : Perm α) =
      ofSubtype (τ : Perm {x : α // x ∉ s}) :=
  rfl

/-- Applying `fixedPointFinsetEquivDerangements` to $\sigma$ and $x \notin s$ restricts the
underlying permutation $\sigma \in \mathrm{Perm}(\alpha)$ to $x$. -/
@[simp, grind =]
theorem fixedPointFinsetEquivDerangements_apply_coe (s : Finset α)
    (σ : {σ : Perm α // σ.fixedPointFinset = s}) (x : {x : α // x ∉ s}) :
    ((fixedPointFinsetEquivDerangements s σ : Perm {x : α // x ∉ s}) x : α) =
      (σ : Perm α) x := by
  have h := congrArg (fun f : Perm α ↦ f x.val)
    (fixedPointFinsetEquivDerangements_symm_apply_coe s (fixedPointFinsetEquivDerangements s σ))
  simpa [ofSubtype_apply_of_mem (p := (· ∉ s)) _ x.property] using h.symm

/-- Outside $s$, the inverse of `fixedPointFinsetEquivDerangements` evaluates a derangement $\tau$
of $\{x : \alpha \mid x \notin s\}$ at $\langle x, hx \rangle$. -/
theorem fixedPointFinsetEquivDerangements_symm_apply_of_notMem (s : Finset α)
    (τ : derangements {x : α // x ∉ s}) {x : α} (hx : x ∉ s) :
    ((fixedPointFinsetEquivDerangements s).symm τ : Perm α) x =
      ((τ : Perm {x : α // x ∉ s}) ⟨x, hx⟩ : α) := by
  rw [fixedPointFinsetEquivDerangements_symm_apply_coe,
    ofSubtype_apply_of_mem (p := (· ∉ s)) _ hx]

/-- On $s$, the inverse of `fixedPointFinsetEquivDerangements` fixes every element $x \in s$. -/
theorem fixedPointFinsetEquivDerangements_symm_apply_of_mem (s : Finset α)
    (τ : derangements {x : α // x ∉ s}) {x : α} (hx : x ∈ s) :
    ((fixedPointFinsetEquivDerangements s).symm τ : Perm α) x = x := by
  rw [fixedPointFinsetEquivDerangements_symm_apply_coe,
    ofSubtype_apply_of_not_mem (p := (· ∉ s)) _ (not_not.mpr hx)]

/-- The subtype of permutations in $\mathrm{Perm}(\alpha)$ with fixed-point finset equal to $s$ has
cardinality `numDerangements (Fintype.card α - s.card)`. -/
theorem card_subtype_fixedPointFinset_eq (s : Finset α) :
    Fintype.card {σ : Perm α // σ.fixedPointFinset = s} =
      numDerangements (Fintype.card α - s.card) := by
  rw [Fintype.card_congr (fixedPointFinsetEquivDerangements s),
    card_derangements_eq_numDerangements]
  have hcard : Fintype.card {x : α // x ∉ s} = sᶜ.card :=
    Fintype.card_of_subtype sᶜ (fun _ ↦ Finset.mem_compl)
  rw [hcard, Finset.card_compl]

/-- The number of permutations in $\mathrm{Perm}(\alpha)$ whose fixed-point finset equals $s$ is
`numDerangements (Fintype.card α - s.card)`. -/
theorem card_filter_fixedPointFinset_eq (s : Finset α) :
    (Finset.univ.filter (fun σ : Perm α ↦ σ.fixedPointFinset = s)).card =
      numDerangements (Fintype.card α - s.card) := by
  rw [← Fintype.card_subtype, card_subtype_fixedPointFinset_eq]

variable (α) in
/-- For any finite type $\alpha$ and $p \in \mathbb{N}$, the number of permutations in
$\mathrm{Perm}(\alpha)$ with exactly $p$ fixed points equals
$\binom{|\alpha|}{p} \, d_{|\alpha| - p}$. -/
theorem card_rencontres_eq_choose_mul_numDerangements (p : ℕ) :
    (rencontres α p).card =
      (Fintype.card α).choose p * numDerangements (Fintype.card α - p) := by
  have hmap :
      Set.MapsTo (fun σ : Perm α ↦ σ.fixedPointFinset)
        (rencontres α p) (Finset.powersetCard p (Finset.univ : Finset α)) := by
    intro σ hσ
    rw [Finset.mem_coe, mem_rencontres_iff, fixedPointCount_def] at hσ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hσ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib :
      ∀ s ∈ Finset.powersetCard p (Finset.univ : Finset α),
        (Finset.filter (fun σ : Perm α ↦ σ.fixedPointFinset = s) (rencontres α p)).card =
          numDerangements (Fintype.card α - p) := by
    intro s hs
    have hscard : s.card = p := (Finset.mem_powersetCard.mp hs).2
    have heq :
        Finset.filter (fun σ : Perm α ↦ σ.fixedPointFinset = s) (rencontres α p) =
          Finset.univ.filter (fun σ : Perm α ↦ σ.fixedPointFinset = s) := by
      ext σ
      simp only [Finset.mem_filter, mem_rencontres_iff, Finset.mem_univ, true_and,
        and_iff_right_iff_imp]
      intro hσ
      rw [fixedPointCount_def, hσ, hscard]
    rw [heq, card_filter_fixedPointFinset_eq, hscard]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul]

/-- On any nonempty finite type $\alpha$, no permutation fixes exactly $|\alpha| - 1$ elements. -/
theorem rencontres_sub_one_eq_empty (h : 1 ≤ Fintype.card α) :
    rencontres α (Fintype.card α - 1) = ∅ := by
  rw [← Finset.card_eq_zero, card_rencontres_eq_choose_mul_numDerangements,
    Nat.sub_sub_self h, numDerangements_one, mul_zero]

end Rencontres

section RencontresFin

/-- Non-vacuity witness: on the nontrivial type `Fin 3`, the transposition swapping `0` and `1`
belongs to `rencontres (Fin 3) 1`. -/
theorem exists_mem_rencontres :
    ∃ σ : Perm (Fin 3), σ ∈ rencontres (Fin 3) 1 := by
  refine ⟨Equiv.swap 0 1, ?_⟩
  rw [mem_rencontres_iff]
  decide

/-- Non-tautology witness: on the nontrivial type `Fin 3`, the transposition swapping `0` and `1`
does not belong to `rencontres (Fin 3) 0`. -/
theorem exists_notMem_rencontres :
    ∃ σ : Perm (Fin 3), σ ∉ rencontres (Fin 3) 0 := by
  refine ⟨Equiv.swap 0 1, ?_⟩
  rw [mem_rencontres_iff]
  decide

/-- For $n \ge 1$, no permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\ n)$ has fixed-point count
equal to $n - 1$. -/
theorem fixedPointCount_ne_sub_one {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    σ.fixedPointCount ≠ n - 1 := by
  intro h
  have hmem : σ ∈ rencontres (Fin n) (n - 1) := mem_rencontres_iff.mpr h
  have hemp : rencontres (Fin n) (n - 1) = ∅ := by
    simpa using rencontres_sub_one_eq_empty (α := Fin n) (by simpa using hn)
  rw [hemp] at hmem
  exact Finset.notMem_empty σ hmem

/-- Every permutation in `Perm (Fin 2)` is either a derangement or the identity permutation `1`. -/
theorem mem_derangements_or_eq_one_fin_two (σ : Perm (Fin 2)) :
    σ ∈ derangements (Fin 2) ∨ σ = 1 := by
  have hle : σ.fixedPointCount ≤ 2 := by
    simpa using fixedPointCount_le_card σ
  have hne : σ.fixedPointCount ≠ 1 := fixedPointCount_ne_sub_one (by decide) σ
  rcases eq_or_ne σ.fixedPointCount 0 with h0 | h0
  · exact Or.inl (mem_derangements_iff_fixedPointCount_eq_zero.mpr h0)
  · right
    apply fixedPointCount_eq_card_iff.mp
    rw [Fintype.card_fin]
    omega

end RencontresFin

end Equiv.Perm

namespace Nat

/-- The rencontre number $e_p(n)$, counting permutations in $\mathfrak{S}_n =
\mathrm{Perm}(\mathrm{Fin}\ n)$ with exactly $p$ fixed points (rencontres). -/
def rencontreNumber (n p : ℕ) : ℕ :=
  (Equiv.Perm.rencontres (Fin n) p).card

/-- Definitional unfolding of `Nat.rencontreNumber`. -/
theorem rencontreNumber_def (n p : ℕ) :
    n.rencontreNumber p = (Equiv.Perm.rencontres (Fin n) p).card :=
  rfl

/-- The cardinality of `Equiv.Perm.rencontres (Fin n) p` equals `n.rencontreNumber p`. -/
@[simp]
theorem card_rencontres_fin (n p : ℕ) :
    (Equiv.Perm.rencontres (Fin n) p).card = n.rencontreNumber p :=
  rfl

/-- For $n < p$, the rencontre number $e_p(n)$ is zero. -/
theorem rencontreNumber_eq_zero_of_lt {n p : ℕ} (h : n < p) :
    n.rencontreNumber p = 0 := by
  rw [rencontreNumber_def, Equiv.Perm.rencontres_eq_empty_of_lt (by simpa using h),
    Finset.card_empty]

/-- For every $n \in \mathbb{N}$, $e_n(n) = 1$. -/
@[simp, grind =]
theorem rencontreNumber_self (n : ℕ) :
    n.rencontreNumber n = 1 := by
  have h := Equiv.Perm.rencontres_card_self (Fin n)
  rw [Fintype.card_fin] at h
  rw [rencontreNumber_def, h, Finset.card_singleton]

/-- For every $n \in \mathbb{N}$, the rencontre number $e_0(n)$ equals the derangement number
`numDerangements n`. -/
@[simp, grind =]
theorem rencontreNumber_zero (n : ℕ) :
    n.rencontreNumber 0 = numDerangements n := by
  rw [rencontreNumber_def, Equiv.Perm.card_rencontres_zero, Fintype.card_fin]

/-- The rencontre numbers $e_p(n)$ for $0 \le p \le n$ sum to $n!$. -/
theorem sum_rencontreNumber (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), n.rencontreNumber p = n.factorial := by
  simpa [card_rencontres_fin, Fintype.card_fin] using Equiv.Perm.sum_card_rencontres (Fin n)

/-- The rencontre number $e_p(n)$ satisfies $e_p(n) = \binom{n}{p} \, d_{n - p}$ for all
$n, p \in \mathbb{N}$. -/
theorem rencontreNumber_eq_choose_mul_numDerangements (n p : ℕ) :
    n.rencontreNumber p = n.choose p * numDerangements (n - p) := by
  simpa [card_rencontres_fin, Fintype.card_fin] using
    Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements (Fin n) p

/-- Binomial-subfactorial partition identity:
$\sum_{p=0}^n \binom{n}{p} d_{n - p} = n!$. -/
theorem sum_choose_mul_numDerangements_sub (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), n.choose p * numDerangements (n - p) = n.factorial := by
  simp_rw [← rencontreNumber_eq_choose_mul_numDerangements]
  exact sum_rencontreNumber n

/-- Reflected binomial-subfactorial partition identity:
$\sum_{p=0}^n \binom{n}{p} d_p = n!$. -/
theorem sum_choose_mul_numDerangements (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), n.choose p * numDerangements p = n.factorial := by
  rw [← Finset.sum_range_reflect]
  refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans (sum_choose_mul_numDerangements_sub n)
  have hle : p ≤ n := Finset.mem_range_succ_iff.mp hp
  rw [Nat.add_sub_cancel, Nat.choose_symm hle]

/-- Over any characteristic-zero field $K$, the derangement number $d_n$ satisfies the alternating
sum formula $d_n = n! \sum_{k=0}^n \frac{(-1)^k}{k!}$. -/
theorem numDerangements_eq_factorial_mul_altSum_of_charZero (K : Type*) [Field K] [CharZero K]
    (n : ℕ) :
    (numDerangements n : K) =
      (n.factorial : K) * ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k / (k.factorial : K) := by
  have hsum : (numDerangements n : K) = ((numDerangements n : ℤ) : K) := by
    simp
  rw [hsum, numDerangements_sum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfac : (k.factorial : K) * ((k + 1).ascFactorial (n - k) : K) = (n.factorial : K) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial k (n - k)).trans
      (congrArg Nat.factorial (Nat.add_sub_of_le hle))
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  rw [← mul_div_assoc, eq_div_iff hk0]
  calc
    (-1 : K) ^ k * ((k + 1).ascFactorial (n - k) : K) * (k.factorial : K) =
        ((k.factorial : K) * ((k + 1).ascFactorial (n - k) : K)) * (-1 : K) ^ k := by ring
    _ = (n.factorial : K) * (-1 : K) ^ k := by rw [hfac]

/-- In $\mathbb{Q}$, the derangement number $d_n$ satisfies
$d_n = n! \sum_{k=0}^n \frac{(-1)^k}{k!}$. -/
theorem numDerangements_eq_factorial_mul_altSum_rat (n : ℕ) :
    (numDerangements n : ℚ) =
      (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k / (k.factorial : ℚ) :=
  numDerangements_eq_factorial_mul_altSum_of_charZero ℚ n

/-- In $\mathbb{R}$, the derangement number $d_n$ satisfies
$d_n = n! \sum_{k=0}^n \frac{(-1)^k}{k!}$. -/
theorem numDerangements_eq_factorial_mul_altSum_real (n : ℕ) :
    (numDerangements n : ℝ) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) :=
  numDerangements_eq_factorial_mul_altSum_of_charZero ℝ n

/-- Over any characteristic-zero field $K$, for $p \le n$, the rencontre number $e_p(n)$ satisfies
$e_p(n) = \frac{n!}{p!} \sum_{k=0}^{n-p} \frac{(-1)^k}{k!}$. -/
theorem rencontreNumber_eq_factorial_div_mul_altSum_of_charZero (K : Type*) [Field K] [CharZero K]
    {n p : ℕ} (hp : p ≤ n) :
    (n.rencontreNumber p : K) =
      (n.factorial : K) / (p.factorial : K) *
        ∑ k ∈ Finset.range (n - p + 1), (-1 : K) ^ k / (k.factorial : K) := by
  rw [rencontreNumber_eq_choose_mul_numDerangements, Nat.cast_mul,
    numDerangements_eq_factorial_mul_altSum_of_charZero K (n - p), ← mul_assoc]
  congr 1
  have hp0 : (p.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [eq_div_iff hp0]
  have hnat : n.choose p * (n - p).factorial * p.factorial = n.factorial := by
    rw [mul_right_comm, Nat.choose_mul_factorial_mul_factorial hp]
  exact_mod_cast hnat

/-- For $p \le n$, the rencontre number $e_p(n)$ in $\mathbb{Q}$ is given by
$e_p(n) = \frac{n!}{p!} \sum_{k=0}^{n-p} \frac{(-1)^k}{k!}$. -/
theorem rencontreNumber_eq_factorial_div_mul_altSum_rat {n p : ℕ} (hp : p ≤ n) :
    (n.rencontreNumber p : ℚ) =
      (n.factorial : ℚ) / (p.factorial : ℚ) *
        ∑ k ∈ Finset.range (n - p + 1), (-1 : ℚ) ^ k / (k.factorial : ℚ) :=
  rencontreNumber_eq_factorial_div_mul_altSum_of_charZero ℚ hp

/-- For $p \le n$, the rencontre number $e_p(n)$ in $\mathbb{R}$ is given by
$e_p(n) = \frac{n!}{p!} \sum_{k=0}^{n-p} \frac{(-1)^k}{k!}$. -/
theorem rencontreNumber_eq_factorial_div_mul_altSum_real {n p : ℕ} (hp : p ≤ n) :
    (n.rencontreNumber p : ℝ) =
      (n.factorial : ℝ) / (p.factorial : ℝ) *
        ∑ k ∈ Finset.range (n - p + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) :=
  rencontreNumber_eq_factorial_div_mul_altSum_of_charZero ℝ hp

/-- For every integer $n \ge 1$, the rencontre number $e_{n-1}(n)$ is zero: no permutation of $n$
elements has exactly $n - 1$ fixed points. -/
theorem rencontreNumber_sub_one {n : ℕ} (hn : 1 ≤ n) :
    n.rencontreNumber (n - 1) = 0 := by
  have h := Equiv.Perm.rencontres_sub_one_eq_empty (α := Fin n) (by simpa using hn)
  rw [Fintype.card_fin] at h
  rw [rencontreNumber_def, h, Finset.card_empty]

/-- Evaluation of $e_0(2) = 1$. -/
theorem rencontreNumber_two_zero : Nat.rencontreNumber 2 0 = 1 := by
  rw [rencontreNumber_zero]
  rfl

/-- Evaluation of $e_1(2) = 0$. -/
@[simp]
theorem rencontreNumber_two_one : Nat.rencontreNumber 2 1 = 0 :=
  rencontreNumber_sub_one (by decide)

/-- Evaluation of $e_2(2) = 1$. -/
theorem rencontreNumber_two_two : Nat.rencontreNumber 2 2 = 1 :=
  rencontreNumber_self 2

/-- Evaluation of $e_0(3) = 2$. -/
theorem rencontreNumber_three_zero : Nat.rencontreNumber 3 0 = 2 := by
  rw [rencontreNumber_eq_choose_mul_numDerangements]
  rfl

/-- Evaluation of $e_1(3) = 3$. -/
@[simp]
theorem rencontreNumber_three_one : Nat.rencontreNumber 3 1 = 3 := by
  rw [rencontreNumber_eq_choose_mul_numDerangements]
  rfl

/-- Evaluation of $e_2(3) = 0$. -/
@[simp]
theorem rencontreNumber_three_two : Nat.rencontreNumber 3 2 = 0 :=
  rencontreNumber_sub_one (by decide)

/-- Evaluation of $e_3(3) = 1$. -/
theorem rencontreNumber_three_three : Nat.rencontreNumber 3 3 = 1 :=
  rencontreNumber_self 3

end Nat
