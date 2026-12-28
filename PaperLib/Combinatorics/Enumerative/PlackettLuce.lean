module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plackett--Luce Ranking Weights and Pairwise Marginals

This module formalizes the Plackett--Luce sequential elimination distribution on rankings
$\sigma \in S_n$ of $n$ alternatives with positive probability weights $p : \mathrm{Fin}\,n \to
\mathbb{R}$ summing to $1$. This is the first-order model in Plackett (1975), not his general
higher-order logistic models. Under sequential sampling without replacement, placing
$\sigma(i)$ at position $i$ has conditional probability
$p(\sigma(i)) / \bigl(1 - \sum_{j < i} p(\sigma(j))\bigr)$,
yielding the Plackett--Luce ranking weight
$$w_p(\sigma) = \prod_{i = 0}^{n - 1} \frac{p(\sigma(i))}{1 - \sum_{j < i} p(\sigma(j))}.$$

We establish positivity of $w_p(\sigma)$, the single-fraction decomposition over prefix
complements, recursive decomposition under conditioning on the top-ranked alternative via
deleted-item renormalization `Combinatorics.deleteProb` and permutation insertion
`Combinatorics.consPerm`, total probability normalization $\sum_{\sigma \in S_n} w_p(\sigma) = 1$,
and a pairwise rank marginal of the Plackett--Luce model:
$$\sum_{\substack{\sigma \in S_n \\ \sigma^{-1}(a) < \sigma^{-1}(b)}} w_p(\sigma)
  = \frac{p(a)}{p(a) + p(b)} \qquad (a \ne b).$$

## Main declarations

- `Combinatorics.plackettLuceWeight`, `Combinatorics.plackettLuceWeight_def`: Plackett--Luce
  sequential elimination weight $w_p(\sigma)$ for a permutation $\sigma \in S_n$.
- `Combinatorics.plackettLuceWeight_pos`, `Combinatorics.plackettLuceWeight_nonneg`: strict
  positivity and nonnegativity of $w_p(\sigma)$ when $p > 0$ and $\sum_i p(i) = 1$.
- `Combinatorics.plackettLuceWeight_eq_prod_div_sum`: expression of $w_p(\sigma)$ as
  $(\prod_i p(i)) / \prod_i (1 - \sum_{j < i} p(\sigma(j)))$.
- `Combinatorics.deleteProb`, `Combinatorics.deleteProb_def`, `Combinatorics.deleteProb_pos`,
  `Combinatorics.sum_deleteProb_eq_one`: conditional probabilities obtained by deleting item $a$
  and renormalizing by $1 - p(a)$.
- `Combinatorics.consPerm`, `Combinatorics.consPerm_def`,
  `Combinatorics.plackettLuceWeight_consPerm`: insertion of a top-ranked item $a$ ahead of a
  permutation $\tau \in S_m$ and the multiplicative recurrence
  $w_p(\mathrm{consPerm}(a, \tau)) = p(a)\, w_{\mathrm{deleteProb}(p, a)}(\tau)$.
- `Combinatorics.sum_plackettLuceWeight_eq_one`: total probability identity
  $\sum_{\sigma \in S_n} w_p(\sigma) = 1$ for every $n \ge 1$.
- `Combinatorics.sum_plackettLuceWeight_rank_lt_eq`: Plackett--Luce pairwise rank marginal
  $\sum_{\sigma^{-1}(a) < \sigma^{-1}(b)} w_p(\sigma) = p(a) / (p(a) + p(b))$ for $a \ne b$.
- `Combinatorics.plackettLuceWeight_uniform_three_one`: concrete evaluation $w_p(1) = 1 / 6$ on
  the uniform distribution $p \equiv 1 / 3$ on $\mathrm{Fin}\,3$.

The two weight definitions are total functions of arbitrary real vectors. Outside the positive,
normalized model, a zero denominator is evaluated by Lean's total real division and the
result need not be a probability distribution.

## References

* R. L. Plackett, *The Analysis of Permutations*, Applied Statistics 24 (1975), 193--202,
  DOI: 10.2307/2346567, §1 (conditional renormalization) and §2 (first-order ranking model).
* Jim Pitman, *Exchangeable and partially exchangeable random partitions*, Probability Theory
  and Related Fields 102 (1995), 145--158, DOI: 10.1007/BF01213386, §3 (related size-biased
  ordering of partition classes).
* Bijan Mazaheri, Siddharth Jain, Matthew Cook, Jehoshua Bruck, *Omitted Labels Induce
  Nontransitive Paradoxes in Causality*, arXiv:2311.06840 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

/-! ### Plackett--Luce sequential elimination weights -/

/-- The Plackett--Luce sequential elimination weight of a ranking $\sigma \in S_n$ under item
weights $p : \mathrm{Fin}\,n \to \mathbb{R}$, given by
$\prod_{i = 0}^{n - 1} p(\sigma(i)) / \bigl(1 - \sum_{j < i} p(\sigma(j))\bigr)$.
This is a probability weight under positive normalized inputs; the definition itself takes
arbitrary real inputs and uses total real division, including division by zero. -/
@[expose] noncomputable def plackettLuceWeight {n : ℕ} (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i : Fin n, p (σ i) / (1 - ∑ j ∈ Finset.Iio i, p (σ j))

/-- Unfolding identity for `Combinatorics.plackettLuceWeight`. -/
theorem plackettLuceWeight_def {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    plackettLuceWeight p σ =
      ∏ i : Fin n, p (σ i) / (1 - ∑ j ∈ Finset.Iio i, p (σ j)) :=
  rfl

/-- On $\mathrm{Fin}\,0$, the empty product gives `Combinatorics.plackettLuceWeight p σ = 1`. -/
@[simp]
theorem plackettLuceWeight_zero (p : Fin 0 → ℝ) (σ : Equiv.Perm (Fin 0)) :
    plackettLuceWeight p σ = 1 := by
  simp [plackettLuceWeight_def]

/-- On $\mathrm{Fin}\,1$, `Combinatorics.plackettLuceWeight p σ` equals `p 0`. -/
@[simp]
theorem plackettLuceWeight_one (p : Fin 1 → ℝ) (σ : Equiv.Perm (Fin 1)) :
    plackettLuceWeight p σ = p 0 := by
  have hIio : Finset.Iio (0 : Fin 1) = ∅ := by
    ext x
    simp
  rw [plackettLuceWeight_def, Fin.prod_univ_one, hIio, Finset.sum_empty, sub_zero,
    div_one, Subsingleton.elim (σ 0) 0]

private lemma one_sub_sum_Iio_pos {n : ℕ} {p : Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    0 < 1 - ∑ j ∈ Finset.Iio i, p (σ j) := by
  have htot : ∑ k : Fin n, p (σ k) = 1 := by
    rw [Equiv.sum_comp σ p, hp_sum]
  have hsplit :
      (∑ k ∈ Finset.univ \ Finset.Iio i, p (σ k)) + ∑ j ∈ Finset.Iio i, p (σ j) = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ (Finset.Iio i)), htot]
  have hpos : 0 < ∑ k ∈ Finset.univ \ Finset.Iio i, p (σ k) :=
    Finset.sum_pos (fun k _ ↦ hp_pos (σ k))
      ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_Iio_self⟩⟩
  linarith

/-- If $p(i) > 0$ for all $i$ and $\sum_i p(i) = 1$, then `Combinatorics.plackettLuceWeight p σ`
is strictly positive for every ranking $\sigma \in S_n$. -/
theorem plackettLuceWeight_pos {n : ℕ} {p : Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) (σ : Equiv.Perm (Fin n)) :
    0 < plackettLuceWeight p σ := by
  rw [plackettLuceWeight_def]
  exact Finset.prod_pos fun i _ ↦
    div_pos (hp_pos (σ i)) (one_sub_sum_Iio_pos hp_pos hp_sum σ i)

/-- If $p(i) > 0$ for all $i$ and $\sum_i p(i) = 1$, then `Combinatorics.plackettLuceWeight p σ`
is nonnegative for every ranking $\sigma \in S_n$. -/
theorem plackettLuceWeight_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) (σ : Equiv.Perm (Fin n)) :
    0 ≤ plackettLuceWeight p σ :=
  (plackettLuceWeight_pos hp_pos hp_sum σ).le

/-- Factorization of `Combinatorics.plackettLuceWeight` as the product of all item weights divided
by the product of the remaining probability masses at each sequential step. -/
theorem plackettLuceWeight_eq_prod_div_sum {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    plackettLuceWeight p σ =
      (∏ i : Fin n, p i) / ∏ i : Fin n, (1 - ∑ j ∈ Finset.Iio i, p (σ j)) := by
  rw [plackettLuceWeight_def, Finset.prod_div_distrib, Equiv.prod_comp σ p]

/-! ### Conditional probabilities and top-item permutation insertion -/

/-- Renormalized conditional probabilities on the $m$ remaining items after item $a$ is selected
first from $\mathrm{Fin}\,(m + 1)$: $\mathrm{deleteProb}(p, a)(k) = p(a.\mathrm{succAbove}(k)) /
(1 - p(a))$. This is a probability vector when $m \ge 1$ and the original weights are positive
and sum to $1$. The definition uses total real division, so if $p(a) = 1$ its values are zero;
when $m = 0$ there are no remaining items. -/
@[expose] noncomputable def deleteProb {m : ℕ} (p : Fin (m + 1) → ℝ)
    (a : Fin (m + 1)) (k : Fin m) : ℝ :=
  p (a.succAbove k) / (1 - p a)

/-- Unfolding identity for `Combinatorics.deleteProb`. -/
theorem deleteProb_def {m : ℕ} (p : Fin (m + 1) → ℝ) (a : Fin (m + 1)) (k : Fin m) :
    deleteProb p a k = p (a.succAbove k) / (1 - p a) :=
  rfl

private lemma one_sub_apply_eq_sum_succAbove {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp_sum : ∑ i, p i = 1) (a : Fin (m + 1)) :
    1 - p a = ∑ k : Fin m, p (a.succAbove k) := by
  have h := Fin.sum_univ_succAbove p a
  linarith

private lemma one_sub_apply_pos {m : ℕ} [NeZero m] {p : Fin (m + 1) → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) (a : Fin (m + 1)) :
    0 < 1 - p a := by
  rw [one_sub_apply_eq_sum_succAbove hp_sum a]
  exact Finset.sum_pos (fun k _ ↦ hp_pos (a.succAbove k)) Finset.univ_nonempty

/-- Every deleted-item conditional probability `Combinatorics.deleteProb p a k` is strictly
positive when $p > 0$ and $\sum_i p(i) = 1$. -/
theorem deleteProb_pos {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (a : Fin (m + 1)) (k : Fin m) :
    0 < deleteProb p a k := by
  have hm : NeZero m := ⟨(Fin.pos k).ne'⟩
  rw [deleteProb_def]
  exact div_pos (hp_pos (a.succAbove k)) (one_sub_apply_pos hp_pos hp_sum a)

/-- The deleted-item conditional probabilities `Combinatorics.deleteProb p a` sum to $1$ when
$m \ge 1$, every original probability is positive, and their sum is $1$.
The conclusion does not follow from $m \ge 1$ alone: for $m=1$, deleting the item of mass $1$
from the vector $(1,0)$ leaves totalized deleted mass $0$. -/
theorem sum_deleteProb_eq_one {m : ℕ} [NeZero m] {p : Fin (m + 1) → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) (a : Fin (m + 1)) :
    ∑ k : Fin m, deleteProb p a k = 1 := by
  have hpos := one_sub_apply_pos hp_pos hp_sum a
  simp only [deleteProb_def, div_eq_mul_inv, ← Finset.sum_mul,
    ← one_sub_apply_eq_sum_succAbove hp_sum a]
  exact mul_inv_cancel₀ hpos.ne'

/-- Insertion of top-ranked element $a \in \mathrm{Fin}\,(m + 1)$ ahead of a ranking
$\tau \in S_m$ of the remaining items, sending $0 \mapsto a$ and $j + 1 \mapsto
a.\mathrm{succAbove}(\tau(j))$. -/
@[expose] noncomputable def consPerm {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases a (a.succAbove ∘ τ)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j k h ↦ ?_, by simp⟩
    induction j using Fin.cases <;> induction k using Fin.cases
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ, Function.comp_apply] at h
      exact absurd h.symm (Fin.succAbove_ne a _)
    · simp only [Fin.cases_zero, Fin.cases_succ, Function.comp_apply] at h
      exact absurd h (Fin.succAbove_ne a _)
    · simp only [Fin.cases_succ, Function.comp_apply, Fin.succAbove_right_inj] at h
      exact congrArg Fin.succ (τ.injective h))

/-- Unfolding identity for `Combinatorics.consPerm`. -/
theorem consPerm_def {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    consPerm a τ =
      Equiv.ofBijective (Fin.cases a (a.succAbove ∘ τ)) (consPerm a τ).bijective :=
  rfl

/-- `Combinatorics.consPerm a τ` places `a` in position `0`. -/
@[simp]
theorem consPerm_zero {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    consPerm a τ 0 = a :=
  rfl

/-- `Combinatorics.consPerm a τ` places `a.succAbove (τ j)` in position `j.succ`. -/
@[simp]
theorem consPerm_succ {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    consPerm a τ j.succ = a.succAbove (τ j) :=
  rfl

/-- The rank of `a` under `Combinatorics.consPerm a τ` is `0`. -/
@[simp]
theorem consPerm_symm_self {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    (consPerm a τ).symm a = 0 :=
  (consPerm a τ).injective (by simp)

/-- The rank of `a.succAbove (τ j)` under `Combinatorics.consPerm a τ` is `j.succ`. -/
@[simp]
theorem consPerm_symm_succAbove {m : ℕ} (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    (consPerm a τ).symm (a.succAbove (τ j)) = j.succ :=
  (consPerm a τ).injective (by simp)

/-- On $\mathrm{Fin}\,(n + 2)$, `Combinatorics.consPerm` agrees with
`Equiv.Perm.decomposeFin'Symm`. -/
theorem consPerm_eq_decomposeFin'Symm {n : ℕ} (a : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    consPerm a τ = Equiv.Perm.decomposeFin'Symm a τ := by
  ext i
  induction i using Fin.cases <;> rfl

private lemma Iio_succ_eq_insert_map {m : ℕ} (k : Fin m) :
    Finset.Iio k.succ =
      insert 0 ((Finset.Iio k).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
  ext j
  induction j using Fin.cases with
  | zero => simp
  | succ j' => simp [Fin.succ_lt_succ_iff]

private lemma sum_Iio_succ_consPerm {m : ℕ} (p : Fin (m + 1) → ℝ)
    (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    ∑ j ∈ Finset.Iio k.succ, p (consPerm a τ j) =
      p a + ∑ j' ∈ Finset.Iio k, p (a.succAbove (τ j')) := by
  rw [Iio_succ_eq_insert_map, Finset.sum_insert (by simp), Finset.sum_map]
  simp

/-- Multiplicative recursion of `Combinatorics.plackettLuceWeight` under top-item insertion:
$w_p(\mathrm{consPerm}(a, \tau)) = p(a)\, w_{\mathrm{deleteProb}(p, a)}(\tau)$. -/
theorem plackettLuceWeight_consPerm {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (a : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    plackettLuceWeight p (consPerm a τ) =
      p a * plackettLuceWeight (deleteProb p a) τ := by
  cases m with
  | zero =>
    rw [plackettLuceWeight_one, plackettLuceWeight_zero, mul_one, Fin.eq_zero a]
  | succ n =>
    have hpos : 0 < 1 - p a := one_sub_apply_pos hp_pos hp_sum a
    have hne : 1 - p a ≠ 0 := hpos.ne'
    have hIio0 : Finset.Iio (0 : Fin (n + 2)) = ∅ := by
      ext x
      simp
    rw [plackettLuceWeight_def, Fin.prod_univ_succ, plackettLuceWeight_def]
    congr 1
    · simp [hIio0]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [consPerm_succ, sum_Iio_succ_consPerm]
      have hsum_div : ∑ x ∈ Finset.Iio k, deleteProb p a (τ x) =
          (∑ x ∈ Finset.Iio k, p (a.succAbove (τ x))) / (1 - p a) := by
        simp only [deleteProb_def, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hsum_div, deleteProb_def]
      field_simp [hne]
      ring

/-! ### Total probability normalization and Luce pairwise choice marginals -/

/-- Total probability identity for the Plackett--Luce distribution: for every $n \ge 1$ and
positive probability vector $p : \mathrm{Fin}\,n \to \mathbb{R}$ with $\sum_i p(i) = 1$,
$\sum_{\sigma \in S_n} w_p(\sigma) = 1$. -/
theorem sum_plackettLuceWeight_eq_one {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) :
    ∑ σ : Equiv.Perm (Fin n), plackettLuceWeight p σ = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction m with
  | zero =>
    have hsum1 : ∑ i : Fin 1, p i = p 0 := Fin.sum_univ_one p
    rw [Fintype.sum_unique, plackettLuceWeight_one, ← hsum1, hp_sum]
  | succ m ih =>
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    simp only [Equiv.Perm.decomposeFin'_symm, ← consPerm_eq_decomposeFin'Symm,
      plackettLuceWeight_consPerm hp_pos hp_sum, ← Finset.mul_sum]
    have hstep : ∀ a : Fin (m + 2),
        ∑ τ : Equiv.Perm (Fin (m + 1)), plackettLuceWeight (deleteProb p a) τ = 1 :=
      fun a ↦ ih (deleteProb_pos hp_pos hp_sum a) (sum_deleteProb_eq_one hp_pos hp_sum a)
    simp only [hstep, mul_one, hp_sum]

/-- Concrete sanity evaluation: on $\mathrm{Fin}\,3$ with uniform probabilities
$p(i) = 1 / 3$, the identity ranking has Plackett--Luce weight $1 / 6$. -/
theorem plackettLuceWeight_uniform_three_one :
    plackettLuceWeight (fun _ : Fin 3 ↦ (1 : ℝ) / 3) 1 = 1 / 6 := by
  have hIio0 : Finset.Iio (0 : Fin 3) = ∅ := by
    ext x
    simp
  have h1 : ∑ j ∈ Finset.Iio (1 : Fin 3), ((1 : ℝ) / 3) = 1 / 3 := by
    have hset : Finset.Iio (1 : Fin 3) = {0} := by
      ext j
      fin_cases j <;> simp
    rw [hset, Finset.sum_singleton]
  have h2 : ∑ j ∈ Finset.Iio (2 : Fin 3), ((1 : ℝ) / 3) = 2 / 3 := by
    have hset : Finset.Iio (2 : Fin 3) = {0, 1} := by
      ext j
      fin_cases j <;> simp
    rw [hset, Finset.sum_pair (by decide)]
    norm_num
  rw [plackettLuceWeight_def, Fin.prod_univ_three, hIio0, Finset.sum_empty, h1, h2]
  norm_num

private lemma consPerm_symm_lt_iff_of_ne {m : ℕ} {c a b : Fin (m + 1)}
    (hca : c ≠ a) (hcb : c ≠ b) (τ : Equiv.Perm (Fin m)) :
    let a' := Classical.choose (Fin.exists_succAbove_eq hca.symm)
    let b' := Classical.choose (Fin.exists_succAbove_eq hcb.symm)
    (consPerm c τ).symm a < (consPerm c τ).symm b ↔ τ.symm a' < τ.symm b' := by
  dsimp only
  set a' := Classical.choose (Fin.exists_succAbove_eq hca.symm)
  set b' := Classical.choose (Fin.exists_succAbove_eq hcb.symm)
  have ha' : c.succAbove a' = a := Classical.choose_spec (Fin.exists_succAbove_eq hca.symm)
  have hb' : c.succAbove b' = b := Classical.choose_spec (Fin.exists_succAbove_eq hcb.symm)
  have ha_eq : (consPerm c τ).symm a = (τ.symm a').succ := by
    conv_lhs => rw [← ha', ← τ.apply_symm_apply a']
    exact consPerm_symm_succAbove c τ (τ.symm a')
  have hb_eq : (consPerm c τ).symm b = (τ.symm b').succ := by
    conv_lhs => rw [← hb', ← τ.apply_symm_apply b']
    exact consPerm_symm_succAbove c τ (τ.symm b')
  rw [ha_eq, hb_eq, Fin.succ_lt_succ_iff]

/-- Pairwise rank marginal under the Plackett--Luce distribution: for
distinct items $a \ne b$ in $\mathrm{Fin}\,n$ and positive probabilities $p$ summing to $1$, the
total Plackett--Luce weight of rankings placing $a$ ahead of $b$ equals $p(a) / (p(a) + p(b))$. -/
theorem sum_plackettLuceWeight_rank_lt_eq {n : ℕ} {p : Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {a b : Fin n} (hab : a ≠ b) :
    (∑ σ : Equiv.Perm (Fin n),
      if σ.symm a < σ.symm b then plackettLuceWeight p σ else 0) =
      p a / (p a + p b) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases m with
    | zero => exact absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) hab
    | succ m =>
      rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
      simp only [Equiv.Perm.decomposeFin'_symm, ← consPerm_eq_decomposeFin'Symm]
      let f : Fin (m + 2) → ℝ := fun c ↦
        ∑ τ : Equiv.Perm (Fin (m + 1)),
          if (consPerm c τ).symm a < (consPerm c τ).symm b then
            plackettLuceWeight p (consPerm c τ)
          else 0
      change ∑ c : Fin (m + 2), f c = p a / (p a + p b)
      have hfa : f a = p a := by
        dsimp only [f]
        obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hab.symm
        have hcond : ∀ τ : Equiv.Perm (Fin (m + 1)),
            (consPerm a τ).symm a < (consPerm a τ).symm b := by
          intro τ
          have hb_eq : (consPerm a τ).symm b = (τ.symm b').succ := by
            conv_lhs => rw [← hb', ← τ.apply_symm_apply b']
            exact consPerm_symm_succAbove a τ (τ.symm b')
          rw [consPerm_symm_self, hb_eq]
          exact Fin.succ_pos _
        simp only [hcond, ↓reduceIte, plackettLuceWeight_consPerm hp_pos hp_sum,
          ← Finset.mul_sum,
          sum_plackettLuceWeight_eq_one (deleteProb_pos hp_pos hp_sum a)
            (sum_deleteProb_eq_one hp_pos hp_sum a),
          mul_one]
      have hfb : f b = 0 := by
        dsimp only [f]
        have hcond : ∀ τ : Equiv.Perm (Fin (m + 1)),
            ¬ ((consPerm b τ).symm a < (consPerm b τ).symm b) := by
          intro τ
          rw [consPerm_symm_self]
          exact Fin.not_lt_zero _
        simp only [hcond, ↓reduceIte, Finset.sum_const_zero]
      have hfc : ∀ c : Fin (m + 2), c ≠ a → c ≠ b →
          f c = p c * (p a / (p a + p b)) := by
        intro c hca hcb
        dsimp only [f]
        set a' := Classical.choose (Fin.exists_succAbove_eq hca.symm)
        set b' := Classical.choose (Fin.exists_succAbove_eq hcb.symm)
        have ha' : c.succAbove a' = a := Classical.choose_spec (Fin.exists_succAbove_eq hca.symm)
        have hb' : c.succAbove b' = b := Classical.choose_spec (Fin.exists_succAbove_eq hcb.symm)
        have ha'b' : a' ≠ b' := fun h ↦ hab (by rw [← ha', ← hb', h])
        have hiff : ∀ τ : Equiv.Perm (Fin (m + 1)),
            ((consPerm c τ).symm a < (consPerm c τ).symm b) ↔ (τ.symm a' < τ.symm b') :=
          fun τ ↦ consPerm_symm_lt_iff_of_ne hca hcb τ
        have hterm : ∀ τ : Equiv.Perm (Fin (m + 1)),
            (if (consPerm c τ).symm a < (consPerm c τ).symm b then
              plackettLuceWeight p (consPerm c τ)
            else 0) =
            p c * (if τ.symm a' < τ.symm b' then
              plackettLuceWeight (deleteProb p c) τ
            else 0) := by
          intro τ
          by_cases hlt : τ.symm a' < τ.symm b'
          · have hlt' : (consPerm c τ).symm a < (consPerm c τ).symm b :=
              (consPerm_symm_lt_iff_of_ne hca hcb τ).mpr hlt
            simp [hlt, hlt', plackettLuceWeight_consPerm hp_pos hp_sum]
          · have hlt' : ¬ ((consPerm c τ).symm a < (consPerm c τ).symm b) :=
              fun h ↦ hlt ((consPerm_symm_lt_iff_of_ne hca hcb τ).mp h)
            simp [hlt, hlt']
        simp_rw [hterm]
        rw [← Finset.mul_sum,
          ih (deleteProb_pos hp_pos hp_sum c) (sum_deleteProb_eq_one hp_pos hp_sum c) ha'b']
        congr 1
        simp only [deleteProb_def, ha', hb']
        have hc_ne : 1 - p c ≠ 0 := (one_sub_apply_pos hp_pos hp_sum c).ne'
        have hab_ne : p a + p b ≠ 0 := (add_pos (hp_pos a) (hp_pos b)).ne'
        field_simp [hc_ne, hab_ne]
      have hb_mem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) f hb_mem, hfa, hfb, zero_add]
      have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, f c =
          (∑ c ∈ (Finset.univ.erase a).erase b, p c) * (p a / (p a + p b)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hc
        exact hfc c hc.2.1 hc.1
      have hsum_rest : ∑ c ∈ (Finset.univ.erase a).erase b, p c = 1 - p a - p b := by
        have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ a)
        have h2 := Finset.add_sum_erase (Finset.univ.erase a) p hb_mem
        linarith
      rw [hrest, hsum_rest]
      have hab_ne : p a + p b ≠ 0 := (add_pos (hp_pos a) (hp_pos b)).ne'
      field_simp [hab_ne]
      ring

end Combinatorics
