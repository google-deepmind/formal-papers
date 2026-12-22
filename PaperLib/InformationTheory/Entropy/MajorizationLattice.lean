/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Majorization Lattice on Finite Probability Distributions and Generalized Entropies

This module formalizes the majorization lattice $(\mathcal{P}_n^\downarrow, \preceq, \wedge, \vee)$
on nonincreasing finite probability distributions (`InformationTheory.SortedProbDist n`), Bapat's
and Cicalese–Vaccaro's explicit meet (cumulative minimum) and join (least concave majorant)
operations, prefix-sum superadditivity, and the sorted tensor-product meet bound.

## Main declarations

* `InformationTheory.SortedProbDist`: nonincreasing real probability distributions on `Fin n`,
  bridged to `ProbabilityTheory.IsProbDist`, `Convexity.StdSimplex`, `PMF (Fin n)`, and
  `TauCeti.decSort`.
* `InformationTheory.SortedProbDist.zeroPad`, `InformationTheory.SortedProbDist.tensorProd`:
  zero-padding and sorted tensor product of finite probability distributions.
* `InformationTheory.SortedProbDist.instPartialOrder`,
  `InformationTheory.SortedProbDist.instLattice`: the Bapat–Cicalese–Vaccaro majorization lattice
  structure on `SortedProbDist n`, with `InformationTheory.SortedProbDist.prefixSum_inf`,
  `InformationTheory.SortedProbDist.prefixSum_sup_eq_upperConcaveHull`,
  `InformationTheory.SortedProbDist.prefixSum_add_le_prefixSum_sup_add_inf`, and
  `InformationTheory.SortedProbDist.tensorProd_le_zeroPad_inf`.

## References

* Roberto Bruno, Ugo Vaccaro, *The Sharma-Mittal Entropy is Subadditive and Supermodular on the
  Majorization Lattice*, arXiv:2605.18600 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset ProbabilityTheory Set TauCeti

namespace InformationTheory

/-! ### 1. Sorted finite probability distributions -/

/-- A nonincreasing real-valued probability distribution $\mathbf{p} = (p_0, \dots, p_{n-1})$ on
`Fin n`: $p_0 \ge p_1 \ge \dots \ge p_{n-1} \ge 0$ and $\sum_{i=0}^{n-1} p_i = 1$. -/
@[ext]
structure SortedProbDist (n : ℕ) where
  /-- Coordinate vector of probabilities. -/
  toFun : Fin n → ℝ
  /-- Pointwise nonnegativity of coordinates. -/
  nonneg : ∀ i : Fin n, 0 ≤ toFun i
  /-- Unit total probability mass. -/
  sum_eq_one : ∑ i : Fin n, toFun i = 1
  /-- Nonincreasing ordering $p_0 \ge p_1 \ge \dots \ge p_{n-1}$. -/
  antitone : Antitone toFun

namespace SortedProbDist

instance {n : ℕ} : CoeFun (SortedProbDist n) (fun _ ↦ Fin n → ℝ) where
  coe := SortedProbDist.toFun

@[simp]
lemma coe_mk {n : ℕ} (f : Fin n → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i = 1)
    (hant : Antitone f) :
    ((⟨f, h0, h1, hant⟩ : SortedProbDist n) : Fin n → ℝ) = f := rfl

/-- Underlying `ProbabilityTheory.IsProbDist` predicate on `Fin n → ℝ`. -/
lemma isProbDist {n : ℕ} (p : SortedProbDist n) : IsProbDist (p : Fin n → ℝ) :=
  ⟨p.nonneg, p.sum_eq_one⟩

/-- Every coordinate of a sorted probability distribution is at most $1$. -/
lemma le_one {n : ℕ} (p : SortedProbDist n) (i : Fin n) : p i ≤ 1 :=
  p.isProbDist.le_one i

/-- Every coordinate of a sorted probability distribution lies in $[0, 1]$. -/
lemma mem_Icc {n : ℕ} (p : SortedProbDist n) (i : Fin n) : p i ∈ Set.Icc (0 : ℝ) 1 :=
  p.isProbDist.mem_Icc i

/-- A sorted probability distribution has nonempty index type (`0 < n`). -/
lemma pos_dim {n : ℕ} (p : SortedProbDist n) : 0 < n := by
  have : Nonempty (Fin n) := p.isProbDist.nonempty
  exact Fin.pos (Classical.arbitrary (Fin n))

/-- Every sorted probability distribution is a weight vector of `Convexity.StdSimplex ℝ (Fin n)`. -/
lemma mem_range_stdSimplex_weights {n : ℕ} (p : SortedProbDist n) :
    (p : Fin n → ℝ) ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) :=
  isProbDist_iff_mem_stdSimplex.mp p.isProbDist

/-- Convert a `SortedProbDist n` to a `PMF (Fin n)`. -/
def toPMF {n : ℕ} (p : SortedProbDist n) : PMF (Fin n) :=
  p.isProbDist.toPMF

/-- Sort any finite probability distribution `p : Fin n → ℝ` into nonincreasing order via
`TauCeti.decSort`. -/
def ofProbDist {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) : SortedProbDist n where
  toFun := decSort p
  nonneg i := by
    rw [decSort_eq_comp_sortDesc]
    exact hp.nonneg _
  sum_eq_one := by
    rw [sum_decSort]
    exact hp.sum_eq_one
  antitone := decSort_antitone p

@[simp, grind =]
lemma ofProbDist_apply {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) (i : Fin n) :
    ofProbDist hp i = decSort p i := rfl

@[simp, grind =]
lemma ofProbDist_self {n : ℕ} (p : SortedProbDist n) :
    ofProbDist p.isProbDist = p := by
  ext i
  exact congr_fun (decSort_eq_self_of_antitone p.antitone) i

/-- The uniform sorted probability distribution $u_n = (1/n, \dots, 1/n)$ on `Fin n` ($n \ge 1$). -/
def uniform (n : ℕ) [NeZero n] : SortedProbDist n where
  toFun _ := (n : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg n)
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  antitone _ _ _ := le_rfl

@[simp, grind =]
lemma uniform_apply (n : ℕ) [NeZero n] (i : Fin n) :
    uniform n i = (n : ℝ)⁻¹ := rfl

/-- The concentrated sorted probability distribution $e_0 = (1, 0, \dots, 0)$ on `Fin n`
($n \ge 1$). -/
def single (n : ℕ) [NeZero n] : SortedProbDist n where
  toFun i := if i.val = 0 then 1 else 0
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by
    have h0 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩]
    · simp
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [hb0]
    · intro habs; exact False.elim (habs h0)
  antitone i j hij := by
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      split_ifs <;> norm_num
    · have hj : j.val ≠ 0 := by
        have : i.val ≤ j.val := hij
        omega
      simp [hi, hj]

@[simp, grind =]
lemma single_apply (n : ℕ) [NeZero n] (i : Fin n) :
    single n i = if i.val = 0 then 1 else 0 := rfl

/-- Zero-padding of `p : SortedProbDist n` to length `m ≥ n` by appending `m - n` zeros. -/
def zeroPad {n : ℕ} (m : ℕ) (hnm : n ≤ m) (p : SortedProbDist n) : SortedProbDist m where
  toFun i := if h : i.val < n then p ⟨i.val, h⟩ else 0
  nonneg i := by
    split_ifs with h
    · exact p.nonneg _
    · exact le_rfl
  sum_eq_one := by
    have hn0 : 0 < n := p.pos_dim
    have hsplit : ∑ i : Fin m, (if h : i.val < n then p ⟨i.val, h⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < n),
          if h : i.val < n then p ⟨i.val, h⟩ else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset (fun i : Fin m ↦ i.val < n) Finset.univ)
        fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    rw [hsplit]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < n),
        (if h : i.val < n then p ⟨i.val, h⟩ else 0) = ∑ j : Fin n, p j := by
      refine Finset.sum_nbij (fun i : Fin m ↦ (⟨i.val % n, Nat.mod_lt _ hn0⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1lt : i₁.val < n := (Finset.mem_filter.mp hi₁).2
        have h2lt : i₂.val < n := (Finset.mem_filter.mp hi₂).2
        have h1 : i₁.val % n = i₂.val % n := congrArg Fin.val heq
        rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h1
        exact Fin.ext h1
      · intro j _
        refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hnm⟩, ?_, ?_⟩
        · simp [j.isLt]
        · exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
      · intro i hi
        have hilt : i.val < n := (Finset.mem_filter.mp hi).2
        simp only [hilt, ↓reduceDIte]
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt hilt).symm
    rw [hbij, p.sum_eq_one]
  antitone i j hij := by
    have hij' : i.val ≤ j.val := hij
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [hi, hj, ↓reduceDIte]
      exact p.antitone (Fin.mk_le_mk.mpr hij')
    · simp only [hi, hj, ↓reduceDIte]
      exact p.nonneg _
    · omega
    · simp only [hi, hj, ↓reduceDIte, le_rfl]

@[simp, grind =]
lemma zeroPad_apply_of_lt {n m : ℕ} (hnm : n ≤ m) (p : SortedProbDist n) {i : Fin m}
    (hi : i.val < n) : p.zeroPad m hnm i = p ⟨i.val, hi⟩ := by
  change (if h : i.val < n then p ⟨i.val, h⟩ else 0) = p ⟨i.val, hi⟩
  split_ifs
  rfl

@[simp, grind =]
lemma zeroPad_apply_of_ge {n m : ℕ} (hnm : n ≤ m) (p : SortedProbDist n) {i : Fin m}
    (hi : n ≤ i.val) : p.zeroPad m hnm i = 0 := by
  change (if h : i.val < n then p ⟨i.val, h⟩ else 0) = 0
  split_ifs with h
  · omega
  · rfl

lemma prefixSum_zeroPad_of_le {n m : ℕ} (hnm : n ≤ m) (p : SortedProbDist n) {k : ℕ}
    (hk : k ≤ n) : prefixSum k (p.zeroPad m hnm) = prefixSum k p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_lt_of_le hk hnm
    rw [prefixSum_succ hkm, prefixSum_succ hk, ih (Nat.le_of_succ_le hk),
      zeroPad_apply_of_lt hnm p (Nat.lt_of_succ_le hk)]

lemma prefixSum_zeroPad_of_ge {n m : ℕ} (hnm : n ≤ m) (p : SortedProbDist n) {k : ℕ}
    (hk : n ≤ k) : prefixSum k (p.zeroPad m hnm) = 1 := by
  rcases le_or_gt k m with hkm | hkm
  · have hstep : ∀ d : ℕ, n + d ≤ m → prefixSum (n + d) (p.zeroPad m hnm) = 1 := by
      intro d hd
      induction d with
      | zero =>
        rw [Nat.add_zero, prefixSum_zeroPad_of_le hnm p le_rfl, prefixSum_of_le le_rfl,
          p.sum_eq_one]
      | succ d ih =>
        have heq : n + (d + 1) = (n + d) + 1 := by omega
        have hlt : n + d < m := by omega
        rw [heq, prefixSum_succ hlt, ih (Nat.le_of_succ_le hd),
          zeroPad_apply_of_ge hnm p (Nat.le_add_right n d), add_zero]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hstep d hkm
  · rw [prefixSum_of_le (Nat.le_of_lt hkm)]
    exact (p.zeroPad m hnm).sum_eq_one

/-- Sorted tensor product $\mathbf{p} \otimes \mathbf{q} \in \mathcal{P}_{nm}^\downarrow$ of
$\mathbf{p} \in \mathcal{P}_n^\downarrow$ and $\mathbf{q} \in \mathcal{P}_m^\downarrow$, defined
as the nonincreasing rearrangement of $(p_i q_j)_{i,j}$. -/
def tensorProd {n m : ℕ} (p : SortedProbDist n) (q : SortedProbDist m) :
    SortedProbDist (n * m) :=
  ofProbDist (p := fun k : Fin (n * m) ↦
      p (finProdFinEquiv.symm k).1 * q (finProdFinEquiv.symm k).2)
    ⟨fun k ↦ mul_nonneg (p.nonneg _) (q.nonneg _), by
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun ij : Fin n × Fin m ↦ p ij.1 * q ij.2),
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, q.sum_eq_one, mul_one]
      exact p.sum_eq_one⟩

/-- For every real exponent $\alpha \in \mathbb{R}$, the $\alpha$-power sum factors multiplicatively
across the sorted tensor product $\mathbf{p} \otimes \mathbf{q}$. -/
theorem sum_rpow_tensorProd (α : ℝ) {n m : ℕ} (p : SortedProbDist n) (q : SortedProbDist m) :
    ∑ k : Fin (n * m), (p.tensorProd q k) ^ α =
      (∑ i : Fin n, (p i) ^ α) * (∑ j : Fin m, (q j) ^ α) := by
  let raw : Fin (n * m) → ℝ :=
    fun k ↦ p (finProdFinEquiv.symm k).1 * q (finProdFinEquiv.symm k).2
  have hperm : ∑ k : Fin (n * m), (decSort raw k) ^ α = ∑ k : Fin (n * m), (raw k) ^ α := by
    rw [decSort_eq_comp_sortDesc]
    exact Equiv.sum_comp (Tuple.sortDesc raw) (fun k ↦ (raw k) ^ α)
  change ∑ k : Fin (n * m), (decSort raw k) ^ α = _
  rw [hperm]
  have hprod : ∑ k : Fin (n * m), (raw k) ^ α =
      ∑ ij : Fin n × Fin m, (p ij.1 * q ij.2) ^ α :=
    Equiv.sum_comp finProdFinEquiv.symm (fun ij : Fin n × Fin m ↦ (p ij.1 * q ij.2) ^ α)
  rw [hprod, Fintype.sum_prod_type]
  simp_rw [Real.mul_rpow (p.nonneg _) (q.nonneg _), ← Finset.mul_sum, ← Finset.sum_mul]

/-- If both $\mathbf{p}$ and $\mathbf{q}$ have strictly positive coordinates, so does
$\mathbf{p} \otimes \mathbf{q}$. -/
lemma pos_tensorProd {n m : ℕ} {p : SortedProbDist n} {q : SortedProbDist m}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (k : Fin (n * m)) :
    0 < p.tensorProd q k := by
  change 0 < decSort _ k
  rw [decSort_eq_comp_sortDesc]
  exact mul_pos (hp _) (hq _)

end SortedProbDist

/-! ### 2. Majorization partial order and Bapat–Cicalese–Vaccaro lattice -/

namespace SortedProbDist

/-- Majorization order $\mathbf{p} \preceq \mathbf{q}$ on $\mathcal{P}_n^\downarrow$:
$\sum_{i=0}^{k-1} p_i \le \sum_{i=0}^{k-1} q_i$ for all $k$. -/
instance {n : ℕ} : LE (SortedProbDist n) where
  le p q := ∀ k : ℕ, prefixSum k (p : Fin n → ℝ) ≤ prefixSum k (q : Fin n → ℝ)

lemma le_def {n : ℕ} (p q : SortedProbDist n) :
    p ≤ q ↔ ∀ k : ℕ, prefixSum k (p : Fin n → ℝ) ≤ prefixSum k (q : Fin n → ℝ) := Iff.rfl

/-- On sorted probability distributions, `p ≤ q` coincides with `TauCeti.MajorizedBy p q`. -/
theorem le_iff_majorizedBy {n : ℕ} (p q : SortedProbDist n) :
    p ≤ q ↔ MajorizedBy (p : Fin n → ℝ) (q : Fin n → ℝ) := by
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_def,
    decSort_eq_self_of_antitone p.antitone, decSort_eq_self_of_antitone q.antitone,
    p.sum_eq_one, q.sum_eq_one]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

instance {n : ℕ} : PartialOrder (SortedProbDist n) where
  le_refl _ _ := le_rfl
  le_trans _ _ _ hpq hqr k := (hpq k).trans (hqr k)
  le_antisymm p q hpq hqp := by
    ext i
    have h0 : prefixSum i.val (p : Fin n → ℝ) = prefixSum i.val (q : Fin n → ℝ) :=
      le_antisymm (hpq i.val) (hqp i.val)
    have h1 : prefixSum (i.val + 1) (p : Fin n → ℝ) = prefixSum (i.val + 1) (q : Fin n → ℝ) :=
      le_antisymm (hpq (i.val + 1)) (hqp (i.val + 1))
    rw [prefixSum_succ i.isLt, prefixSum_succ i.isLt] at h1
    linarith

/-- The uniform distribution is the bottom element of `SortedProbDist n` ($n \ge 1$). -/
theorem uniform_le {n : ℕ} [NeZero n] (p : SortedProbDist n) : uniform n ≤ p := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      have hcard_lt : #{i : Fin n | i.val < k} = k := by
        have heq : Finset.univ.filter (fun i : Fin n ↦ i.val < k) =
            Finset.univ.map (Fin.castLEEmb hkn) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castLEEmb_apply]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [heq, Finset.card_map, Finset.card_fin]
      have hunif : prefixSum k (uniform n : Fin n → ℝ) = (k : ℝ) * (n : ℝ)⁻¹ := by
        simp only [prefixSum_def, uniform_apply, Finset.sum_const, hcard_lt, nsmul_eq_mul]
      rw [hunif, mul_inv_le_iff₀ (Nat.cast_pos.mpr hn)]
      have hrem : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), p i =
          1 - prefixSum k (p : Fin n → ℝ) := by
        have htot : prefixSum k (p : Fin n → ℝ) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), p i = ∑ i : Fin n, p i := by
          rw [prefixSum_def, ← Finset.sum_union]
          · congr 1; ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun _ ↦ trivial, fun _ ↦ Nat.lt_or_ge i.val k⟩
          · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_le.mpr h1 h2
        linarith [p.sum_eq_one]
      let mid : Fin n := ⟨k - 1, by omega⟩
      have hleft : (k : ℝ) * p mid ≤ prefixSum k (p : Fin n → ℝ) := by
        have hsum : ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), p mid ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), p i := by
          refine Finset.sum_le_sum fun i hi ↦ p.antitone (Fin.mk_le_mk.mpr ?_)
          have hi' : i.val < k := (Finset.mem_filter.mp hi).2
          omega
        rw [Finset.sum_const, hcard_lt, nsmul_eq_mul] at hsum
        rw [prefixSum_def]
        exact hsum
      have hright : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), p i ≤
          ((n - k : ℕ) : ℝ) * p mid := by
        have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), p i ≤
            ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), p mid := by
          refine Finset.sum_le_sum fun i hi ↦ p.antitone (Fin.mk_le_mk.mpr ?_)
          have hi' : k ≤ i.val := (Finset.mem_filter.mp hi).2
          omega
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard : #{i : Fin n | k ≤ i.val} = n - k := by
          have htot_card := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ i.val < k) (fun _ ↦ (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
            Fintype.card_fin] at htot_card
          have hge_eq : Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k) =
              Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val) := by
            ext i; simp
          rw [hge_eq, hcard_lt] at htot_card
          omega
        rw [hcard] at hsum
        exact hsum
      rw [Nat.cast_sub hkn] at hright
      have h0n : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
      have h0k : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have havg : (k : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), p i ≤
          ((n : ℝ) - (k : ℝ)) * prefixSum k (p : Fin n → ℝ) := by nlinarith
      rw [hrem] at havg
      linarith
  · rw [prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      (uniform n).sum_eq_one, p.sum_eq_one]

/-- The concentrated distribution $e_0 = (1, 0, \dots, 0)$ is the top element of
`SortedProbDist n` ($n \ge 1$). -/
theorem le_single {n : ℕ} [NeZero n] (p : SortedProbDist n) : p ≤ single n := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hsingle : prefixSum k (single n : Fin n → ℝ) = 1 := by
      have h1 : prefixSum 1 (single n : Fin n → ℝ) = 1 := by
        rw [prefixSum_succ hn, prefixSum_zero, zero_add, single_apply]; simp
      have hge : prefixSum 1 (single n : Fin n → ℝ) ≤ prefixSum k (single n : Fin n → ℝ) :=
        monotone_prefixSum (fun i ↦ (single n).nonneg i) (Nat.one_le_iff_ne_zero.mpr hk0)
      have hle : prefixSum k (single n : Fin n → ℝ) ≤ 1 :=
        (monotone_prefixSum (fun i ↦ (single n).nonneg i) (le_max_left k n)).trans_eq
          ((prefixSum_of_le (le_max_right k n) _).trans (single n).sum_eq_one)
      linarith
    rw [hsingle]
    exact (monotone_prefixSum p.nonneg (le_max_left k n)).trans_eq
      ((prefixSum_of_le (le_max_right k n) _).trans p.sum_eq_one)

/-! #### Meet (greatest lower bound) via cumulative minimum -/

/-- Cumulative minimum of prefix sums of `p` and `q`. -/
def infCum {n : ℕ} (p q : SortedProbDist n) (k : ℕ) : ℝ :=
  min (prefixSum k (p : Fin n → ℝ)) (prefixSum k (q : Fin n → ℝ))

private lemma infCum_zero {n : ℕ} (p q : SortedProbDist n) : infCum p q 0 = 0 := by
  simp [infCum]

private lemma infCum_self {n : ℕ} (p q : SortedProbDist n) : infCum p q n = 1 := by
  simp [infCum, prefixSum_of_le le_rfl, p.sum_eq_one, q.sum_eq_one]

private lemma infCum_concave {n : ℕ} (p q : SortedProbDist n) {i : ℕ} (hi : i + 1 < n) :
    infCum p q (i + 2) - infCum p q (i + 1) ≤ infCum p q (i + 1) - infCum p q i := by
  have hp_anti : p ⟨i + 1, hi⟩ ≤ p ⟨i, Nat.lt_of_succ_lt hi⟩ :=
    p.antitone (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hq_anti : q ⟨i + 1, hi⟩ ≤ q ⟨i, Nat.lt_of_succ_lt hi⟩ :=
    q.antitone (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hp_conc : prefixSum (i + 2) (p : Fin n → ℝ) + prefixSum i (p : Fin n → ℝ) ≤
      2 * prefixSum (i + 1) (p : Fin n → ℝ) := by
    rw [prefixSum_succ hi, prefixSum_succ (Nat.lt_of_succ_lt hi)]; linarith
  have hq_conc : prefixSum (i + 2) (q : Fin n → ℝ) + prefixSum i (q : Fin n → ℝ) ≤
      2 * prefixSum (i + 1) (q : Fin n → ℝ) := by
    rw [prefixSum_succ hi, prefixSum_succ (Nat.lt_of_succ_lt hi)]; linarith
  unfold infCum
  rcases le_total (prefixSum (i + 1) (p : Fin n → ℝ))
      (prefixSum (i + 1) (q : Fin n → ℝ)) with hle | hle
  · rw [min_eq_left hle]
    have h2 : min (prefixSum (i + 2) (p : Fin n → ℝ)) (prefixSum (i + 2) (q : Fin n → ℝ)) ≤
        prefixSum (i + 2) (p : Fin n → ℝ) := min_le_left _ _
    have h0 : min (prefixSum i (p : Fin n → ℝ)) (prefixSum i (q : Fin n → ℝ)) ≤
        prefixSum i (p : Fin n → ℝ) := min_le_left _ _
    linarith
  · rw [min_eq_right hle]
    have h2 : min (prefixSum (i + 2) (p : Fin n → ℝ)) (prefixSum (i + 2) (q : Fin n → ℝ)) ≤
        prefixSum (i + 2) (q : Fin n → ℝ) := min_le_right _ _
    have h0 : min (prefixSum i (p : Fin n → ℝ)) (prefixSum i (q : Fin n → ℝ)) ≤
        prefixSum i (q : Fin n → ℝ) := min_le_right _ _
    linarith

/-- Greatest lower bound (meet) $\mathbf{p} \wedge \mathbf{q}$ in the majorization lattice,
defined via cumulative sums $\sum_{i=0}^{k-1} (\mathbf{p} \wedge \mathbf{q})_i =
\min\left\{\sum_{i=0}^{k-1} p_i, \sum_{i=0}^{k-1} q_i\right\}$. -/
def inf {n : ℕ} (p q : SortedProbDist n) : SortedProbDist n where
  toFun i := infCum p q (i.val + 1) - infCum p q i.val
  nonneg i := by
    have hn : 0 < n := Fin.pos i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hanti : Antitone (fun j : Fin (m + 1) ↦ infCum p q (j.val + 1) - infCum p q j.val) := by
      refine antitone_iff_forall_lt.mpr fun a b hab ↦ ?_
      have hstep : ∀ d : ℕ, a.val + d < m + 1 →
          infCum p q (a.val + d + 1) - infCum p q (a.val + d) ≤
            infCum p q (a.val + 1) - infCum p q a.val := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have h1 := infCum_concave p q (i := a.val + d) (by omega)
          have h2 := ih (by omega)
          have hnorm : a.val + (d + 1) = a.val + d + 1 := by omega
          rw [hnorm]
          linarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
      have h3 := hstep (d + 1) (by omega)
      have hb0 : b.val = a.val + (d + 1) := by omega
      have hb1 : b.val + 1 = a.val + (d + 1) + 1 := by omega
      rw [hb1, hb0]
      exact h3
    have hlast : 0 ≤ infCum p q (m + 1) - infCum p q m := by
      rw [infCum_self]
      unfold infCum
      rcases le_total (prefixSum m (p : Fin (m + 1) → ℝ))
          (prefixSum m (q : Fin (m + 1) → ℝ)) with hle | hle
      · rw [min_eq_left hle]
        have hp1 := p.sum_eq_one
        rw [← prefixSum_of_le (n := m + 1) le_rfl, prefixSum_succ (Nat.lt_succ_self m)] at hp1
        linarith [p.nonneg ⟨m, Nat.lt_succ_self m⟩]
      · rw [min_eq_right hle]
        have hq1 := q.sum_eq_one
        rw [← prefixSum_of_le (n := m + 1) le_rfl, prefixSum_succ (Nat.lt_succ_self m)] at hq1
        linarith [q.nonneg ⟨m, Nat.lt_succ_self m⟩]
    exact hlast.trans (hanti (Fin.le_last i))
  sum_eq_one := by
    have hteles : ∀ k : ℕ, k ≤ n →
        prefixSum k (fun i : Fin n ↦ infCum p q (i.val + 1) - infCum p q i.val) = infCum p q k := by
      intro k hk
      induction k with
      | zero => simp [infCum_zero]
      | succ k ih => rw [prefixSum_succ hk, ih (Nat.le_of_succ_le hk)]; ring
    rw [← prefixSum_of_le le_rfl, hteles n le_rfl, infCum_self]
  antitone := by
    refine antitone_iff_forall_lt.mpr fun a b hab ↦ ?_
    have hstep : ∀ d : ℕ, a.val + d < n →
        infCum p q (a.val + d + 1) - infCum p q (a.val + d) ≤
          infCum p q (a.val + 1) - infCum p q a.val := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := infCum_concave p q (i := a.val + d) (by omega)
        have h2 := ih (by omega)
        have hnorm : a.val + (d + 1) = a.val + d + 1 := by omega
        rw [hnorm]
        linarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have h3 := hstep (d + 1) (by omega)
    have hb0 : b.val = a.val + (d + 1) := by omega
    have hb1 : b.val + 1 = a.val + (d + 1) + 1 := by omega
    rw [hb1, hb0]
    exact h3

instance {n : ℕ} : Min (SortedProbDist n) where
  min := inf

lemma inf_apply {n : ℕ} (p q : SortedProbDist n) (i : Fin n) :
    (p ⊓ q) i =
      min (prefixSum (i.val + 1) (p : Fin n → ℝ)) (prefixSum (i.val + 1) (q : Fin n → ℝ)) -
        min (prefixSum i.val (p : Fin n → ℝ)) (prefixSum i.val (q : Fin n → ℝ)) := rfl

/-- Exact prefix-sum formula for the majorization meet $\mathbf{p} \wedge \mathbf{q}$. -/
theorem prefixSum_inf {n : ℕ} (p q : SortedProbDist n) {k : ℕ} (hk : k ≤ n) :
    prefixSum k ((p ⊓ q : SortedProbDist n) : Fin n → ℝ) =
      min (prefixSum k (p : Fin n → ℝ)) (prefixSum k (q : Fin n → ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [prefixSum_succ hk, ih (Nat.le_of_succ_le hk), inf_apply]; ring

lemma inf_le_left {n : ℕ} (p q : SortedProbDist n) : p ⊓ q ≤ p := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · rw [prefixSum_inf p q hkn]; exact min_le_left _ _
  · rw [prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      (p ⊓ q).sum_eq_one, p.sum_eq_one]

lemma inf_le_right {n : ℕ} (p q : SortedProbDist n) : p ⊓ q ≤ q := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · rw [prefixSum_inf p q hkn]; exact min_le_right _ _
  · rw [prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      (p ⊓ q).sum_eq_one, q.sum_eq_one]

lemma le_inf {n : ℕ} {r p q : SortedProbDist n} (hrp : r ≤ p) (hrq : r ≤ q) : r ≤ p ⊓ q := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · rw [prefixSum_inf p q hkn]; exact le_min (hrp k) (hrq k)
  · rw [prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      r.sum_eq_one, (p ⊓ q).sum_eq_one]

/-- Every coordinate of $\mathbf{p} \wedge \mathbf{q}$ is bounded below by $\min(p_i, q_i)$. -/
theorem min_apply_le_inf_apply {n : ℕ} (p q : SortedProbDist n) (i : Fin n) :
    min (p i) (q i) ≤ (p ⊓ q) i := by
  rw [inf_apply, prefixSum_succ i.isLt, prefixSum_succ i.isLt]
  rcases le_total (prefixSum i.val (p : Fin n → ℝ)) (prefixSum i.val (q : Fin n → ℝ)) with hle | hle
  · rw [min_eq_left hle]
    rcases le_total (prefixSum i.val (p : Fin n → ℝ) + p i)
        (prefixSum i.val (q : Fin n → ℝ) + q i) with h2 | h2
    · rw [min_eq_left h2]; linarith [min_le_left (p i) (q i)]
    · rw [min_eq_right h2]; linarith [min_le_right (p i) (q i)]
  · rw [min_eq_right hle]
    rcases le_total (prefixSum i.val (p : Fin n → ℝ) + p i)
        (prefixSum i.val (q : Fin n → ℝ) + q i) with h2 | h2
    · rw [min_eq_left h2]; linarith [min_le_left (p i) (q i)]
    · rw [min_eq_right h2]; linarith [min_le_right (p i) (q i)]

/-- Every coordinate of $\mathbf{p} \wedge \mathbf{q}$ is bounded above by $p_i + q_i$. -/
theorem inf_apply_le_add {n : ℕ} (p q : SortedProbDist n) (i : Fin n) :
    (p ⊓ q) i ≤ p i + q i := by
  rw [inf_apply, prefixSum_succ i.isLt, prefixSum_succ i.isLt]
  have hp0 := p.nonneg i
  have hq0 := q.nonneg i
  rcases le_total (prefixSum i.val (p : Fin n → ℝ)) (prefixSum i.val (q : Fin n → ℝ)) with hle | hle
  · rw [min_eq_left hle]
    have hm : min (prefixSum i.val (p : Fin n → ℝ) + p i) (prefixSum i.val (q : Fin n → ℝ) + q i) ≤
        prefixSum i.val (p : Fin n → ℝ) + p i := min_le_left _ _
    linarith
  · rw [min_eq_right hle]
    have hm : min (prefixSum i.val (p : Fin n → ℝ) + p i) (prefixSum i.val (q : Fin n → ℝ) + q i) ≤
        prefixSum i.val (q : Fin n → ℝ) + q i := min_le_right _ _
    linarith

/-- $\mathbf{p} \otimes \mathbf{q} \preceq \mathbf{p}$ (after zero-padding $\mathbf{p}$ to
dimension $n^2$). -/
theorem tensorProd_le_zeroPad_left {n : ℕ} (p q : SortedProbDist n) :
    p.tensorProd q ≤ p.zeroPad (n * n) (Nat.le_mul_self n) := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · rw [prefixSum_zeroPad_of_le (Nat.le_mul_self n) p hkn]
    have hkn2 : k ≤ n * n := hkn.trans (Nat.le_mul_self n)
    let raw : Fin (n * n) → ℝ :=
      fun idx ↦ p (finProdFinEquiv.symm idx).1 * q (finProdFinEquiv.symm idx).2
    have hsort : decSort (p.tensorProd q : Fin (n * n) → ℝ) = decSort raw :=
      decSort_decSort raw
    rw [← decSort_eq_self_of_antitone (p.tensorProd q).antitone, hsort]
    let S : Finset (Fin (n * n)) :=
      (Finset.univ.filter fun i : Fin (n * n) ↦ i.val < k).map (Tuple.sortDesc raw).toEmbedding
    have hScard : S.card = k := by
      have hbij : (Finset.univ.filter fun i : Fin (n * n) ↦ i.val < k) =
          Finset.univ.map (Fin.castLEEmb hkn2) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [Finset.card_map, hbij, Finset.card_map, Finset.card_fin]
    have hps : prefixSum k (decSort raw) = ∑ idx ∈ S, raw idx := by
      rw [prefixSum_def, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [decSort_eq_comp_sortDesc]; rfl
    rw [hps]
    let T : Finset (Fin n × Fin n) := S.map finProdFinEquiv.symm.toEmbedding
    let I : Finset (Fin n) := T.image Prod.fst
    have hIcard : I.card ≤ k := (Finset.card_image_le).trans (by simp [T, hScard])
    have hsum_le : ∑ idx ∈ S, raw idx ≤ ∑ i ∈ I, p i := by
      have hT : ∑ idx ∈ S, raw idx = ∑ ij ∈ T, p ij.1 * q ij.2 :=
        (Finset.sum_map S finProdFinEquiv.symm.toEmbedding (fun ij ↦ p ij.1 * q ij.2)).symm
      rw [hT]
      have hsub : T ⊆ I ×ˢ (Finset.univ : Finset (Fin n)) := fun ij hij ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hij, Finset.mem_univ _⟩
      calc
        ∑ ij ∈ T, p ij.1 * q ij.2
            ≤ ∑ ij ∈ I ×ˢ (Finset.univ : Finset (Fin n)), p ij.1 * q ij.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun ij _ _ ↦
                mul_nonneg (p.nonneg _) (q.nonneg _)
        _ = ∑ i ∈ I, p i * (∑ j : Fin n, q j) := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ i ∈ I, p i := by simp [q.sum_eq_one]
    have hI_le : ∑ i ∈ I, p i ≤ prefixSum I.card (p : Fin n → ℝ) := by
      simpa [decSort_eq_self_of_antitone p.antitone] using
        sum_le_prefixSum_decSort (p : Fin n → ℝ) I
    exact hsum_le.trans (hI_le.trans (monotone_prefixSum p.nonneg hIcard))
  · rw [prefixSum_zeroPad_of_ge (Nat.le_mul_self n) p (Nat.le_of_lt hkn)]
    exact (monotone_prefixSum (p.tensorProd q).nonneg (le_max_left k (n * n))).trans_eq
      ((prefixSum_of_le (le_max_right k (n * n)) _).trans (p.tensorProd q).sum_eq_one)

/-- $\mathbf{p} \otimes \mathbf{q} \preceq \mathbf{q}$ (after zero-padding $\mathbf{q}$ to
dimension $n^2$). -/
theorem tensorProd_le_zeroPad_right {n : ℕ} (p q : SortedProbDist n) :
    p.tensorProd q ≤ q.zeroPad (n * n) (Nat.le_mul_self n) := by
  have hcomm : p.tensorProd q = q.tensorProd p := by
    ext k
    change decSort _ k = decSort _ k
    let swapIdx : Equiv.Perm (Fin (n * n)) :=
      (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin n) (Fin n))).trans finProdFinEquiv
    have hraw : (fun idx : Fin (n * n) ↦
        p (finProdFinEquiv.symm idx).1 * q (finProdFinEquiv.symm idx).2) =
        (fun idx : Fin (n * n) ↦
          q (finProdFinEquiv.symm idx).1 * p (finProdFinEquiv.symm idx).2) ∘ swapIdx := by
      ext idx
      dsimp [swapIdx]
      simp [mul_comm]
    rw [hraw, decSort_comp_perm]
  rw [hcomm]
  exact tensorProd_le_zeroPad_left q p

/-- $\mathbf{p} \otimes \mathbf{q} \preceq \mathbf{p} \wedge \mathbf{q}$ (after zero-padding
$\mathbf{p} \wedge \mathbf{q}$ to dimension $n^2$). -/
theorem tensorProd_le_zeroPad_inf {n : ℕ} (p q : SortedProbDist n) :
    p.tensorProd q ≤ (p ⊓ q).zeroPad (n * n) (Nat.le_mul_self n) := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · rw [prefixSum_zeroPad_of_le (Nat.le_mul_self n) (p ⊓ q) hkn, prefixSum_inf p q hkn]
    refine le_min ?_ ?_
    · simpa [prefixSum_zeroPad_of_le (Nat.le_mul_self n) p hkn] using
        tensorProd_le_zeroPad_left p q k
    · simpa [prefixSum_zeroPad_of_le (Nat.le_mul_self n) q hkn] using
        tensorProd_le_zeroPad_right p q k
  · rw [prefixSum_zeroPad_of_ge (Nat.le_mul_self n) (p ⊓ q) (Nat.le_of_lt hkn)]
    exact (monotone_prefixSum (p.tensorProd q).nonneg (le_max_left k (n * n))).trans_eq
      ((prefixSum_of_le (le_max_right k (n * n)) _).trans (p.tensorProd q).sum_eq_one)

/-! #### Join (least upper bound) via discrete upper concave hull -/

/-- Chord interpolation between $(a, U(a))$ and $(b, U(b))$ evaluated at $k$. -/
def chordVal (U : ℕ → ℝ) (a b k : ℕ) : ℝ :=
  (((b - k : ℕ) : ℝ) * U a + ((k - a : ℕ) : ℝ) * U b) / ((b - a : ℕ) : ℝ)

/-- Index pairs $(a, b)$ with $0 \le a \le k \le b \le n$ and $a < b$. -/
def chordPairs (n k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun ab ↦ ab.1 ≤ k ∧ k ≤ ab.2 ∧ ab.1 < ab.2)

lemma chordPairs_nonempty {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (chordPairs n k).Nonempty := by
  by_cases hkn : k < n
  · refine ⟨(k, k + 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, by omega⟩⟩
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · have hkeq : k = n := by omega
    subst k
    refine ⟨(n - 1, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, by omega⟩⟩
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

/-- Discrete upper concave hull (least concave majorant) of $U : \{0, \dots, n\} \to \mathbb{R}$
at index $k \in \{0, \dots, n\}$. -/
def upperConcaveHull (U : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if h : 0 < n ∧ k ≤ n then
    (chordPairs n k).sup' (chordPairs_nonempty h.1 h.2) (fun ab ↦ chordVal U ab.1 ab.2 k)
  else
    U k

private lemma upperConcaveHull_of_le {U : ℕ → ℝ} {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    upperConcaveHull U n k =
      (chordPairs n k).sup' (chordPairs_nonempty hn hk) (fun ab ↦ chordVal U ab.1 ab.2 k) := by
  change (if h : 0 < n ∧ k ≤ n then _ else _) = _
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hn, hk⟩)

private lemma upperConcaveHull_of_not_pos {U : ℕ → ℝ} {n k : ℕ} (hn : ¬ 0 < n) :
    upperConcaveHull U n k = U k := by
  change (if h : 0 < n ∧ k ≤ n then _ else _) = _
  split_ifs with h
  · exact False.elim (hn h.1)
  · rfl

private lemma le_upperConcaveHull (U : ℕ → ℝ) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    U k ≤ upperConcaveHull U n k := by
  rw [upperConcaveHull_of_le hn hk]
  by_cases hkn : k < n
  · have hmem : (k, k + 1) ∈ chordPairs n k :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    have hle := Finset.le_sup' (fun ab : ℕ × ℕ ↦ chordVal U ab.1 ab.2 k) hmem
    have hval : chordVal U k (k + 1) k = U k := by simp [chordVal]
    linarith
  · have hkeq : k = n := by omega
    subst k
    have hmem : (n - 1, n) ∈ chordPairs n n :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    have hle := Finset.le_sup' (fun ab : ℕ × ℕ ↦ chordVal U ab.1 ab.2 n) hmem
    have hval : chordVal U (n - 1) n n = U n := by
      have hsub : n - (n - 1) = 1 := by omega
      simp [chordVal, hsub]
    linarith

private lemma chordVal_le_upperConcaveHull (U : ℕ → ℝ) {n a b k : ℕ} (hb : b ≤ n)
    (hak : a ≤ k) (hkb : k ≤ b) (hab : a < b) :
    chordVal U a b k ≤ upperConcaveHull U n k := by
  have hn : 0 < n := by omega
  have hk : k ≤ n := hkb.trans hb
  rw [upperConcaveHull_of_le hn hk]
  have hmem : (a, b) ∈ chordPairs n k :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ⟨hak, hkb, hab⟩⟩
  exact Finset.le_sup' (fun ab : ℕ × ℕ ↦ chordVal U ab.1 ab.2 k) hmem

private lemma upperConcaveHull_zero (U : ℕ → ℝ) (n : ℕ) :
    upperConcaveHull U n 0 = U 0 := by
  by_cases hn : 0 < n
  · have h0 := le_upperConcaveHull U hn (Nat.zero_le n)
    rw [upperConcaveHull_of_le hn (Nat.zero_le n)] at h0 ⊢
    refine le_antisymm ?_ h0
    refine Finset.sup'_le _ _ fun ab hab ↦ ?_
    have hcond := (Finset.mem_filter.mp hab).2
    have ha0 : ab.1 = 0 := by omega
    have hb0 : (0 : ℝ) < ((ab.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp [chordVal, ha0, mul_div_cancel_left₀ _ hb0.ne']
  · exact upperConcaveHull_of_not_pos hn

private lemma upperConcaveHull_self (U : ℕ → ℝ) (n : ℕ) :
    upperConcaveHull U n n = U n := by
  by_cases hn : 0 < n
  · have hn' := le_upperConcaveHull U hn le_rfl
    rw [upperConcaveHull_of_le hn le_rfl] at hn' ⊢
    refine le_antisymm ?_ hn'
    refine Finset.sup'_le _ _ fun ab hab ↦ ?_
    have hcond := (Finset.mem_filter.mp hab).2
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
    have hbn : ab.2 = n := by
      have hlt := Finset.mem_range.mp hmem.2
      omega
    have hpos : (0 : ℝ) < ((n - ab.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp [chordVal, hbn, mul_div_cancel_left₀ _ hpos.ne']
  · exact upperConcaveHull_of_not_pos hn

/-- If `D` is discrete concave on `{0, ..., n}` and majorizes `U` pointwise on `{0, ..., n}`,
then the discrete upper concave hull `upperConcaveHull U n k` is at most `D k` for all `k ≤ n`. -/
theorem upperConcaveHull_le_of_concave {U D : ℕ → ℝ} {n : ℕ}
    (hUD : ∀ k ≤ n, U k ≤ D k)
    (hD : ∀ i, i + 1 < n → D (i + 2) - D (i + 1) ≤ D (i + 1) - D i)
    {k : ℕ} (hk : k ≤ n) :
    upperConcaveHull U n k ≤ D k := by
  by_cases hn : 0 < n
  · rw [upperConcaveHull_of_le hn hk]
    refine Finset.sup'_le _ _ fun ab hab ↦ ?_
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
    have hcond := (Finset.mem_filter.mp hab).2
    have ha_le : ab.1 ≤ n := by have := Finset.mem_range.mp hmem.1; omega
    have hb_le : ab.2 ≤ n := by have := Finset.mem_range.mp hmem.2; omega
    obtain ⟨hak, hkb, hab_lt⟩ := hcond
    have hslope : ∀ j, j < n → ∀ m, j ≤ m → m < n →
        D (m + 1) - D m ≤ D (j + 1) - D j := by
      intro j hj m hjm hm
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjm
      subst hd
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := hD (j + d) (by omega)
        have h2 := ih (by omega) (by omega)
        have hnorm : j + (d + 1) = j + d + 1 := by omega
        rw [hnorm]
        linarith
    by_cases hkn : k < n
    · have hleft : ((k - ab.1 : ℕ) : ℝ) * (D (k + 1) - D k) ≤ D k - D ab.1 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hak
        have hstep : ∀ d : ℕ, ab.1 + d ≤ k →
            ((d : ℕ) : ℝ) * (D (k + 1) - D k) ≤ D (ab.1 + d) - D ab.1 := by
          intro d hdk
          induction d with
          | zero => simp
          | succ d ih =>
            have h1 := ih (by omega)
            have h2 := hslope (ab.1 + d) (by omega) k (by omega) hkn
            have hnorm : ab.1 + (d + 1) = ab.1 + d + 1 := by omega
            rw [hnorm, Nat.cast_add, Nat.cast_one]
            nlinarith
        have hres := hstep d (by omega)
        have hsub : k - ab.1 = d := by omega
        rw [hsub]
        exact hres.trans_eq (by rw [← hd])
      have hright : D ab.2 - D k ≤ ((ab.2 - k : ℕ) : ℝ) * (D (k + 1) - D k) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkb
        have hstep : ∀ d : ℕ, k + d ≤ ab.2 →
            D (k + d) - D k ≤ ((d : ℕ) : ℝ) * (D (k + 1) - D k) := by
          intro d hdb
          induction d with
          | zero => simp
          | succ d ih =>
            have h1 := ih (by omega)
            have h2 := hslope k hkn (k + d) (by omega) (by omega)
            have hnorm : k + (d + 1) = k + d + 1 := by omega
            rw [hnorm, Nat.cast_add, Nat.cast_one]
            nlinarith
        have hres := hstep d (by omega)
        have hsub : ab.2 - k = d := by omega
        rw [hsub]
        exact (by rw [← hd] : D ab.2 - D k = D (k + d) - D k).trans_le hres
      have hden : (0 : ℝ) < ((ab.2 - ab.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [chordVal, div_le_iff₀ hden]
      have hba : ((ab.2 - ab.1 : ℕ) : ℝ) = ((ab.2 - k : ℕ) : ℝ) + ((k - ab.1 : ℕ) : ℝ) := by
        have : ab.2 - ab.1 = (ab.2 - k) + (k - ab.1) := by omega
        rw [this, Nat.cast_add]
      have hUa : U ab.1 ≤ D ab.1 := hUD ab.1 ha_le
      have hUb : U ab.2 ≤ D ab.2 := hUD ab.2 hb_le
      have h0_1 : (0 : ℝ) ≤ ((ab.2 - k : ℕ) : ℝ) := Nat.cast_nonneg _
      have h0_2 : (0 : ℝ) ≤ ((k - ab.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hUa_mul : ((ab.2 - k : ℕ) : ℝ) * U ab.1 ≤ ((ab.2 - k : ℕ) : ℝ) * D ab.1 :=
        mul_le_mul_of_nonneg_left hUa h0_1
      have hUb_mul : ((k - ab.1 : ℕ) : ℝ) * U ab.2 ≤ ((k - ab.1 : ℕ) : ℝ) * D ab.2 :=
        mul_le_mul_of_nonneg_left hUb h0_2
      have hleft_mul := mul_le_mul_of_nonneg_left hleft h0_1
      have hright_mul := mul_le_mul_of_nonneg_left hright h0_2
      have hcomm_prod :
          ((ab.2 - k : ℕ) : ℝ) * (((k - ab.1 : ℕ) : ℝ) * (D (k + 1) - D k)) =
            ((k - ab.1 : ℕ) : ℝ) * (((ab.2 - k : ℕ) : ℝ) * (D (k + 1) - D k)) := by ring
      have hDk_mul : D k * ((ab.2 - ab.1 : ℕ) : ℝ) =
          ((ab.2 - k : ℕ) : ℝ) * D k + ((k - ab.1 : ℕ) : ℝ) * D k := by
        rw [hba]; ring
      linarith
    · have hkeq : k = n := by omega
      have hbe : ab.2 = n := by omega
      have hden : (0 : ℝ) < ((n - ab.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [chordVal, hkeq, hbe, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
      rw [mul_div_cancel_left₀ _ hden.ne']
      exact hUD n le_rfl
  · rw [upperConcaveHull_of_not_pos hn]
    exact hUD k hk

private lemma chordVal_midpoint {U : ℕ → ℝ} {a b k : ℕ} (hak : a ≤ k - 1) (hkb : k + 1 ≤ b)
    (hk1 : 1 ≤ k) :
    chordVal U a b (k - 1) + chordVal U a b (k + 1) = 2 * chordVal U a b k := by
  unfold chordVal
  have c1 : ((b - (k - 1) : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) + 1 := by
    have : b - (k - 1) = (b - k) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)]
  have c2 : (((k - 1) - a : ℕ) : ℝ) = (k : ℝ) - 1 - (a : ℝ) := by
    rw [Nat.cast_sub hak, Nat.cast_sub hk1, Nat.cast_one]
  have c3 : ((b - (k + 1) : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub hkb, Nat.cast_add, Nat.cast_one]; ring
  have c4 : (((k + 1) - a : ℕ) : ℝ) = (k : ℝ) + 1 - (a : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have c5 : ((b - k : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have c6 : ((k - a : ℕ) : ℝ) = (k : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
  rw [c1, c2, c3, c4, c5, c6]
  ring

private lemma chordVal_affine_real (U : ℕ → ℝ) (a b : ℕ) :
    let L : ℝ → ℝ := fun x ↦ (((b : ℝ) - x) * U a + (x - (a : ℝ)) * U b) / ((b : ℝ) - (a : ℝ))
    ∀ m : ℕ, a ≤ m → m ≤ b → chordVal U a b m = L m := by
  intro L m ham hmb
  dsimp [L, chordVal]
  rw [Nat.cast_sub hmb, Nat.cast_sub ham, Nat.cast_sub (ham.trans hmb)]

private lemma chordVal_sum_le_two_hull_of_mem_k (U : ℕ → ℝ) {n k a₁ b₁ a₂ b₂ : ℕ}
    (hk1 : 1 ≤ k) (_hkn : k + 1 ≤ n)
    (hb₁ : b₁ ≤ n) (ha₁k : a₁ ≤ k - 1) (hkb₁ : k ≤ b₁) (hab₁ : a₁ < b₁)
    (hb₂ : b₂ ≤ n) (ha₂k : a₂ ≤ k) (hkb₂ : k + 1 ≤ b₂) (hab₂ : a₂ < b₂) :
    chordVal U a₁ b₁ (k - 1) + chordVal U a₂ b₂ (k + 1) ≤ 2 * upperConcaveHull U n k := by
  let L1 : ℝ → ℝ := fun x ↦
    (((b₁ : ℝ) - x) * U a₁ + (x - (a₁ : ℝ)) * U b₁) / ((b₁ : ℝ) - (a₁ : ℝ))
  let L2 : ℝ → ℝ := fun x ↦
    (((b₂ : ℝ) - x) * U a₂ + (x - (a₂ : ℝ)) * U b₂) / ((b₂ : ℝ) - (a₂ : ℝ))
  let L12 : ℝ → ℝ := fun x ↦
    (((b₂ : ℝ) - x) * U a₁ + (x - (a₁ : ℝ)) * U b₂) / ((b₂ : ℝ) - (a₁ : ℝ))
  have hk_cast1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  have hk_cast2 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  have ha₁_lt_b₁ : (a₁ : ℝ) < (b₁ : ℝ) := Nat.cast_lt.mpr hab₁
  have ha₂_lt_b₂ : (a₂ : ℝ) < (b₂ : ℝ) := Nat.cast_lt.mpr hab₂
  have ha₁_lt_b₂ : (a₁ : ℝ) < (b₂ : ℝ) := Nat.cast_lt.mpr (by omega)
  have hL1_km1 : chordVal U a₁ b₁ (k - 1) = L1 ((k : ℝ) - 1) := by
    rw [chordVal_affine_real U a₁ b₁ (k - 1) ha₁k (by omega), hk_cast1]
  have hL1_k : chordVal U a₁ b₁ k = L1 (k : ℝ) :=
    chordVal_affine_real U a₁ b₁ k (by omega) hkb₁
  have hL2_kp1 : chordVal U a₂ b₂ (k + 1) = L2 ((k : ℝ) + 1) := by
    rw [chordVal_affine_real U a₂ b₂ (k + 1) (by omega) hkb₂, hk_cast2]
  have hL2_k : chordVal U a₂ b₂ k = L2 (k : ℝ) :=
    chordVal_affine_real U a₂ b₂ k ha₂k (by omega)
  have hL1_mid : L1 ((k : ℝ) - 1) + L1 ((k : ℝ) + 1) = 2 * L1 (k : ℝ) := by
    dsimp [L1]; field_simp [sub_ne_zero.mpr ha₁_lt_b₁.ne']; ring
  have hL2_mid : L2 ((k : ℝ) - 1) + L2 ((k : ℝ) + 1) = 2 * L2 (k : ℝ) := by
    dsimp [L2]; field_simp [sub_ne_zero.mpr ha₂_lt_b₂.ne']; ring
  have hk1_le : L1 (k : ℝ) ≤ upperConcaveHull U n k :=
    hL1_k ▸ chordVal_le_upperConcaveHull U hb₁ (by omega) hkb₁ hab₁
  have hk2_le : L2 (k : ℝ) ≤ upperConcaveHull U n k :=
    hL2_k ▸ chordVal_le_upperConcaveHull U hb₂ ha₂k (by omega) hab₂
  rw [hL1_km1, hL2_kp1]
  rcases le_total (L2 ((k : ℝ) + 1)) (L1 ((k : ℝ) + 1)) with hR | hR
  · linarith
  · rcases le_total (L1 ((k : ℝ) - 1)) (L2 ((k : ℝ) - 1)) with hL | hL
    · linarith
    · have ha₁_le_km1 : (a₁ : ℝ) ≤ (k : ℝ) - 1 := by
        rw [← hk_cast1]; exact Nat.cast_le.mpr ha₁k
      have hkp1_le_b₂ : (k : ℝ) + 1 ≤ (b₂ : ℝ) := by
        rw [← hk_cast2]; exact Nat.cast_le.mpr hkb₂
      have hdiff_anti : ∀ x y : ℝ, x ≤ y → L1 y - L2 y ≤ L1 x - L2 x := by
        intro x y hxy
        have hlin : ∀ z : ℝ, L1 z - L2 z =
            ((L1 ((k : ℝ) - 1) - L2 ((k : ℝ) - 1)) * (((k : ℝ) + 1) - z) +
             (L1 ((k : ℝ) + 1) - L2 ((k : ℝ) + 1)) * (z - ((k : ℝ) - 1))) / 2 := by
          intro z
          dsimp [L1, L2]
          field_simp [sub_ne_zero.mpr ha₁_lt_b₁.ne', sub_ne_zero.mpr ha₂_lt_b₂.ne']
          ring
        rw [hlin x, hlin y]
        have hslope_le : L1 ((k : ℝ) + 1) - L2 ((k : ℝ) + 1) ≤
            L1 ((k : ℝ) - 1) - L2 ((k : ℝ) - 1) := by linarith
        nlinarith
      have hL2_le_L1_a1 : L2 (a₁ : ℝ) ≤ L1 (a₁ : ℝ) := by
        have := hdiff_anti (a₁ : ℝ) ((k : ℝ) - 1) ha₁_le_km1; linarith
      have hL1_le_L2_b2 : L1 (b₂ : ℝ) ≤ L2 (b₂ : ℝ) := by
        have := hdiff_anti ((k : ℝ) + 1) (b₂ : ℝ) hkp1_le_b₂; linarith
      have hL1_le_L12 : L1 ((k : ℝ) - 1) ≤ L12 ((k : ℝ) - 1) := by
        have h1id : L1 ((k : ℝ) - 1) =
            ((((b₂ : ℝ) - ((k : ℝ) - 1)) * L1 (a₁ : ℝ) +
              (((k : ℝ) - 1) - (a₁ : ℝ)) * L1 (b₂ : ℝ)) / ((b₂ : ℝ) - (a₁ : ℝ))) := by
          dsimp [L1]
          field_simp [sub_ne_zero.mpr ha₁_lt_b₁.ne', sub_ne_zero.mpr ha₁_lt_b₂.ne']
          ring
        have h12id : L12 ((k : ℝ) - 1) =
            ((((b₂ : ℝ) - ((k : ℝ) - 1)) * L1 (a₁ : ℝ) +
              (((k : ℝ) - 1) - (a₁ : ℝ)) * L2 (b₂ : ℝ)) / ((b₂ : ℝ) - (a₁ : ℝ))) := by
          dsimp [L12, L1, L2]
          field_simp [sub_ne_zero.mpr ha₁_lt_b₁.ne', sub_ne_zero.mpr ha₂_lt_b₂.ne',
            sub_ne_zero.mpr ha₁_lt_b₂.ne']
          ring
        have hnonneg1 : (0 : ℝ) ≤ ((k : ℝ) - 1) - (a₁ : ℝ) := sub_nonneg.mpr ha₁_le_km1
        rw [h1id, h12id]
        exact div_le_div_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left hL1_le_L2_b2 hnonneg1) _)
          (sub_nonneg.mpr ha₁_lt_b₂.le)
      have hL2_le_L12 : L2 ((k : ℝ) + 1) ≤ L12 ((k : ℝ) + 1) := by
        have h2id : L2 ((k : ℝ) + 1) =
            ((((b₂ : ℝ) - ((k : ℝ) + 1)) * L2 (a₁ : ℝ) +
              (((k : ℝ) + 1) - (a₁ : ℝ)) * L2 (b₂ : ℝ)) / ((b₂ : ℝ) - (a₁ : ℝ))) := by
          dsimp [L2]
          field_simp [sub_ne_zero.mpr ha₂_lt_b₂.ne', sub_ne_zero.mpr ha₁_lt_b₂.ne']
          ring
        have h12id : L12 ((k : ℝ) + 1) =
            ((((b₂ : ℝ) - ((k : ℝ) + 1)) * L1 (a₁ : ℝ) +
              (((k : ℝ) + 1) - (a₁ : ℝ)) * L2 (b₂ : ℝ)) / ((b₂ : ℝ) - (a₁ : ℝ))) := by
          dsimp [L12, L1, L2]
          field_simp [sub_ne_zero.mpr ha₁_lt_b₁.ne', sub_ne_zero.mpr ha₂_lt_b₂.ne',
            sub_ne_zero.mpr ha₁_lt_b₂.ne']
          ring
        have hnonneg2 : (0 : ℝ) ≤ (b₂ : ℝ) - ((k : ℝ) + 1) := sub_nonneg.mpr hkp1_le_b₂
        rw [h2id, h12id]
        exact div_le_div_of_nonneg_right
          (add_le_add_left (mul_le_mul_of_nonneg_left hL2_le_L1_a1 hnonneg2) _)
          (sub_nonneg.mpr ha₁_lt_b₂.le)
      have hm12 := chordVal_midpoint (U := U) ha₁k hkb₂ hk1
      have hk12 := chordVal_le_upperConcaveHull U (a := a₁) (b := b₂) (k := k)
        hb₂ (by omega) (by omega) (by omega)
      have hL12_km1 : chordVal U a₁ b₂ (k - 1) = L12 ((k : ℝ) - 1) := by
        rw [chordVal_affine_real U a₁ b₂ (k - 1) ha₁k (by omega), hk_cast1]
      have hL12_kp1 : chordVal U a₁ b₂ (k + 1) = L12 ((k : ℝ) + 1) := by
        rw [chordVal_affine_real U a₁ b₂ (k + 1) (by omega) hkb₂, hk_cast2]
      rw [hL12_km1, hL12_kp1] at hm12
      linarith

private lemma chordVal_sum_le_two_hull (U : ℕ → ℝ) {n k a₁ b₁ a₂ b₂ : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hb₁ : b₁ ≤ n) (ha₁k : a₁ ≤ k - 1) (hkb₁ : k - 1 ≤ b₁) (hab₁ : a₁ < b₁)
    (hb₂ : b₂ ≤ n) (ha₂k : a₂ ≤ k + 1) (hkb₂ : k + 1 ≤ b₂) (hab₂ : a₂ < b₂) :
    chordVal U a₁ b₁ (k - 1) + chordVal U a₂ b₂ (k + 1) ≤ 2 * upperConcaveHull U n k := by
  let a₁' : ℕ := if b₁ = k - 1 then k - 1 else a₁
  let b₁' : ℕ := if b₁ = k - 1 then k else b₁
  let a₂' : ℕ := if a₂ = k + 1 then k else a₂
  let b₂' : ℕ := if a₂ = k + 1 then k + 1 else b₂
  have h1eq : chordVal U a₁ b₁ (k - 1) = chordVal U a₁' b₁' (k - 1) := by
    dsimp [a₁', b₁']
    split_ifs with hb
    · subst hb
      have h2 : ((k - (k - 1) : ℕ) : ℝ) = 1 := by
        have : k - (k - 1) = 1 := by omega
        rw [this, Nat.cast_one]
      have hpos : (0 : ℝ) < (((k - 1) - a₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp [chordVal, h2, mul_div_cancel_left₀ _ hpos.ne']
    · rfl
  have h2eq : chordVal U a₂ b₂ (k + 1) = chordVal U a₂' b₂' (k + 1) := by
    dsimp [a₂', b₂']
    split_ifs with ha
    · subst ha
      have hpos : (0 : ℝ) < ((b₂ - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp [chordVal, mul_div_cancel_left₀ _ hpos.ne']
    · rfl
  rw [h1eq, h2eq]
  exact chordVal_sum_le_two_hull_of_mem_k U hk1 hkn
    (by dsimp [b₁']; split_ifs <;> omega)
    (by dsimp [a₁']; split_ifs <;> omega)
    (by dsimp [b₁']; split_ifs <;> omega)
    (by dsimp [a₁', b₁']; split_ifs <;> omega)
    (by dsimp [b₂']; split_ifs <;> omega)
    (by dsimp [a₂']; split_ifs <;> omega)
    (by dsimp [b₂']; split_ifs <;> omega)
    (by dsimp [a₂', b₂']; split_ifs <;> omega)

private lemma upperConcaveHull_concave (U : ℕ → ℝ) {n i : ℕ} (hi : i + 1 < n) :
    upperConcaveHull U n (i + 2) - upperConcaveHull U n (i + 1) ≤
      upperConcaveHull U n (i + 1) - upperConcaveHull U n i := by
  have hn : 0 < n := by omega
  have hi0 : i ≤ n := by omega
  have hi1 : i + 1 ≤ n := by omega
  have hi2 : i + 2 ≤ n := by omega
  rw [upperConcaveHull_of_le hn hi2, upperConcaveHull_of_le hn hi1, upperConcaveHull_of_le hn hi0]
  obtain ⟨ab1, hab1, hmax1⟩ := Finset.exists_mem_eq_sup' (chordPairs_nonempty hn hi0)
    (fun ab ↦ chordVal U ab.1 ab.2 i)
  obtain ⟨ab2, hab2, hmax2⟩ := Finset.exists_mem_eq_sup' (chordPairs_nonempty hn hi2)
    (fun ab ↦ chordVal U ab.1 ab.2 (i + 2))
  have hmem1 := Finset.mem_product.mp (Finset.mem_filter.mp hab1).1
  have hcond1 := (Finset.mem_filter.mp hab1).2
  have hmem2 := Finset.mem_product.mp (Finset.mem_filter.mp hab2).1
  have hcond2 := (Finset.mem_filter.mp hab2).2
  have hb1 : ab1.2 ≤ n := by have := Finset.mem_range.mp hmem1.2; omega
  have hb2 : ab2.2 ≤ n := by have := Finset.mem_range.mp hmem2.2; omega
  have hsum := chordVal_sum_le_two_hull U (k := i + 1) (by omega) hi2
    hb1 (by omega) (by omega) hcond1.2.2
    hb2 (by omega) (by omega) hcond2.2.2
  rw [upperConcaveHull_of_le hn hi1] at hsum
  have heq1 : chordVal U ab1.1 ab1.2 (i + 1 - 1) = chordVal U ab1.1 ab1.2 i := by
    have : i + 1 - 1 = i := by omega
    rw [this]
  have heq2 : chordVal U ab2.1 ab2.2 (i + 1 + 1) = chordVal U ab2.1 ab2.2 (i + 2) := rfl
  linarith

/-- Discrete upper concave hull of `k ↦ max (prefixSum k p) (prefixSum k q)`. -/
def supCum {n : ℕ} (p q : SortedProbDist n) (k : ℕ) : ℝ :=
  upperConcaveHull (fun m ↦ max (prefixSum m (p : Fin n → ℝ)) (prefixSum m (q : Fin n → ℝ))) n k

/-- Least upper bound (join) $\mathbf{p} \vee \mathbf{q}$ in the majorization lattice,
defined via the discrete least concave majorant of
$k \mapsto \max\left\{\sum_{i=0}^{k-1} p_i, \sum_{i=0}^{k-1} q_i\right\}$. -/
def sup {n : ℕ} (p q : SortedProbDist n) : SortedProbDist n where
  toFun i := supCum p q (i.val + 1) - supCum p q i.val
  nonneg i := by
    have hn : 0 < n := Fin.pos i
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let U : ℕ → ℝ := fun k ↦
      max (prefixSum k (p : Fin (m + 1) → ℝ)) (prefixSum k (q : Fin (m + 1) → ℝ))
    have hanti : Antitone (fun j : Fin (m + 1) ↦ supCum p q (j.val + 1) - supCum p q j.val) := by
      refine antitone_iff_forall_lt.mpr fun a b hab ↦ ?_
      have hstep : ∀ d : ℕ, a.val + d < m + 1 →
          supCum p q (a.val + d + 1) - supCum p q (a.val + d) ≤
            supCum p q (a.val + 1) - supCum p q a.val := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have h1 : upperConcaveHull U (m + 1) (a.val + d + 2) -
              upperConcaveHull U (m + 1) (a.val + d + 1) ≤
              upperConcaveHull U (m + 1) (a.val + d + 1) -
              upperConcaveHull U (m + 1) (a.val + d) :=
            upperConcaveHull_concave U (i := a.val + d) (by omega)
          have h2 := ih (by omega)
          have hnorm : a.val + (d + 1) = a.val + d + 1 := by omega
          rw [hnorm]
          change upperConcaveHull U (m + 1) (a.val + d + 2) -
            upperConcaveHull U (m + 1) (a.val + d + 1) ≤
            upperConcaveHull U (m + 1) (a.val + 1) - upperConcaveHull U (m + 1) a.val
          change upperConcaveHull U (m + 1) (a.val + d + 1) -
            upperConcaveHull U (m + 1) (a.val + d) ≤
            upperConcaveHull U (m + 1) (a.val + 1) - upperConcaveHull U (m + 1) a.val at h2
          linarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
      have h3 := hstep (d + 1) (by omega)
      have hb0 : b.val = a.val + (d + 1) := by omega
      have hb1 : b.val + 1 = a.val + (d + 1) + 1 := by omega
      rw [hb1, hb0]
      exact h3
    have hlast : 0 ≤ supCum p q (m + 1) - supCum p q m := by
      unfold supCum
      rw [upperConcaveHull_self]
      have htop : max (prefixSum (m + 1) (p : Fin (m + 1) → ℝ))
          (prefixSum (m + 1) (q : Fin (m + 1) → ℝ)) = 1 := by
        simp [prefixSum_of_le le_rfl, p.sum_eq_one, q.sum_eq_one]
      rw [htop]
      have hle1 : upperConcaveHull U (m + 1) m ≤ 1 := by
        refine upperConcaveHull_le_of_concave (D := fun _ ↦ 1) (fun k _ ↦ ?_) (fun _ _ ↦ by simp)
          (Nat.le_succ m)
        exact max_le
          ((monotone_prefixSum p.nonneg (le_max_left k (m + 1))).trans_eq
            ((prefixSum_of_le (le_max_right k (m + 1)) _).trans p.sum_eq_one))
          ((monotone_prefixSum q.nonneg (le_max_left k (m + 1))).trans_eq
            ((prefixSum_of_le (le_max_right k (m + 1)) _).trans q.sum_eq_one))
      linarith
    exact hlast.trans (hanti (Fin.le_last i))
  sum_eq_one := by
    have hteles : ∀ k : ℕ, k ≤ n →
        prefixSum k (fun i : Fin n ↦ supCum p q (i.val + 1) - supCum p q i.val) = supCum p q k := by
      intro k hk
      induction k with
      | zero => simp [supCum, upperConcaveHull_zero]
      | succ k ih => rw [prefixSum_succ hk, ih (Nat.le_of_succ_le hk)]; ring
    rw [← prefixSum_of_le le_rfl, hteles n le_rfl]
    unfold supCum
    rw [upperConcaveHull_self]
    simp [prefixSum_of_le le_rfl, p.sum_eq_one, q.sum_eq_one]
  antitone := by
    refine antitone_iff_forall_lt.mpr fun a b hab ↦ ?_
    let U : ℕ → ℝ := fun k ↦
      max (prefixSum k (p : Fin n → ℝ)) (prefixSum k (q : Fin n → ℝ))
    have hstep : ∀ d : ℕ, a.val + d < n →
        supCum p q (a.val + d + 1) - supCum p q (a.val + d) ≤
          supCum p q (a.val + 1) - supCum p q a.val := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 : upperConcaveHull U n (a.val + d + 2) -
            upperConcaveHull U n (a.val + d + 1) ≤
            upperConcaveHull U n (a.val + d + 1) -
            upperConcaveHull U n (a.val + d) :=
          upperConcaveHull_concave U (i := a.val + d) (by omega)
        have h2 := ih (by omega)
        have hnorm : a.val + (d + 1) = a.val + d + 1 := by omega
        rw [hnorm]
        change upperConcaveHull U n (a.val + d + 2) -
          upperConcaveHull U n (a.val + d + 1) ≤
          upperConcaveHull U n (a.val + 1) - upperConcaveHull U n a.val
        change upperConcaveHull U n (a.val + d + 1) -
          upperConcaveHull U n (a.val + d) ≤
          upperConcaveHull U n (a.val + 1) - upperConcaveHull U n a.val at h2
        linarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have h3 := hstep (d + 1) (by omega)
    have hb0 : b.val = a.val + (d + 1) := by omega
    have hb1 : b.val + 1 = a.val + (d + 1) + 1 := by omega
    rw [hb1, hb0]
    exact h3

instance instMax {n : ℕ} : Max (SortedProbDist n) where
  max := sup

lemma sup_apply {n : ℕ} (p q : SortedProbDist n) (i : Fin n) :
    (p ⊔ q) i = supCum p q (i.val + 1) - supCum p q i.val := rfl

/-- Exact prefix-sum formula for the majorization join $\mathbf{p} \vee \mathbf{q}$. -/
theorem prefixSum_sup_eq_upperConcaveHull {n : ℕ} (p q : SortedProbDist n) {k : ℕ} (hk : k ≤ n) :
    prefixSum k ((p ⊔ q : SortedProbDist n) : Fin n → ℝ) =
      upperConcaveHull
        (fun m ↦ max (prefixSum m (p : Fin n → ℝ)) (prefixSum m (q : Fin n → ℝ))) n k := by
  induction k with
  | zero => simp [upperConcaveHull_zero]
  | succ k ih =>
    rw [prefixSum_succ hk, ih (Nat.le_of_succ_le hk), sup_apply]
    dsimp only [Fin.val_mk, supCum]
    ring

/-- For every prefix length $k$, the sum of the $k$-prefix sums of $\mathbf{p}$ and $\mathbf{q}$
is bounded above by that of $\mathbf{p} \vee \mathbf{q}$ and $\mathbf{p} \wedge \mathbf{q}$. -/
theorem prefixSum_add_le_prefixSum_sup_add_inf {n : ℕ} (p q : SortedProbDist n) (k : ℕ) :
    prefixSum k (p : Fin n → ℝ) + prefixSum k (q : Fin n → ℝ) ≤
      prefixSum k ((p ⊔ q : SortedProbDist n) : Fin n → ℝ) +
        prefixSum k ((p ⊓ q : SortedProbDist n) : Fin n → ℝ) := by
  rcases le_or_gt k n with hkn | hkn
  · by_cases hn : 0 < n
    · rw [prefixSum_sup_eq_upperConcaveHull p q hkn, prefixSum_inf p q hkn]
      have hhull := le_upperConcaveHull
        (fun m ↦ max (prefixSum m (p : Fin n → ℝ)) (prefixSum m (q : Fin n → ℝ))) hn hkn
      have hmaxmin :
          prefixSum k (p : Fin n → ℝ) + prefixSum k (q : Fin n → ℝ) =
            max (prefixSum k (p : Fin n → ℝ)) (prefixSum k (q : Fin n → ℝ)) +
              min (prefixSum k (p : Fin n → ℝ)) (prefixSum k (q : Fin n → ℝ)) :=
        (max_add_min _ _).symm
      linarith
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  · rw [prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      p.sum_eq_one, q.sum_eq_one, (p ⊔ q).sum_eq_one, (p ⊓ q).sum_eq_one]

lemma le_sup_left {n : ℕ} (p q : SortedProbDist n) : p ≤ p ⊔ q := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · by_cases hn : 0 < n
    · rw [prefixSum_sup_eq_upperConcaveHull p q hkn]
      exact (le_max_left _ _).trans
        (le_upperConcaveHull
          (fun m ↦ max (prefixSum m (p : Fin n → ℝ)) (prefixSum m (q : Fin n → ℝ))) hn hkn)
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  · rw [prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      p.sum_eq_one, (p ⊔ q).sum_eq_one]

lemma le_sup_right {n : ℕ} (p q : SortedProbDist n) : q ≤ p ⊔ q := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · by_cases hn : 0 < n
    · rw [prefixSum_sup_eq_upperConcaveHull p q hkn]
      exact (le_max_right _ _).trans
        (le_upperConcaveHull
          (fun m ↦ max (prefixSum m (p : Fin n → ℝ)) (prefixSum m (q : Fin n → ℝ))) hn hkn)
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  · rw [prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      q.sum_eq_one, (p ⊔ q).sum_eq_one]

lemma sup_le {n : ℕ} {p q r : SortedProbDist n} (hpr : p ≤ r) (hqr : q ≤ r) : p ⊔ q ≤ r := by
  intro k
  rcases le_or_gt k n with hkn | hkn
  · rw [prefixSum_sup_eq_upperConcaveHull p q hkn]
    refine upperConcaveHull_le_of_concave (fun m _ ↦ max_le (hpr m) (hqr m)) (fun i hi ↦ ?_) hkn
    have hr_anti : r ⟨i + 1, hi⟩ ≤ r ⟨i, Nat.lt_of_succ_lt hi⟩ :=
      r.antitone (Fin.mk_le_mk.mpr (Nat.le_succ i))
    rw [prefixSum_succ hi, prefixSum_succ (Nat.lt_of_succ_lt hi)]
    linarith
  · rw [prefixSum_of_le (Nat.le_of_lt hkn), prefixSum_of_le (Nat.le_of_lt hkn),
      (p ⊔ q).sum_eq_one, r.sum_eq_one]

/-- Bapat–Cicalese–Vaccaro majorization lattice structure on `SortedProbDist n`. -/
instance instLattice {n : ℕ} : Lattice (SortedProbDist n) where
  sup := Max.max
  inf := Min.min
  le_sup_left := le_sup_left
  le_sup_right := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left := inf_le_left
  inf_le_right := inf_le_right
  le_inf _ _ _ := le_inf

end SortedProbDist
end InformationTheory
