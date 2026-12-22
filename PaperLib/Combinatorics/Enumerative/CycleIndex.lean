module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Pólya's Symmetric-Group Cycle Index Polynomials and Generating Series

This module develops Pólya's cycle index polynomials $Z(\mathfrak{S}_k; x_1, \dots, x_k)$ of the
symmetric groups over arbitrary commutative $\mathbb{Q}$-algebras (Stanley, *Enumerative
Combinatorics*, Vol. 2, Example 5.2.10), connecting partition centralizer weights, permutation
full cycle types, complete exponential Bell polynomials, formal exponential power series
substitution, and symmetric-polynomial power-sum and elementary specializations.

## Main declarations

- `Combinatorics.symmCycleIndex`, `Combinatorics.symmCycleIndex_def`,
  `Combinatorics.symmCycleIndex_zero`, `Combinatorics.symmCycleIndex_one`,
  `Combinatorics.symmCycleIndex_two`, `Combinatorics.symmCycleIndex_three`,
  `Combinatorics.symmCycleIndex_congr`, `Combinatorics.map_symmCycleIndex`,
  `Combinatorics.symmCycleIndex_pow_mul`, `Combinatorics.symmCycleIndex_const_one`: Pólya's
  symmetric-group cycle index polynomial, low-degree evaluations, active-variable congruence,
  homomorphism equivariance, weighted homogeneity, and all-ones normalization.
- `Combinatorics.symmCycleIndex_eq_sum_prod_Icc`, `Combinatorics.symmCycleIndex_mul_natCast`,
  `Combinatorics.symmCycleIndex_eq_sum_perm`,
  `Combinatorics.symmCycleIndex_eq_inv_factorial_mul_completeBellPoly`,
  `Combinatorics.completeBellPoly_eq_factorial_mul_symmCycleIndex`: multiplicity-product
  expansions, permutation-average formula, and bidirectional complete Bell polynomial bridge.
- `PowerSeries.symmCycleIndexSeries`, `PowerSeries.symmCycleIndexSeries_eq_subst_exp`,
  `PowerSeries.subst_exp_mk_eq_symmCycleIndexSeries`,
  `PowerSeries.coeff_subst_exp_mk_eq_sum_partition`: Pólya's exponential generating function
  identity and partition coefficient formula.
- `Combinatorics.symmCycleIndex_C_mul_psum`,
  `Combinatorics.symmCycleIndex_mul_natCast_C_mul_psum`, `Combinatorics.symmCycleIndex_psum`,
  `Combinatorics.symmCycleIndex_neg_one_pow_sub_one_mul_psum`,
  `PowerSeries.prod_subst_exp_mk_C_mul_X_pow`,
  `PowerSeries.coeff_prod_subst_exp_mk_C_mul_X_pow`,
  `Combinatorics.exists_symmCycleIndex_witness`: power-sum and elementary symmetric polynomial
  specializations, finite-variable exponential product identity, and rational separation witnesses.

## References

* Tewodros Amdeberhan, Michael Griffin, Ken Ono, *Some topological genera and Jacobi forms*,
  arXiv:2502.02432 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Pólya's symmetric-group cycle index polynomial and representations -/

namespace Combinatorics

section CycleIndex

private lemma partition_toFinset_subset_Icc {k : ℕ} (μ : k.Partition) :
    μ.parts.toFinset ⊆ Finset.Icc 1 k := by
  intro j hj
  rw [Multiset.mem_toFinset] at hj
  exact Finset.mem_Icc.mpr ⟨μ.parts_pos hj, Nat.Partition.le_of_mem_parts hj⟩

private lemma multiset_prod_map_pow_mul {S : Type*} [CommSemiring S] (m : Multiset ℕ)
    (r : S) (x : ℕ → S) :
    (m.map fun j ↦ r ^ j * x j).prod = r ^ m.sum * (m.map x).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.map_cons,
      Multiset.prod_cons, ih, pow_add]
    ring

private lemma multiset_prod_map_mul {S : Type*} [CommSemiring S] (m : Multiset ℕ)
    (f g : ℕ → S) :
    (m.map fun j ↦ f j * g j).prod = (m.map f).prod * (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, ih]
    ring

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Pólya's cycle index polynomial $Z(\mathfrak{S}_k; x_1, \dots, x_k)$ of the symmetric group of
degree $k$ evaluated at a $1$-indexed sequence `x : ℕ → R` over a commutative $\mathbb{Q}$-algebra
$R$:
$$Z(\mathfrak{S}_k; x) = \sum_{\mu \vdash k} \frac{1}{z_\mu} \prod_{p \in \mu} x_p.$$ -/
def symmCycleIndex (k : ℕ) (x : ℕ → R) : R :=
  ∑ μ : k.Partition, algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹) * (μ.parts.map x).prod

/-- Definitional unfolding of `Combinatorics.symmCycleIndex`. -/
theorem symmCycleIndex_def (k : ℕ) (x : ℕ → R) :
    symmCycleIndex k x =
      ∑ μ : k.Partition, algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹) * (μ.parts.map x).prod := rfl

/-- Base evaluation $Z(\mathfrak{S}_0; x) = 1$. -/
@[simp, grind =]
theorem symmCycleIndex_zero (x : ℕ → R) : symmCycleIndex 0 x = 1 := by
  rw [symmCycleIndex_def, Fintype.sum_unique]
  have hp : (default : (0 : ℕ).Partition).parts = 0 := Nat.Partition.partition_zero_parts _
  have hz : TauCeti.zPart (default : (0 : ℕ).Partition) = 1 := by
    rw [TauCeti.zPart_def, hp, Multiset.toFinset_zero, Finset.prod_empty]
  simp [hz]

/-- Degree-$1$ evaluation $Z(\mathfrak{S}_1; x) = x_1$. -/
@[simp, grind =]
theorem symmCycleIndex_one (x : ℕ → R) : symmCycleIndex 1 x = x 1 := by
  rw [symmCycleIndex_def, Fintype.sum_unique]
  have heq : (default : (1 : ℕ).Partition) = Nat.Partition.indiscrete 1 := Subsingleton.elim _ _
  rw [heq, TauCeti.zPart_indiscrete one_ne_zero, Nat.Partition.indiscrete_parts one_ne_zero]
  simp

/-- Active-variable congruence: $Z(\mathfrak{S}_k; x)$ depends only on $x_1, \dots, x_k$. -/
theorem symmCycleIndex_congr {k : ℕ} {x y : ℕ → R}
    (h : ∀ j, 1 ≤ j → j ≤ k → x j = y j) :
    symmCycleIndex k x = symmCycleIndex k y := by
  rw [symmCycleIndex_def, symmCycleIndex_def]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg _ (congrArg Multiset.prod ?_)
  exact Multiset.map_congr rfl fun j hj ↦ h j (μ.parts_pos hj) (Nat.Partition.le_of_mem_parts hj)

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`Combinatorics.symmCycleIndex`. -/
@[simp, grind =]
theorem map_symmCycleIndex {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (k : ℕ) (x : ℕ → R) :
    f (symmCycleIndex k x) = symmCycleIndex k (fun j ↦ f (x j)) := by
  rw [symmCycleIndex_def, symmCycleIndex_def, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, RingHom.map_rat_algebraMap, map_multiset_prod, Multiset.map_map]
  rfl

/-- Weighted homogeneity of Pólya's cycle index polynomial:
$Z(\mathfrak{S}_k; (r^j x_j)_{j \ge 1}) = r^k Z(\mathfrak{S}_k; x)$. -/
theorem symmCycleIndex_pow_mul (k : ℕ) (r : R) (x : ℕ → R) :
    symmCycleIndex k (fun j ↦ r ^ j * x j) = r ^ k * symmCycleIndex k x := by
  rw [symmCycleIndex_def, symmCycleIndex_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [multiset_prod_map_pow_mul, μ.parts_sum]
  ring

/-- Sign-weighted homogeneity: $Z(\mathfrak{S}_k; ((-1)^j x_j)_{j \ge 1}) = (-1)^k
Z(\mathfrak{S}_k; x)$. -/
theorem symmCycleIndex_neg_one_pow_mul (k : ℕ) (x : ℕ → R) :
    symmCycleIndex k (fun j ↦ (-1 : R) ^ j * x j) = (-1 : R) ^ k * symmCycleIndex k x :=
  symmCycleIndex_pow_mul k (-1) x

/-- All-ones normalization: $Z(\mathfrak{S}_k; 1, 1, \dots) = 1$ for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem symmCycleIndex_const_one (k : ℕ) : symmCycleIndex k (fun _ ↦ (1 : R)) = 1 := by
  rw [symmCycleIndex_def]
  have hprod : ∀ μ : k.Partition, (μ.parts.map fun _ : ℕ ↦ (1 : R)).prod = 1 := fun μ ↦
    Multiset.prod_eq_one fun r hr ↦ by obtain ⟨_, _, h⟩ := Multiset.mem_map.mp hr; exact h.symm
  simp_rw [hprod, mul_one, ← map_sum, TauCeti.sum_inv_zPart, map_one]

/-- Multiplicity-product expansion of Pólya's cycle index polynomial for all $k \in \mathbb{N}$:
$$Z(\mathfrak{S}_k; x) = \sum_{\mu \vdash k} \prod_{j=1}^{k}
  \frac{1}{m_j(\mu)!} \left(\frac{x_j}{j}\right)^{m_j(\mu)}.$$ -/
theorem symmCycleIndex_eq_sum_prod_Icc (k : ℕ) (x : ℕ → R) :
    symmCycleIndex k x =
      ∑ μ : k.Partition, ∏ j ∈ Finset.Icc 1 k,
        algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
          (algebraMap ℚ R ((j : ℚ)⁻¹) * x j) ^ TauCeti.partMultiplicity μ j := by
  rw [symmCycleIndex_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hsub := partition_toFinset_subset_Icc μ
  have hz : algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹) =
      ∏ j ∈ Finset.Icc 1 k,
        algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
          (algebraMap ℚ R ((j : ℚ)⁻¹)) ^ TauCeti.partMultiplicity μ j := by
    rw [TauCeti.zPart_eq_prod_of_subset μ hsub, Nat.cast_prod, ← Finset.prod_inv_distrib, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← TauCeti.partMultiplicity_eq_count, Nat.cast_mul, Nat.cast_pow, mul_inv, ← inv_pow,
      map_mul, map_pow, mul_comm]
  have hx : (μ.parts.map x).prod =
      ∏ j ∈ Finset.Icc 1 k, x j ^ TauCeti.partMultiplicity μ j := by
    rw [Finset.prod_multiset_map_count]
    simp only [TauCeti.partMultiplicity_eq_count]
    refine Finset.prod_subset hsub fun j _ hj ↦ ?_
    rw [Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp hj), pow_zero]
  rw [hz, hx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ← mul_pow]

/-- Scaled multiplicity-product expansion: evaluating at $x_j = j\, c_j$ cancels $1 / j$ and yields
$$Z\bigl(\mathfrak{S}_k; (j\, c_j)_{j \ge 1}\bigr) =
  \sum_{\mu \vdash k} \prod_{j=1}^{k} \frac{c_j^{m_j(\mu)}}{m_j(\mu)!}.$$ -/
theorem symmCycleIndex_mul_natCast (k : ℕ) (c : ℕ → R) :
    symmCycleIndex k (fun j ↦ (j : R) * c j) =
      ∑ μ : k.Partition, ∏ j ∈ Finset.Icc 1 k,
        algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
          (c j) ^ TauCeti.partMultiplicity μ j := by
  rw [symmCycleIndex_eq_sum_prod_Icc]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by
    have := (Finset.mem_Icc.mp hj).1; omega)).ne'
  have hjc : algebraMap ℚ R ((j : ℚ)⁻¹) * ((j : R) * c j) = c j := by
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ R) j, ← map_mul, inv_mul_cancel₀ hj0, map_one,
      one_mul]
  rw [hjc]

/-- Permutation-average representation of Pólya's cycle index polynomial over $\mathfrak{S}_k$:
$$Z(\mathfrak{S}_k; x) =
  \frac{1}{k!} \sum_{\sigma \in \mathfrak{S}_k} \prod_{p \in \rho(\sigma)} x_p.$$ -/
theorem symmCycleIndex_eq_sum_perm (k : ℕ) (x : ℕ → R) :
    symmCycleIndex k x =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin k), (σ.fullCycleType.map x).prod := by
  let p : Equiv.Perm (Fin k) → k.Partition :=
    fun σ ↦ Equiv.cast (congrArg Nat.Partition (Fintype.card_fin k)) σ.partition
  have hp_parts : ∀ σ : Equiv.Perm (Fin k), (p σ).parts = σ.partition.parts :=
    fun σ ↦ TauCeti.parts_equivCast (Fintype.card_fin k) σ.partition
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum,
    symmCycleIndex_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hfib_eq : ∀ σ ∈ Finset.univ.filter (fun σ ↦ p σ = μ),
      (σ.fullCycleType.map x).prod = (μ.parts.map x).prod := by
    intro σ hσ
    rw [Equiv.Perm.fullCycleType_def, ← hp_parts σ, (Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ p σ = μ)).card =
      Nat.card {σ : Equiv.Perm (Fin k) // σ.partition.parts = μ.parts} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ σ), Nat.Partition.ext_iff, hp_parts]
  have hmul_q : ((Nat.card {σ : Equiv.Perm (Fin k) // σ.partition.parts = μ.parts} : ℚ)) *
      (TauCeti.zPart μ : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast TauCeti.card_partition_parts_mul_zPart_fin k μ
  have hz0 : (TauCeti.zPart μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos μ).ne'
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hcard, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  field_simp
  linarith

/-- Bridge from Pólya's cycle index polynomial to the complete exponential Bell polynomial:
$$Z(\mathfrak{S}_k; x) = \frac{1}{k!}\, B_k\bigl(((j - 1)!\, x_j)_{j \ge 1}\bigr).$$ -/
theorem symmCycleIndex_eq_inv_factorial_mul_completeBellPoly (k : ℕ) (x : ℕ → R) :
    symmCycleIndex k x =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        completeBellPoly k (fun j ↦ algebraMap ℚ R (((j - 1).factorial : ℚ)) * x j) := by
  cases k with
  | zero => simp
  | succ m =>
    let n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    rw [symmCycleIndex_eq_sum_prod_Icc n x,
      completeBellPoly_eq_sum_piAntidiag hn
        (fun j ↦ algebraMap ℚ R (((j - 1).factorial : ℚ)) * x j),
      Finset.mul_sum]
    refine Finset.sum_bij (fun μ _ i ↦ TauCeti.partMultiplicity μ i.val) ?_ ?_ ?_ ?_
    · intro μ _
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        TauCeti.partMultiplicity_eq_count]
      refine ⟨fun i ↦ Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans μ.card_parts_le), ?_⟩
      rw [Finset.sum_coe_sort (Finset.Icc 1 n) (fun j ↦ j * μ.parts.count j)]
      calc
        ∑ j ∈ Finset.Icc 1 n, j * μ.parts.count j
          = ∑ j ∈ Finset.Icc 1 n, μ.parts.count j • j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
        _ = μ.parts.sum :=
            (Finset.sum_multiset_count_of_subset μ.parts _ (partition_toFinset_subset_Icc μ)).symm
        _ = n := μ.parts_sum
    · intro μ₁ _ μ₂ _ heq
      ext1; rw [Multiset.ext]; intro j
      by_cases hj : j ∈ Finset.Icc 1 n
      · simpa [TauCeti.partMultiplicity_eq_count] using congrFun heq ⟨j, hj⟩
      · have hnot₁ : j ∉ μ₁.parts := fun h ↦
          hj (partition_toFinset_subset_Icc μ₁ (Multiset.mem_toFinset.mpr h))
        have hnot₂ : j ∉ μ₂.parts := fun h ↦
          hj (partition_toFinset_subset_Icc μ₂ (Multiset.mem_toFinset.mpr h))
        rw [Multiset.count_eq_zero_of_notMem hnot₁, Multiset.count_eq_zero_of_notMem hnot₂]
    · intro l hl
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hl
      let M : Multiset ℕ := ∑ i : Finset.Icc 1 n, Multiset.replicate (l i) i.val
      have hpos : ∀ {p : ℕ}, p ∈ M → 0 < p := by
        intro p hp
        rw [Multiset.mem_sum] at hp
        obtain ⟨i, _, hpi⟩ := hp
        rw [Multiset.eq_of_mem_replicate hpi]
        exact (Finset.mem_Icc.mp i.property).1
      have hsum : M.sum = n := by
        rw [Multiset.sum_sum]
        simpa [Multiset.sum_replicate, mul_comm] using hl.2
      refine ⟨⟨M, hpos, hsum⟩, Finset.mem_univ _, funext fun j ↦ ?_⟩
      simp only [TauCeti.partMultiplicity_eq_count, M, Multiset.count_sum',
        Multiset.count_replicate, ← Subtype.ext_iff]
      simp [eq_comm]
    · intro μ _
      rw [← Finset.prod_coe_sort (Finset.Icc 1 n) (fun j ↦
        algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
          (algebraMap ℚ R ((j : ℚ)⁻¹) * x j) ^ TauCeti.partMultiplicity μ j)]
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfac_cancel :
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
              algebraMap ℚ R
                ((n.factorial : ℚ) /
                  ∏ i : Finset.Icc 1 n, ((TauCeti.partMultiplicity μ i.val).factorial : ℚ)) =
            ∏ i : Finset.Icc 1 n,
              algebraMap ℚ R (((TauCeti.partMultiplicity μ i.val).factorial : ℚ)⁻¹) := by
        rw [← map_mul, div_eq_mul_inv, inv_mul_cancel_left₀ hn0, ← Finset.prod_inv_distrib,
          map_prod]
      rw [← mul_assoc, hfac_cancel, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi1 : i.val ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp i.property).1
      have hi_q : (i.val.factorial : ℚ)⁻¹ * ((i.val - 1).factorial : ℚ) = (i.val : ℚ)⁻¹ := by
        have hmul : (i.val : ℚ) * ((i.val - 1).factorial : ℚ) = (i.val.factorial : ℚ) := by
          exact_mod_cast Nat.mul_factorial_pred hi1
        have hi0 : (i.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi1
        have hpred0 : ((i.val - 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [← hmul]
        field_simp
      rw [← mul_assoc (algebraMap ℚ R ((i.val.factorial : ℚ)⁻¹)), ← map_mul, hi_q]

/-- Inverse bridge expressing the complete exponential Bell polynomial in terms of Pólya's cycle
index polynomial:
$$B_k(x) = k!\, Z\!\left(\mathfrak{S}_k; \left(\frac{x_j}{(j - 1)!}\right)_{j \ge 1}\right).$$ -/
theorem completeBellPoly_eq_factorial_mul_symmCycleIndex (k : ℕ) (x : ℕ → R) :
    completeBellPoly k x =
      (k.factorial : R) *
        symmCycleIndex k (fun j ↦ algebraMap ℚ R (((j - 1).factorial : ℚ)⁻¹) * x j) := by
  rw [symmCycleIndex_eq_inv_factorial_mul_completeBellPoly, ← mul_assoc]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkc : (k.factorial : R) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk0, map_one]
  rw [hkc, one_mul]
  refine completeBellPoly_congr fun j _ _ ↦ ?_
  have hj0 : ((j - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hj0, map_one, one_mul]

/-- Degree-$2$ evaluation $Z(\mathfrak{S}_2; x) = \frac{1}{2}(x_1^2 + x_2)$. -/
@[simp, grind =]
theorem symmCycleIndex_two (x : ℕ → R) :
    symmCycleIndex 2 x = algebraMap ℚ R (1 / 2) * (x 1 ^ 2 + x 2) := by
  rw [symmCycleIndex_eq_inv_factorial_mul_completeBellPoly, completeBellPoly_two]
  have h2 : ((Nat.factorial 2 : ℚ)⁻¹) = 1 / 2 := by norm_num [Nat.factorial]
  simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, map_one, one_mul, h2]
  ring

/-- Degree-$3$ evaluation $Z(\mathfrak{S}_3; x) = \frac{1}{6}(x_1^3 + 3 x_1 x_2 + 2 x_3)$. -/
@[simp, grind =]
theorem symmCycleIndex_three (x : ℕ → R) :
    symmCycleIndex 3 x = algebraMap ℚ R (1 / 6) * (x 1 ^ 3 + 3 * x 1 * x 2 + 2 * x 3) := by
  rw [symmCycleIndex_eq_inv_factorial_mul_completeBellPoly, completeBellPoly_three]
  have h6 : ((Nat.factorial 3 : ℚ)⁻¹) = 1 / 6 := by norm_num [Nat.factorial]
  have h2 : ((Nat.factorial (3 - 1) : ℚ)) = 2 := by norm_num [Nat.factorial]
  simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, map_one, one_mul, h6, h2, map_ofNat]
  ring

end CycleIndex

end Combinatorics

/-! ### Formal cycle index generating series and exponential composition -/

namespace PowerSeries

section CycleIndexSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal ordinary generating series $\mathcal{Z}_x(X) = \sum_{k=0}^{\infty}
Z(\mathfrak{S}_k; x) X^k$ of Pólya's symmetric-group cycle index polynomials. -/
def symmCycleIndexSeries (x : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ Combinatorics.symmCycleIndex k x

/-- Definitional unfolding of `PowerSeries.symmCycleIndexSeries`. -/
theorem symmCycleIndexSeries_def (x : ℕ → R) :
    symmCycleIndexSeries x = PowerSeries.mk fun k ↦ Combinatorics.symmCycleIndex k x := rfl

/-- Coefficient of $X^k$ in `PowerSeries.symmCycleIndexSeries`. -/
@[simp, grind =]
theorem coeff_symmCycleIndexSeries (k : ℕ) (x : ℕ → R) :
    PowerSeries.coeff k (symmCycleIndexSeries x) = Combinatorics.symmCycleIndex k x :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `PowerSeries.symmCycleIndexSeries` equals `1`. -/
@[simp]
theorem constantCoeff_symmCycleIndexSeries (x : ℕ → R) :
    PowerSeries.constantCoeff (symmCycleIndexSeries x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_symmCycleIndexSeries,
    Combinatorics.symmCycleIndex_zero]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.symmCycleIndexSeries`. -/
@[simp]
theorem map_symmCycleIndexSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (x : ℕ → R) :
    PowerSeries.map f (symmCycleIndexSeries x) = symmCycleIndexSeries (fun j ↦ f (x j)) := by
  ext k
  simp [Combinatorics.map_symmCycleIndex]

/-- Pólya's cycle index exponential generating identity:
$$\sum_{k=0}^{\infty} Z(\mathfrak{S}_k; x) X^k =
  \exp\!\left(\sum_{k=1}^{\infty} \frac{x_k}{k} X^k\right).$$ -/
theorem symmCycleIndexSeries_eq_subst_exp (x : ℕ → R) :
    symmCycleIndexSeries x =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R ((k : ℚ)⁻¹) * x k) := by
  let y : ℕ → R := fun j ↦ algebraMap ℚ R (((j - 1).factorial : ℚ)) * x j
  have hexp : expGenSeries y =
      PowerSeries.mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R ((k : ℚ)⁻¹) * x k := by
    ext k
    cases k with
    | zero => simp
    | succ m =>
      simp only [coeff_expGenSeries_succ, coeff_mk, Nat.succ_ne_zero, ↓reduceIte, y,
        Nat.add_sub_cancel]
      rw [← mul_assoc, ← map_mul]
      congr 2
      have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
  have hbell : completeBellSeries y = symmCycleIndexSeries x := by
    ext k
    rw [coeff_completeBellSeries, coeff_symmCycleIndexSeries,
      Combinatorics.symmCycleIndex_eq_inv_factorial_mul_completeBellPoly]
  rw [← hexp, subst_exp_expGenSeries_eq_completeBellSeries, hbell]

/-- Scaled exponential substitution identity:
$$\exp\!\left(\sum_{k=1}^{\infty} c_k X^k\right) =
  \sum_{k=0}^{\infty} Z\bigl(\mathfrak{S}_k; (j\, c_j)_{j \ge 1}\bigr) X^k.$$ -/
theorem subst_exp_mk_eq_symmCycleIndexSeries (c : ℕ → R) :
    (PowerSeries.exp R).subst (PowerSeries.mk fun k ↦ if k = 0 then 0 else c k) =
      symmCycleIndexSeries (fun k ↦ (k : R) * c k) := by
  rw [symmCycleIndexSeries_eq_subst_exp]
  congr 1
  ext k
  cases k with
  | zero => simp
  | succ m =>
    simp only [coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul, inv_mul_cancel₀ hm0,
      map_one, one_mul]

/-- Partition expansion of the $X^k$-coefficient of $\exp\bigl(\sum_{j \ge 1} c_j X^j\bigr)$:
$$[X^k] \exp\!\left(\sum_{j=1}^{\infty} c_j X^j\right) =
  \sum_{\mu \vdash k} \prod_{j=1}^{k} \frac{c_j^{m_j(\mu)}}{m_j(\mu)!}.$$ -/
theorem coeff_subst_exp_mk_eq_sum_partition (k : ℕ) (c : ℕ → R) :
    PowerSeries.coeff k
        ((PowerSeries.exp R).subst (PowerSeries.mk fun j ↦ if j = 0 then 0 else c j)) =
      ∑ μ : k.Partition, ∏ j ∈ Finset.Icc 1 k,
        algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
          (c j) ^ TauCeti.partMultiplicity μ j := by
  rw [subst_exp_mk_eq_symmCycleIndexSeries, coeff_symmCycleIndexSeries,
    Combinatorics.symmCycleIndex_mul_natCast]

end CycleIndexSeries

end PowerSeries

/-! ### Symmetric-polynomial power-sum and elementary specializations -/

namespace Combinatorics

section SymmetricSpecializations

variable {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℚ R]

/-- Evaluating Pólya's cycle index polynomial at weighted power sums
$j \mapsto c_j\, p_j(X)$ in `MvPolynomial σ R` expands in the `MvPolynomial.psumPart` family:
$$Z\bigl(\mathfrak{S}_k; (c_j p_j)_{j \ge 1}\bigr) =
  \sum_{\mu \vdash k} \frac{\prod_{q \in \mu} c_q}{z_\mu}\, p_\mu.$$ -/
theorem symmCycleIndex_C_mul_psum (k : ℕ) (c : ℕ → R) :
    symmCycleIndex k (fun j ↦ MvPolynomial.C (c j) * MvPolynomial.psum σ R j) =
      ∑ μ : k.Partition,
        MvPolynomial.C (algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹) * (μ.parts.map c).prod) *
          MvPolynomial.psumPart σ R μ := by
  rw [symmCycleIndex_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [multiset_prod_map_mul, ← MvPolynomial.psumPart,
    show (μ.parts.map fun j ↦ (MvPolynomial.C (c j) : MvPolynomial σ R)).prod =
      MvPolynomial.C (μ.parts.map c).prod by
      rw [show (fun j ↦ (MvPolynomial.C (c j) : MvPolynomial σ R)) = MvPolynomial.C ∘ c from rfl,
        ← Multiset.map_map, ← map_multiset_prod],
    IsScalarTower.algebraMap_apply ℚ R (MvPolynomial σ R), MvPolynomial.algebraMap_eq,
    ← mul_assoc, ← map_mul]

/-- Evaluating Pólya's cycle index polynomial at $j \mapsto j\, c_j\, p_j(X)$ yields the
multiplicity-product expansion against `MvPolynomial.psumPart`:
$$Z\bigl(\mathfrak{S}_k; (j\, c_j\, p_j)_{j \ge 1}\bigr) =
  \sum_{\mu \vdash k}
    \left(\prod_{j=1}^{k} \frac{c_j^{m_j(\mu)}}{m_j(\mu)!}\right) p_\mu.$$ -/
theorem symmCycleIndex_mul_natCast_C_mul_psum (k : ℕ) (c : ℕ → R) :
    symmCycleIndex k
        (fun j ↦ (j : MvPolynomial σ R) * (MvPolynomial.C (c j) * MvPolynomial.psum σ R j)) =
      ∑ μ : k.Partition,
        MvPolynomial.C (∏ j ∈ Finset.Icc 1 k,
          algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
            (c j) ^ TauCeti.partMultiplicity μ j) *
          MvPolynomial.psumPart σ R μ := by
  rw [symmCycleIndex_mul_natCast]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hsub := partition_toFinset_subset_Icc μ
  have hp : MvPolynomial.psumPart σ R μ =
      ∏ j ∈ Finset.Icc 1 k, MvPolynomial.psum σ R j ^ TauCeti.partMultiplicity μ j := by
    rw [MvPolynomial.psumPart, Finset.prod_multiset_map_count]
    simp only [TauCeti.partMultiplicity_eq_count]
    refine Finset.prod_subset hsub fun j _ hj ↦ ?_
    rw [Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp hj), pow_zero]
  rw [hp, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, IsScalarTower.algebraMap_apply ℚ R (MvPolynomial σ R),
    MvPolynomial.algebraMap_eq, mul_pow, mul_assoc]

/-- Unweighted power-sum specialization $Z(\mathfrak{S}_k; (p_j)_{j \ge 1}) =
\sum_{\mu \vdash k} z_\mu^{-1} p_\mu$. -/
theorem symmCycleIndex_psum (k : ℕ) :
    symmCycleIndex k (MvPolynomial.psum σ R) =
      ∑ μ : k.Partition,
        algebraMap ℚ (MvPolynomial σ R) ((TauCeti.zPart μ : ℚ)⁻¹) *
          MvPolynomial.psumPart σ R μ := by
  have h := symmCycleIndex_C_mul_psum (σ := σ) k (fun _ ↦ (1 : R))
  simp only [map_one, one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hp1 : (μ.parts.map fun _ : ℕ ↦ (1 : R)).prod = 1 :=
    Multiset.prod_eq_one fun r hr ↦ by obtain ⟨_, _, h1⟩ := Multiset.mem_map.mp hr; exact h1.symm
  rw [hp1, mul_one, IsScalarTower.algebraMap_apply ℚ R (MvPolynomial σ R),
    MvPolynomial.algebraMap_eq]

end SymmetricSpecializations

end Combinatorics

namespace PowerSeries

section SymmetricProduct

private lemma exp_subst_add {A : Type*} [CommRing A] [Algebra ℚ A] {g₁ g₂ : A⟦X⟧}
    (hg₁ : constantCoeff g₁ = 0) (hg₂ : constantCoeff g₂ = 0) :
    (exp A).subst (g₁ + g₂) = (exp A).subst g₁ * (exp A).subst g₂ := by
  have hg12 : constantCoeff (g₁ + g₂) = 0 := by rw [map_add, hg₁, hg₂, add_zero]
  have hcL : constantCoeff ((exp A).subst (g₁ + g₂)) = 1 := constantCoeff_subst_exp hg12
  have hc1 : constantCoeff ((exp A).subst g₁) = 1 := constantCoeff_subst_exp hg₁
  have hc2 : constantCoeff ((exp A).subst g₂) = 1 := constantCoeff_subst_exp hg₂
  have hcR : constantCoeff ((exp A).subst g₁ * (exp A).subst g₂) = 1 := by
    rw [map_mul, hc1, hc2, one_mul]
  rw [← logOf_inj hcL hcR, logOf_subst_exp hg12, logOf_mul hc1 hc2, logOf_subst_exp hg₁,
    logOf_subst_exp hg₂]

private lemma exp_subst_sum {ι A : Type*} [CommRing A] [Algebra ℚ A] (s : Finset ι)
    (g : ι → A⟦X⟧) (hg : ∀ i ∈ s, constantCoeff (g i) = 0) :
    (exp A).subst (∑ i ∈ s, g i) = ∏ i ∈ s, (exp A).subst (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    have h0 := subst_exp_logOf (A := A) (f := 1) constantCoeff_one
    rwa [logOf_one] at h0
  | @insert a s ha ih =>
    have hsum0 : constantCoeff (∑ i ∈ s, g i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      exp_subst_add (hg a (Finset.mem_insert_self a s)) hsum0,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

variable {σ R : Type*} [Fintype σ] [CommRing R] [Algebra ℚ R]

/-- Finite-variable exponential product identity over `MvPolynomial σ R`:
$$\prod_{i : \sigma} \exp\!\left(\sum_{j=1}^{\infty} c_j X_i^j T^j\right) =
  \sum_{k=0}^{\infty} Z\bigl(\mathfrak{S}_k; (j\, c_j\, p_j)_{j \ge 1}\bigr) T^k.$$ -/
theorem prod_subst_exp_mk_C_mul_X_pow (c : ℕ → R) :
    (∏ i : σ, (PowerSeries.exp (MvPolynomial σ R)).subst
      (PowerSeries.mk fun j ↦
        if j = 0 then 0 else MvPolynomial.C (c j) * (MvPolynomial.X i) ^ j)) =
      symmCycleIndexSeries
        (fun j ↦ (j : MvPolynomial σ R) * (MvPolynomial.C (c j) * MvPolynomial.psum σ R j)) := by
  rw [← exp_subst_sum Finset.univ _ (fun i _ ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, ite_eq_left rfl]),
    ← subst_exp_mk_eq_symmCycleIndexSeries]
  congr 1
  refine PowerSeries.ext fun j ↦ ?_
  rw [map_sum, coeff_mk]
  cases j with
  | zero => simp
  | succ m =>
    simp only [coeff_mk, Nat.succ_ne_zero, ↓reduceIte, ← Finset.mul_sum, MvPolynomial.psum]

/-- Coefficient extraction of `PowerSeries.prod_subst_exp_mk_C_mul_X_pow` in the
`MvPolynomial.psumPart` basis:
$$[T^k] \prod_{i : \sigma} \exp\!\left(\sum_{j=1}^{\infty} c_j X_i^j T^j\right) =
  \sum_{\mu \vdash k}
    \left(\prod_{j=1}^{k} \frac{c_j^{m_j(\mu)}}{m_j(\mu)!}\right) p_\mu.$$ -/
theorem coeff_prod_subst_exp_mk_C_mul_X_pow (k : ℕ) (c : ℕ → R) :
    PowerSeries.coeff k
      (∏ i : σ, (PowerSeries.exp (MvPolynomial σ R)).subst
        (PowerSeries.mk fun j ↦
          if j = 0 then 0 else MvPolynomial.C (c j) * (MvPolynomial.X i) ^ j)) =
      ∑ μ : k.Partition,
        MvPolynomial.C (∏ j ∈ Finset.Icc 1 k,
          algebraMap ℚ R (((TauCeti.partMultiplicity μ j).factorial : ℚ)⁻¹) *
            (c j) ^ TauCeti.partMultiplicity μ j) *
          MvPolynomial.psumPart σ R μ := by
  rw [prod_subst_exp_mk_C_mul_X_pow, coeff_symmCycleIndexSeries,
    Combinatorics.symmCycleIndex_mul_natCast_C_mul_psum]

end SymmetricProduct

end PowerSeries

namespace Combinatorics

section ElementarySpecializationAndWitness

open scoped PowerSeries

/-- Pólya's signed power-sum specialization to the $k$-th elementary symmetric polynomial:
$$Z\bigl(\mathfrak{S}_k; ((-1)^{j - 1} p_j)_{j \ge 1}\bigr) = e_k.$$ -/
theorem symmCycleIndex_neg_one_pow_sub_one_mul_psum {σ R : Type*} [Fintype σ]
    [CommRing R] [Algebra ℚ R] (k : ℕ) :
    symmCycleIndex k (fun j ↦ (-1 : MvPolynomial σ R) ^ (j - 1) * MvPolynomial.psum σ R j) =
      MvPolynomial.esymm σ R k := by
  classical
  let A := MvPolynomial σ R
  let g : σ → A⟦X⟧ := fun i ↦ PowerSeries.mk fun j ↦
    if j = 0 then 0
    else algebraMap ℚ A ((j : ℚ)⁻¹) * ((-1 : A) ^ (j - 1) * (MvPolynomial.X i) ^ j)
  have hg_exp : ∀ i : σ,
      (PowerSeries.exp A).subst (g i) = 1 + PowerSeries.C (MvPolynomial.X i) * PowerSeries.X := by
    intro i
    have hlog := PowerSeries.logOf_one_sub_C_mul_X (A := A) (-MvPolynomial.X i)
    have h1 : (1 - PowerSeries.C (-MvPolynomial.X i) * PowerSeries.X : A⟦X⟧) =
        1 + PowerSeries.C (MvPolynomial.X i) * PowerSeries.X := by
      rw [map_neg, neg_mul, sub_neg_eq_add]
    rw [h1] at hlog
    have hgi : g i = PowerSeries.logOf (1 + PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) := by
      rw [hlog]
      refine PowerSeries.ext fun j ↦ ?_
      cases j with
      | zero => simp [g]
      | succ m =>
        simp only [g, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          Algebra.smul_def]
        rw [neg_pow (MvPolynomial.X i : A) (m + 1), pow_succ (-1 : A) m]
        ring
    rw [hgi, PowerSeries.subst_exp_logOf (by simp)]
  have hsum : (∑ i : σ, g i) = PowerSeries.mk fun j ↦
      if j = 0 then 0
      else algebraMap ℚ A ((j : ℚ)⁻¹) * ((-1 : A) ^ (j - 1) * MvPolynomial.psum σ R j) := by
    refine PowerSeries.ext fun j ↦ ?_
    rw [map_sum, PowerSeries.coeff_mk]
    cases j with
    | zero => simp [g]
    | succ m =>
      simp only [g, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        ← Finset.mul_sum, MvPolynomial.psum]
  have hser : PowerSeries.symmCycleIndexSeries
      (fun j ↦ (-1 : A) ^ (j - 1) * MvPolynomial.psum σ R j) =
      ∏ i : σ, (1 + PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) := by
    rw [PowerSeries.symmCycleIndexSeries_eq_subst_exp, ← hsum,
      PowerSeries.exp_subst_sum Finset.univ g (fun i _ ↦ by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
          ite_eq_left rfl])]
    exact Finset.prod_congr rfl fun i _ ↦ hg_exp i
  have hcoeff := congrArg (PowerSeries.coeff k) hser
  rw [PowerSeries.coeff_symmCycleIndexSeries, Finset.prod_one_add, map_sum] at hcoeff
  rw [hcoeff, MvPolynomial.esymm, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht : (∏ i ∈ t, (PowerSeries.C (MvPolynomial.X i) * PowerSeries.X : A⟦X⟧)) =
      PowerSeries.C (∏ i ∈ t, MvPolynomial.X i) * PowerSeries.X ^ t.card := by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
  rw [ht, PowerSeries.coeff_C_mul_X_pow]
  by_cases hcard : t.card = k
  · rw [ite_eq_left hcard.symm, ite_eq_left hcard]
  · rw [ite_eq_right (Ne.symm hcard), ite_eq_right hcard]

/-- Domain-authentic non-vacuity and separation witness on `ℚ`: verifies `Nontrivial ℚ`,
distinct degree-$3$ cycle index values $Z(\mathfrak{S}_3; 1) = 1$, $Z(\mathfrak{S}_3; 2) = 4$,
$Z(\mathfrak{S}_3; \mathrm{id}) = 13 / 6$, and $Z(\mathfrak{S}_3; (-1)^{j - 1} \cdot 2) = 0$,
together with $[X^2] \exp(\sum_{j \ge 1} X^j) = 3 / 2$. -/
theorem exists_symmCycleIndex_witness :
    Nontrivial ℚ ∧
      symmCycleIndex 3 (fun _ ↦ (1 : ℚ)) = 1 ∧
      symmCycleIndex 3 (fun _ ↦ (2 : ℚ)) = 4 ∧
      symmCycleIndex 3 (fun j ↦ (j : ℚ)) = 13 / 6 ∧
      symmCycleIndex 3 (fun j ↦ (-1 : ℚ) ^ (j - 1) * 2) = 0 ∧
      PowerSeries.coeff 2
        ((PowerSeries.exp ℚ).subst (PowerSeries.mk fun j ↦ if j = 0 then 0 else (1 : ℚ))) =
        3 / 2 := by
  refine ⟨inferInstance, symmCycleIndex_const_one 3, ?_, ?_, ?_, ?_⟩
  · rw [symmCycleIndex_three]; norm_num
  · rw [symmCycleIndex_three]; norm_num
  · rw [symmCycleIndex_three]; norm_num
  · rw [PowerSeries.subst_exp_mk_eq_symmCycleIndexSeries, PowerSeries.coeff_symmCycleIndexSeries,
      symmCycleIndex_two]
    norm_num

end ElementarySpecializationAndWitness

end Combinatorics
