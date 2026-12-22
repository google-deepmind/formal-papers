module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.Entropy.LogicalEntropy.Partitions
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Classical Logical Entropy, Compound Measures, Dit-Bit Transform, and Directed Divergence

This module develops classical logical entropy on finite types, finite partitions, and discrete
random variables, together with the nonlinear dit-bit transform to Shannon entropy and directed
logical divergence.

## Main definitions

* `PaperLib.InformationTheory.logicalEntropy`, `PaperLib.InformationTheory.raoQuadraticEntropy`:
  distribution logical entropy $h(p) = 1 - \sum_u p(u)^2$ and Rao's quadratic entropy
  $Q_d(p) = \sum_{u,v} d(u,v) p(u) p(v)$.
* `PaperLib.InformationTheory.blockProb`, `PaperLib.InformationTheory.partitionLogicalEntropy`,
  `PaperLib.InformationTheory.condPartitionLogicalEntropy`,
  `PaperLib.InformationTheory.mutualPartitionLogicalInfo`,
  `PaperLib.InformationTheory.tripleMutualPartitionLogicalInfo`: block weights and logical entropy,
  conditional logical entropy, mutual logical information, and three-way mutual logical
  information for finite partitions.
* `PaperLib.InformationTheory.rvLogicalEntropy`,
  `PaperLib.InformationTheory.jointRVLogicalEntropy`,
  `PaperLib.InformationTheory.condRVLogicalEntropy`,
  `PaperLib.InformationTheory.mutualRVLogicalInfo`,
  `PaperLib.InformationTheory.tripleMutualRVLogicalInfo`: random-variable logical entropies via
  coimage partitions.
* `PaperLib.InformationTheory.shannonEntropyBase2`,
  `PaperLib.InformationTheory.directedLogicalDiv`: base-2 discrete Shannon entropy and directed
  logical divergence $d^*(p \parallel q)$.

## Main results

* `PaperLib.InformationTheory.logicalEntropy_pi_single`,
  `PaperLib.InformationTheory.logicalEntropy_uniform`,
  `PaperLib.InformationTheory.logicalEntropy_comp_equiv`,
  `PaperLib.InformationTheory.logicalEntropy_eq_sum_mul_one_sub`,
  `PaperLib.InformationTheory.logicalEntropy_eq_sum_ne`,
  `PaperLib.InformationTheory.logicalEntropy_eq_two_mul_sum_lt`,
  `PaperLib.InformationTheory.logicalEntropy_eq_tsallisEntropy_two`,
  `PaperLib.InformationTheory.sq_sub_uniform_sum_eq`,
  `PaperLib.InformationTheory.logicalEntropy_nonneg`,
  `PaperLib.InformationTheory.logicalEntropy_le_one_sub_inv_card`,
  `PaperLib.InformationTheory.logicalEntropy_eq_one_sub_inv_card_iff`,
  `PaperLib.InformationTheory.logicalEntropy_eq_zero_iff`,
  `PaperLib.InformationTheory.logicalEntropy_eq_zero_iff_pi_single`,
  `PaperLib.InformationTheory.raoQuadraticEntropy_discreteMetric`:
  core identities, Brukner-Zeilinger distance formula, Tsallis-2 coincidence, and extrema on
  `ProbabilityTheory.IsProbDist`.
* `PaperLib.InformationTheory.sum_blockProb_parts`,
  `PaperLib.InformationTheory.partitionLogicalEntropy_eq_one_sub_sum_blockProb_sq`,
  `PaperLib.InformationTheory.partitionLogicalEntropy_eq_sum_blockProb_mul_one_sub`,
  `PaperLib.InformationTheory.partitionLogicalEntropy_uniform`,
  `PaperLib.InformationTheory.partitionLogicalEntropy_mono`,
  `PaperLib.InformationTheory.partitionLogicalEntropy_le_logicalEntropy`,
  `PaperLib.InformationTheory.raoQuadraticEntropy_ditset`: partition identities, monotonicity, and
  Rao specialization.
* `PaperLib.InformationTheory.partitionLogicalEntropy_eq_cond_add_mutual`,
  `PaperLib.InformationTheory.condPartitionLogicalEntropy_eq_sub_inf`,
  `PaperLib.InformationTheory.partitionLogicalEntropy_inf_eq_add_sub_mutual`,
  `PaperLib.InformationTheory.partitionLogicalEntropy_inf_eq_cond_add_cond_add_mutual`,
  `PaperLib.InformationTheory.tripleMutualPartitionLogicalInfo_eq_inclExcl`,
  `PaperLib.InformationTheory.mutualPartitionLogicalInfo_pos_of_common_dit`: Venn decompositions,
  inclusion-exclusion, and positivity via Common Dits.
* `PaperLib.InformationTheory.rvLogicalEntropy_eq_sum`,
  `PaperLib.InformationTheory.jointRVLogicalEntropy_eq_prodMk`,
  `PaperLib.InformationTheory.rvLogicalEntropy_eq_one_sub_sum_fiber_sq`,
  `PaperLib.InformationTheory.mutualRVLogicalInfo_eq_mul_of_indep`,
  `PaperLib.InformationTheory.jointRVLogicalEntropy_eq_of_indep`,
  `PaperLib.InformationTheory.condRVLogicalEntropy_eq_mul_one_sub_of_indep`: random-variable sum
  formulas, Venn identities, and multiplicativity under independence.
* `PaperLib.InformationTheory.shannonEntropyBase2_eq_pmfEntropyBase`,
  `PaperLib.ProbabilityTheory.IsProbDist.shannonEntropyBase2_eq_pmfEntropyBase`,
  `PaperLib.InformationTheory.shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy`,
  `PaperLib.InformationTheory.one_sub_le_logb_two`,
  `PaperLib.InformationTheory.one_sub_eq_logb_two_iff`,
  `PaperLib.InformationTheory.logicalEntropy_le_finiteShannonEntropy`,
  `PaperLib.InformationTheory.logicalEntropy_le_shannonEntropyBase2`,
  `PaperLib.InformationTheory.logicalEntropy_eq_shannonEntropyBase2_iff`,
  `PaperLib.InformationTheory.directedLogicalDiv_nonneg`,
  `PaperLib.InformationTheory.directedLogicalDiv_eq_zero_iff`,
  `PaperLib.InformationTheory.directedLogicalDiv_uniform`: dit-bit bounds and directed logical
  divergence properties.

## References

* C. Gini, *Variabilità e mutabilità*, Bologna, 1912.
* E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), 688, doi:10.1038/163688a0.
* C. R. Rao, *Diversity and Dissimilarity Coefficients: A Unified Approach*, Theor. Popul. Biol.
  21 (1982), 24–43, doi:10.1016/0040-5809(82)90004-1.
* D. Ellerman, *New Foundations for Information Theory: Logical Entropy and Shannon Entropy*,
  Springer, Cham, 2021, Chapters 1–2, doi:10.1007/978-3-030-86552-8, ISBN 978-3-030-86552-8.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* David Ellerman, *Introduction to Logical Entropy and its Relationship to Shannon Entropy*,
  arXiv:2112.01966 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory InformationTheory

namespace PaperLib

namespace InformationTheory

/-! ### 1. Distribution logical entropy and Rao quadratic entropy -/

section DistributionEntropy

variable {U V : Type*}

/-- Distribution logical entropy $h(p) = 1 - \sum_{u \in U} p(u)^2$ of a real-valued function
`p : U → ℝ` on a finite type `U`. -/
def logicalEntropy [Fintype U] (p : U → ℝ) : ℝ :=
  1 - ∑ u : U, p u ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.logicalEntropy`. -/
lemma logicalEntropy_def [Fintype U] (p : U → ℝ) :
    logicalEntropy p = 1 - ∑ u : U, p u ^ 2 := by
  rw [logicalEntropy]

/-- A Dirac point-mass vector `Pi.single a 1` has zero logical entropy. -/
@[simp, grind =]
theorem logicalEntropy_pi_single [Fintype U] [DecidableEq U] (a : U) :
    logicalEntropy (Pi.single a (1 : ℝ)) = 0 := by
  rw [logicalEntropy_def]
  have hsum : ∑ u : U, (Pi.single a (1 : ℝ) : U → ℝ) u ^ 2 = 1 := by
    rw [Fintype.sum_eq_single a fun u hu ↦ by simp [hu]]
    simp
  linarith

/-- Logical entropy of the uniform distribution `fun _ : U ↦ (Fintype.card U : ℝ)⁻¹` on a
nonempty finite type `U` equals `1 - (Fintype.card U : ℝ)⁻¹`. -/
theorem logicalEntropy_uniform [Fintype U] [Nonempty U] :
    logicalEntropy (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) = 1 - (Fintype.card U : ℝ)⁻¹ := by
  rw [logicalEntropy_def]
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Permutation invariance of `InformationTheory.logicalEntropy` along a bijection. -/
theorem logicalEntropy_comp_equiv [Fintype U] [Fintype V] (e : U ≃ V) (p : V → ℝ) :
    logicalEntropy (p ∘ e) = logicalEntropy p := by
  rw [logicalEntropy_def, logicalEntropy_def]
  congr 1
  exact Equiv.sum_comp e fun v ↦ p v ^ 2

/-- Expectation form of logical entropy: when `∑ u, p u = 1`,
`logicalEntropy p = ∑ u, p u * (1 - p u)`. -/
theorem logicalEntropy_eq_sum_mul_one_sub [Fintype U] {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    logicalEntropy p = ∑ u : U, p u * (1 - p u) := by
  rw [logicalEntropy_def]
  have hsub : ∑ u : U, p u * (1 - p u) = (∑ u : U, p u) - ∑ u : U, p u ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  linarith

/-- Off-diagonal two-draw sum formula: when `∑ u, p u = 1`,
`logicalEntropy p = ∑ x ∈ (Finset.univ : Finset U).offDiag, p x.1 * p x.2`. -/
theorem logicalEntropy_eq_sum_ne [Fintype U] {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    logicalEntropy p = ∑ x ∈ (Finset.univ : Finset U).offDiag, p x.1 * p x.2 := by
  classical
  rw [logicalEntropy_def]
  have hsq : (∑ u : U, p u) * (∑ v : U, p v) =
      (∑ x ∈ (Finset.univ : Finset U).diag, p x.1 * p x.2) +
        ∑ x ∈ (Finset.univ : Finset U).offDiag, p x.1 * p x.2 := by
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ),
      Finset.diag_union_offDiag, Finset.univ_product_univ, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hdiag : ∑ x ∈ (Finset.univ : Finset U).diag, p x.1 * p x.2 = ∑ u : U, p u ^ 2 := by
    rw [Finset.sum_diag]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hp, one_mul, hdiag] at hsq
  linarith

/-- Ordered pair half-sum formula on a linear order: when `∑ u, p u = 1`,
`logicalEntropy p = 2 * ∑ x ∈ (Finset.univ ×ˢ Finset.univ).filter (fun x : U × U ↦ x.1 < x.2),
p x.1 * p x.2`. -/
theorem logicalEntropy_eq_two_mul_sum_lt [Fintype U] [LinearOrder U]
    {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    logicalEntropy p =
      2 * ∑ x ∈ (Finset.univ ×ˢ Finset.univ).filter (fun x : U × U ↦ x.1 < x.2),
        p x.1 * p x.2 := by
  rw [logicalEntropy_eq_sum_ne hp]
  set sLt : Finset (U × U) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun x : U × U ↦ x.1 < x.2)
  set sGt : Finset (U × U) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun x : U × U ↦ x.2 < x.1)
  have hunion : (Finset.univ : Finset U).offDiag = sLt ∪ sGt := by
    ext x
    simp only [sLt, sGt, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Finset.mem_product]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [sLt, sGt, Finset.mem_filter] at hx1 hx2
    exact lt_asymm hx1.2 hx2.2
  have hswap : ∑ x ∈ sGt, p x.1 * p x.2 = ∑ x ∈ sLt, p x.1 * p x.2 := by
    refine Finset.sum_bij (fun x _ ↦ Prod.swap x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      exact Prod.swap_injective hxy
    · intro y hy
      refine ⟨Prod.swap y, ?_, Prod.swap_swap y⟩
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hy ⊢
      exact hy
    · intro x _
      simp [mul_comm]
  rw [hunion, Finset.sum_union hdisj, hswap, two_mul]

/-- Logical entropy equals order-`2` Tsallis entropy `tsallisEntropy 2 p`. -/
theorem logicalEntropy_eq_tsallisEntropy_two [Fintype U] (p : U → ℝ) :
    logicalEntropy p = tsallisEntropy 2 p := by
  rw [logicalEntropy_def, tsallisEntropy_of_ne_one (by norm_num)]
  have hsq : ∑ u : U, (p u) ^ (2 : ℝ) = ∑ u : U, p u ^ 2 :=
    Finset.sum_congr rfl fun u _ ↦ Real.rpow_two (p u)
  rw [hsq]
  ring

/-- **Brukner-Zeilinger Euclidean distance identity**: on a nonempty finite type `U`, if
`∑ u, p u = 1`, then `∑ u, (p u - (Fintype.card U : ℝ)⁻¹) ^ 2 =
(1 - (Fintype.card U : ℝ)⁻¹) - logicalEntropy p`. -/
theorem sq_sub_uniform_sum_eq [Fintype U] [Nonempty U] {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    ∑ u : U, (p u - (Fintype.card U : ℝ)⁻¹) ^ 2 =
      (1 - (Fintype.card U : ℝ)⁻¹) - logicalEntropy p := by
  rw [logicalEntropy_def]
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∑ u : U, (p u - (Fintype.card U : ℝ)⁻¹) ^ 2 =
      (∑ u : U, p u ^ 2) - 2 * (Fintype.card U : ℝ)⁻¹ * (∑ u : U, p u) +
        (Fintype.card U : ℝ) * ((Fintype.card U : ℝ)⁻¹) ^ 2 := by
    have hpt : ∀ u : U, (p u - (Fintype.card U : ℝ)⁻¹) ^ 2 =
        p u ^ 2 - 2 * (Fintype.card U : ℝ)⁻¹ * p u + ((Fintype.card U : ℝ)⁻¹) ^ 2 :=
      fun u ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, hp]
  field_simp
  ring

/-- Logical entropy of a finite probability distribution is nonnegative. -/
theorem logicalEntropy_nonneg [Fintype U] {p : U → ℝ} (hp : IsProbDist p) :
    0 ≤ logicalEntropy p := by
  rw [logicalEntropy_eq_sum_mul_one_sub hp.sum_eq_one]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hp.nonneg u) (sub_nonneg.mpr (hp.le_one u))

/-- Logical entropy of a finite probability distribution on `U` is at most
`1 - (Fintype.card U : ℝ)⁻¹`. -/
theorem logicalEntropy_le_one_sub_inv_card [Fintype U] {p : U → ℝ} (hp : IsProbDist p) :
    logicalEntropy p ≤ 1 - (Fintype.card U : ℝ)⁻¹ := by
  have _ : Nonempty U := hp.nonempty
  have hid := sq_sub_uniform_sum_eq hp.sum_eq_one
  have hsq : 0 ≤ ∑ u : U, (p u - (Fintype.card U : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ sq_nonneg _
  linarith

/-- Logical entropy of a finite probability distribution attains `1 - (Fintype.card U : ℝ)⁻¹` if
and only if `p` is the uniform distribution on `U`. -/
theorem logicalEntropy_eq_one_sub_inv_card_iff [Fintype U] {p : U → ℝ} (hp : IsProbDist p) :
    logicalEntropy p = 1 - (Fintype.card U : ℝ)⁻¹ ↔
      ∀ u : U, p u = (Fintype.card U : ℝ)⁻¹ := by
  have _ : Nonempty U := hp.nonempty
  have hid := sq_sub_uniform_sum_eq hp.sum_eq_one
  have hzero : ∑ u : U, (p u - (Fintype.card U : ℝ)⁻¹) ^ 2 = 0 ↔
      ∀ u : U, p u = (Fintype.card U : ℝ)⁻¹ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sq_nonneg _]
    simp [sub_eq_zero]
  rw [← hzero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma eq_zero_of_isProbDist_of_apply_eq_one [Fintype U] {p : U → ℝ} (hp : IsProbDist p)
    {a u : U} (ha : p a = 1) (hua : u ≠ a) : p u = 0 := by
  classical
  have hsum := Finset.add_sum_erase Finset.univ p (Finset.mem_univ a)
  rw [ha, hp.sum_eq_one] at hsum
  have herase : ∑ x ∈ Finset.univ.erase a, p x = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hp.nonneg x).mp herase
  exact hall u (Finset.mem_erase.2 ⟨hua, Finset.mem_univ u⟩)

/-- Logical entropy of a finite probability distribution vanishes if and only if some outcome has
probability `1`. -/
theorem logicalEntropy_eq_zero_iff [Fintype U] {p : U → ℝ} (hp : IsProbDist p) :
    logicalEntropy p = 0 ↔ ∃ a : U, p a = 1 := by
  constructor
  · intro h0
    rw [logicalEntropy_eq_sum_mul_one_sub hp.sum_eq_one,
      Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        mul_nonneg (hp.nonneg u) (sub_nonneg.mpr (hp.le_one u))] at h0
    by_contra! hne1
    have hzero : ∀ u : U, p u = 0 := fun u ↦ by
      rcases mul_eq_zero.mp (h0 u (Finset.mem_univ u)) with hu0 | hu1
      · exact hu0
      · exact False.elim (hne1 u (by linarith))
    have hsum : ∑ u : U, p u = 0 := Finset.sum_eq_zero fun u _ ↦ hzero u
    linarith [hp.sum_eq_one]
  · rintro ⟨a, ha⟩
    rw [logicalEntropy_def,
      Fintype.sum_eq_single a fun u hu ↦ by simp [eq_zero_of_isProbDist_of_apply_eq_one hp ha hu],
      ha]
    norm_num

/-- Logical entropy of a finite probability distribution on a decidable type vanishes if and only if
`p = Pi.single a 1` for some `a : U`. -/
theorem logicalEntropy_eq_zero_iff_pi_single [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : IsProbDist p) :
    logicalEntropy p = 0 ↔ ∃ a : U, p = Pi.single a 1 := by
  rw [logicalEntropy_eq_zero_iff hp]
  refine exists_congr fun a ↦ ⟨fun ha ↦ funext fun u ↦ ?_, fun h ↦ by simp [h]⟩
  rcases eq_or_ne u a with rfl | hua
  · simp [ha]
  · simp [hua, eq_zero_of_isProbDist_of_apply_eq_one hp ha hua]

/-- Rao's quadratic entropy $Q_d(p) = \sum_{u, v \in U} d(u, v) p(u) p(v)$ of `p : U → ℝ` with
respect to a dissimilarity kernel `d : U → U → ℝ`. -/
def raoQuadraticEntropy [Fintype U] (d : U → U → ℝ) (p : U → ℝ) : ℝ :=
  ∑ u, ∑ v, d u v * p u * p v

/-- Definitional unfolding of `PaperLib.InformationTheory.raoQuadraticEntropy`. -/
lemma raoQuadraticEntropy_def [Fintype U] (d : U → U → ℝ) (p : U → ℝ) :
    raoQuadraticEntropy d p = ∑ u, ∑ v, d u v * p u * p v := by
  rw [raoQuadraticEntropy]

/-- Rao's quadratic entropy with respect to the discrete metric `fun u v ↦ if u = v then 0 else 1`
equals `logicalEntropy p` whenever `∑ u, p u = 1`. -/
theorem raoQuadraticEntropy_discreteMetric [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    raoQuadraticEntropy (fun u v ↦ if u = v then 0 else 1) p = logicalEntropy p := by
  rw [raoQuadraticEntropy_def, logicalEntropy_def]
  have hterm : ∀ u v : U,
      (if u = v then (0 : ℝ) else 1) * p u * p v =
        p u * p v - if u = v then p u * p v else 0 := fun u v ↦ by
    by_cases huv : u = v <;> simp [huv]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, mul_one, hp]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [sq]

end DistributionEntropy

/-! ### 2. Partition and random-variable compound logical entropies -/

section PartitionEntropy

open PaperLib.Finpartition

variable {U : Type*}

/-- Block probability $\Pr(B) = \sum_{u \in B} p(u)$ of a finset `B : Finset U` with respect to
`p : U → ℝ`. -/
def blockProb (p : U → ℝ) (B : Finset U) : ℝ :=
  ∑ u ∈ B, p u

/-- Definitional unfolding of `PaperLib.InformationTheory.blockProb`. -/
lemma blockProb_def (p : U → ℝ) (B : Finset U) :
    blockProb p B = ∑ u ∈ B, p u := by
  rw [blockProb]

/-- The block probability of the empty finset is `0`. -/
@[simp, grind =]
lemma blockProb_empty (p : U → ℝ) :
    blockProb p ∅ = 0 := by
  simp [blockProb_def]

/-- The block probability of a singleton `{u}` is `p u`. -/
@[simp, grind =]
lemma blockProb_singleton (p : U → ℝ) (u : U) :
    blockProb p {u} = p u := by
  simp [blockProb_def]

/-- The block probabilities of a finite partition of `Finset.univ` sum to `∑ u, p u`. -/
theorem sum_blockProb_parts [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    ∑ B ∈ π.parts, blockProb p B = ∑ u : U, p u := by
  conv_rhs => rw [← π.biUnion_parts, Finset.sum_biUnion π.supIndep.pairwiseDisjoint]
  simp [blockProb_def]

/-- Logical entropy $h(\pi, p) = \sum_{(u, v) \in \mathrm{dit}(\pi)} p(u) p(v)$ of a finite
partition `π` of `Finset.univ` with respect to `p : U → ℝ`. -/
def partitionLogicalEntropy [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) : ℝ :=
  ∑ x ∈ ditset π, p x.1 * p x.2

/-- Definitional unfolding of `PaperLib.InformationTheory.partitionLogicalEntropy`. -/
lemma partitionLogicalEntropy_def [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    partitionLogicalEntropy π p = ∑ x ∈ ditset π, p x.1 * p x.2 := by
  rw [partitionLogicalEntropy]

/-- The indiscrete partition `⊤` has zero logical entropy. -/
@[simp, grind =]
theorem partitionLogicalEntropy_top [Fintype U] [DecidableEq U] (p : U → ℝ) :
    partitionLogicalEntropy ⊤ p = 0 := by
  simp [partitionLogicalEntropy_def]

/-- Off-diagonal summation formula for the discrete singleton partition `⊥`. -/
theorem partitionLogicalEntropy_bot_eq_sum_offDiag [Fintype U] [DecidableEq U] (p : U → ℝ) :
    partitionLogicalEntropy ⊥ p = ∑ x ∈ (Finset.univ : Finset U).offDiag, p x.1 * p x.2 := by
  simp [partitionLogicalEntropy_def]

/-- On a unit-sum weight function, the discrete singleton partition `⊥` has logical entropy equal
to `logicalEntropy p`. -/
@[simp, grind =]
theorem partitionLogicalEntropy_bot [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    partitionLogicalEntropy ⊥ p = logicalEntropy p := by
  rw [partitionLogicalEntropy_bot_eq_sum_offDiag, logicalEntropy_eq_sum_ne hp]

private lemma sum_inditset_eq_sum_blockProb_sq [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    ∑ x ∈ inditset π, p x.1 * p x.2 = ∑ B ∈ π.parts, blockProb p B ^ 2 := by
  rw [inditset_eq_biUnion π, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.sum_product, blockProb_def, sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  · intro B hB C hC hBC
    exact Finset.disjoint_product.2 (Or.inl (π.disjoint hB hC hBC))

/-- Block-probability complement formula: when `∑ u, p u = 1`,
`partitionLogicalEntropy π p = 1 - ∑ B ∈ π.parts, blockProb p B ^ 2`. -/
theorem partitionLogicalEntropy_eq_one_sub_sum_blockProb_sq [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    partitionLogicalEntropy π p = 1 - ∑ B ∈ π.parts, blockProb p B ^ 2 := by
  rw [partitionLogicalEntropy_def]
  have htot : (∑ x ∈ ditset π, p x.1 * p x.2) + ∑ x ∈ inditset π, p x.1 * p x.2 = 1 := by
    rw [← Finset.sum_union (disjoint_ditset_inditset π), ditset_union_inditset π,
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp, mul_one]
  rw [sum_inditset_eq_sum_blockProb_sq] at htot
  linarith

/-- Block-expectation formula: when `∑ u, p u = 1`,
`partitionLogicalEntropy π p = ∑ B ∈ π.parts, blockProb p B * (1 - blockProb p B)`. -/
theorem partitionLogicalEntropy_eq_sum_blockProb_mul_one_sub [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    partitionLogicalEntropy π p = ∑ B ∈ π.parts, blockProb p B * (1 - blockProb p B) := by
  rw [partitionLogicalEntropy_eq_one_sub_sum_blockProb_sq π hp]
  have hsum : ∑ B ∈ π.parts, blockProb p B = 1 := (sum_blockProb_parts π p).trans hp
  have hsub : ∑ B ∈ π.parts, blockProb p B * (1 - blockProb p B) =
      (∑ B ∈ π.parts, blockProb p B) - ∑ B ∈ π.parts, blockProb p B ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun B _ ↦ by ring
  linarith

/-- Uniform partition logical entropy as the distinction cardinality ratio
`(#(ditset π) : ℝ) / (Fintype.card U : ℝ) ^ 2`. -/
theorem partitionLogicalEntropy_uniform [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) :
    partitionLogicalEntropy π (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) =
      (#(ditset π) : ℝ) / (Fintype.card U : ℝ) ^ 2 := by
  rw [partitionLogicalEntropy_def, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Uniform partition logical entropy in block-size form:
`1 - ∑ B ∈ π.parts, ((#B : ℝ) / Fintype.card U) ^ 2`. -/
theorem partitionLogicalEntropy_uniform_eq_one_sub [Fintype U] [DecidableEq U] [Nonempty U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) :
    partitionLogicalEntropy π (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) =
      1 - ∑ B ∈ π.parts, ((#B : ℝ) / Fintype.card U) ^ 2 := by
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hunif : ∑ _ : U, (Fintype.card U : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [partitionLogicalEntropy_eq_one_sub_sum_blockProb_sq π hunif]
  congr 1
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [blockProb_def, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Partition logical entropy is nonnegative for every nonnegative weight function. -/
theorem partitionLogicalEntropy_nonneg [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ partitionLogicalEntropy π p :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hp x.2)

/-- Refinement monotonicity of partition logical entropy: if `π ≤ σ` (`π` refines `σ`) and `p` is
nonnegative, then `partitionLogicalEntropy σ p ≤ partitionLogicalEntropy π p`. -/
theorem partitionLogicalEntropy_mono [Fintype U] [DecidableEq U]
    {π σ : _root_.Finpartition (Finset.univ : Finset U)} (h : π ≤ σ)
    {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    partitionLogicalEntropy σ p ≤ partitionLogicalEntropy π p :=
  Finset.sum_le_sum_of_subset_of_nonneg (le_iff_ditset_subset.1 h)
    fun x _ _ ↦ mul_nonneg (hp x.1) (hp x.2)

/-- For a finite probability distribution `p`, `partitionLogicalEntropy π p ≤ logicalEntropy p`. -/
theorem partitionLogicalEntropy_le_logicalEntropy [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) {p : U → ℝ} (hp : IsProbDist p) :
    partitionLogicalEntropy π p ≤ logicalEntropy p := by
  rw [← partitionLogicalEntropy_bot hp.sum_eq_one]
  exact partitionLogicalEntropy_mono bot_le hp.nonneg

/-- Partition logical entropy of a finite probability distribution is at most `1`. -/
theorem partitionLogicalEntropy_le_one [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) {p : U → ℝ} (hp : IsProbDist p) :
    partitionLogicalEntropy π p ≤ 1 := by
  refine (partitionLogicalEntropy_le_logicalEntropy π hp).trans ?_
  exact (logicalEntropy_le_one_sub_inv_card hp).trans
    (sub_le_self 1 (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- Rao's quadratic entropy for the distinction indicator `fun u v ↦ if (u, v) ∈ ditset π then 1
else 0` equals `partitionLogicalEntropy π p`. -/
theorem raoQuadraticEntropy_ditset [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    raoQuadraticEntropy (fun u v ↦ if (u, v) ∈ ditset π then 1 else 0) p =
      partitionLogicalEntropy π p := by
  rw [raoQuadraticEntropy_def, partitionLogicalEntropy_def]
  rw [← Fintype.sum_prod_type
    (fun x : U × U ↦ (if x ∈ ditset π then (1 : ℝ) else 0) * p x.1 * p x.2)]
  have hterm : ∀ x : U × U,
      (if x ∈ ditset π then (1 : ℝ) else 0) * p x.1 * p x.2 =
        if x ∈ ditset π then p x.1 * p x.2 else 0 := fun x ↦ by
    by_cases hx : x ∈ ditset π <;> simp [hx]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Conditional logical entropy $h(\pi \mid \sigma, p) =
\sum_{(u, v) \in \mathrm{dit}(\pi) \setminus \mathrm{dit}(\sigma)} p(u) p(v)$ of partition `π`
given partition `σ`. -/
def condPartitionLogicalEntropy [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) : ℝ :=
  ∑ x ∈ ditset π \ ditset σ, p x.1 * p x.2

/-- Definitional unfolding of `PaperLib.InformationTheory.condPartitionLogicalEntropy`. -/
lemma condPartitionLogicalEntropy_def [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    condPartitionLogicalEntropy π σ p = ∑ x ∈ ditset π \ ditset σ, p x.1 * p x.2 := by
  rw [condPartitionLogicalEntropy]

/-- Mutual logical information $m(\pi, \sigma, p) =
\sum_{(u, v) \in \mathrm{dit}(\pi) \cap \mathrm{dit}(\sigma)} p(u) p(v)$ of partitions `π` and
`σ`. -/
def mutualPartitionLogicalInfo [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) : ℝ :=
  ∑ x ∈ ditset π ∩ ditset σ, p x.1 * p x.2

/-- Definitional unfolding of `PaperLib.InformationTheory.mutualPartitionLogicalInfo`. -/
lemma mutualPartitionLogicalInfo_def [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    mutualPartitionLogicalInfo π σ p = ∑ x ∈ ditset π ∩ ditset σ, p x.1 * p x.2 := by
  rw [mutualPartitionLogicalInfo]

/-- Three-way mutual logical information $m(\pi, \sigma, \tau, p) =
\sum_{(u, v) \in \mathrm{dit}(\pi) \cap \mathrm{dit}(\sigma) \cap \mathrm{dit}(\tau)} p(u) p(v)$
of partitions `π`, `σ`, and `τ`. -/
def tripleMutualPartitionLogicalInfo [Fintype U] [DecidableEq U]
    (π σ τ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) : ℝ :=
  ∑ x ∈ ditset π ∩ ditset σ ∩ ditset τ, p x.1 * p x.2

/-- Definitional unfolding of `PaperLib.InformationTheory.tripleMutualPartitionLogicalInfo`. -/
lemma tripleMutualPartitionLogicalInfo_def [Fintype U] [DecidableEq U]
    (π σ τ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    tripleMutualPartitionLogicalInfo π σ τ p =
      ∑ x ∈ ditset π ∩ ditset σ ∩ ditset τ, p x.1 * p x.2 := by
  rw [tripleMutualPartitionLogicalInfo]

@[simp, grind =]
lemma condPartitionLogicalEntropy_self [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    condPartitionLogicalEntropy π π p = 0 := by
  simp [condPartitionLogicalEntropy_def]

@[simp, grind =]
lemma condPartitionLogicalEntropy_top_left [Fintype U] [DecidableEq U]
    (σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    condPartitionLogicalEntropy ⊤ σ p = 0 := by
  simp [condPartitionLogicalEntropy_def]

@[simp, grind =]
lemma condPartitionLogicalEntropy_top_right [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    condPartitionLogicalEntropy π ⊤ p = partitionLogicalEntropy π p := by
  simp [condPartitionLogicalEntropy_def, partitionLogicalEntropy_def]

@[simp, grind =]
lemma condPartitionLogicalEntropy_bot_right [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    condPartitionLogicalEntropy π ⊥ p = 0 := by
  rw [condPartitionLogicalEntropy_def, Finset.sdiff_eq_empty_iff_subset.2
    (le_iff_ditset_subset.1 bot_le), Finset.sum_empty]

@[simp, grind =]
lemma mutualPartitionLogicalInfo_self [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    mutualPartitionLogicalInfo π π p = partitionLogicalEntropy π p := by
  simp [mutualPartitionLogicalInfo_def, partitionLogicalEntropy_def]

@[simp, grind =]
lemma mutualPartitionLogicalInfo_top_left [Fintype U] [DecidableEq U]
    (σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    mutualPartitionLogicalInfo ⊤ σ p = 0 := by
  simp [mutualPartitionLogicalInfo_def]

@[simp, grind =]
lemma mutualPartitionLogicalInfo_top_right [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    mutualPartitionLogicalInfo π ⊤ p = 0 := by
  simp [mutualPartitionLogicalInfo_def]

@[simp, grind =]
lemma mutualPartitionLogicalInfo_bot_left [Fintype U] [DecidableEq U]
    (σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    mutualPartitionLogicalInfo ⊥ σ p = partitionLogicalEntropy σ p := by
  rw [mutualPartitionLogicalInfo_def, Finset.inter_eq_right.2
    (le_iff_ditset_subset.1 bot_le), partitionLogicalEntropy_def]

@[simp, grind =]
lemma mutualPartitionLogicalInfo_bot_right [Fintype U] [DecidableEq U]
    (π : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    mutualPartitionLogicalInfo π ⊥ p = partitionLogicalEntropy π p := by
  rw [mutualPartitionLogicalInfo_def, Finset.inter_eq_left.2
    (le_iff_ditset_subset.1 bot_le), partitionLogicalEntropy_def]

/-- Symmetry of mutual logical information for partitions. -/
theorem mutualPartitionLogicalInfo_comm [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    mutualPartitionLogicalInfo π σ p = mutualPartitionLogicalInfo σ π p := by
  rw [mutualPartitionLogicalInfo_def, mutualPartitionLogicalInfo_def, Finset.inter_comm]

@[simp, grind =]
lemma tripleMutualPartitionLogicalInfo_top_left [Fintype U] [DecidableEq U]
    (σ τ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    tripleMutualPartitionLogicalInfo ⊤ σ τ p = 0 := by
  simp [tripleMutualPartitionLogicalInfo_def]

@[simp, grind =]
lemma tripleMutualPartitionLogicalInfo_top_mid [Fintype U] [DecidableEq U]
    (π τ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    tripleMutualPartitionLogicalInfo π ⊤ τ p = 0 := by
  simp [tripleMutualPartitionLogicalInfo_def]

@[simp, grind =]
lemma tripleMutualPartitionLogicalInfo_top_right [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    tripleMutualPartitionLogicalInfo π σ ⊤ p = 0 := by
  simp [tripleMutualPartitionLogicalInfo_def]

@[simp, grind =]
lemma tripleMutualPartitionLogicalInfo_bot_left [Fintype U] [DecidableEq U]
    (σ τ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    tripleMutualPartitionLogicalInfo ⊥ σ τ p = mutualPartitionLogicalInfo σ τ p := by
  rw [tripleMutualPartitionLogicalInfo_def, Finset.inter_eq_right.2
    (le_iff_ditset_subset.1 bot_le), mutualPartitionLogicalInfo_def]

@[simp, grind =]
lemma tripleMutualPartitionLogicalInfo_bot_mid [Fintype U] [DecidableEq U]
    (π τ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    tripleMutualPartitionLogicalInfo π ⊥ τ p = mutualPartitionLogicalInfo π τ p := by
  rw [tripleMutualPartitionLogicalInfo_def, Finset.inter_eq_left.2
    (le_iff_ditset_subset.1 bot_le), mutualPartitionLogicalInfo_def]

@[simp, grind =]
lemma tripleMutualPartitionLogicalInfo_bot_right [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    tripleMutualPartitionLogicalInfo π σ ⊥ p = mutualPartitionLogicalInfo π σ p := by
  rw [tripleMutualPartitionLogicalInfo_def, Finset.inter_eq_left.2
    (Finset.inter_subset_left.trans (le_iff_ditset_subset.1 bot_le)),
    mutualPartitionLogicalInfo_def]

/-- Conditional partition logical entropy is nonnegative when `p` is nonnegative. -/
theorem condPartitionLogicalEntropy_nonneg [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ condPartitionLogicalEntropy π σ p :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hp x.2)

/-- Mutual partition logical information is nonnegative when `p` is nonnegative. -/
theorem mutualPartitionLogicalInfo_nonneg [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ mutualPartitionLogicalInfo π σ p :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hp x.2)

/-- Three-way mutual partition logical information is nonnegative when `p` is nonnegative. -/
theorem tripleMutualPartitionLogicalInfo_nonneg [Fintype U] [DecidableEq U]
    (π σ τ : _root_.Finpartition (Finset.univ : Finset U)) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ tripleMutualPartitionLogicalInfo π σ τ p :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hp x.2)

/-- Venn decomposition $h(\pi, p) = h(\pi \mid \sigma, p) + m(\pi, \sigma, p)$. -/
theorem partitionLogicalEntropy_eq_cond_add_mutual [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    partitionLogicalEntropy π p =
      condPartitionLogicalEntropy π σ p + mutualPartitionLogicalInfo π σ p := by
  rw [partitionLogicalEntropy_def, condPartitionLogicalEntropy_def, mutualPartitionLogicalInfo_def,
    ← Finset.sum_union (Finset.disjoint_sdiff_inter (ditset π) (ditset σ)),
    Finset.sdiff_union_inter]

/-- Venn difference formula $h(\pi \mid \sigma, p) = h(\pi \sqcap \sigma, p) - h(\sigma, p)$. -/
theorem condPartitionLogicalEntropy_eq_sub_inf [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    condPartitionLogicalEntropy π σ p =
      partitionLogicalEntropy (π ⊓ σ) p - partitionLogicalEntropy σ p := by
  rw [condPartitionLogicalEntropy_def, partitionLogicalEntropy_def, partitionLogicalEntropy_def,
    ditset_inf]
  exact eq_sub_of_add_eq (by
    simpa [Finset.union_sdiff_cancel_right] using
      Finset.sum_sdiff (Finset.subset_union_right : ditset σ ⊆ ditset π ∪ ditset σ)
        (f := fun x : U × U ↦ p x.1 * p x.2))

/-- Venn inclusion-exclusion identity for two partitions:
$h(\pi \sqcap \sigma, p) = h(\pi, p) + h(\sigma, p) - m(\pi, \sigma, p)$. -/
theorem partitionLogicalEntropy_inf_eq_add_sub_mutual [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    partitionLogicalEntropy (π ⊓ σ) p =
      partitionLogicalEntropy π p + partitionLogicalEntropy σ p -
        mutualPartitionLogicalInfo π σ p := by
  rw [partitionLogicalEntropy_def, partitionLogicalEntropy_def, partitionLogicalEntropy_def,
    mutualPartitionLogicalInfo_def, ditset_inf]
  have hsum := Finset.sum_union_inter (s₁ := ditset π) (s₂ := ditset σ)
    (f := fun x : U × U ↦ p x.1 * p x.2)
  linarith

/-- Disjoint three-region Venn decomposition of the common refinement `π ⊓ σ`:
$h(\pi \sqcap \sigma, p) = h(\pi \mid \sigma, p) + h(\sigma \mid \pi, p) + m(\pi, \sigma, p)$. -/
theorem partitionLogicalEntropy_inf_eq_cond_add_cond_add_mutual [Fintype U] [DecidableEq U]
    (π σ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    partitionLogicalEntropy (π ⊓ σ) p =
      condPartitionLogicalEntropy π σ p + condPartitionLogicalEntropy σ π p +
        mutualPartitionLogicalInfo π σ p := by
  have h1 := partitionLogicalEntropy_inf_eq_add_sub_mutual π σ p
  have h2 := partitionLogicalEntropy_eq_cond_add_mutual π σ p
  have h3 := partitionLogicalEntropy_eq_cond_add_mutual σ π p
  have hcomm := mutualPartitionLogicalInfo_comm π σ p
  linarith

private lemma sum_filter_eq_sum_univ_ite {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → ℝ) :
    ∑ x ∈ S, f x = ∑ x : α, if x ∈ S then f x else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma sum_inter_three_eq_inclExcl {α : Type*} [DecidableEq α]
    (A B C : Finset α) (f : α → ℝ) :
    ∑ x ∈ A ∩ B ∩ C, f x =
      ∑ x ∈ A ∪ B ∪ C, f x - ∑ x ∈ A, f x - ∑ x ∈ B, f x - ∑ x ∈ C, f x +
        ∑ x ∈ A ∩ B, f x + ∑ x ∈ A ∩ C, f x + ∑ x ∈ B ∩ C, f x := by
  have h1 : ∑ x ∈ (A ∪ B) ∪ C, f x + ∑ x ∈ (A ∪ B) ∩ C, f x =
      ∑ x ∈ A ∪ B, f x + ∑ x ∈ C, f x := Finset.sum_union_inter
  have h2 : ∑ x ∈ A ∪ B, f x + ∑ x ∈ A ∩ B, f x =
      ∑ x ∈ A, f x + ∑ x ∈ B, f x := Finset.sum_union_inter
  have h3 : ∑ x ∈ (A ∩ C) ∪ (B ∩ C), f x + ∑ x ∈ (A ∩ C) ∩ (B ∩ C), f x =
      ∑ x ∈ A ∩ C, f x + ∑ x ∈ B ∩ C, f x := Finset.sum_union_inter
  have hinter : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [Finset.union_inter_distrib_right] at h1
  rw [hinter] at h3
  linarith

/-- Three-partition inclusion-exclusion formula for `tripleMutualPartitionLogicalInfo`:
$m(\pi, \sigma, \tau, p) = h(\pi \sqcap \sigma \sqcap \tau, p) - h(\pi, p) - h(\sigma, p) -
h(\tau, p) + m(\pi, \sigma, p) + m(\pi, \tau, p) + m(\sigma, \tau, p)$. -/
theorem tripleMutualPartitionLogicalInfo_eq_inclExcl [Fintype U] [DecidableEq U]
    (π σ τ : _root_.Finpartition (Finset.univ : Finset U)) (p : U → ℝ) :
    tripleMutualPartitionLogicalInfo π σ τ p =
      partitionLogicalEntropy (π ⊓ σ ⊓ τ) p -
        partitionLogicalEntropy π p - partitionLogicalEntropy σ p -
        partitionLogicalEntropy τ p +
        mutualPartitionLogicalInfo π σ p + mutualPartitionLogicalInfo π τ p +
        mutualPartitionLogicalInfo σ τ p := by
  simp only [tripleMutualPartitionLogicalInfo_def, partitionLogicalEntropy_def,
    mutualPartitionLogicalInfo_def, ditset_inf]
  exact sum_inter_three_eq_inclExcl (ditset π) (ditset σ) (ditset τ) fun x ↦ p x.1 * p x.2

/-- **Positivity of mutual logical information via the Common Dits theorem**: if `π` and `σ` are
both non-indiscrete (`π ≠ ⊤` and `σ ≠ ⊤`) and `p u > 0` for all `u : U`, then
`0 < mutualPartitionLogicalInfo π σ p`. -/
theorem mutualPartitionLogicalInfo_pos_of_common_dit [Fintype U] [DecidableEq U]
    {π σ : _root_.Finpartition (Finset.univ : Finset U)} (hπ : π ≠ ⊤) (hσ : σ ≠ ⊤)
    {p : U → ℝ} (hp : ∀ u : U, 0 < p u) :
    0 < mutualPartitionLogicalInfo π σ p := by
  obtain ⟨x, hx⟩ := exists_mem_ditset_inter
    (ditset_nonempty_iff.2 hπ) (ditset_nonempty_iff.2 hσ)
  rw [mutualPartitionLogicalInfo_def]
  exact (mul_pos (hp x.1) (hp x.2)).trans_le
    (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hp y.1).le (hp y.2).le) hx)

/-! ### Random-variable compound logical entropies -/

section RandomVariables

variable {α β γ : Type*}

/-- Logical entropy $h(X) = h(X^{-1}, p)$ of a finite-valued random variable `X : U → α` with
respect to `p : U → ℝ`. -/
def rvLogicalEntropy [Fintype U] [DecidableEq U] [DecidableEq α]
    (X : U → α) (p : U → ℝ) : ℝ :=
  partitionLogicalEntropy (coimage X) p

/-- Definitional unfolding of `PaperLib.InformationTheory.rvLogicalEntropy`. -/
lemma rvLogicalEntropy_def [Fintype U] [DecidableEq U] [DecidableEq α]
    (X : U → α) (p : U → ℝ) :
    rvLogicalEntropy X p = partitionLogicalEntropy (coimage X) p := by
  rw [rvLogicalEntropy]

/-- Joint logical entropy $h(X, Y) = h(X^{-1} \sqcap Y^{-1}, p)$ of two random variables
`X : U → α` and `Y : U → β` with respect to `p : U → ℝ`. -/
def jointRVLogicalEntropy [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) (p : U → ℝ) : ℝ :=
  partitionLogicalEntropy (coimage X ⊓ coimage Y) p

/-- Definitional unfolding of `PaperLib.InformationTheory.jointRVLogicalEntropy`. -/
lemma jointRVLogicalEntropy_def [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) (p : U → ℝ) :
    jointRVLogicalEntropy X Y p =
      partitionLogicalEntropy (coimage X ⊓ coimage Y) p := by
  rw [jointRVLogicalEntropy]

/-- Conditional logical entropy $h(X \mid Y) = h(X^{-1} \mid Y^{-1}, p)$ of `X : U → α` given
`Y : U → β` with respect to `p : U → ℝ`. -/
def condRVLogicalEntropy [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) (p : U → ℝ) : ℝ :=
  condPartitionLogicalEntropy (coimage X) (coimage Y) p

/-- Definitional unfolding of `PaperLib.InformationTheory.condRVLogicalEntropy`. -/
lemma condRVLogicalEntropy_def [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) (p : U → ℝ) :
    condRVLogicalEntropy X Y p =
      condPartitionLogicalEntropy (coimage X) (coimage Y) p := by
  rw [condRVLogicalEntropy]

/-- Mutual logical information $m(X, Y) = m(X^{-1}, Y^{-1}, p)$ of two random variables
`X : U → α` and `Y : U → β` with respect to `p : U → ℝ`. -/
def mutualRVLogicalInfo [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) (p : U → ℝ) : ℝ :=
  mutualPartitionLogicalInfo (coimage X) (coimage Y) p

/-- Definitional unfolding of `PaperLib.InformationTheory.mutualRVLogicalInfo`. -/
lemma mutualRVLogicalInfo_def [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) (p : U → ℝ) :
    mutualRVLogicalInfo X Y p =
      mutualPartitionLogicalInfo (coimage X) (coimage Y) p := by
  rw [mutualRVLogicalInfo]

/-- Three-way mutual logical information $m(X, Y, Z) = m(X^{-1}, Y^{-1}, Z^{-1}, p)$ of three
random variables `X : U → α`, `Y : U → β`, and `Z : U → γ` with respect to `p : U → ℝ`. -/
def tripleMutualRVLogicalInfo [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : U → α) (Y : U → β) (Z : U → γ) (p : U → ℝ) : ℝ :=
  tripleMutualPartitionLogicalInfo (coimage X) (coimage Y) (coimage Z) p

/-- Definitional unfolding of `PaperLib.InformationTheory.tripleMutualRVLogicalInfo`. -/
lemma tripleMutualRVLogicalInfo_def [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : U → α) (Y : U → β) (Z : U → γ) (p : U → ℝ) :
    tripleMutualRVLogicalInfo X Y Z p =
      tripleMutualPartitionLogicalInfo (coimage X) (coimage Y) (coimage Z) p := by
  rw [tripleMutualRVLogicalInfo]

/-- Joint logical entropy `jointRVLogicalEntropy X Y p` equals the logical entropy of the paired
random variable `fun u ↦ (X u, Y u)`. -/
theorem jointRVLogicalEntropy_eq_prodMk [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ) :
    jointRVLogicalEntropy X Y p = rvLogicalEntropy (fun u ↦ (X u, Y u)) p := by
  rw [jointRVLogicalEntropy_def, rvLogicalEntropy_def, coimage_prodMk]

/-- Direct summation formula for `rvLogicalEntropy`:
$h(X) = \sum_{(u, v) \in U \times U,\, X(u) \neq X(v)} p(u) p(v)$. -/
theorem rvLogicalEntropy_eq_sum [Fintype U] [DecidableEq U] [DecidableEq α]
    (X : U → α) (p : U → ℝ) :
    rvLogicalEntropy X p =
      ∑ x ∈ Finset.univ.filter (fun x : U × U ↦ X x.1 ≠ X x.2), p x.1 * p x.2 := by
  rw [rvLogicalEntropy_def, partitionLogicalEntropy_def]
  congr 1
  ext x
  simp

/-- Direct summation formula for `jointRVLogicalEntropy`:
$h(X, Y) = \sum_{(u, v) \in U \times U,\, X(u) \neq X(v) \text{ or } Y(u) \neq Y(v)} p(u) p(v)$. -/
theorem jointRVLogicalEntropy_eq_sum [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ) :
    jointRVLogicalEntropy X Y p =
      ∑ x ∈ Finset.univ.filter (fun x : U × U ↦ X x.1 ≠ X x.2 ∨ Y x.1 ≠ Y x.2),
        p x.1 * p x.2 := by
  rw [jointRVLogicalEntropy_def, partitionLogicalEntropy_def]
  congr 1
  ext x
  simp

/-- Direct summation formula for `condRVLogicalEntropy`:
$h(X \mid Y) = \sum_{(u, v) \in U \times U,\, X(u) \neq X(v) \text{ and } Y(u) = Y(v)}
p(u) p(v)$. -/
theorem condRVLogicalEntropy_eq_sum [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ) :
    condRVLogicalEntropy X Y p =
      ∑ x ∈ Finset.univ.filter (fun x : U × U ↦ X x.1 ≠ X x.2 ∧ Y x.1 = Y x.2),
        p x.1 * p x.2 := by
  rw [condRVLogicalEntropy_def, condPartitionLogicalEntropy_def]
  congr 1
  ext x
  simp

/-- Direct summation formula for `mutualRVLogicalInfo`:
$m(X, Y) = \sum_{(u, v) \in U \times U,\, X(u) \neq X(v) \text{ and } Y(u) \neq Y(v)} p(u) p(v)$. -/
theorem mutualRVLogicalInfo_eq_sum [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ) :
    mutualRVLogicalInfo X Y p =
      ∑ x ∈ Finset.univ.filter (fun x : U × U ↦ X x.1 ≠ X x.2 ∧ Y x.1 ≠ Y x.2),
        p x.1 * p x.2 := by
  rw [mutualRVLogicalInfo_def, mutualPartitionLogicalInfo_def]
  congr 1
  ext x
  simp

/-- Direct summation formula for `tripleMutualRVLogicalInfo`:
$m(X, Y, Z) = \sum_{(u, v) \in U \times U,\, X(u) \neq X(v),\, Y(u) \neq Y(v),\, Z(u) \neq Z(v)}
p(u) p(v)$. -/
theorem tripleMutualRVLogicalInfo_eq_sum [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : U → α) (Y : U → β) (Z : U → γ) (p : U → ℝ) :
    tripleMutualRVLogicalInfo X Y Z p =
      ∑ x ∈ Finset.univ.filter
          (fun x : U × U ↦ X x.1 ≠ X x.2 ∧ Y x.1 ≠ Y x.2 ∧ Z x.1 ≠ Z x.2),
        p x.1 * p x.2 := by
  rw [tripleMutualRVLogicalInfo_def, tripleMutualPartitionLogicalInfo_def]
  congr 1
  ext x
  simp

/-- Fiber-law identity for `rvLogicalEntropy`: when `∑ u, p u = 1`, `rvLogicalEntropy X p` equals
`1 - ∑ a ∈ Finset.univ.image X, (∑ u ∈ Finset.univ.filter (fun u ↦ X u = a), p u) ^ 2`. -/
theorem rvLogicalEntropy_eq_one_sub_sum_fiber_sq [Fintype U] [DecidableEq U] [DecidableEq α]
    (X : U → α) {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    rvLogicalEntropy X p =
      1 - ∑ a ∈ Finset.univ.image X,
        (∑ u ∈ Finset.univ.filter (fun u ↦ X u = a), p u) ^ 2 := by
  rw [rvLogicalEntropy_def, partitionLogicalEntropy_eq_one_sub_sum_blockProb_sq _ hp,
    parts_coimage]
  congr 1
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [blockProb_def]
  · intro a₁ ha₁ a₂ _ha₂ heq
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ha₁
    have hu : u ∈ Finset.univ.filter (fun w ↦ X w = X u) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩
    dsimp only at heq
    rw [heq, Finset.mem_filter] at hu
    exact hu.2

@[simp, grind =]
lemma condRVLogicalEntropy_self [Fintype U] [DecidableEq U] [DecidableEq α]
    (X : U → α) (p : U → ℝ) :
    condRVLogicalEntropy X X p = 0 :=
  condPartitionLogicalEntropy_self _ p

@[simp, grind =]
lemma mutualRVLogicalInfo_self [Fintype U] [DecidableEq U] [DecidableEq α]
    (X : U → α) (p : U → ℝ) :
    mutualRVLogicalInfo X X p = rvLogicalEntropy X p :=
  mutualPartitionLogicalInfo_self _ p

/-- Symmetry of mutual logical information for random variables. -/
theorem mutualRVLogicalInfo_comm [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) (p : U → ℝ) :
    mutualRVLogicalInfo X Y p = mutualRVLogicalInfo Y X p :=
  mutualPartitionLogicalInfo_comm _ _ p

/-- Random-variable logical entropy is nonnegative for nonnegative `p`. -/
theorem rvLogicalEntropy_nonneg [Fintype U] [DecidableEq U] [DecidableEq α]
    (X : U → α) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ rvLogicalEntropy X p :=
  partitionLogicalEntropy_nonneg _ hp

/-- Joint random-variable logical entropy is nonnegative for nonnegative `p`. -/
theorem jointRVLogicalEntropy_nonneg [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ jointRVLogicalEntropy X Y p :=
  partitionLogicalEntropy_nonneg _ hp

/-- Conditional random-variable logical entropy is nonnegative for nonnegative `p`. -/
theorem condRVLogicalEntropy_nonneg [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ condRVLogicalEntropy X Y p :=
  condPartitionLogicalEntropy_nonneg _ _ hp

/-- Mutual random-variable logical information is nonnegative for nonnegative `p`. -/
theorem mutualRVLogicalInfo_nonneg [Fintype U] [DecidableEq U] [DecidableEq α] [DecidableEq β]
    (X : U → α) (Y : U → β) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ mutualRVLogicalInfo X Y p :=
  mutualPartitionLogicalInfo_nonneg _ _ hp

/-- Three-way mutual random-variable logical information is nonnegative for nonnegative `p`. -/
theorem tripleMutualRVLogicalInfo_nonneg [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : U → α) (Y : U → β) (Z : U → γ) {p : U → ℝ} (hp : ∀ u : U, 0 ≤ p u) :
    0 ≤ tripleMutualRVLogicalInfo X Y Z p :=
  tripleMutualPartitionLogicalInfo_nonneg _ _ _ hp

/-- Random-variable Venn decomposition $h(X) = h(X \mid Y) + m(X, Y)$. -/
theorem rvLogicalEntropy_eq_cond_add_mutual [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ) :
    rvLogicalEntropy X p = condRVLogicalEntropy X Y p + mutualRVLogicalInfo X Y p :=
  partitionLogicalEntropy_eq_cond_add_mutual _ _ p

/-- Random-variable conditional identity $h(X \mid Y) = h(X, Y) - h(Y)$. -/
theorem condRVLogicalEntropy_eq_sub [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ) :
    condRVLogicalEntropy X Y p = jointRVLogicalEntropy X Y p - rvLogicalEntropy Y p :=
  condPartitionLogicalEntropy_eq_sub_inf _ _ p

/-- Random-variable Venn inclusion-exclusion identity:
$h(X, Y) = h(X) + h(Y) - m(X, Y)$. -/
theorem jointRVLogicalEntropy_eq_add_sub_mutual [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ) :
    jointRVLogicalEntropy X Y p =
      rvLogicalEntropy X p + rvLogicalEntropy Y p - mutualRVLogicalInfo X Y p :=
  partitionLogicalEntropy_inf_eq_add_sub_mutual _ _ p

/-- Random-variable disjoint Venn decomposition:
$h(X, Y) = h(X \mid Y) + h(Y \mid X) + m(X, Y)$. -/
theorem jointRVLogicalEntropy_eq_cond_add_cond_add_mutual [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ) :
    jointRVLogicalEntropy X Y p =
      condRVLogicalEntropy X Y p + condRVLogicalEntropy Y X p + mutualRVLogicalInfo X Y p :=
  partitionLogicalEntropy_inf_eq_cond_add_cond_add_mutual _ _ p

/-- Three-variable inclusion-exclusion identity for `tripleMutualRVLogicalInfo`:
$m(X, Y, Z) = h((X, Y), Z) - h(X) - h(Y) - h(Z) + m(X, Y) + m(X, Z) + m(Y, Z)$. -/
theorem tripleMutualRVLogicalInfo_eq_inclExcl [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : U → α) (Y : U → β) (Z : U → γ) (p : U → ℝ) :
    tripleMutualRVLogicalInfo X Y Z p =
      jointRVLogicalEntropy (fun u ↦ (X u, Y u)) Z p -
        rvLogicalEntropy X p - rvLogicalEntropy Y p - rvLogicalEntropy Z p +
        mutualRVLogicalInfo X Y p + mutualRVLogicalInfo X Z p + mutualRVLogicalInfo Y Z p := by
  rw [tripleMutualRVLogicalInfo_def, tripleMutualPartitionLogicalInfo_eq_inclExcl,
    jointRVLogicalEntropy_def, coimage_prodMk]
  rfl

private lemma sum_mul_comp_eq_sum_image {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (h : ι → ℝ) (g : κ → ℝ) :
    ∑ u : ι, h u * g (f u) =
      ∑ c ∈ Finset.univ.image f, (∑ u ∈ Finset.univ.filter (fun u ↦ f u = c), h u) * g c := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f)
    (fun u _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ u))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.1 hu).2]

private lemma sum_prod_mul_comp_eq_sum_image {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (p : ι → ℝ) (K : κ → κ → ℝ) :
    ∑ u : ι, ∑ v : ι, p u * (p v * K (f u) (f v)) =
      ∑ c₁ ∈ Finset.univ.image f, ∑ c₂ ∈ Finset.univ.image f,
        (∑ u ∈ Finset.univ.filter (fun u ↦ f u = c₁), p u) *
          (∑ v ∈ Finset.univ.filter (fun v ↦ f v = c₂), p v) * K c₁ c₂ := by
  have hinner : ∀ u : ι, ∑ v : ι, p u * (p v * K (f u) (f v)) =
      ∑ c₂ ∈ Finset.univ.image f,
        p u * ((∑ v ∈ Finset.univ.filter (fun v ↦ f v = c₂), p v) * K (f u) c₂) := fun u ↦ by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg (p u * ·) (sum_mul_comp_eq_sum_image f p (K (f u)))
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have houter : ∀ c₂ ∈ Finset.univ.image f,
      ∑ u : ι, p u * ((∑ v ∈ Finset.univ.filter (fun v ↦ f v = c₂), p v) * K (f u) c₂) =
        ∑ c₁ ∈ Finset.univ.image f,
          (∑ u ∈ Finset.univ.filter (fun u ↦ f u = c₁), p u) *
            (∑ v ∈ Finset.univ.filter (fun v ↦ f v = c₂), p v) * K c₁ c₂ := fun c₂ _ ↦ by
    rw [sum_mul_comp_eq_sum_image f p
      (fun c₁ ↦ (∑ v ∈ Finset.univ.filter (fun v ↦ f v = c₂), p v) * K c₁ c₂)]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl houter, Finset.sum_comm]

private lemma rvLogicalEntropy_eq_sum_image {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (W : ι → κ) (p : ι → ℝ) :
    rvLogicalEntropy W p =
      ∑ c₁ ∈ Finset.univ.image W, ∑ c₂ ∈ Finset.univ.image W,
        (∑ u ∈ Finset.univ.filter (fun u ↦ W u = c₁), p u) *
          (∑ v ∈ Finset.univ.filter (fun v ↦ W v = c₂), p v) *
          if c₁ ≠ c₂ then (1 : ℝ) else 0 := by
  rw [rvLogicalEntropy_eq_sum, sum_filter_eq_sum_univ_ite, Fintype.sum_prod_type]
  have hite : ∀ u v : ι,
      (if (u, v) ∈ Finset.univ.filter (fun x : ι × ι ↦ W x.1 ≠ W x.2) then p u * p v else 0) =
        p u * (p v * if W u ≠ W v then (1 : ℝ) else 0) := fun u v ↦ by
    by_cases hx : W u ≠ W v <;> simp [hx]
  simp_rw [hite]
  exact sum_prod_mul_comp_eq_sum_image W p (fun c₁ c₂ ↦ if c₁ ≠ c₂ then (1 : ℝ) else 0)

/-- **Multiplicativity of mutual logical information under stochastic independence**: if
`Pr(X = a, Y = b) = Pr(X = a) * Pr(Y = b)` for all `a, b`, then
`mutualRVLogicalInfo X Y p = rvLogicalEntropy X p * rvLogicalEntropy Y p`. -/
theorem mutualRVLogicalInfo_eq_mul_of_indep [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ)
    (hindep : ∀ (a : α) (b : β),
      (∑ u ∈ Finset.univ.filter (fun u ↦ X u = a ∧ Y u = b), p u) =
        (∑ u ∈ Finset.univ.filter (fun u ↦ X u = a), p u) *
          (∑ u ∈ Finset.univ.filter (fun u ↦ Y u = b), p u)) :
    mutualRVLogicalInfo X Y p = rvLogicalEntropy X p * rvLogicalEntropy Y p := by
  let pX : α → ℝ := fun a ↦ ∑ u ∈ Finset.univ.filter (fun u ↦ X u = a), p u
  let pY : β → ℝ := fun b ↦ ∑ u ∈ Finset.univ.filter (fun u ↦ Y u = b), p u
  let Z : U → α × β := fun u ↦ (X u, Y u)
  let pZ : α × β → ℝ := fun ab ↦ ∑ u ∈ Finset.univ.filter (fun u ↦ Z u = ab), p u
  have hpZ_eq : ∀ ab : α × β, pZ ab = pX ab.1 * pY ab.2 := fun ⟨a, b⟩ ↦ by
    simpa [pZ, Z, Prod.ext_iff] using hindep a b
  have hm : mutualRVLogicalInfo X Y p =
      ∑ z₁ ∈ Finset.univ.image Z, ∑ z₂ ∈ Finset.univ.image Z,
        pZ z₁ * pZ z₂ * if z₁.1 ≠ z₂.1 ∧ z₁.2 ≠ z₂.2 then (1 : ℝ) else 0 := by
    rw [mutualRVLogicalInfo_eq_sum, sum_filter_eq_sum_univ_ite, Fintype.sum_prod_type]
    have hite : ∀ u v : U,
        (if (u, v) ∈ Finset.univ.filter (fun x : U × U ↦ X x.1 ≠ X x.2 ∧ Y x.1 ≠ Y x.2)
          then p u * p v else 0) =
          p u * (p v * if (Z u).1 ≠ (Z v).1 ∧ (Z u).2 ≠ (Z v).2 then (1 : ℝ) else 0) :=
      fun u v ↦ by by_cases hx : X u ≠ X v ∧ Y u ≠ Y v <;> simp [Z, hx]
    simp_rw [hite]
    exact sum_prod_mul_comp_eq_sum_image Z p
      (fun z₁ z₂ ↦ if z₁.1 ≠ z₂.1 ∧ z₁.2 ≠ z₂.2 then (1 : ℝ) else 0)
  let sXY : Finset (α × β) := Finset.univ.image X ×ˢ Finset.univ.image Y
  have hsub : Finset.univ.image Z ⊆ sXY := by
    intro ⟨a, b⟩ hab
    obtain ⟨u, _, hu⟩ := Finset.mem_image.1 hab
    rw [← hu]
    exact Finset.mem_product.2
      ⟨Finset.mem_image_of_mem X (Finset.mem_univ u),
       Finset.mem_image_of_mem Y (Finset.mem_univ u)⟩
  have hpZ_zero : ∀ z : α × β, z ∉ Finset.univ.image Z → pZ z = 0 := fun z hz ↦ by
    have hemp : Finset.univ.filter (fun u ↦ Z u = z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hu
      exact hz (Finset.mem_image.2 ⟨u, Finset.mem_univ u, hu⟩)
    simp [pZ, hemp]
  have hm_prod : mutualRVLogicalInfo X Y p =
      ∑ z₁ ∈ sXY, ∑ z₂ ∈ sXY,
        pZ z₁ * pZ z₂ * if z₁.1 ≠ z₂.1 ∧ z₁.2 ≠ z₂.2 then (1 : ℝ) else 0 := by
    rw [hm, ← Finset.sum_subset hsub fun z₁ _ hz₁ ↦ by simp [hpZ_zero z₁ hz₁]]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    exact Finset.sum_subset hsub fun z₂ _ hz₂ ↦ by simp [hpZ_zero z₂ hz₂]
  rw [hm_prod, rvLogicalEntropy_eq_sum_image X p, rvLogicalEntropy_eq_sum_image Y p]
  simp_rw [hpZ_eq, sXY, Finset.sum_product]
  have hfactor : ∑ a ∈ Finset.univ.image X, ∑ b ∈ Finset.univ.image Y,
      ∑ a' ∈ Finset.univ.image X, ∑ b' ∈ Finset.univ.image Y,
        pX a * pY b * (pX a' * pY b') * (if a ≠ a' ∧ b ≠ b' then (1 : ℝ) else 0) =
      ∑ a ∈ Finset.univ.image X, ∑ a' ∈ Finset.univ.image X,
        ∑ b ∈ Finset.univ.image Y, ∑ b' ∈ Finset.univ.image Y,
          (pX a * pX a' * if a ≠ a' then (1 : ℝ) else 0) *
            (pY b * pY b' * if b ≠ b' then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    by_cases ha : a ≠ a' <;> by_cases hb : b ≠ b' <;> simp [ha, hb]
    ring
  rw [hfactor]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rfl

/-- Joint logical entropy of independent random variables:
$h(X, Y) = h(X) + h(Y) - h(X) h(Y)$. -/
theorem jointRVLogicalEntropy_eq_of_indep [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ)
    (hindep : ∀ (a : α) (b : β),
      (∑ u ∈ Finset.univ.filter (fun u ↦ X u = a ∧ Y u = b), p u) =
        (∑ u ∈ Finset.univ.filter (fun u ↦ X u = a), p u) *
          (∑ u ∈ Finset.univ.filter (fun u ↦ Y u = b), p u)) :
    jointRVLogicalEntropy X Y p =
      rvLogicalEntropy X p + rvLogicalEntropy Y p -
        rvLogicalEntropy X p * rvLogicalEntropy Y p := by
  rw [jointRVLogicalEntropy_eq_add_sub_mutual, mutualRVLogicalInfo_eq_mul_of_indep X Y p hindep]

/-- Conditional logical entropy of independent random variables:
$h(X \mid Y) = h(X)(1 - h(Y))$. -/
theorem condRVLogicalEntropy_eq_mul_one_sub_of_indep [Fintype U] [DecidableEq U]
    [DecidableEq α] [DecidableEq β] (X : U → α) (Y : U → β) (p : U → ℝ)
    (hindep : ∀ (a : α) (b : β),
      (∑ u ∈ Finset.univ.filter (fun u ↦ X u = a ∧ Y u = b), p u) =
        (∑ u ∈ Finset.univ.filter (fun u ↦ X u = a), p u) *
          (∑ u ∈ Finset.univ.filter (fun u ↦ Y u = b), p u)) :
    condRVLogicalEntropy X Y p = rvLogicalEntropy X p * (1 - rvLogicalEntropy Y p) := by
  have h1 := rvLogicalEntropy_eq_cond_add_mutual X Y p
  have h2 := mutualRVLogicalInfo_eq_mul_of_indep X Y p hindep
  linarith

end RandomVariables

end PartitionEntropy

/-! ### 3. Dit-bit transform, Shannon comparison, and directed logical divergence -/

noncomputable section DitBitAndDivergence

variable {U : Type*}

/-- Base-2 discrete Shannon entropy $H(p) = \sum_{u \in U} p(u) \log_2(1 / p(u))$ of `p : U → ℝ` on
a finite type `U` (with $0 \log_2(1 / 0) = 0$). -/
def shannonEntropyBase2 [Fintype U] (p : U → ℝ) : ℝ :=
  ∑ u, p u * Real.logb 2 (1 / p u)

/-- Definitional unfolding of `PaperLib.InformationTheory.shannonEntropyBase2`. -/
lemma shannonEntropyBase2_def [Fintype U] (p : U → ℝ) :
    shannonEntropyBase2 p = ∑ u, p u * Real.logb 2 (1 / p u) := by
  rw [shannonEntropyBase2]

/-- Base-2 Shannon entropy equals `(Real.log 2)⁻¹ * finiteShannonEntropy p`. -/
theorem shannonEntropyBase2_eq_inv_log_two_mul_finiteShannonEntropy [Fintype U] (p : U → ℝ) :
    shannonEntropyBase2 p = (Real.log 2)⁻¹ * finiteShannonEntropy p := by
  rw [shannonEntropyBase2_def, finiteShannonEntropy_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Real.logb, one_div, Real.log_inv]
  ring

/-- Bridge between `PaperLib.InformationTheory.shannonEntropyBase2` on `p.toProbDist` and
`InformationTheory.pmfEntropyBase 2 p`. -/
theorem shannonEntropyBase2_eq_pmfEntropyBase [Fintype U] (p : PMF U) :
    shannonEntropyBase2 p.toProbDist = pmfEntropyBase 2 p := by
  rw [shannonEntropyBase2_def, pmfEntropyBase_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [PMF.toProbDist_apply, Real.negMulLog_def, Real.logb, one_div, Real.log_inv]
  dsimp only
  norm_num
  ring

end DitBitAndDivergence

end InformationTheory

namespace ProbabilityTheory

/-- Bridge between `PaperLib.InformationTheory.shannonEntropyBase2` and
`InformationTheory.pmfEntropyBase 2` for a finite probability distribution. -/
theorem IsProbDist.shannonEntropyBase2_eq_pmfEntropyBase
    {U : Type*} [Fintype U] {p : U → ℝ} (hp : IsProbDist p) :
    InformationTheory.shannonEntropyBase2 p = pmfEntropyBase 2 hp.toPMF := by
  have h := InformationTheory.shannonEntropyBase2_eq_pmfEntropyBase hp.toPMF
  rwa [hp.toProbDist_toPMF] at h

end ProbabilityTheory

namespace InformationTheory

noncomputable section DitBitAndDivergence

variable {U : Type*}

/-- Logical entropy of the uniform distribution on a finite type of cardinality `2 ^ m` equals
`1 - (2 : ℝ)⁻¹ ^ m`. -/
theorem logicalEntropy_uniform_two_pow [Fintype U] {m : ℕ} (hcard : Fintype.card U = 2 ^ m) :
    logicalEntropy (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) = 1 - (2 : ℝ)⁻¹ ^ m := by
  have _ : Nonempty U := Fintype.card_pos_iff.mp (hcard ▸ pow_pos (by decide) m)
  rw [logicalEntropy_uniform, hcard]
  push_cast
  rw [inv_pow]

/-- Base-2 Shannon entropy of the uniform distribution on a finite type of cardinality `2 ^ m`
equals `m`. -/
theorem shannonEntropyBase2_uniform_two_pow [Fintype U] {m : ℕ} (hcard : Fintype.card U = 2 ^ m) :
    shannonEntropyBase2 (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) = m := by
  have _ : Nonempty U := Fintype.card_pos_iff.mp (hcard ▸ pow_pos (by decide) m)
  have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shannonEntropyBase2_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, one_div, inv_inv, hcard]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Pointwise natural-logarithm dit-bit inequality: `1 - x ≤ -Real.log x` for all `0 < x`. -/
theorem one_sub_le_neg_log {x : ℝ} (hx : 0 < x) :
    1 - x ≤ -Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).trans_eq
    (by norm_num)

/-- Pointwise base-2 dit-bit inequality: `1 - x ≤ Real.logb 2 (1 / x)` for `0 < x ≤ 1`. -/
theorem one_sub_le_logb_two {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 - x ≤ Real.logb 2 (1 / x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneg_nn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
  have hdiv : -Real.log x ≤ -Real.log x / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right hneg_nn log_two_lt_one.le)
  rw [Real.logb, one_div, Real.log_inv]
  exact (one_sub_le_neg_log hx0).trans hdiv

/-- Pointwise equality characterization in the base-2 dit-bit inequality for `0 < x ≤ 1`:
`1 - x = Real.logb 2 (1 / x) ↔ x = 1`. -/
theorem one_sub_eq_logb_two_iff {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 - x = Real.logb 2 (1 / x) ↔ x = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt1 : 1 - x < -Real.log x := by linarith [Real.log_lt_sub_one_of_pos hx0 hne]
  have hneg_nn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
  have hdiv : -Real.log x ≤ Real.logb 2 (1 / x) := by
    rw [Real.logb, one_div, Real.log_inv]
    exact (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right hneg_nn log_two_lt_one.le)
  linarith

/-- Logical entropy of a finite probability distribution is bounded above by its natural-base
Shannon entropy: `logicalEntropy p ≤ finiteShannonEntropy p`. -/
theorem logicalEntropy_le_finiteShannonEntropy [Fintype U] {p : U → ℝ} (hp : IsProbDist p) :
    logicalEntropy p ≤ finiteShannonEntropy p := by
  rw [logicalEntropy_eq_sum_mul_one_sub hp.sum_eq_one, finiteShannonEntropy_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rcases eq_or_lt_of_le (hp.nonneg u) with hu0 | hupos
  · simp [← hu0]
  · rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (one_sub_le_neg_log hupos) hupos.le

/-- Logical entropy of a finite probability distribution is bounded above by its base-2 Shannon
entropy: `logicalEntropy p ≤ shannonEntropyBase2 p`. -/
theorem logicalEntropy_le_shannonEntropyBase2 [Fintype U] {p : U → ℝ} (hp : IsProbDist p) :
    logicalEntropy p ≤ shannonEntropyBase2 p := by
  rw [logicalEntropy_eq_sum_mul_one_sub hp.sum_eq_one, shannonEntropyBase2_def]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rcases eq_or_lt_of_le (hp.nonneg u) with hu0 | hupos
  · simp [← hu0]
  · exact mul_le_mul_of_nonneg_left (one_sub_le_logb_two hupos (hp.le_one u)) hupos.le

/-- Equality characterization between logical entropy and base-2 Shannon entropy for a finite
probability distribution: `logicalEntropy p = shannonEntropyBase2 p ↔ ∃ a : U, p a = 1`. -/
theorem logicalEntropy_eq_shannonEntropyBase2_iff [Fintype U] {p : U → ℝ} (hp : IsProbDist p) :
    logicalEntropy p = shannonEntropyBase2 p ↔ ∃ a : U, p a = 1 := by
  constructor
  · intro heq
    rw [logicalEntropy_eq_sum_mul_one_sub hp.sum_eq_one, shannonEntropyBase2_def] at heq
    have hpt : ∀ u ∈ (Finset.univ : Finset U),
        p u * (1 - p u) ≤ p u * Real.logb 2 (1 / p u) := fun u _ ↦ by
      rcases eq_or_lt_of_le (hp.nonneg u) with hu0 | hupos
      · simp [← hu0]
      · exact mul_le_mul_of_nonneg_left (one_sub_le_logb_two hupos (hp.le_one u)) hupos.le
    have hall := (Finset.sum_eq_sum_iff_of_le hpt).mp heq
    obtain ⟨a, hapos⟩ := hp.exists_pos
    have haeq := mul_left_cancel₀ hapos.ne' (hall a (Finset.mem_univ a))
    exact ⟨a, (one_sub_eq_logb_two_iff hapos (hp.le_one a)).mp haeq⟩
  · rintro ⟨a, ha⟩
    have h0 : logicalEntropy p = 0 := (logicalEntropy_eq_zero_iff hp).mpr ⟨a, ha⟩
    have hs0 : shannonEntropyBase2 p = 0 := by
      rw [shannonEntropyBase2_def,
        Fintype.sum_eq_single a fun u hu ↦ by simp [eq_zero_of_isProbDist_of_apply_eq_one hp ha hu],
        ha]
      simp
    linarith

/-- Directed logical divergence $d^*(p \parallel q) = \sum_{u \in U} (q(u) - p(u))^2 / q(u)$
(Pearson $\chi^2$-divergence) between `p, q : U → ℝ`. -/
def directedLogicalDiv [Fintype U] (p q : U → ℝ) : ℝ :=
  ∑ u, (q u - p u) ^ 2 / q u

/-- Definitional unfolding of `PaperLib.InformationTheory.directedLogicalDiv`. -/
lemma directedLogicalDiv_def [Fintype U] (p q : U → ℝ) :
    directedLogicalDiv p q = ∑ u, (q u - p u) ^ 2 / q u := by
  rw [directedLogicalDiv]

/-- Directed logical divergence of any weight function from itself is `0`. -/
@[simp, grind =]
theorem directedLogicalDiv_self [Fintype U] (p : U → ℝ) :
    directedLogicalDiv p p = 0 := by
  simp [directedLogicalDiv_def]

/-- Ratio-difference representation of directed logical divergence: when `∑ u, p u = 1`,
`∑ u, q u = 1`, and `0 < q u` for all `u`,
`directedLogicalDiv p q = ∑ u, p u * (p u / q u - 1)`. -/
theorem directedLogicalDiv_eq_sum_mul_sub_one [Fintype U] {p q : U → ℝ}
    (hp : ∑ u : U, p u = 1) (hq : ∑ u : U, q u = 1) (hqpos : ∀ u : U, 0 < q u) :
    directedLogicalDiv p q = ∑ u, p u * (p u / q u - 1) := by
  rw [directedLogicalDiv_def]
  have hterm : ∀ u : U,
      (q u - p u) ^ 2 / q u = (q u - p u) + p u * (p u / q u - 1) := fun u ↦ by
    have hqu : q u ≠ 0 := (hqpos u).ne'
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq, hp, sub_self, zero_add]

/-- Squared-ratio representation of directed logical divergence: when `∑ u, p u = 1`,
`∑ u, q u = 1`, and `0 < q u` for all `u`,
`directedLogicalDiv p q = (∑ u, p u ^ 2 / q u) - 1`. -/
theorem directedLogicalDiv_eq_sum_sq_div_sub_one [Fintype U] {p q : U → ℝ}
    (hp : ∑ u : U, p u = 1) (hq : ∑ u : U, q u = 1) (hqpos : ∀ u : U, 0 < q u) :
    directedLogicalDiv p q = (∑ u, p u ^ 2 / q u) - 1 := by
  rw [directedLogicalDiv_eq_sum_mul_sub_one hp hq hqpos]
  have hterm : ∀ u : U, p u * (p u / q u - 1) = p u ^ 2 / q u - p u := fun u ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib, hp]

/-- Directed logical divergence is nonnegative whenever `0 ≤ q u` for all `u`. -/
theorem directedLogicalDiv_nonneg [Fintype U] (p : U → ℝ) {q : U → ℝ} (hq : ∀ u : U, 0 ≤ q u) :
    0 ≤ directedLogicalDiv p q :=
  Finset.sum_nonneg fun u _ ↦ div_nonneg (sq_nonneg _) (hq u)

/-- Definiteness of directed logical divergence: when `0 < q u` for all `u`,
`directedLogicalDiv p q = 0 ↔ p = q`. -/
theorem directedLogicalDiv_eq_zero_iff [Fintype U] {p q : U → ℝ} (hq : ∀ u : U, 0 < q u) :
    directedLogicalDiv p q = 0 ↔ p = q := by
  rw [directedLogicalDiv_def, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    div_nonneg (sq_nonneg _) (hq u).le]
  refine ⟨fun h ↦ funext fun u ↦ ?_, fun h ↦ by subst h; simp⟩
  have hdiv : (q u - p u) ^ 2 / q u = 0 := h u (Finset.mem_univ u)
  have hsq : (q u - p u) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right (hq u).ne'
  linarith [sq_eq_zero_iff.mp hsq]

/-- Directed logical divergence from the uniform distribution in terms of squared Euclidean
deviation: `directedLogicalDiv p (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) =
(Fintype.card U : ℝ) * ∑ u : U, (p u - (Fintype.card U : ℝ)⁻¹) ^ 2`. -/
theorem directedLogicalDiv_uniform_eq_card_mul_sum_sq [Fintype U] (p : U → ℝ) :
    directedLogicalDiv p (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) =
      (Fintype.card U : ℝ) * ∑ u : U, (p u - (Fintype.card U : ℝ)⁻¹) ^ 2 := by
  rw [directedLogicalDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [div_inv_eq_mul]
  ring

/-- Directed logical divergence from the uniform distribution in terms of logical entropy: when
`∑ u, p u = 1`, `directedLogicalDiv p (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) =
(Fintype.card U : ℝ) * ((1 - (Fintype.card U : ℝ)⁻¹) - logicalEntropy p)`. -/
theorem directedLogicalDiv_uniform [Fintype U] [Nonempty U]
    {p : U → ℝ} (hp : ∑ u : U, p u = 1) :
    directedLogicalDiv p (fun _ : U ↦ (Fintype.card U : ℝ)⁻¹) =
      (Fintype.card U : ℝ) * ((1 - (Fintype.card U : ℝ)⁻¹) - logicalEntropy p) := by
  rw [directedLogicalDiv_uniform_eq_card_mul_sum_sq, sq_sub_uniform_sum_eq hp]

end DitBitAndDivergence

end InformationTheory

end PaperLib
