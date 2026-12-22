module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Bounded-Offspring Multitype Stochastic Substitution Processes

Bounded-offspring multitype branching and stochastic substitution processes in discrete time:
additive convolution powers on `PMF`, finite-type branching step kernels with moment and generating
function identities, `IsStochasticSubstitutionProcess` with conditioning, shift, and conditional
moment identities, the canonical `Measure.infinitePi` realization, and `Fin 2` witnesses.

## Main declarations

- `ProbabilityTheory.addConvPMF`, `ProbabilityTheory.natConvPMF`, `ProbabilityTheory.branchStepPMF`,
  `ProbabilityTheory.finite_support_branchStepPMF`,
  `ProbabilityTheory.tsum_branchStepPMF_mul_dotProduct`,
  `ProbabilityTheory.tsum_branchStepPMF_sq_sub_mean`,
  `ProbabilityTheory.tsum_branchStepPMF_sq_sub_mean_le`,
  `ProbabilityTheory.tsum_branchStepPMF_exp_mul`, `ProbabilityTheory.tsum_branchStepPMF_prod_pow`.
- `ProbabilityTheory.offspringMeanMatrix`, `ProbabilityTheory.IsStochasticSubstitutionProcess`,
  `ProbabilityTheory.isStochasticSubstitutionProcess_cond`,
  `ProbabilityTheory.isStochasticSubstitutionProcess_shift`,
  `ProbabilityTheory.ae_mem_support_branchStepPMF`, `ProbabilityTheory.memLp_sum_of_memLp_zero`,
  `ProbabilityTheory.setIntegral_comp_succ_eq`,
  `ProbabilityTheory.integral_sq_dotProduct_succ_sub_mulVec_le`.
- `ProbabilityTheory.CanonicalSubstSample`, `ProbabilityTheory.canonicalSubstMeasure`,
  `ProbabilityTheory.canonicalSubstFiltration`, `ProbabilityTheory.canonicalSubstStep`,
  `ProbabilityTheory.canonicalSubstProcess`,
  `ProbabilityTheory.isStochasticSubstitutionProcess_canonicalSubstProcess`.
- `ProbabilityTheory.exists_fin2_isStochasticSubstitutionProcess`,
  `ProbabilityTheory.exists_fin2_not_isStochasticSubstitutionProcess`.

## References

* Nero Ziyu Li, Thomas Britz, *On the scale-freeness of random colored substitution networks*,
  arXiv:2109.14463 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Convolution powers and branching step transition kernels -/

section BranchStepKernel
section AddConvPMF
variable {M : Type*} [AddCommMonoid M]

/-- Additive convolution of two probability mass functions on an additive commutative monoid. -/
def addConvPMF (μ ν : PMF M) : PMF M := μ.bind fun x ↦ ν.map (fun y ↦ x + y)

theorem addConvPMF_def (μ ν : PMF M) : addConvPMF μ ν = μ.bind fun x ↦ ν.map (fun y ↦ x + y) := rfl

@[simp] theorem pure_zero_addConvPMF (μ : PMF M) : addConvPMF (PMF.pure 0) μ = μ := by
  simp only [addConvPMF_def, PMF.pure_bind, zero_add]; exact PMF.map_id μ

@[simp] theorem addConvPMF_pure_zero (μ : PMF M) : addConvPMF μ (PMF.pure 0) = μ := by
  simp [addConvPMF_def, PMF.map]

/-- Additive `PMF` convolution is commutative. -/
theorem addConvPMF_comm (μ ν : PMF M) : addConvPMF μ ν = addConvPMF ν μ := by
  simp only [addConvPMF_def, PMF.map, Function.comp_def]; rw [PMF.bind_comm]
  exact congr_arg (ν.bind ·) (funext fun y ↦ congr_arg (μ.bind ·) (funext fun x ↦ by rw [add_comm]))

/-- Additive `PMF` convolution is associative. -/
theorem addConvPMF_assoc (μ ν ρ : PMF M) :
    addConvPMF (addConvPMF μ ν) ρ = addConvPMF μ (addConvPMF ν ρ) := by
  simp only [addConvPMF_def, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, add_assoc]

/-- Commutativity instance for `addConvPMF`. -/
instance instCommutativeAddConvPMF : Std.Commutative (addConvPMF (M := M)) := ⟨addConvPMF_comm⟩

/-- Associativity instance for `addConvPMF`. -/
instance instAssociativeAddConvPMF : Std.Associative (addConvPMF (M := M)) := ⟨addConvPMF_assoc⟩

/-- The `m`-fold additive convolution power of `ν : PMF M` on an additive commutative monoid `M`. -/
def natConvPMF : ℕ → PMF M → PMF M | 0, _ => PMF.pure 0 | m + 1, ν => addConvPMF (natConvPMF m ν) ν

@[simp, grind =] theorem natConvPMF_zero (ν : PMF M) : natConvPMF 0 ν = PMF.pure 0 := rfl

@[simp, grind =] theorem natConvPMF_succ (m : ℕ) (ν : PMF M) :
    natConvPMF (m + 1) ν = addConvPMF (natConvPMF m ν) ν := rfl

theorem natConvPMF_def (m : ℕ) (ν : PMF M) :
    natConvPMF m ν = Nat.rec (PMF.pure 0) (fun _ acc ↦ addConvPMF acc ν) m := by
  induction m <;> simp_all

theorem natConvPMF_one (ν : PMF M) : natConvPMF 1 ν = ν := by simp [natConvPMF]

/-- Addition law for additive `PMF` convolution powers. -/
theorem natConvPMF_add (m n : ℕ) (ν : PMF M) :
    natConvPMF (m + n) ν = addConvPMF (natConvPMF m ν) (natConvPMF n ν) := by
  induction n with | zero => simp | succ n ih =>
    rw [← add_assoc, natConvPMF_succ, ih, natConvPMF_succ, addConvPMF_assoc]

private lemma finite_support_addConvPMF {μ ν : PMF M} (hμ : μ.support.Finite)
    (hν : ν.support.Finite) : (addConvPMF μ ν).support.Finite := by
  rw [addConvPMF_def, PMF.support_bind]; exact hμ.biUnion fun _ _ ↦ by
    rw [PMF.support_map]; exact hν.image _

private lemma finite_support_natConvPMF (m : ℕ) {ν : PMF M} (hν : ν.support.Finite) :
    (natConvPMF m ν).support.Finite := by
  induction m with | zero => simp | succ _ ih => exact finite_support_addConvPMF ih hν

private lemma finset_fold_pure_zero {α : Type*} (s : Finset α) (f : α → PMF M)
    (hf : ∀ a ∈ s, f a = PMF.pure 0) : s.fold addConvPMF (PMF.pure 0) f = PMF.pure 0 := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.fold_insert ha, hf a (Finset.mem_insert_self a s),
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), pure_zero_addConvPMF]

private lemma finite_support_finset_fold {α : Type*} (s : Finset α) (f : α → PMF M)
    (hf : ∀ a ∈ s, (f a).support.Finite) : (s.fold addConvPMF (PMF.pure 0) f).support.Finite := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.fold_insert ha]; exact finite_support_addConvPMF (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tsum_pmf_mul_eq_sum_finset {α : Type*} (μ : PMF α) (s : Finset α)
    (hs : μ.support ⊆ s) (f : α → ℝ) :
    ∑' a : α, (μ a).toReal * f a = ∑ a ∈ s, (μ a).toReal * f a :=
  tsum_eq_sum fun a ha ↦ by
    have h0 : μ a = 0 := by by_contra hne; exact ha (hs ((μ.mem_support_iff a).mpr hne))
    simp [h0]

private lemma tsum_pmf_toReal_eq_sum {α : Type*} (μ : PMF α) (s : Finset α) (hs : μ.support ⊆ s) :
    ∑ a ∈ s, (μ a).toReal = 1 := by
  have h := tsum_pmf_mul_eq_sum_finset μ s hs (fun _ ↦ (1 : ℝ)); simp only [mul_one] at h
  have hsum : HasSum (fun a : α ↦ (μ a).toNNReal) 1 := by
    rw [← ENNReal.hasSum_coe]
    simpa [ENNReal.coe_toNNReal (μ.apply_ne_top _)] using μ.hasSum_coe_one
  exact h.symm.trans (NNReal.hasSum_coe.mpr hsum).tsum_eq

private lemma tsum_map_pmf_mul {α β : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (g : α → β) (f : β → ℝ) :
    ∑' b : β, ((μ.map g) b).toReal * f b = ∑' a : α, (μ a).toReal * f (g a) := by
  classical
  have hmap : (μ.map g).support.Finite := by rw [PMF.support_map]; exact hμ.image g
  rw [tsum_pmf_mul_eq_sum_finset (μ.map g) hmap.toFinset (by simp),
    tsum_pmf_mul_eq_sum_finset μ hμ.toFinset (by simp)]
  have hterm (b : β) :
      ((μ.map g) b).toReal = ∑ a ∈ hμ.toFinset, if b = g a then (μ a).toReal else 0 := by
    rw [PMF.map_apply, tsum_eq_sum (s := hμ.toFinset) fun a ha ↦ by
        by_contra hne; split_ifs at hne
        · exact ha (hμ.mem_toFinset.mpr ((μ.mem_support_iff a).mpr hne))
        · exact hne rfl,
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [μ.apply_ne_top])]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hterm, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (g a) (fun b _ hba ↦ by simp [hba]) fun hga ↦ (hga ?_).elim]; · simp
  rw [Set.Finite.mem_toFinset, PMF.support_map]; exact ⟨a, hμ.mem_toFinset.mp ha, rfl⟩

private lemma tsum_addConvPMF_mul_eq_double {μ ν : PMF M} (hμ : μ.support.Finite)
    (hν : ν.support.Finite) (f : M → ℝ) : ∑' z : M, (addConvPMF μ ν z).toReal * f z =
      ∑' x : M, (μ x).toReal * ∑' y : M, (ν y).toReal * f (x + y) := by
  classical
  have hconv := finite_support_addConvPMF hμ hν
  rw [tsum_pmf_mul_eq_sum_finset (addConvPMF μ ν) hconv.toFinset (by simp),
    tsum_pmf_mul_eq_sum_finset μ hμ.toFinset (by simp)]
  have hterm (z : M) : (addConvPMF μ ν z).toReal = ∑ x ∈ hμ.toFinset, (μ x).toReal *
      ∑ y ∈ hν.toFinset, if z = x + y then (ν y).toReal else 0 := by
    rw [addConvPMF_def, PMF.bind_apply, tsum_eq_sum (s := hμ.toFinset) fun x hx ↦ by
        by_contra hne
        exact hx (hμ.mem_toFinset.mpr ((μ.mem_support_iff x).mpr (mul_ne_zero_iff.mp hne).1)),
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [ENNReal.toReal_mul, PMF.map_apply,
      tsum_eq_sum (s := hν.toFinset) fun y hy ↦ by
        by_contra hne; split_ifs at hne
        · exact hy (hν.mem_toFinset.mpr ((ν.mem_support_iff y).mpr hne))
        · exact hne rfl,
      ENNReal.toReal_sum (fun y _ ↦ by split_ifs <;> simp [ν.apply_ne_top])]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  simp_rw [hterm, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, tsum_pmf_mul_eq_sum_finset ν hν.toFinset (by simp)]
  refine Finset.sum_congr rfl fun y hy ↦ ?_; simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (x + y) (fun z _ hzne ↦ by simp [hzne]) fun hxy ↦ (hxy ?_).elim]; · simp
  rw [Set.Finite.mem_toFinset, addConvPMF_def, PMF.mem_support_bind_iff]
  exact ⟨x, hμ.mem_toFinset.mp hx,
    (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hν.mem_toFinset.mp hy, rfl⟩⟩

private lemma tsum_addConvPMF_mul_of_add {μ ν : PMF M} (hμ : μ.support.Finite)
    (hν : ν.support.Finite) {g : M → ℝ} (hg_add : ∀ x y, g (x + y) = g x + g y) :
    ∑' z : M, (addConvPMF μ ν z).toReal * g z =
      (∑' x : M, (μ x).toReal * g x) + (∑' y : M, (ν y).toReal * g y) := by
  rw [tsum_addConvPMF_mul_eq_double hμ hν g, tsum_pmf_mul_eq_sum_finset μ hμ.toFinset (by simp)]
  have hinner (x : M) : ∑' y, (ν y).toReal * g (x + y) = g x + ∑' y, (ν y).toReal * g y := by
    rw [tsum_pmf_mul_eq_sum_finset ν hν.toFinset (by simp),
      tsum_pmf_mul_eq_sum_finset ν hν.toFinset (by simp)]
    simp_rw [hg_add x, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      tsum_pmf_toReal_eq_sum ν hν.toFinset (by simp), one_mul]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    tsum_pmf_toReal_eq_sum μ hμ.toFinset (by simp), one_mul,
    ← tsum_pmf_mul_eq_sum_finset μ hμ.toFinset (by simp)]

private lemma tsum_addConvPMF_sq_sub_of_add {μ ν : PMF M} (hμ : μ.support.Finite)
    (hν : ν.support.Finite) {g : M → ℝ} (hg_add : ∀ x y, g (x + y) = g x + g y) :
    let m₁ := ∑' x : M, (μ x).toReal * g x; let m₂ := ∑' y : M, (ν y).toReal * g y
    ∑' z : M, (addConvPMF μ ν z).toReal * (g z - (m₁ + m₂)) ^ 2 =
      (∑' x : M, (μ x).toReal * (g x - m₁) ^ 2) + (∑' y : M, (ν y).toReal * (g y - m₂) ^ 2) := by
  intro m₁ m₂; rw [tsum_addConvPMF_mul_eq_double hμ hν (fun z ↦ (g z - (m₁ + m₂)) ^ 2)]
  have hm₂ : ∑ y ∈ hν.toFinset, (ν y).toReal * (g y - m₂) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      tsum_pmf_toReal_eq_sum ν hν.toFinset (by simp), one_mul]
    linarith [tsum_pmf_mul_eq_sum_finset ν hν.toFinset (by simp) g]
  have hinner (x : M) : ∑' y : M, (ν y).toReal * (g (x + y) - (m₁ + m₂)) ^ 2 =
      (g x - m₁) ^ 2 + ∑' y : M, (ν y).toReal * (g y - m₂) ^ 2 := by
    rw [tsum_pmf_mul_eq_sum_finset ν hν.toFinset (by simp),
      tsum_pmf_mul_eq_sum_finset ν hν.toFinset (by simp)]
    simp_rw [show ∀ y, (g (x + y) - (m₁ + m₂)) ^ 2 =
      (g x - m₁) ^ 2 + 2 * (g x - m₁) * (g y - m₂) + (g y - m₂) ^ 2 from
        fun y ↦ by rw [hg_add x y]; ring, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      tsum_pmf_toReal_eq_sum ν hν.toFinset (by simp), one_mul]
    rw [show ∑ y ∈ hν.toFinset, (ν y).toReal * (2 * (g x - m₁) * (g y - m₂)) =
      2 * (g x - m₁) * ∑ y ∈ hν.toFinset, (ν y).toReal * (g y - m₂) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring, hm₂, mul_zero, add_zero]
  rw [tsum_pmf_mul_eq_sum_finset μ hμ.toFinset (by simp)]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    tsum_pmf_toReal_eq_sum μ hμ.toFinset (by simp), one_mul,
    ← tsum_pmf_mul_eq_sum_finset μ hμ.toFinset (by simp)]

private lemma tsum_addConvPMF_mul_of_mul {μ ν : PMF M} (hμ : μ.support.Finite)
    (hν : ν.support.Finite) {φ : M → ℝ} (hφ_mul : ∀ x y, φ (x + y) = φ x * φ y) :
    ∑' z : M, (addConvPMF μ ν z).toReal * φ z =
      (∑' x : M, (μ x).toReal * φ x) * (∑' y : M, (ν y).toReal * φ y) := by
  rw [tsum_addConvPMF_mul_eq_double hμ hν φ, tsum_pmf_mul_eq_sum_finset μ hμ.toFinset (by simp),
    tsum_pmf_mul_eq_sum_finset μ hμ.toFinset (by simp)]
  have hinner (x : M) : ∑' y, (ν y).toReal * φ (x + y) = φ x * ∑' y, (ν y).toReal * φ y := by
    rw [tsum_pmf_mul_eq_sum_finset ν hν.toFinset (by simp),
      tsum_pmf_mul_eq_sum_finset ν hν.toFinset (by simp), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hφ_mul]; ring
  simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul]

private lemma tsum_natConvPMF_mul_of_add (m : ℕ) {ν : PMF M} (hν : ν.support.Finite)
    {g : M → ℝ} (hg0 : g 0 = 0) (hg_add : ∀ x y, g (x + y) = g x + g y) :
    ∑' y, (natConvPMF m ν y).toReal * g y = (m : ℝ) * ∑' y, (ν y).toReal * g y := by
  induction m with
  | zero =>
    rw [natConvPMF_zero, tsum_eq_single 0 (fun y hy ↦ by simp [PMF.pure_apply_of_ne _ _ hy])]
    simp [hg0]
  | succ m ih =>
    rw [natConvPMF_succ, tsum_addConvPMF_mul_of_add (finite_support_natConvPMF m hν) hν hg_add,
      ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma tsum_fold_addConvPMF_mul_of_add {ι : Type*} (s : Finset ι) (f : ι → PMF M)
    (hf : ∀ i ∈ s, (f i).support.Finite) {g : M → ℝ} (hg0 : g 0 = 0)
    (hg_add : ∀ x y, g (x + y) = g x + g y) :
    ∑' y, (s.fold addConvPMF (PMF.pure 0) f y).toReal * g y =
      ∑ i ∈ s, ∑' y, (f i y).toReal * g y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.fold_empty, tsum_eq_single 0 (fun y hy ↦ by simp [PMF.pure_apply_of_ne _ _ hy])]
    simp [hg0]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, tsum_addConvPMF_mul_of_add (hf a (Finset.mem_insert_self a s))
      (finite_support_finset_fold _ _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hg_add,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

end AddConvPMF

/-- One-step branching transition kernel for a multitype substitution process. -/
def branchStepPMF {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (n : ι → ℕ) : PMF (ι → ℕ) :=
  Finset.univ.fold addConvPMF (PMF.pure 0) (fun i ↦ natConvPMF (n i) ((p i).map (offspring i)))

theorem branchStepPMF_def {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (n : ι → ℕ) :
    branchStepPMF p offspring n = Finset.univ.fold addConvPMF (PMF.pure 0)
      (fun i ↦ natConvPMF (n i) ((p i).map (offspring i))) := rfl

@[simp] theorem branchStepPMF_zero {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) :
    branchStepPMF p offspring 0 = PMF.pure 0 :=
  finset_fold_pure_zero _ _ fun _ _ ↦ natConvPMF_zero _

/-- Branching additivity of `branchStepPMF` in the parent population vector `m + n`. -/
theorem branchStepPMF_add {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (m n : ι → ℕ) :
    branchStepPMF p offspring (m + n) =
      addConvPMF (branchStepPMF p offspring m) (branchStepPMF p offspring n) := by
  suffices h : ∀ s : Finset ι,
      s.fold addConvPMF (PMF.pure 0) (fun i ↦ natConvPMF (m i + n i) ((p i).map (offspring i))) =
        addConvPMF
          (s.fold addConvPMF (PMF.pure 0) (fun i ↦ natConvPMF (m i) ((p i).map (offspring i))))
          (s.fold addConvPMF (PMF.pure 0) (fun i ↦ natConvPMF (n i) ((p i).map (offspring i)))) by
    simpa [branchStepPMF_def] using h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, Finset.fold_insert ha, ih, natConvPMF_add]
    set B := natConvPMF (n a) ((p a).map (offspring a))
    set S₁ := s.fold addConvPMF (PMF.pure 0) (fun i ↦ natConvPMF (m i) ((p i).map (offspring i)))
    set S₂ := s.fold addConvPMF (PMF.pure 0) (fun i ↦ natConvPMF (n i) ((p i).map (offspring i)))
    rw [addConvPMF_assoc, addConvPMF_assoc, ← addConvPMF_assoc B S₁ S₂,
      addConvPMF_comm B S₁, addConvPMF_assoc S₁ B S₂]

@[simp] theorem branchStepPMF_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (i₀ : ι) :
    branchStepPMF p offspring (Pi.single i₀ 1) = (p i₀).map (offspring i₀) := by
  rw [branchStepPMF_def, ← Finset.insert_erase (Finset.mem_univ i₀),
    Finset.fold_insert (Finset.notMem_erase i₀ _), finset_fold_pure_zero _ _ fun a ha ↦ by
      rw [Pi.single_eq_of_ne (Finset.mem_erase.mp ha).1, natConvPMF_zero],
    addConvPMF_pure_zero, Pi.single_eq_same, natConvPMF_one]

/-- `branchStepPMF p offspring n` has finite support whenever each choice type `κ i` is finite. -/
theorem finite_support_branchStepPMF {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Finite (κ i)] (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (n : ι → ℕ) :
    (branchStepPMF p offspring n).support.Finite :=
  finite_support_finset_fold _ _ fun _ _ ↦ finite_support_natConvPMF _
    (by rw [PMF.support_map]; exact Set.toFinite _)

section BranchStepIdentities
variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
  (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))

/-- Linear expectation identity for `branchStepPMF p offspring n` against any weight vector `w`. -/
theorem tsum_branchStepPMF_mul_dotProduct (n : ι → ℕ) (w : ι → ℝ) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ) * w j) =
      ∑ i, (n i : ℝ) * ∑ k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * w j := by
  let g : (ι → ℕ) → ℝ := fun y ↦ ∑ j, (y j : ℝ) * w j
  have hg_add (x y : ι → ℕ) : g (x + y) = g x + g y := by
    simp only [g, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hfs (i : ι) : ((p i).map (offspring i)).support.Finite := by
    rw [PMF.support_map]; exact Set.toFinite _
  rw [branchStepPMF_def, tsum_fold_addConvPMF_mul_of_add _ _
    (fun i _ ↦ finite_support_natConvPMF _ (hfs i)) (by simp [g]) hg_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_natConvPMF_mul_of_add _ (hfs i) (by simp [g]) hg_add,
    tsum_map_pmf_mul (Set.toFinite _) (offspring i) g, tsum_fintype]

/-- Exact variance / second central moment identity for `branchStepPMF p offspring n`. -/
theorem tsum_branchStepPMF_sq_sub_mean (n : ι → ℕ) (w : ι → ℝ) :
    let mean := ∑ i, (n i : ℝ) * ∑ k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * w j
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * ((∑ j, (y j : ℝ) * w j) - mean) ^ 2 =
      ∑ i, (n i : ℝ) * ∑ k, (p i k).toReal * ((∑ j, (offspring i k j : ℝ) * w j) -
        ∑ k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2 := by
  let g : (ι → ℕ) → ℝ := fun y ↦ ∑ j, (y j : ℝ) * w j
  have hg_add (x y : ι → ℕ) : g (x + y) = g x + g y := by
    simp only [g, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hfs (i : ι) : ((p i).map (offspring i)).support.Finite := by
    rw [PMF.support_map]; exact Set.toFinite _
  have hpure_var : ∑' y, (PMF.pure (0 : ι → ℕ) y).toReal *
      (g y - ∑' x, (PMF.pure (0 : ι → ℕ) x).toReal * g x) ^ 2 = 0 := by
    rw [tsum_eq_single 0 (fun y hy ↦ by simp [PMF.pure_apply_of_ne _ _ hy]),
      tsum_eq_single 0 (fun x hx ↦ by simp [PMF.pure_apply_of_ne _ _ hx])]; simp [g]
  have hvar_nat (m : ℕ) (ν : PMF (ι → ℕ)) (hν : ν.support.Finite) :
      ∑' y, (natConvPMF m ν y).toReal * (g y - ∑' x, (natConvPMF m ν x).toReal * g x) ^ 2 =
        (m : ℝ) * ∑' y, (ν y).toReal * (g y - ∑' x, (ν x).toReal * g x) ^ 2 := by
    induction m with
    | zero => rw [natConvPMF_zero, hpure_var]; simp
    | succ m ih =>
      rw [natConvPMF_succ, tsum_addConvPMF_mul_of_add (finite_support_natConvPMF m hν) hν hg_add,
        tsum_addConvPMF_sq_sub_of_add (finite_support_natConvPMF m hν) hν hg_add, ih,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hfold (s : Finset ι) :
      ∑' y, (s.fold addConvPMF (PMF.pure 0)
        (fun i ↦ natConvPMF (n i) ((p i).map (offspring i))) y).toReal *
          (g y - ∑' x, (s.fold addConvPMF (PMF.pure 0)
            (fun i ↦ natConvPMF (n i) ((p i).map (offspring i))) x).toReal * g x) ^ 2 =
        ∑ i ∈ s, (n i : ℝ) * ∑ k, (p i k).toReal *
          (g (offspring i k) - ∑ k', (p i k').toReal * g (offspring i k')) ^ 2 := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.fold_empty, Finset.sum_empty, hpure_var]
    | insert a s ha ih =>
      have hfs_s := finite_support_finset_fold s
        (fun i ↦ natConvPMF (n i) ((p i).map (offspring i)))
        fun i _ ↦ finite_support_natConvPMF _ (hfs i)
      rw [Finset.fold_insert ha, tsum_addConvPMF_mul_of_add (finite_support_natConvPMF _ (hfs a))
        hfs_s hg_add, tsum_addConvPMF_sq_sub_of_add (finite_support_natConvPMF _ (hfs a))
        hfs_s hg_add, ih, Finset.sum_insert ha, hvar_nat _ _ (hfs a)]; congr 2
      rw [tsum_map_pmf_mul (Set.toFinite _) (offspring a)
        (fun y ↦ (g y - ∑' x, (((p a).map (offspring a)) x).toReal * g x) ^ 2),
        tsum_map_pmf_mul (Set.toFinite _) (offspring a) g, tsum_fintype, tsum_fintype]
  have hvar_eq := hfold Finset.univ
  rw [← branchStepPMF_def, tsum_branchStepPMF_mul_dotProduct p offspring n w] at hvar_eq
  simpa [g] using hvar_eq

/-- Variance upper bound for `branchStepPMF p offspring n` against `w`. -/
theorem tsum_branchStepPMF_sq_sub_mean_le [Nonempty ι] (n : ι → ℕ) (w : ι → ℝ) :
    let mean := ∑ i, (n i : ℝ) * ∑ k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * w j
    let C := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ∑ k, (p i k).toReal * ((∑ j, (offspring i k j : ℝ) * w j) -
        ∑ k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal *
        ((∑ j, (y j : ℝ) * w j) - mean) ^ 2 ≤ C * ∑ i, (n i : ℝ) := by
  intro mean C; rw [tsum_branchStepPMF_sq_sub_mean, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun i ↦ ∑ k, (p i k).toReal *
    ((∑ j, (offspring i k j : ℝ) * w j) -
      ∑ k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2) (Finset.mem_univ i))
    (Nat.cast_nonneg _)

private lemma tsum_branchStepPMF_mul_of_mul (n : ι → ℕ) {φ : (ι → ℕ) → ℝ}
    (hφ_zero : φ 0 = 1) (hφ_mul : ∀ x y, φ (x + y) = φ x * φ y) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * φ y =
      ∏ i, (∑ k, (p i k).toReal * φ (offspring i k)) ^ (n i) := by
  have hfs (i : ι) : ((p i).map (offspring i)).support.Finite := by
    rw [PMF.support_map]; exact Set.toFinite _
  have hnat (m : ℕ) (ν : PMF (ι → ℕ)) (hν : ν.support.Finite) :
      ∑' y, (natConvPMF m ν y).toReal * φ y = (∑' y, (ν y).toReal * φ y) ^ m := by
    induction m with
    | zero =>
      rw [natConvPMF_zero, tsum_eq_single 0 (fun y hy ↦ by simp [PMF.pure_apply_of_ne _ _ hy])]
      simp [hφ_zero]
    | succ m ih =>
      rw [natConvPMF_succ, tsum_addConvPMF_mul_of_mul (finite_support_natConvPMF m hν) hν hφ_mul,
        ih, pow_succ]
  have hfold (s : Finset ι) : ∑' y, (s.fold addConvPMF (PMF.pure 0)
        (fun i ↦ natConvPMF (n i) ((p i).map (offspring i))) y).toReal * φ y =
        ∏ i ∈ s, (∑ k, (p i k).toReal * φ (offspring i k)) ^ (n i) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.fold_empty, tsum_eq_single 0 (fun y hy ↦ by simp [PMF.pure_apply_of_ne _ _ hy])]
      simp [hφ_zero]
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, tsum_addConvPMF_mul_of_mul (finite_support_natConvPMF _ (hfs a))
        (finite_support_finset_fold _ _ fun i _ ↦ finite_support_natConvPMF _ (hfs i)) hφ_mul,
        hnat _ _ (hfs a), ih, Finset.prod_insert ha,
        tsum_map_pmf_mul (Set.toFinite _) (offspring a) φ, tsum_fintype]
  simpa [branchStepPMF_def] using hfold Finset.univ

/-- Exponential moment-generating function factorization for `branchStepPMF p offspring n`. -/
theorem tsum_branchStepPMF_exp_mul (n : ι → ℕ) (θ : ℝ) (w : ι → ℝ) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * Real.exp (θ * ∑ j, (y j : ℝ) * w j) =
      ∏ i, (∑ k, (p i k).toReal * Real.exp (θ * ∑ j, (offspring i k j : ℝ) * w j)) ^ (n i) :=
  tsum_branchStepPMF_mul_of_mul p offspring n (by simp) fun _ _ ↦ by
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, mul_add, Real.exp_add]

/-- Multivariate probability generating function factorization for `branchStepPMF p offspring n`. -/
theorem tsum_branchStepPMF_prod_pow (n : ι → ℕ) (s : ι → ℝ) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * ∏ j, s j ^ (y j) =
      ∏ i, (∑ k, (p i k).toReal * ∏ j, s j ^ (offspring i k j)) ^ (n i) :=
  tsum_branchStepPMF_mul_of_mul p offspring n (by simp) fun _ _ ↦ by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

end BranchStepIdentities
end BranchStepKernel

/-! ### 2. Stochastic substitution processes and canonical `Measure.infinitePi` construction -/

section SubstitutionProcess

/-- Offspring mean matrix `M i j = ∑ k, (p i k).toReal * (offspring i k j : ℝ)`. -/
def offspringMeanMatrix {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) : Matrix ι ι ℝ :=
  fun i j ↦ ∑ k, (p i k).toReal * (offspring i k j : ℝ)

theorem offspringMeanMatrix_def {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) :
    offspringMeanMatrix p offspring = fun i j ↦ ∑ k, (p i k).toReal * (offspring i k j : ℝ) := rfl

@[simp, grind =] theorem offspringMeanMatrix_apply {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (i j : ι) :
    offspringMeanMatrix p offspring i j = ∑ k, (p i k).toReal * (offspring i k j : ℝ) := rfl

/-- Every entry of `offspringMeanMatrix p offspring` is nonnegative. -/
theorem offspringMeanMatrix_nonneg {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (i j : ι) :
    0 ≤ offspringMeanMatrix p offspring i j :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- Matrix-vector form of the one-step linear expectation identity for `branchStepPMF`. -/
theorem tsum_branchStepPMF_mul_dotProduct_eq_mulVec {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (n : ι → ℕ) (w : ι → ℝ) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ) * w j) =
      ∑ i, (n i : ℝ) * ((offspringMeanMatrix p offspring) *ᵥ w) i := by
  rw [tsum_branchStepPMF_mul_dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  simp only [Matrix.mulVec, dotProduct, offspringMeanMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Predicate characterizing a discrete-time stochastic substitution (multitype branching) process
`(α t)_{t ∈ ℕ}` adapted to filtration `ℱ` under `μ`. -/
class IsStochasticSubstitutionProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] {κ : ι → Type*} (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (α : ℕ → Ω → (ι → ℕ)) : Prop where
  /-- Adaptation of the population vector at each generation `t` to `ℱ t`. -/
  adapted : ∀ t, Measurable[ℱ t] (α t)
  /-- Conditional one-step branching transition law given `ℱ t` and `α t = n`. -/
  branch_law : ∀ t (B : Set Ω), MeasurableSet[ℱ t] B → ∀ (n y : ι → ℕ),
    μ (B ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y}) =
      μ (B ∩ {ω | α t ω = n}) * branchStepPMF p offspring n y

@[simp, grind =] theorem isStochasticSubstitutionProcess_iff {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] {κ : ι → Type*} (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (α : ℕ → Ω → (ι → ℕ)) :
    IsStochasticSubstitutionProcess ℱ μ p offspring α ↔
      (∀ t, Measurable[ℱ t] (α t)) ∧ (∀ t (B : Set Ω), MeasurableSet[ℱ t] B → ∀ (n y : ι → ℕ),
        μ (B ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y}) =
          μ (B ∩ {ω | α t ω = n}) * branchStepPMF p offspring n y) :=
  ⟨fun h ↦ ⟨h.adapted, h.branch_law⟩, fun h ↦ ⟨h.1, h.2⟩⟩

private lemma measurableSet_singleton_pi_nat {ι : Type*} [Finite ι] (n : ι → ℕ) :
    MeasurableSet ({n} : Set (ι → ℕ)) := by
  rw [show ({n} : Set (ι → ℕ)) = Set.univ.pi fun i ↦ {n i} by ext x; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (n i)

private lemma measurableSet_eq_const_of_measurable {Ω ι : Type*} [Finite ι]
    {m : MeasurableSpace Ω} {f : Ω → (ι → ℕ)} (hf : Measurable[m] f) (n : ι → ℕ) :
    MeasurableSet[m] {ω | f ω = n} := hf (measurableSet_singleton_pi_nat n)

private lemma measurable_of_singleton_preimage {Ω ι : Type*} [Finite ι]
    {m : MeasurableSpace Ω} {f : Ω → (ι → ℕ)} (hf : ∀ y : ι → ℕ, MeasurableSet[m] (f ⁻¹' {y})) :
    Measurable[m] f := fun s _ ↦ by
  rw [show f ⁻¹' s = ⋃ y ∈ s, f ⁻¹' {y} by ext ω; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ hf y

private def maxOffspringSum {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (offspring : ∀ i, κ i → (ι → ℕ)) : ℕ :=
  Finset.univ.sup fun i ↦ Finset.univ.sup fun k ↦ ∑ j, offspring i k j

private lemma sum_le_maxOffspringSum_of_mem_support {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (n y : ι → ℕ)
    (hy : y ∈ (branchStepPMF p offspring n).support) :
    ∑ j, y j ≤ maxOffspringSum offspring * ∑ i, n i := by
  classical
  let B := maxOffspringSum offspring
  have hadd {μ ν : PMF (ι → ℕ)} {k₁ k₂ : ℕ}
      (h1 : ∀ x ∈ μ.support, ∑ j, x j ≤ k₁) (h2 : ∀ z ∈ ν.support, ∑ j, z j ≤ k₂) :
      ∀ w ∈ (addConvPMF μ ν).support, ∑ j, w j ≤ k₁ + k₂ := fun w hw ↦ by
    rw [addConvPMF_def, PMF.mem_support_bind_iff] at hw; rcases hw with ⟨x, hx, hw'⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp hw' with ⟨z, hz, rfl⟩
    simpa only [Pi.add_apply, Finset.sum_add_distrib] using add_le_add (h1 x hx) (h2 z hz)
  have hnat (i : ι) (m : ℕ) :
      ∀ w ∈ (natConvPMF m ((p i).map (offspring i))).support, ∑ j, w j ≤ B * m := by
    induction m with
    | zero => intro w hw; rw [natConvPMF_zero, PMF.support_pure, mem_singleton_iff] at hw; simp [hw]
    | succ m ih =>
      intro w hw; rw [natConvPMF_succ] at hw
      refine (hadd ih (fun z hz ↦ ?_) w hw).trans_eq (by ring)
      rcases (PMF.mem_support_map_iff _ _ _).mp hz with ⟨k, _, rfl⟩
      exact (Finset.le_sup (Finset.mem_univ k)).trans
        (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun k ↦ ∑ j, offspring i k j)
          (Finset.mem_univ i))
  have hfold (s : Finset ι) : ∀ w ∈ (s.fold addConvPMF (PMF.pure 0)
      fun i ↦ natConvPMF (n i) ((p i).map (offspring i))).support, ∑ j, w j ≤ B * ∑ i ∈ s, n i := by
    induction s using Finset.induction_on with
    | empty =>
      intro w hw; rw [Finset.fold_empty, PMF.support_pure, mem_singleton_iff] at hw; simp [hw]
    | insert a s ha ih =>
      intro w hw; rw [Finset.fold_insert ha] at hw; rw [Finset.sum_insert ha, mul_add]
      exact hadd (hnat a (n a)) ih w hw
  exact hfold Finset.univ y (by simpa [branchStepPMF_def] using hy)

private lemma memLp_dotProduct_of_memLp_sum {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {α : ℕ → Ω → (ι → ℕ)}
    (hadapt : ∀ t, Measurable[ℱ t] (α t)) {q : ℝ≥0∞} {t : ℕ}
    (ht : MemLp (fun ω ↦ ∑ i, (α t ω i : ℝ)) q μ) (w : ι → ℝ) :
    MemLp (fun ω ↦ ∑ i, (α t ω i : ℝ) * w i) q μ := by
  have hm_t : Measurable (α t) := (hadapt t).mono (ℱ.le t) le_rfl
  refine (ht.const_mul (∑ i, |w i|)).mono' ((Finset.measurable_sum _ fun i _ ↦
    (measurable_from_top.comp ((measurable_pi_apply i).comp hm_t)).mul_const (w i))
      |>.stronglyMeasurable.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm (|w i|)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α t ω j)) (Finset.mem_univ i)) (abs_nonneg _)

section ProcessMoments
variable {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω} {κ : ι → Type*}
  {ℱ : Filtration ℕ m0} {μ : Measure Ω} {p : ∀ i, PMF (κ i)}
  {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}

/-- Conditioning on an `ℱ 0`-measurable event `A` preserves `IsStochasticSubstitutionProcess`. -/
theorem isStochasticSubstitutionProcess_cond
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    IsStochasticSubstitutionProcess ℱ ((μ A)⁻¹ • μ.restrict A) p offspring α := by
  refine ⟨hproc.adapted, fun t B hB n y ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' (ℱ.le 0 A hA)]
  rw [show B ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y} ∩ A =
      (B ∩ A) ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y} by ext ω; simp only [mem_inter_iff]; tauto,
    show B ∩ {ω | α t ω = n} ∩ A = (B ∩ A) ∩ {ω | α t ω = n} by
      ext ω; simp only [mem_inter_iff]; tauto,
    hproc.branch_law t (B ∩ A) (hB.inter (ℱ.mono t.zero_le A hA)) n y, mul_assoc]

/-- Shifting time by `1` in filtration and process preserves `IsStochasticSubstitutionProcess`. -/
theorem isStochasticSubstitutionProcess_shift
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) :
    let ℱ' : Filtration ℕ m0 :=
      ⟨fun t ↦ ℱ (t + 1), fun _ _ h ↦ ℱ.mono (Nat.add_le_add_right h 1), fun t ↦ ℱ.le (t + 1)⟩
    IsStochasticSubstitutionProcess ℱ' μ p offspring (fun t ↦ α (t + 1)) :=
  ⟨fun t ↦ hproc.adapted (t + 1), fun t B hB n y ↦ hproc.branch_law (t + 1) B hB n y⟩

/-- Almost-sure support containment of `α (t + 1) ω` in `branchStepPMF p offspring (α t ω)`. -/
theorem ae_mem_support_branchStepPMF
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) (t : ℕ) :
    ∀ᵐ ω ∂μ, α (t + 1) ω ∈ (branchStepPMF p offspring (α t ω)).support := by
  rw [ae_iff, show {ω | α (t + 1) ω ∉ (branchStepPMF p offspring (α t ω)).support} =
    ⋃ (n : ι → ℕ) (y ∈ (branchStepPMF p offspring n).supportᶜ),
      {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y} by ext ω; simp [Set.mem_iUnion]]
  refine measure_iUnion_null fun n ↦
    (measure_biUnion_null_iff (Set.to_countable _)).mpr fun y hy ↦ ?_
  have hzero : branchStepPMF p offspring n y = 0 := by
    by_contra hne; exact hy ((branchStepPMF p offspring n).mem_support_iff y |>.mpr hne)
  simpa only [Set.univ_inter, hzero, mul_zero] using hproc.branch_law t Set.univ .univ n y

/-- Propagation of `L^q` integrability of total population size across generations. -/
theorem memLp_sum_of_memLp_zero [∀ i, Finite (κ i)]
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) {q : ℝ≥0∞}
    (hq : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) q μ) (t : ℕ) :
    MemLp (fun ω ↦ ∑ i, (α t ω i : ℝ)) q μ := by
  let _ : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  induction t with
  | zero => exact hq
  | succ t ih =>
    have hm1 : Measurable (α (t + 1)) := (hproc.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl
    refine ih.const_mul (maxOffspringSum offspring : ℝ) |>.mono' ((Finset.measurable_sum _ fun j _ ↦
      measurable_from_top.comp ((measurable_pi_apply j).comp hm1))
        |>.stronglyMeasurable.aestronglyMeasurable) ?_
    filter_upwards [ae_mem_support_branchStepPMF hproc t] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
    exact_mod_cast sum_le_maxOffspringSum_of_mem_support p offspring (α t ω) (α (t + 1) ω) hω

private lemma setIntegral_inter_eq_const_comp_succ [∀ i, Finite (κ i)] [IsFiniteMeasure μ]
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {t : ℕ} {B : Set Ω} (hB : MeasurableSet[ℱ t] B) (n : ι → ℕ) (f : (ι → ℕ) → ℝ) :
    ∫ ω in B ∩ {ω | α t ω = n}, f (α (t + 1) ω) ∂μ =
      μ.real (B ∩ {ω | α t ω = n}) *
        ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * f y := by
  classical
  let A : Set Ω := B ∩ {ω | α t ω = n}
  let S : Finset (ι → ℕ) := (finite_support_branchStepPMF p offspring n).toFinset
  have hAm : MeasurableSet A := (ℱ.le t B hB).inter
    (measurableSet_eq_const_of_measurable ((hproc.adapted t).mono (ℱ.le t) le_rfl) n)
  have hm_y (y : ι → ℕ) : MeasurableSet {ω' | α (t + 1) ω' = y} :=
    measurableSet_eq_const_of_measurable ((hproc.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl) y
  have hcongr : ∀ᵐ ω ∂(μ.restrict A), f (α (t + 1) ω) =
      ∑ y ∈ S, Set.indicator {ω' | α (t + 1) ω' = y} (fun _ ↦ f y) ω := by
    rw [ae_restrict_iff' hAm]; filter_upwards [ae_mem_support_branchStepPMF hproc t] with ω hω hA
    rw [Finset.sum_eq_single (α (t + 1) ω) (fun y _ hy ↦ by simp [Set.indicator, Ne.symm hy])
      fun hnot ↦ (hnot ((Set.Finite.mem_toFinset _).mpr (hA.2 ▸ hω))).elim]; simp
  rw [setIntegral_congr_ae hAm ((ae_restrict_iff' hAm).mp hcongr)]
  change ∫ ω, ∑ y ∈ S, Set.indicator {ω' | α (t + 1) ω' = y} (fun _ ↦ f y) ω ∂(μ.restrict A) = _
  rw [integral_finsetSum _ fun y _ ↦ (integrable_const (f y)).indicator (hm_y y)]
  have hterm (y : ι → ℕ) :
      ∫ ω, Set.indicator {ω' | α (t + 1) ω' = y} (fun _ ↦ f y) ω ∂(μ.restrict A) =
        μ.real A * ((branchStepPMF p offspring n y).toReal * f y) := by
    rw [integral_indicator (hm_y y), setIntegral_const, smul_eq_mul]
    simp only [Measure.real, Measure.restrict_apply (hm_y y), Set.inter_comm _ A]
    rw [show (μ (A ∩ {ω' | α (t + 1) ω' = y})).toReal =
      (μ A).toReal * (branchStepPMF p offspring n y).toReal by
        simpa [ENNReal.toReal_mul] using congrArg ENNReal.toReal (hproc.branch_law t B hB n y)]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [tsum_pmf_mul_eq_sum_finset (branchStepPMF p offspring n) S (by simp [S]) f]

/-- Tower identity on `ℱ t`-measurable events `B` for `f (α (t + 1) ω)`. -/
theorem setIntegral_comp_succ_eq [∀ i, Finite (κ i)] [IsFiniteMeasure μ]
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {t : ℕ} {B : Set Ω} (hB : MeasurableSet[ℱ t] B) (f : (ι → ℕ) → ℝ)
    (hf : Integrable (fun ω ↦ f (α (t + 1) ω)) μ)
    (hg : Integrable (fun ω ↦ ∑' y, (branchStepPMF p offspring (α t ω) y).toReal * f y) μ) :
    ∫ ω in B, f (α (t + 1) ω) ∂μ =
      ∫ ω in B, (∑' y : ι → ℕ, (branchStepPMF p offspring (α t ω) y).toReal * f y) ∂μ := by
  let S : (ι → ℕ) → Set Ω := fun n ↦ B ∩ {ω | α t ω = n}
  have hSm (n : ι → ℕ) : MeasurableSet (S n) := (ℱ.le t B hB).inter
    (measurableSet_eq_const_of_measurable ((hproc.adapted t).mono (ℱ.le t) le_rfl) n)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  rw [← (show (⋃ n : ι → ℕ, S n) = B by ext ω; simp [S, Set.mem_iUnion]),
    integral_iUnion hSm hSdisj hf.integrableOn, integral_iUnion hSm hSdisj hg.integrableOn]
  refine tsum_congr fun n ↦ ?_
  rw [setIntegral_inter_eq_const_comp_succ hproc hB n f,
    setIntegral_congr_fun (hSm n) fun ω hω ↦ by
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω; rw [hω.2],
    setIntegral_const, smul_eq_mul]

/-- One-step conditional second central moment bound along a stochastic substitution process. -/
theorem integral_sq_dotProduct_succ_sub_mulVec_le [Nonempty ι] [∀ i, Fintype (κ i)]
    [IsFiniteMeasure μ] (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) (t : ℕ) (w : ι → ℝ) :
    let Cw := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ∑ k, (p i k).toReal * ((∑ j, (offspring i k j : ℝ) * w j) -
        ∑ k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2
    ∫ ω, ((∑ j, (α (t + 1) ω j : ℝ) * w j) -
        ∑ i, (α t ω i : ℝ) * ((offspringMeanMatrix p offspring) *ᵥ w) i) ^ 2 ∂μ ≤
      Cw * ∫ ω, ∑ i, (α t ω i : ℝ) ∂μ := by
  intro Cw
  let g : (ι → ℕ) → ℝ := fun y ↦ ∑ j, (y j : ℝ) * w j
  let m : (ι → ℕ) → ℝ := fun n ↦ ∑ i, (n i : ℝ) * ((offspringMeanMatrix p offspring) *ᵥ w) i
  let Y : Ω → ℝ := fun ω ↦ g (α (t + 1) ω); let Z : Ω → ℝ := fun ω ↦ m (α t ω)
  have hY_Lp := memLp_dotProduct_of_memLp_sum hproc.adapted
    (memLp_sum_of_memLp_zero hproc hL2 (t + 1)) w
  have hZ_Lp := memLp_dotProduct_of_memLp_sum hproc.adapted
    (memLp_sum_of_memLp_zero hproc hL2 t) ((offspringMeanMatrix p offspring) *ᵥ w)
  have hf_le (n : ι → ℕ) :
      ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (g y - m n) ^ 2 ≤
        Cw * ∑ i, (n i : ℝ) := by
    have hb := tsum_branchStepPMF_sq_sub_mean_le p offspring n w; dsimp only at hb
    rwa [← tsum_branchStepPMF_mul_dotProduct, tsum_branchStepPMF_mul_dotProduct_eq_mulVec] at hb
  let S : (ι → ℕ) → Set Ω := fun n ↦ {ω | α t ω = n}
  have hSm (n : ι → ℕ) : MeasurableSet (S n) :=
    ℱ.le t _ (measurableSet_eq_const_of_measurable (hproc.adapted t) n)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsub_int : Integrable (fun ω ↦ (Y ω - Z ω) ^ 2) μ := (hY_Lp.sub hZ_Lp).integrable_sq
  have hrhs_int : Integrable (fun ω ↦ Cw * ∑ i, (α t ω i : ℝ)) μ :=
    ((memLp_sum_of_memLp_zero hproc hL2 t).integrable one_le_two).const_mul Cw
  change ∫ ω, (Y ω - Z ω) ^ 2 ∂μ ≤ _; rw [← integral_const_mul,
    ← setIntegral_univ (f := fun ω ↦ (Y ω - Z ω) ^ 2),
    ← setIntegral_univ (f := fun ω ↦ Cw * ∑ i, (α t ω i : ℝ)),
    ← (show (⋃ n : ι → ℕ, S n) = Set.univ by ext ω; simp [S, Set.mem_iUnion]),
    integral_iUnion hSm hSdisj hsub_int.integrableOn,
    integral_iUnion hSm hSdisj hrhs_int.integrableOn]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (hasSum_integral_iUnion hSm hSdisj hsub_int.integrableOn).summable
    (hasSum_integral_iUnion hSm hSdisj hrhs_int.integrableOn).summable
  have hc1 : ∫ ω in S n, (Y ω - Z ω) ^ 2 ∂μ = ∫ ω in S n, (g (α (t + 1) ω) - m n) ^ 2 ∂μ :=
    setIntegral_congr_fun (hSm n) fun ω hω ↦ by simp only [S, mem_ofPred_eq] at hω; simp [Y, Z, hω]
  have hstep := setIntegral_inter_eq_const_comp_succ hproc (@MeasurableSet.univ Ω (ℱ t)) n
    (fun y ↦ (g y - m n) ^ 2); simp only [Set.univ_inter] at hstep
  rw [hc1, hstep, setIntegral_congr_fun (hSm n) fun ω hω ↦ by
      simp only [S, mem_ofPred_eq] at hω; rw [hω], setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hf_le n) ENNReal.toReal_nonneg

end ProcessMoments

/-- Sample space for the canonical `Measure.infinitePi` multitype substitution process. -/
abbrev CanonicalSubstSample (ι : Type*) (κ : ι → Type*) : Type _ := (ℕ × ι × ℕ) → (∀ i, κ i)

/-- Canonical product probability measure on `CanonicalSubstSample ι κ`. -/
def canonicalSubstMeasure {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, MeasurableSpace (κ i)]
    (p : ∀ i, PMF (κ i)) : Measure (CanonicalSubstSample ι κ) :=
  Measure.infinitePi (fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun i ↦ (p i).toMeasure))

theorem canonicalSubstMeasure_def {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, MeasurableSpace (κ i)] (p : ∀ i, PMF (κ i)) : canonicalSubstMeasure p =
      Measure.infinitePi (fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun i ↦ (p i).toMeasure)) := rfl

/-- The canonical product measure `canonicalSubstMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalSubstMeasure {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, MeasurableSpace (κ i)] (p : ∀ i, PMF (κ i)) :
    IsProbabilityMeasure (canonicalSubstMeasure p) := by
  rw [canonicalSubstMeasure_def]; infer_instance

/-- Natural filtration on `CanonicalSubstSample ι κ` generated by all generation indices `< t`. -/
def canonicalSubstFiltration {ι : Type*} (κ : ι → Type*) [∀ i, MeasurableSpace (κ i)] :
    Filtration ℕ (inferInstance : MeasurableSpace (CanonicalSubstSample ι κ)) where
  seq t := ⨆ u ∈ {u : ℕ × ι × ℕ | u.1 < t},
    MeasurableSpace.comap (fun ω : CanonicalSubstSample ι κ ↦ ω u) inferInstance
  mono' _ _ h := biSup_mono fun _ hu ↦ lt_of_lt_of_le hu h
  le' _ := iSup₂_le fun u _ ↦ (measurable_pi_apply u).comap_le

theorem canonicalSubstFiltration_def {ι : Type*} (κ : ι → Type*) [∀ i, MeasurableSpace (κ i)]
    (t : ℕ) : canonicalSubstFiltration κ t = ⨆ u ∈ {u : ℕ × ι × ℕ | u.1 < t},
      MeasurableSpace.comap (fun ω : CanonicalSubstSample ι κ ↦ ω u) inferInstance := rfl

/-- One-step deterministic realization of the branching update at generation `t`. -/
def canonicalSubstStep {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (t : ℕ) (n : ι → ℕ) (ω : CanonicalSubstSample ι κ) : ι → ℕ :=
  ∑ i : ι, ∑ r ∈ Finset.range (n i), offspring i (ω (t, i, r) i)

theorem canonicalSubstStep_def {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (t : ℕ) (n : ι → ℕ) (ω : CanonicalSubstSample ι κ) :
    canonicalSubstStep offspring t n ω =
      ∑ i : ι, ∑ r ∈ Finset.range (n i), offspring i (ω (t, i, r) i) := rfl

@[simp, grind =] theorem canonicalSubstStep_apply {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (t : ℕ) (n : ι → ℕ) (ω : CanonicalSubstSample ι κ) (j : ι) :
    canonicalSubstStep offspring t n ω j =
      ∑ i : ι, ∑ r ∈ Finset.range (n i), offspring i (ω (t, i, r) i) j := by
  simp [canonicalSubstStep_def]

/-- Canonical multitype substitution process starting from deterministic population `α₀`. -/
def canonicalSubstProcess {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (α₀ : ι → ℕ) : ℕ → CanonicalSubstSample ι κ → (ι → ℕ)
  | 0, _ => α₀
  | t + 1, ω => canonicalSubstStep offspring t (canonicalSubstProcess offspring α₀ t ω) ω

@[simp, grind =] theorem canonicalSubstProcess_zero {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (α₀ : ι → ℕ) (ω : CanonicalSubstSample ι κ) :
    canonicalSubstProcess offspring α₀ 0 ω = α₀ := rfl

@[simp, grind =] theorem canonicalSubstProcess_succ {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (α₀ : ι → ℕ) (t : ℕ) (ω : CanonicalSubstSample ι κ) :
    canonicalSubstProcess offspring α₀ (t + 1) ω =
      canonicalSubstStep offspring t (canonicalSubstProcess offspring α₀ t ω) ω := rfl

theorem canonicalSubstProcess_def {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (α₀ : ι → ℕ) (t : ℕ) :
    canonicalSubstProcess offspring α₀ t =
      Nat.rec (fun _ ↦ α₀) (fun s acc ω ↦ canonicalSubstStep offspring s (acc ω) ω) t := by
  induction t with | zero => rfl | succ _ ih => ext ω j; simp [ih]

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) :
    Measurable f := fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma measure_pi_nat_ext {ι : Type*} [Finite ι] {μ ν : Measure (ι → ℕ)}
    (h : ∀ n : ι → ℕ, μ {n} = ν {n}) : μ = ν := by
  ext s _; rw [show s = ⋃ n ∈ s, ({n} : Set (ι → ℕ)) by simp,
    measure_biUnion (Set.to_countable s) (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun n _ ↦ measurableSet_singleton_pi_nat n),
    measure_biUnion (Set.to_countable s) (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun n _ ↦ measurableSet_singleton_pi_nat n)]; simp_rw [h]

private lemma map_add_eq_addConvPMF_toMeasure {Ω ι : Type*} [Finite ι]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → (ι → ℕ)} (hU : Measurable U) (hV : Measurable V) (hUV : U ⟂ᵢ[μ] V)
    {ν₁ ν₂ : PMF (ι → ℕ)} (hμU : μ.map U = ν₁.toMeasure) (hμV : μ.map V = ν₂.toMeasure) :
    μ.map (fun ω ↦ U ω + V ω) = (addConvPMF ν₁ ν₂).toMeasure := by
  classical
  refine measure_pi_nat_ext fun z ↦ ?_
  have hS : MeasurableSet ({p : (ι → ℕ) × (ι → ℕ) | p.1 + p.2 = z}) :=
    (measurable_fst.add measurable_snd) (measurableSet_singleton_pi_nat z)
  rw [Measure.map_apply (show Measurable fun ω ↦ U ω + V ω from hU.add hV)
    (measurableSet_singleton_pi_nat z)]
  change μ ((fun ω ↦ (U ω, V ω)) ⁻¹' {p : (ι → ℕ) × (ι → ℕ) | p.1 + p.2 = z}) = _
  rw [← Measure.map_apply (hU.prodMk hV) hS, hUV.map_prod_eq_prod_map_map hU.aemeasurable
    hV.aemeasurable, hμU, hμV, Measure.prod_apply hS]
  change ∫⁻ x, ν₂.toMeasure {y | x + y = z} ∂ν₁.toMeasure = _
  rw [lintegral_countable', PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton_pi_nat z),
    addConvPMF_def, PMF.bind_apply]; refine tsum_congr fun x ↦ ?_
  rw [ν₁.toMeasure_apply_singleton x (measurableSet_singleton_pi_nat x), mul_comm]; congr 1
  rw [PMF.toMeasure_apply_eq_tsum, PMF.map_apply]; refine tsum_congr fun y ↦ ?_
  by_cases hxy : x + y = z <;> simp [hxy, eq_comm, Ne.symm]

private lemma map_canonicalSubstStep_eq {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (t : ℕ) (n : ι → ℕ) :
    (canonicalSubstMeasure p).map (canonicalSubstStep offspring t n) =
      (branchStepPMF p offspring n).toMeasure := by
  classical
  let μ := canonicalSubstMeasure p
  let Z : ι → ℕ → CanonicalSubstSample ι κ → (ι → ℕ) := fun i r ω ↦ offspring i (ω (t, i, r) i)
  have hm_Z (i : ι) (r : ℕ) : Measurable (Z i r) :=
    (measurable_of_finite_singleton (fun f : ∀ j, κ j ↦ offspring i (f i))).comp
      (measurable_pi_apply (t, i, r))
  have hlaw_Z (i : ι) (r : ℕ) : μ.map (Z i r) = ((p i).map (offspring i)).toMeasure := by
    have hm1 : Measurable (fun f : ∀ j, κ j ↦ f i) := measurable_pi_apply i
    have hm2 : Measurable (offspring i) := measurable_of_finite_singleton _
    change μ.map (((offspring i ∘ fun f : ∀ j, κ j ↦ f i) ∘ fun ω ↦ ω (t, i, r))) = _
    rw [← Measure.map_map (hm2.comp hm1) (measurable_pi_apply _),
      show μ.map (fun ω ↦ ω (t, i, r)) = Measure.pi (fun j ↦ (p j).toMeasure) by
        simpa [μ, canonicalSubstMeasure_def] using Measure.infinitePi_map_eval
          (fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun j ↦ (p j).toMeasure)) (t, i, r),
      ← Measure.map_map hm2 hm1, (measurePreserving_eval _ i).map_eq,
      ← (p i).toMeasure_map (offspring i) hm2]
  have hZ_indep : iIndepFun (fun q : ι × ℕ ↦ Z q.1 q.2) μ :=
    ((show iIndepFun (fun u (ω : CanonicalSubstSample ι κ) ↦ ω u) μ by
      simpa [μ, canonicalSubstMeasure_def] using
        iIndepFun_infinitePi (P := fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun j ↦ (p j).toMeasure))
          (X := fun _ f ↦ f) (fun _ ↦ measurable_id)).precomp
      (fun a b hab ↦ by simpa using hab : Function.Injective fun q : ι × ℕ ↦ (t, q.1, q.2))).comp
      (fun q f ↦ offspring q.1 (f q.1)) fun _ ↦ measurable_of_finite_singleton _
  have hnat_law (i : ι) (m : ℕ) : μ.map (fun ω ↦ ∑ r ∈ Finset.range m, Z i r ω) =
      (natConvPMF m ((p i).map (offspring i))).toMeasure := by
    induction m with
    | zero => simp [Measure.map_const, PMF.toMeasure_pure]
    | succ m ih =>
      rw [show (fun ω ↦ ∑ r ∈ Finset.range (m + 1), Z i r ω) =
        fun ω ↦ (∑ r ∈ Finset.range m, Z i r ω) + Z i m ω by ext ω j; simp [Finset.sum_range_succ],
        natConvPMF_succ]
      have hind : (fun ω ↦ ∑ r ∈ Finset.range m, Z i r ω) ⟂ᵢ[μ] Z i m := by
        rw [← (show (∑ r ∈ Finset.range m, Z i r) = fun ω ↦ ∑ r ∈ Finset.range m, Z i r ω by
          ext ω j; simp [Finset.sum_apply])]
        exact (hZ_indep.precomp (g := fun r : ℕ ↦ (i, r)) fun a b hab ↦ by simpa using hab)
          |>.indepFun_sum_range_succ (fun r ↦ hm_Z i r) m
      exact map_add_eq_addConvPMF_toMeasure
        (Finset.measurable_sum _ fun r _ ↦ hm_Z i r) (hm_Z i m) hind ih (hlaw_Z i m)
  have hfold_law (s : Finset ι) : μ.map (fun ω ↦ ∑ i ∈ s, ∑ r ∈ Finset.range (n i), Z i r ω) =
      (s.fold addConvPMF (PMF.pure 0)
        fun i ↦ natConvPMF (n i) ((p i).map (offspring i))).toMeasure := by
    induction s using Finset.induction_on with
    | empty => simp [Measure.map_const, PMF.toMeasure_pure]
    | @insert a s ha ih =>
      rw [show (fun ω ↦ ∑ i ∈ insert a s, ∑ r ∈ Finset.range (n i), Z i r ω) =
          fun ω ↦ (∑ r ∈ Finset.range (n a), Z a r ω) +
            ∑ i ∈ s, ∑ r ∈ Finset.range (n i), Z i r ω by ext ω j; simp [Finset.sum_insert ha],
        Finset.fold_insert ha]
      let S : Finset (ι × ℕ) :=
        (Finset.range (n a)).map ⟨fun r ↦ (a, r), fun _ _ h ↦ by simpa using h⟩
      let T : Finset (ι × ℕ) := s.biUnion fun i ↦
        (Finset.range (n i)).map ⟨fun r ↦ (i, r), fun _ _ h ↦ by simpa using h⟩
      have hST : Disjoint S T := Finset.disjoint_left.mpr fun q hqS hqT ↦ by
        simp only [S, T, Finset.mem_map, Finset.mem_range, Finset.mem_biUnion] at hqS hqT
        rcases hqS with ⟨r, _, rfl⟩; rcases hqT with ⟨i, hi, _, _, hiq⟩
        exact ha ((show i = a from congrArg Prod.fst hiq) ▸ hi)
      have hind_sum : (fun ω ↦ ∑ r ∈ Finset.range (n a), Z a r ω) ⟂ᵢ[μ]
          (fun ω ↦ ∑ i ∈ s, ∑ r ∈ Finset.range (n i), Z i r ω) := by
        rw [show (fun ω ↦ ∑ r ∈ Finset.range (n a), Z a r ω) =
            (fun f : S → (ι → ℕ) ↦ ∑ q : S, f q) ∘ (fun ω (q : S) ↦ Z q.val.1 q.val.2 ω) by
              ext ω j; simp only [Function.comp_apply, Finset.sum_apply]
              rw [Finset.sum_coe_sort S (fun q ↦ Z q.1 q.2 ω j), Finset.sum_map]; rfl,
          show (fun ω ↦ ∑ i ∈ s, ∑ r ∈ Finset.range (n i), Z i r ω) =
            (fun f : T → (ι → ℕ) ↦ ∑ q : T, f q) ∘ (fun ω (q : T) ↦ Z q.val.1 q.val.2 ω) by
              ext ω j; simp only [Function.comp_apply, Finset.sum_apply]
              rw [Finset.sum_coe_sort T (fun q ↦ Z q.1 q.2 ω j)]; dsimp only [T]
              rw [Finset.sum_biUnion fun i _ j' _ hij ↦ Finset.disjoint_left.mpr fun q hqi hqj ↦ by
                simp only [Finset.mem_map] at hqi hqj; rcases hqi with ⟨_, _, rfl⟩
                rcases hqj with ⟨_, _, hq⟩; exact hij (congrArg Prod.fst hq).symm]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_map]; rfl]
        exact (hZ_indep.indepFun_finset S T hST (fun q ↦ hm_Z q.1 q.2)).comp
          (Finset.measurable_sum _ fun q _ ↦ measurable_pi_apply q)
          (Finset.measurable_sum _ fun q _ ↦ measurable_pi_apply q)
      exact map_add_eq_addConvPMF_toMeasure (Finset.measurable_sum _ fun r _ ↦ hm_Z a r)
        (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦ hm_Z i r)
        hind_sum (hnat_law a (n a)) ih
  exact branchStepPMF_def p offspring n ▸ hfold_law Finset.univ

/-- `canonicalSubstProcess offspring α₀` satisfies `IsStochasticSubstitutionProcess`. -/
theorem isStochasticSubstitutionProcess_canonicalSubstProcess {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (α₀ : ι → ℕ) :
    IsStochasticSubstitutionProcess (canonicalSubstFiltration κ) (canonicalSubstMeasure p)
      p offspring (canonicalSubstProcess offspring α₀) := by
  classical
  let ℱ := canonicalSubstFiltration κ; let μ := canonicalSubstMeasure p
  let comapEval := fun u : ℕ × ι × ℕ ↦
    MeasurableSpace.comap (fun ω : CanonicalSubstSample ι κ ↦ ω u) inferInstance
  let 𝒢 : ℕ → MeasurableSpace (CanonicalSubstSample ι κ) :=
    fun t ↦ ⨆ u ∈ {u : ℕ × ι × ℕ | u.1 = t}, comapEval u
  have hm_step (t : ℕ) (n : ι → ℕ) : Measurable[𝒢 t] (canonicalSubstStep offspring t n) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦
      (measurable_of_finite_singleton (fun f : ∀ j, κ j ↦ offspring i (f i))).comp
        (measurable_iff_comap_le.mpr
          (le_biSup comapEval (show (t, i, r) ∈ {u : ℕ × ι × ℕ | u.1 = t} from rfl)))
  have h𝒢_le (t : ℕ) : 𝒢 t ≤ ℱ (t + 1) := iSup₂_le fun u hu ↦
    le_biSup comapEval (by simp only [Set.mem_ofPred_eq] at hu ⊢; omega)
  have hadapt : ∀ t, Measurable[ℱ t] (canonicalSubstProcess offspring α₀ t) := fun t ↦ by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      refine measurable_of_singleton_preimage fun y ↦ ?_
      rw [show canonicalSubstProcess offspring α₀ (t + 1) ⁻¹' {y} =
        ⋃ n : ι → ℕ, ({ω | canonicalSubstProcess offspring α₀ t ω = n} ∩
          {ω | canonicalSubstStep offspring t n ω = y}) by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, canonicalSubstProcess_succ,
          Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hn, hy⟩ ↦ hn ▸ hy⟩]
      exact MeasurableSet.iUnion fun n ↦
        (ℱ.mono t.le_succ _ (measurableSet_eq_const_of_measurable ih n)).inter
          (h𝒢_le t _ (measurableSet_eq_const_of_measurable (hm_step t n) y))
  have hcoord_indep : iIndep comapEval μ := by
    simpa [μ, canonicalSubstMeasure_def] using
      (iIndepFun_infinitePi (P := fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun j ↦ (p j).toMeasure))
        (X := fun _ f ↦ f) (fun _ ↦ measurable_id)).iIndep
  refine ⟨hadapt, fun t B hB n y ↦ ?_⟩
  have hindep_FG : Indep (ℱ t) (𝒢 t) μ :=
    indep_iSup_of_disjoint (fun u ↦ (measurable_pi_apply u).comap_le) hcoord_indep
      (Set.disjoint_left.mpr fun u hu1 hu2 ↦ lt_irrefl t (hu2 ▸ hu1))
  let A : Set (CanonicalSubstSample ι κ) := B ∩ {ω | canonicalSubstProcess offspring α₀ t ω = n}
  rw [show B ∩ {ω | canonicalSubstProcess offspring α₀ t ω = n} ∩
      {ω | canonicalSubstProcess offspring α₀ (t + 1) ω = y} =
      A ∩ {ω | canonicalSubstStep offspring t n ω = y} by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, canonicalSubstProcess_succ]
      exact ⟨fun ⟨⟨hBω, hn⟩, hy⟩ ↦ ⟨⟨hBω, hn⟩, hn ▸ hy⟩,
        fun ⟨⟨hBω, hn⟩, hy⟩ ↦ ⟨⟨hBω, hn⟩, hn ▸ hy⟩⟩,
    show μ (A ∩ {ω | canonicalSubstStep offspring t n ω = y}) =
      μ A * μ {ω | canonicalSubstStep offspring t n ω = y} by
      simpa using hindep_FG A {ω | canonicalSubstStep offspring t n ω = y}
        (hB.inter (measurableSet_eq_const_of_measurable (hadapt t) n))
        (measurableSet_eq_const_of_measurable (hm_step t n) y)]
  congr 1; change μ (canonicalSubstStep offspring t n ⁻¹' {y}) = _
  rw [← Measure.map_apply ((hm_step t n).mono ((h𝒢_le t).trans (ℱ.le (t + 1))) le_rfl)
    (measurableSet_singleton_pi_nat y), map_canonicalSubstStep_eq,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton_pi_nat y)]

end SubstitutionProcess

/-! ### 3. Concrete Fin 2 non-vacuity and sharpness witnesses -/

section Fin2Witnesses

private lemma sum_fin2_coe_eq_one {a b : NNReal} (h : (a : ℝ) + b = 1) :
    ∑ i : Fin 2, (![(a : ℝ≥0∞), (b : ℝ≥0∞)] i) = 1 := by
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj]; exact_mod_cast h

private def fin2WitnessProbs : ∀ _ : Fin 2, PMF (Fin 2)
  | 0 => PMF.ofFintype ![((1 / 3 : NNReal) : ℝ≥0∞), ((2 / 3 : NNReal) : ℝ≥0∞)]
      (sum_fin2_coe_eq_one (by push_cast; norm_num))
  | 1 => PMF.ofFintype ![((1 / 4 : NNReal) : ℝ≥0∞), ((3 / 4 : NNReal) : ℝ≥0∞)]
      (sum_fin2_coe_eq_one (by push_cast; norm_num))

private def fin2WitnessOffspring : ∀ _ : Fin 2, Fin 2 → (Fin 2 → ℕ)
  | 0, 0 => ![3, 3] | 0, 1 => ![0, 3] | 1, 0 => ![4, 2] | 1, 1 => ![2, 2]

private lemma nontrivial_canonicalSubstSample_fin2 :
    Nontrivial (CanonicalSubstSample (Fin 2) (fun _ ↦ Fin 2)) :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ zero_ne_one (congrFun (congrFun h (0, 0, 0)) 0)⟩

/-- Positive non-vacuity witness on `Fin 2`: `canonicalSubstProcess` realizes a genuinely random
two-type stochastic substitution process on a `[Nontrivial]` probability space, with explicit
`2 × 2` offspring mean matrix `[[1, 3], [5 / 2, 2]]` and generation-`1` outcomes of probabilities
`1 / 3` and `2 / 3`. -/
theorem exists_fin2_isStochasticSubstitutionProcess :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 2, PMF (Fin 2))
      (offspring : ∀ _ : Fin 2, Fin 2 → (Fin 2 → ℕ)) (α : ℕ → Ω → (Fin 2 → ℕ)),
      IsStochasticSubstitutionProcess ℱ μ p offspring α ∧
      offspringMeanMatrix p offspring =
        Matrix.of (fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 1 | 0, 1 => 3 | 1, 0 => 5 / 2 | 1, 1 => 2) ∧
      μ {ω | α 1 ω = ![3, 3]} = ((1 / 3 : NNReal) : ℝ≥0∞) ∧
      μ {ω | α 1 ω = ![0, 3]} = ((2 / 3 : NNReal) : ℝ≥0∞) := by
  let α₀ : Fin 2 → ℕ := Pi.single 0 1; let Ω := CanonicalSubstSample (Fin 2) (fun _ ↦ Fin 2)
  let α := canonicalSubstProcess fin2WitnessOffspring α₀
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess
    fin2WitnessProbs fin2WitnessOffspring α₀
  have hlaw (y : Fin 2 → ℕ) : canonicalSubstMeasure fin2WitnessProbs {ω | α 1 ω = y} =
      ((fin2WitnessProbs 0).map (fin2WitnessOffspring 0)) y := by
    have hb := hproc.branch_law 0 Set.univ .univ α₀ y
    rwa [show Set.univ ∩ {ω : Ω | α 0 ω = α₀} ∩ {ω : Ω | α 1 ω = y} = {ω : Ω | α 1 ω = y} by
      ext ω; simp [α], show Set.univ ∩ {ω : Ω | α 0 ω = α₀} = (Set.univ : Set Ω) by ext ω; simp [α],
      measure_univ, one_mul, branchStepPMF_single_one] at hb
  have hne : fin2WitnessOffspring 0 0 ≠ fin2WitnessOffspring 0 1 := fun h ↦ by
    simpa [fin2WitnessOffspring] using congrFun h 0
  refine ⟨Ω, nontrivial_canonicalSubstSample_fin2, inferInstance, canonicalSubstFiltration _,
    canonicalSubstMeasure fin2WitnessProbs, inferInstance, fin2WitnessProbs, fin2WitnessOffspring,
    α, hproc, by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [offspringMeanMatrix_apply, Fin.sum_univ_two, fin2WitnessProbs, fin2WitnessOffspring]
        <;> norm_num, ?_, ?_⟩
  · change canonicalSubstMeasure fin2WitnessProbs {ω | α 1 ω = fin2WitnessOffspring 0 0} = _
    rw [hlaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]; simp [hne, fin2WitnessProbs]
  · change canonicalSubstMeasure fin2WitnessProbs {ω | α 1 ω = fin2WitnessOffspring 0 1} = _
    rw [hlaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]; simp [hne.symm, fin2WitnessProbs]

/-- Negative sharpness witness on `Fin 2`: an adapted process on a `[Nontrivial]` probability space
that stays constant at `Pi.single 0 1` violates `IsStochasticSubstitutionProcess` under a
non-identity two-type branching mechanism. -/
theorem exists_fin2_not_isStochasticSubstitutionProcess :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 2, PMF (Fin 2))
      (offspring : ∀ _ : Fin 2, Fin 2 → (Fin 2 → ℕ)) (α : ℕ → Ω → (Fin 2 → ℕ)),
      (∀ t, Measurable[ℱ t] (α t)) ∧ ¬ IsStochasticSubstitutionProcess ℱ μ p offspring α := by
  let α₀ : Fin 2 → ℕ := Pi.single 0 1; let Ω := CanonicalSubstSample (Fin 2) (fun _ ↦ Fin 2)
  let α : ℕ → Ω → (Fin 2 → ℕ) := fun _ _ ↦ α₀
  refine ⟨Ω, nontrivial_canonicalSubstSample_fin2, inferInstance, canonicalSubstFiltration _,
    canonicalSubstMeasure fin2WitnessProbs, inferInstance, fin2WitnessProbs, fin2WitnessOffspring,
    α, fun _ ↦ measurable_const, fun hproc ↦ ?_⟩
  have hb := hproc.branch_law 0 Set.univ .univ α₀ α₀
  rw [show Set.univ ∩ {ω : Ω | α 0 ω = α₀} ∩ {ω : Ω | α 1 ω = α₀} = (Set.univ : Set Ω) by
      ext ω; simp [α], show Set.univ ∩ {ω : Ω | α 0 ω = α₀} = (Set.univ : Set Ω) by ext ω; simp [α],
    measure_univ, one_mul, branchStepPMF_single_one, PMF.map_apply,
    tsum_fintype, Fin.sum_univ_two] at hb
  have hn (k : Fin 2) : α₀ ≠ fin2WitnessOffspring 0 k := fun h ↦ by
    fin_cases k <;> simpa [α₀, fin2WitnessOffspring] using congrFun h 0
  simp [hn 0, hn 1] at hb

end Fin2Witnesses

end ProbabilityTheory
