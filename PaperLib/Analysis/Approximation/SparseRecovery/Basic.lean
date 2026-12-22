module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.ENat.Basic

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Sparse Recovery Primitives: $\ell^0$-Cardinality, Coordinate Restriction, and $\ell^1$ Operators

Foundational theory for $\ell^0$-sparsity (`PaperLib.NormedSpace.l0Encard`) in `ℕ∞` (avoiding
finite-default truncation on infinite-support sequences), coordinate support restriction
(`PaperLib.lp.restrictL1`) and $\ell^1$-norm complement splitting
(`PaperLib.lp.norm_restrictL1_add_compl`), bounded linear $\ell^1$-synthesis operators
(`PaperLib.NormedSpace.l1SynthesisCLM`) from norm-bounded families in Banach spaces, series
expansion formulas (`PaperLib.NormedSpace.clm_lp_one_apply_eq_tsum`), and bounded linear
$\ell^1$-analysis operators (`PaperLib.NormedSpace.l1AnalysisCLM`) via Banach--Steinhaus.

## Main definitions

* `PaperLib.NormedSpace.l0Encard`: extended-natural support cardinality
  `(Function.support c).encard : ℕ∞`.
* `PaperLib.lp.restrictL1`: coordinate restriction `Set.indicator M (d : ι → E)` in
  `lp (fun _ : ι ↦ E) 1`.
* `PaperLib.NormedSpace.l1SynthesisCLM`: bounded linear synthesis
  `lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] X` from a norm-bounded family in a Banach space `X`.
* `PaperLib.NormedSpace.l1AnalysisCLM`: bounded linear analysis
  `X →L[𝕜] lp (fun _ : ι ↦ 𝕜) 1` from a pointwise $\ell^1$-summable family of continuous linear
  functionals on a Banach space `X`.

## Main results

* `PaperLib.NormedSpace.l0Encard_add_le`, `PaperLib.NormedSpace.l0Encard_smul_of_ne_zero`,
  `PaperLib.NormedSpace.l0Encard_le_of_support_subset`,
  `PaperLib.NormedSpace.l0Encard_lt_top_iff_finite_support`,
  `PaperLib.NormedSpace.l0Encard_eq_ncard_of_finite`: basic calculus of `l0Encard`.
* `PaperLib.lp.restrictL1_add_compl`, `PaperLib.lp.norm_restrictL1_add_compl`,
  `PaperLib.lp.norm_restrictL1_le`, `PaperLib.lp.norm_restrictL1_eq_sum`,
  `PaperLib.lp.l0Encard_restrictL1_le`, `PaperLib.lp.hasSum_single_restrictL1`: coordinate
  splitting and norm decomposition in `ℓ¹`.
* `PaperLib.NormedSpace.clm_lp_one_apply_eq_tsum`, `PaperLib.NormedSpace.hasSum_l1SynthesisCLM`,
  `PaperLib.NormedSpace.norm_l1SynthesisCLM_le`, `PaperLib.NormedSpace.l1SynthesisCLM_of_clm_eq`,
  `PaperLib.NormedSpace.exists_bound_tsum_norm_apply`,
  `PaperLib.NormedSpace.norm_l1AnalysisCLM_apply`: $\ell^1$-synthesis and analysis theorems.

## References

* D. L. Donoho, *Compressed sensing*, IEEE Trans. Inform. Theory 52(4) (2006), 1289--1306,
  DOI `10.1109/tit.2006.871582`.
* A. Cohen, W. Dahmen, and R. DeVore, *Compressed sensing and best $k$-term approximation*,
  J. Amer. Math. Soc. 22(1) (2008), 211--231, DOI `10.1090/s0894-0347-08-00610-3`.
* R. Gribonval and M. Nielsen, *Sparse representations in unions of bases*,
  IEEE Trans. Inform. Theory 49(12) (2003), 3320--3325, DOI `10.1109/tit.2003.820031`.
* M. Elad, *Sparse and Redundant Representations*, Springer New York, 2010,
  DOI `10.1007/978-1-4419-7011-4`.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*,
  Springer New York, 2013, DOI `10.1007/978-0-8176-4948-7`.
* K. Mahesh Krishna, *A Functional Version of the Sparsity Theorem*, arXiv:2510.09609 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace PaperLib.NormedSpace

/-! ### Extended-Natural Support Cardinality (`l0Encard`) -/

section L0Encard

variable {ι α : Type*}

/-- The $\ell^0$-cardinality of `c : ι → α`, defined as `(Function.support c).encard : ℕ∞` so
infinite-support sequences evaluate to `⊤` rather than truncating to `0`. -/
@[expose] noncomputable def l0Encard [Zero α] (c : ι → α) : ℕ∞ :=
  (Function.support c).encard

/-- Definitional equation for `PaperLib.NormedSpace.l0Encard`. -/
lemma l0Encard_def [Zero α] (c : ι → α) :
    l0Encard c = (Function.support c).encard := rfl

@[simp, grind =]
lemma l0Encard_zero [Zero α] : l0Encard (0 : ι → α) = 0 := by
  simp [l0Encard_def]

@[simp, grind =]
lemma l0Encard_neg [InvolutiveNeg α] [Zero α] (hneg : (-0 : α) = 0) (c : ι → α) :
    l0Encard (-c) = l0Encard c := by
  rw [l0Encard_def, l0Encard_def]
  congr 1
  ext i
  simp only [Function.mem_support, Pi.neg_apply, ne_eq]
  constructor <;> intro h h0
  · exact h (by rw [h0, hneg])
  · exact h (neg_injective (h0.trans hneg.symm))

/-- Scaling by a scalar with no zero-smul divisors preserves `l0Encard`. -/
theorem l0Encard_smul_of_ne_zero {𝕜 : Type*} [Ring 𝕜] [AddCommGroup α] [Module 𝕜 α]
    [NoZeroSMulDivisors 𝕜 α] {r : 𝕜} (hr : r ≠ 0) (c : ι → α) :
    l0Encard (r • c) = l0Encard c := by
  rw [l0Encard_def, l0Encard_def]
  congr 1
  ext i
  simp only [Function.mem_support, Pi.smul_apply, ne_eq]
  constructor
  · intro h h0
    apply h
    rw [h0, smul_zero]
  · intro h h0
    exact h ((eq_zero_or_eq_zero_of_smul_eq_zero h0).resolve_left hr)

/-- Subadditivity of `l0Encard` under pointwise addition. -/
theorem l0Encard_add_le [AddZeroClass α] (c d : ι → α) :
    l0Encard (c + d) ≤ l0Encard c + l0Encard d := by
  rw [l0Encard_def, l0Encard_def, l0Encard_def]
  exact (Set.encard_le_encard (Function.support_add c d)).trans
    (Set.encard_union_le (Function.support c) (Function.support d))

@[simp, grind =]
lemma l0Encard_eq_zero_iff [Zero α] {c : ι → α} : l0Encard c = 0 ↔ c = 0 := by
  rw [l0Encard_def, Set.encard_eq_zero, Function.support_eq_empty_iff]

/-- Positive `l0Encard` characterizes nonzero functions. -/
theorem l0Encard_pos_iff [Zero α] {c : ι → α} : 0 < l0Encard c ↔ c ≠ 0 := by
  rw [pos_iff_ne_zero, ne_eq, l0Encard_eq_zero_iff]

/-- A single nonzero coordinate vector has `l0Encard` equal to `1`. -/
@[simp, grind =]
theorem l0Encard_single [DecidableEq ι] [Zero α] (i : ι) {a : α} (ha : a ≠ 0) :
    l0Encard (Pi.single i a) = 1 := by
  have hsupp : Function.support (Pi.single i a) = {i} := by
    ext j
    simp only [Function.mem_support, Set.mem_singleton_iff]
    by_cases hij : j = i
    · subst hij; simp [ha]
    · simp [hij]
  rw [l0Encard_def, hsupp, Set.encard_singleton]

/-- Monotonicity of `l0Encard` under support inclusion. -/
theorem l0Encard_le_of_support_subset [Zero α] {c : ι → α} {M : Set ι}
    (hM : Function.support c ⊆ M) : l0Encard c ≤ M.encard :=
  Set.encard_le_encard hM

/-- `l0Encard c < ⊤` holds if and only if `c` has finite support. -/
theorem l0Encard_lt_top_iff_finite_support [Zero α] (c : ι → α) :
    l0Encard c < ⊤ ↔ (Function.support c).Finite := by
  rw [l0Encard_def, lt_top_iff_ne_top, Set.encard_ne_top_iff]

/-- On finitely supported functions, `l0Encard` agrees with `Set.ncard`. -/
theorem l0Encard_eq_ncard_of_finite [Zero α] {c : ι → α} (hc : (Function.support c).Finite) :
    l0Encard c = ((Function.support c).ncard : ℕ∞) := by
  rw [l0Encard_def, hc.cast_ncard_eq]

/-- Reindexing along a bijection preserves `l0Encard`. -/
theorem l0Encard_comp_equiv {κ : Type*} [Zero α] (e : κ ≃ ι) (c : ι → α) :
    l0Encard (c ∘ e) = l0Encard c := by
  rw [l0Encard_def, l0Encard_def]
  have hpre : Function.support (c ∘ e) = e ⁻¹' Function.support c := by
    ext k
    simp [Function.mem_support]
  rw [hpre]
  exact Set.encard_preimage_of_bijective e.bijective _

/-- On a finite index type `ι`, `l0Encard c ≤ Fintype.card ι`. -/
theorem l0Encard_le_card [Zero α] [Fintype ι] (c : ι → α) :
    l0Encard c ≤ Fintype.card ι :=
  Set.encard_le_card.trans_eq ENat.card_eq_coe_fintype_card

end L0Encard

end PaperLib.NormedSpace

namespace PaperLib.lp

/-! ### Coordinate Support Restriction in `ℓ¹` -/

section RestrictL1

variable {ι E : Type*} [NormedAddCommGroup E]

/-- Coordinate restriction of `d : lp (fun _ : ι ↦ E) 1` to a subset `M : Set ι`, zeroing
coordinates outside `M`. -/
@[expose] noncomputable def restrictL1 (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) :
    lp (fun _ : ι ↦ E) 1 :=
  ⟨M.indicator (d : ι → E), by
    classical
    refine (lp.memℓp d).mono' (fun i ↦ ?_)
    by_cases hi : i ∈ M
    · simp [hi]
    · simp [hi]⟩

/-- Definitional equation for `PaperLib.lp.restrictL1`. -/
lemma restrictL1_def (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) :
    (lp.restrictL1 M d : ι → E) = M.indicator (d : ι → E) := rfl

@[simp, grind =]
lemma restrictL1_apply (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) (i : ι) :
    lp.restrictL1 M d i = M.indicator (d : ι → E) i := rfl

@[simp, grind =]
lemma restrictL1_empty (d : lp (fun _ : ι ↦ E) 1) : lp.restrictL1 ∅ d = 0 := by
  ext i
  simp [restrictL1_apply]

@[simp, grind =]
lemma restrictL1_univ (d : lp (fun _ : ι ↦ E) 1) : lp.restrictL1 Set.univ d = d := by
  ext i
  simp [restrictL1_apply]

@[simp, grind =]
lemma restrictL1_zero (M : Set ι) : lp.restrictL1 M (0 : lp (fun _ : ι ↦ E) 1) = 0 := by
  ext i
  classical
  rw [restrictL1_apply, Set.indicator_apply]
  split_ifs <;> simp

@[simp, grind =]
lemma restrictL1_neg (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) :
    lp.restrictL1 M (-d) = -lp.restrictL1 M d := by
  ext i
  classical
  simp only [restrictL1_apply, FunLike.coe_neg, Pi.neg_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- Coordinate restriction commutes with addition. -/
theorem restrictL1_add (M : Set ι) (c d : lp (fun _ : ι ↦ E) 1) :
    lp.restrictL1 M (c + d) = lp.restrictL1 M c + lp.restrictL1 M d := by
  ext i
  classical
  simp only [restrictL1_apply, FunLike.coe_add, Pi.add_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- Coordinate restriction commutes with subtraction. -/
theorem restrictL1_sub (M : Set ι) (c d : lp (fun _ : ι ↦ E) 1) :
    lp.restrictL1 M (c - d) = lp.restrictL1 M c - lp.restrictL1 M d := by
  ext i
  classical
  simp only [restrictL1_apply, FunLike.coe_sub, Pi.sub_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- Coordinate restriction commutes with scalar multiplication. -/
theorem restrictL1_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (M : Set ι) (a : 𝕜) (d : lp (fun _ : ι ↦ E) 1) :
    lp.restrictL1 M (a • d) = a • lp.restrictL1 M d := by
  ext i
  classical
  simp only [restrictL1_apply, FunLike.coe_smul, Pi.smul_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- Splitting an `ℓ¹` element across `M` and `Mᶜ` reconstructs the original element. -/
theorem restrictL1_add_compl (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) :
    lp.restrictL1 M d + lp.restrictL1 Mᶜ d = d := by
  ext i
  classical
  by_cases hi : i ∈ M <;> simp [restrictL1_apply, hi]

/-- Exact `ℓ¹` norm decomposition across `M` and `Mᶜ`: `‖d_M‖₁ + ‖d_{Mᶜ}‖₁ = ‖d‖₁`. -/
theorem norm_restrictL1_add_compl (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) :
    ‖lp.restrictL1 M d‖ + ‖lp.restrictL1 Mᶜ d‖ = ‖d‖ := by
  classical
  have hM := lp.hasSum_norm_one (lp.restrictL1 M d)
  have hMc := lp.hasSum_norm_one (lp.restrictL1 Mᶜ d)
  have hD := lp.hasSum_norm_one d
  have hsum : HasSum (fun i ↦ ‖lp.restrictL1 M d i‖ + ‖lp.restrictL1 Mᶜ d i‖)
      (‖lp.restrictL1 M d‖ + ‖lp.restrictL1 Mᶜ d‖) := hM.add hMc
  have hpt : (fun i ↦ ‖lp.restrictL1 M d i‖ + ‖lp.restrictL1 Mᶜ d i‖) = fun i ↦ ‖d i‖ := by
    funext i
    by_cases hi : i ∈ M <;> simp [restrictL1_apply, hi]
  rw [hpt] at hsum
  exact hsum.unique hD

/-- Restricting to a subset does not increase the `ℓ¹` norm. -/
theorem norm_restrictL1_le (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) :
    ‖lp.restrictL1 M d‖ ≤ ‖d‖ := by
  have h := norm_restrictL1_add_compl M d
  linarith [norm_nonneg (lp.restrictL1 Mᶜ d)]

/-- On a finite subset `M : Finset ι`, `‖lp.restrictL1 (M : Set ι) d‖ = ∑ i ∈ M, ‖d i‖`. -/
theorem norm_restrictL1_eq_sum (M : Finset ι) (d : lp (fun _ : ι ↦ E) 1) :
    ‖lp.restrictL1 (M : Set ι) d‖ = ∑ i ∈ M, ‖d i‖ := by
  have hhas := lp.hasSum_norm_one (lp.restrictL1 (M : Set ι) d)
  have hzero : ∀ i ∉ M, ‖lp.restrictL1 (M : Set ι) d i‖ = 0 := fun i hi ↦ by
    simp [restrictL1_apply, hi]
  have hfin : HasSum (fun i ↦ ‖lp.restrictL1 (M : Set ι) d i‖)
      (∑ i ∈ M, ‖lp.restrictL1 (M : Set ι) d i‖) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hsum_eq : ∑ i ∈ M, ‖lp.restrictL1 (M : Set ι) d i‖ = ∑ i ∈ M, ‖d i‖ :=
    Finset.sum_congr rfl fun i hi ↦ by simp [restrictL1_apply, hi]
  rw [hsum_eq] at hfin
  exact hhas.unique hfin

/-- The `l0Encard` of a coordinate restriction is at most the cardinality of the mask `M`. -/
theorem l0Encard_restrictL1_le (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) :
    PaperLib.NormedSpace.l0Encard (lp.restrictL1 M d : ι → E) ≤ M.encard := by
  refine PaperLib.NormedSpace.l0Encard_le_of_support_subset fun i hi ↦ ?_
  rw [Function.mem_support, restrictL1_apply] at hi
  by_contra hiM
  exact hi (Set.indicator_of_notMem hiM _)

/-- An element supported inside `M` equals its restriction to `M`. -/
theorem restrictL1_eq_self_of_support_subset {M : Set ι} {d : lp (fun _ : ι ↦ E) 1}
    (hd : Function.support (d : ι → E) ⊆ M) :
    lp.restrictL1 M d = d := by
  ext i
  classical
  by_cases hi : i ∈ M
  · simp [restrictL1_apply, hi]
  · have h0 : d i = 0 := by
      by_contra hne
      exact hi (hd hne)
    simp [restrictL1_apply, hi, h0]

/-- An element supported inside `M` has zero restriction to `Mᶜ`. -/
theorem restrictL1_compl_eq_zero_of_support_subset {M : Set ι} {d : lp (fun _ : ι ↦ E) 1}
    (hd : Function.support (d : ι → E) ⊆ M) :
    lp.restrictL1 Mᶜ d = 0 := by
  have h := restrictL1_add_compl M d
  rw [restrictL1_eq_self_of_support_subset hd] at h
  exact add_left_cancel (h.trans (add_zero d).symm)

/-- Unconditional coordinate expansion of `PaperLib.lp.restrictL1 M d` in
`lp (fun _ : ι ↦ E) 1`. -/
theorem hasSum_single_restrictL1 [DecidableEq ι] (M : Set ι) (d : lp (fun _ : ι ↦ E) 1) :
    HasSum (fun i : ι ↦ lp.single 1 i (M.indicator (d : ι → E) i)) (lp.restrictL1 M d) := by
  simpa [restrictL1_apply] using lp.hasSum_single ENNReal.one_ne_top (lp.restrictL1 M d)

end RestrictL1

end PaperLib.lp

namespace PaperLib.NormedSpace

/-! ### Bounded Linear `ℓ¹`-Synthesis and `ℓ¹`-Analysis Operators -/

section L1Operators

variable (𝕜 : Type*) {ι X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Series formula `θ a = ∑' i, a i • θ (lp.single 1 i 1)` for a bounded linear operator out of
`lp (fun _ : ι ↦ 𝕜) 1`. -/
theorem clm_lp_one_apply_eq_tsum [DecidableEq ι] (θ : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] X)
    (a : lp (fun _ : ι ↦ 𝕜) 1) :
    θ a = ∑' i : ι, a i • θ (lp.single (1 : ℝ≥0∞) i 1) :=
  (θ.hasSum_smul_lp_single ENNReal.one_ne_top a).tsum_eq.symm

section Synthesis

private lemma summable_smul_of_bddAbove [CompleteSpace X] {τ : ι → X}
    (hτ : BddAbove (Set.range fun i ↦ ‖τ i‖)) (a : lp (fun _ : ι ↦ 𝕜) 1) :
    Summable fun i : ι ↦ a i • τ i := by
  obtain ⟨C, hC⟩ := hτ
  have hC' : ∀ i : ι, ‖τ i‖ ≤ max C 0 := fun i ↦ (hC ⟨i, rfl⟩).trans (le_max_left C 0)
  have hdom : Summable fun i : ι ↦ max C 0 * ‖a i‖ :=
    (lp.hasSum_norm_one a).summable.mul_left (max C 0)
  refine Summable.of_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC' i) (norm_nonneg (a i))

/-- Norm bound for `∑' i, a i • τ i` when `‖τ i‖ ≤ C` uniformly. -/
theorem norm_tsum_smul_le_of_bound {τ : ι → X} {C : ℝ}
    (hC : ∀ i : ι, ‖τ i‖ ≤ C) (a : lp (fun _ : ι ↦ 𝕜) 1) :
    ‖∑' i : ι, a i • τ i‖ ≤ C * ‖a‖ := by
  have ha : Summable fun i : ι ↦ ‖a i‖ := (lp.hasSum_norm_one a).summable
  have hdom : Summable fun i : ι ↦ C * ‖a i‖ := ha.mul_left C
  have hsum : Summable fun i : ι ↦ ‖a i • τ i‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg (a i))
  calc ‖∑' i : ι, a i • τ i‖
      ≤ ∑' i : ι, ‖a i • τ i‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' i : ι, C * ‖a i‖ := hsum.tsum_le_tsum (fun i ↦ by
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg (a i))) hdom
    _ = C * ∑' i : ι, ‖a i‖ := tsum_mul_left
    _ = C * ‖a‖ := by rw [(lp.hasSum_norm_one a).tsum_eq]

variable [CompleteSpace X]

/-- Bounded linear $\ell^1$-synthesis operator `a ↦ ∑' i, a i • τ i` associated to any norm-bounded
family `τ : ι → X` in a Banach space `X`. -/
@[expose] noncomputable def l1SynthesisCLM (τ : ι → X) (hτ : BddAbove (Set.range fun i ↦ ‖τ i‖)) :
    lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] X :=
  let C : ℝ := max (Classical.choose hτ) 0
  have hC : ∀ i : ι, ‖τ i‖ ≤ C := fun i ↦
    ((Classical.choose_spec hτ) ⟨i, rfl⟩).trans (le_max_left _ 0)
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' i : ι, a i • τ i
      map_add' := fun a b ↦ by
        have ha := summable_smul_of_bddAbove 𝕜 hτ a
        have hb := summable_smul_of_bddAbove 𝕜 hτ b
        simpa only [FunLike.coe_add, Pi.add_apply, add_smul] using ha.tsum_add hb
      map_smul' := fun r a ↦ by
        have ha := summable_smul_of_bddAbove 𝕜 hτ a
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        exact (ha.hasSum.const_smul r).tsum_eq }
    C
    (fun a ↦ norm_tsum_smul_le_of_bound 𝕜 hC a)

/-- Definitional equation for `PaperLib.NormedSpace.l1SynthesisCLM`. -/
lemma l1SynthesisCLM_def (τ : ι → X) (hτ : BddAbove (Set.range fun i ↦ ‖τ i‖))
    (a : lp (fun _ : ι ↦ 𝕜) 1) :
    l1SynthesisCLM 𝕜 τ hτ a = ∑' i : ι, a i • τ i := rfl

/-- Coordinate-series application formula for `PaperLib.NormedSpace.l1SynthesisCLM`. -/
lemma l1SynthesisCLM_apply (τ : ι → X) (hτ : BddAbove (Set.range fun i ↦ ‖τ i‖))
    (a : lp (fun _ : ι ↦ 𝕜) 1) :
    l1SynthesisCLM 𝕜 τ hτ a = ∑' i : ι, a i • τ i := rfl

/-- The synthesis series `i ↦ a i • τ i` has unconditional sum `l1SynthesisCLM 𝕜 τ hτ a`. -/
theorem hasSum_l1SynthesisCLM (τ : ι → X) (hτ : BddAbove (Set.range fun i ↦ ‖τ i‖))
    (a : lp (fun _ : ι ↦ 𝕜) 1) :
    HasSum (fun i : ι ↦ a i • τ i) (l1SynthesisCLM 𝕜 τ hτ a) :=
  (summable_smul_of_bddAbove 𝕜 hτ a).hasSum

@[simp, grind =]
lemma l1SynthesisCLM_single [DecidableEq ι] (τ : ι → X)
    (hτ : BddAbove (Set.range fun i ↦ ‖τ i‖)) (i : ι) (r : 𝕜) :
    l1SynthesisCLM 𝕜 τ hτ (lp.single (E := fun _ : ι ↦ 𝕜) (1 : ℝ≥0∞) i r) = r • τ i := by
  rw [l1SynthesisCLM_apply]
  refine (tsum_eq_single i fun j hj ↦ ?_).trans (by simp)
  rw [lp.single_apply_ne (E := fun _ : ι ↦ 𝕜) 1 i r hj, zero_smul]

/-- Operator norm bound on `l1SynthesisCLM 𝕜 τ hτ` from any uniform bound `∀ i, ‖τ i‖ ≤ C` with
`0 ≤ C`. -/
theorem norm_l1SynthesisCLM_le (τ : ι → X) (hτ : BddAbove (Set.range fun i ↦ ‖τ i‖))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i : ι, ‖τ i‖ ≤ C) :
    ‖l1SynthesisCLM 𝕜 τ hτ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun a ↦ norm_tsum_smul_le_of_bound 𝕜 hC a

/-- Any bounded linear operator `θ : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] X` agrees with
`l1SynthesisCLM 𝕜 τ hτ` whenever `θ (lp.single 1 i 1) = τ i`. -/
theorem l1SynthesisCLM_of_clm_eq [DecidableEq ι] (θ : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] X)
    (τ : ι → X) (hτ : BddAbove (Set.range fun i ↦ ‖τ i‖))
    (hsingle : ∀ i : ι, θ (lp.single (1 : ℝ≥0∞) i 1) = τ i) :
    l1SynthesisCLM 𝕜 τ hτ = θ := by
  ext a
  rw [l1SynthesisCLM_apply, clm_lp_one_apply_eq_tsum 𝕜 θ a]
  exact tsum_congr fun i ↦ by rw [hsingle i]

end Synthesis

section Analysis

variable [CompleteSpace X]

/-- Uniform Banach--Steinhaus bound for pointwise $\ell^1$-summable families of functionals. -/
theorem exists_bound_tsum_norm_apply {f : ι → StrongDual 𝕜 X}
    (hf : ∀ x : X, Summable fun i : ι ↦ ‖f i x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∑' i : ι, ‖f i x‖ ≤ C * ‖x‖ := by
  classical
  let T : Finset ι → X →L[𝕜] lp (fun _ : ι ↦ 𝕜) 1 := fun s ↦
    ∑ i ∈ s, (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ 𝕜) 1 i).comp (f i)
  have hpt : ∀ x : X, ∃ M : ℝ, ∀ s : Finset ι, ‖T s x‖ ≤ M := fun x ↦ by
    refine ⟨∑' i : ι, ‖f i x‖, fun s ↦ ?_⟩
    have hnorm : ‖T s x‖ = ∑ i ∈ s, ‖f i x‖ := by
      simp only [T, sum_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, lp.singleContinuousLinearMap_apply]
      simpa [Real.rpow_one] using lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 1)
        (by norm_num) (fun i ↦ f i x) s
    rw [hnorm]
    exact (hf x).sum_le_tsum s fun _ _ ↦ norm_nonneg _
  obtain ⟨C, hC⟩ := banach_steinhaus (g := T) hpt
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  refine (hf x).tsum_le_of_sum_le fun s ↦ ?_
  have hnorm : ‖T s x‖ = ∑ i ∈ s, ‖f i x‖ := by
    simp only [T, sum_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, lp.singleContinuousLinearMap_apply]
    simpa [Real.rpow_one] using lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 1)
      (by norm_num) (fun i ↦ f i x) s
  calc ∑ i ∈ s, ‖f i x‖ = ‖T s x‖ := hnorm.symm
    _ ≤ ‖T s‖ * ‖x‖ := (T s).le_opNorm x
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (hC s) (norm_nonneg x)
    _ ≤ max C 0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg x)

/-- Bounded linear $\ell^1$-analysis operator `x ↦ (f i x)_i` associated to any pointwise
$\ell^1$-summable family `f : ι → StrongDual 𝕜 X` on a Banach space `X` (via the Banach--Steinhaus
uniform boundedness principle). -/
@[expose] noncomputable def l1AnalysisCLM (f : ι → StrongDual 𝕜 X)
    (hf : ∀ x : X, Summable fun i : ι ↦ ‖f i x‖) :
    X →L[𝕜] lp (fun _ : ι ↦ 𝕜) 1 :=
  let hbound := exists_bound_tsum_norm_apply 𝕜 hf
  let C : ℝ := Classical.choose hbound
  have hspec : 0 ≤ C ∧ ∀ x : X, ∑' i : ι, ‖f i x‖ ≤ C * ‖x‖ := Classical.choose_spec hbound
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ f i x, memℓp_gen (by simpa using hf x)⟩
      map_add' := fun x y ↦ by
        ext i
        change f i (x + y) = f i x + f i y
        exact map_add (f i) x y
      map_smul' := fun r x ↦ by
        ext i
        change f i (r • x) = r • f i x
        exact map_smul (f i) r x }
    C
    (fun x ↦ by
      have hhas := lp.hasSum_norm_one (⟨fun i ↦ f i x, memℓp_gen (by simpa using hf x)⟩ :
        lp (fun _ : ι ↦ 𝕜) 1)
      simpa [← hhas.tsum_eq] using hspec.2 x)

/-- Definitional coordinate evaluation of `PaperLib.NormedSpace.l1AnalysisCLM`. -/
lemma l1AnalysisCLM_def (f : ι → StrongDual 𝕜 X) (hf : ∀ x : X, Summable fun i : ι ↦ ‖f i x‖)
    (x : X) (i : ι) :
    l1AnalysisCLM 𝕜 f hf x i = f i x := rfl

@[simp, grind =]
lemma l1AnalysisCLM_apply (f : ι → StrongDual 𝕜 X) (hf : ∀ x : X, Summable fun i : ι ↦ ‖f i x‖)
    (x : X) (i : ι) :
    l1AnalysisCLM 𝕜 f hf x i = f i x := rfl

/-- Exact $\ell^1$-norm formula `‖l1AnalysisCLM 𝕜 f hf x‖ = ∑' i, ‖f i x‖`. -/
theorem norm_l1AnalysisCLM_apply (f : ι → StrongDual 𝕜 X)
    (hf : ∀ x : X, Summable fun i : ι ↦ ‖f i x‖) (x : X) :
    ‖l1AnalysisCLM 𝕜 f hf x‖ = ∑' i : ι, ‖f i x‖ := by
  have hhas := lp.hasSum_norm_one (l1AnalysisCLM 𝕜 f hf x)
  simpa [l1AnalysisCLM_apply] using hhas.tsum_eq.symm

end Analysis

end L1Operators

end PaperLib.NormedSpace
