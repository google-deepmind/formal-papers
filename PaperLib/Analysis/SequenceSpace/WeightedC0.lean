module

public import PaperLib.Analysis.SequenceSpace.MatrixClass
public import PaperLib.Analysis.SequenceSpace.WeightedLp

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Weighted Null Sequence Spaces $c_0(w)$ and Their Matrix Classes

This module defines the positively weighted vector-valued null sequence space
`SequenceSpace.WeightedC0 w hw X` over an arbitrary index type $\iota$, strictly positive weight
$w : \iota \to (0, \infty)$, and normed additive commutative group $X$, consisting of families
$f : \iota \to X$ satisfying $w(i) \|f(i)\|_X \to 0$ along the cofinite filter.

It equips `WeightedC0 w hw X` with a diamond-free Banach space structure (transferring completeness
from `WeightedLp ∞ w hw X` via closedness), develops evaluation, single-coordinate insertion,
weight-change operators, unconditional coordinate expansions, the diagonal isometric equivalence
$D_w \colon c_0(w) \simeq_{\mathrm{li}} C_0(\iota, \mathbb{K})$ on discrete index types, the
coordinate-free isometric dual identification $c_0(w)^* \simeq_{\mathrm{li}} \ell^1_{w^{-1}}$, the
BK/AK-space and Schauder basis structure on $\mathbb{N}$, the exact characterization of the matrix
classes $(c_0(r), \ell_\infty(s))$ and $(c_0(r), c_0(s))$, operator norm formulas, Hausdorff measure
of noncompactness and compactness criteria, and non-vacuous $\inf_n w_n = 0$ separation witnesses.

## Main declarations

* **Carrier and Banach structure**: `SequenceSpace.WeightedC0`, `WeightedC0.ext`,
  `WeightedC0.toFun_eq_coe`, `WeightedC0.tendsto_mul_norm`, `WeightedC0.ofTendsto`,
  `WeightedC0.memℓp_infty_of_tendsto`, `WeightedC0.toWeightedLp`, `WeightedC0.toWeightedLpLI`,
  diamond-free `NormedAddCommGroup`, `NormedSpace 𝕜`, and `CompleteSpace`.
* **Coordinate and norm API**: `coe_zero`, `coe_add`, `coe_neg`, `coe_sub`, `coe_nsmul`,
  `coe_zsmul`, `coe_smul`, `coe_sum`, `zero_apply`, `add_apply`, `neg_apply`, `sub_apply`,
  `smul_apply`, `sum_apply`, `norm_mul_apply_le_norm`, `norm_apply_le_div`, `norm_eq_ciSup_mul`,
  `norm_le_of_forall_mul_le`, `bddAbove_range_mul_norm`.
* **Operators, basis, and diagonal isometry**: `WeightedC0.evalCLM`, `WeightedC0.norm_evalCLM`,
  `WeightedC0.single`, `WeightedC0.norm_single`, `WeightedC0.singleCLM`,
  `WeightedC0.norm_singleCLM`, `WeightedC0.changeWeight`, `WeightedC0.norm_changeWeight_le`,
  `WeightedC0.hasSum_single`, `WeightedC0.hasSum_smul_single`, `WeightedC0.toC0Equiv`.
* **Isometric dual $c_0(w)^* \simeq_{\mathrm{li}} \ell^1_{w^{-1}}$**: `WeightedC0.invPos`,
  `WeightedC0.sum_inv_mul_norm_apply_single_one_le`,
  `WeightedC0.summable_inv_mul_norm_apply_single_one`, `WeightedC0.dualEquiv`,
  `WeightedC0.dualEquiv_apply`, `WeightedC0.dualEquiv_symm_apply`,
  `WeightedC0.norm_strongDual_eq_tsum_inv`.
* **BK/AK structure and weighted matrix classes on $\mathbb{N}$**:
  `SequenceSpace.weightedC0ToSeqLM`, `SequenceSpace.weightedLpToSeqLM`,
  `SequenceSpace.isBKSpace_weightedC0`, `SequenceSpace.isAKSpace_weightedC0`,
  `SequenceSpace.weightedC0SchauderBasis`, `SequenceSpace.diagConjMatrix`,
  `SequenceSpace.HasBoundedWeightedRowL1`, `SequenceSpace.mem_betaDual_weightedC0_iff`,
  `SequenceSpace.betaDualNorm_weightedC0_eq_tsum`,
  `SequenceSpace.memMatrixClass_weightedC0_lInfty_iff`,
  `SequenceSpace.memMatrixClass_weightedC0_weightedC0_iff`,
  `SequenceSpace.norm_matrixTransformCLM_weightedC0`,
  `SequenceSpace.hausdorffNoncompactness_matrixTransformCLM_weightedC0`,
  `SequenceSpace.isCompactOperator_matrixTransformCLM_weightedC0_iff`.
* **Vanishing-infimum separation witnesses**: `SequenceSpace.decayInvWeight`,
  `SequenceSpace.geomHalfWeight`, `SequenceSpace.iInf_decayInvWeight`,
  `SequenceSpace.decayInvSqrtWitness`, `SequenceSpace.not_memLInftySeq_decayInvSqrtWitness`,
  `SequenceSpace.not_memC0Seq_decayInvSqrtWitness`.

## References

* Arnab Patra, Jyoti Rani, Sanjay Kumar Mahto, *Spectral properties of the Rhaly operator on
  weighted null sequence spaces and associated operator ideals*, arXiv:2305.04624 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Topology
open scoped ENNReal ZeroAtInfty BigOperators ComplexConjugate

namespace SequenceSpace

/-! ### Section 1: Weighted null sequence space `WeightedC0` and Banach structure -/

/-- The positively weighted null sequence space $c_0(w, X)$ over an index type `ι`, strictly
positive weight `w : ι → ℝ` (`hw : ∀ i, 0 < w i`), and normed additive commutative group `X`,
consisting of families `f : ι → X` such that `w i * ‖f i‖ → 0` along `Filter.cofinite`. -/
structure WeightedC0 {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (X : Type*) [NormedAddCommGroup X] : Type _ where
  /-- Underlying family `ι → X`. -/
  toFun : ι → X
  /-- Weighted norms `w i * ‖toFun i‖` vanish along the cofinite filter. -/
  tendsto_mul_norm' : Tendsto (fun i ↦ w i * ‖toFun i‖) Filter.cofinite (𝓝 0)

namespace WeightedC0

section Instances

variable {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i} {X : Type*} [NormedAddCommGroup X]

/-- Function-like coercion viewing `f : WeightedC0 w hw X` as a family `ι → X`. -/
instance instFunLike : FunLike (WeightedC0 w hw X) ι X where
  coe := WeightedC0.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Coordinatewise extensionality for `WeightedC0 w hw X`. -/
@[ext]
theorem ext {f g : WeightedC0 w hw X} (h : ∀ i, f i = g i) : f = g :=
  DFunLike.ext f g h

/-- `f.toFun` agrees with function coercion `⇑f`. -/
theorem toFun_eq_coe (f : WeightedC0 w hw X) : f.toFun = ⇑f := rfl

/-- The weighted coordinate norms `w i * ‖f i‖` tend to `0` along `Filter.cofinite`. -/
theorem tendsto_mul_norm (f : WeightedC0 w hw X) :
    Tendsto (fun i ↦ w i * ‖f i‖) Filter.cofinite (𝓝 0) :=
  f.tendsto_mul_norm'

/-- Construct an element of `WeightedC0 w hw X` from a family `f : ι → X` whose weighted norms
`w i * ‖f i‖` tend to `0` along `Filter.cofinite`. -/
def ofTendsto (f : ι → X) (hf : Tendsto (fun i ↦ w i * ‖f i‖) Filter.cofinite (𝓝 0)) :
    WeightedC0 w hw X :=
  ⟨f, hf⟩

/-- Coordinate evaluation of `WeightedC0.ofTendsto f hf`. -/
@[simp, grind =]
theorem ofTendsto_apply (f : ι → X)
    (hf : Tendsto (fun i ↦ w i * ‖f i‖) Filter.cofinite (𝓝 0)) (i : ι) :
    ofTendsto (hw := hw) f hf i = f i := rfl

/-- Any family `f : ι → X` with `w i * ‖f i‖ → 0` along `Filter.cofinite` has bounded weighted
norms, hence defines an `ℓ^∞` family. -/
theorem memℓp_infty_of_tendsto {f : ι → X}
    (hf : Tendsto (fun i ↦ w i * ‖f i‖) Filter.cofinite (𝓝 0)) :
    BddAbove (Set.range fun i ↦ w i * ‖f i‖) := by
  have hfin : {i | ¬ w i * ‖f i‖ < 1}.Finite :=
    eventually_cofinite.1 (hf.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨M, hM⟩ := (hfin.image fun i ↦ w i * ‖f i‖).bddAbove
  refine ⟨max 1 M, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : ¬ w i * ‖f i‖ < 1
  · exact le_max_of_le_right (hM ⟨i, hi, rfl⟩)
  · exact le_max_of_le_left (not_not.1 hi).le

/-- Canonical embedding of `WeightedC0 w hw X` into `WeightedLp ∞ w hw X`. -/
def toWeightedLp (f : WeightedC0 w hw X) : WeightedLp ∞ w hw X :=
  WeightedLp.ofBddAbove (⇑f) (memℓp_infty_of_tendsto f.tendsto_mul_norm)

/-- `toWeightedLp` preserves every coordinate value. -/
@[simp, grind =]
theorem toWeightedLp_apply (f : WeightedC0 w hw X) (i : ι) : f.toWeightedLp i = f i := rfl

/-- `toWeightedLp` is injective. -/
theorem toWeightedLp_injective :
    Function.Injective (toWeightedLp : WeightedC0 w hw X → WeightedLp ∞ w hw X) :=
  fun _ _ h ↦ ext fun i ↦ DFunLike.congr_fun h i

/-- Additive commutative group structure on `WeightedC0 w hw X`. -/
instance instAddCommGroup : AddCommGroup (WeightedC0 w hw X) where
  zero := ⟨0, by simp only [Pi.zero_apply, norm_zero, mul_zero]; exact tendsto_const_nhds⟩
  add f g := ⟨⇑f + ⇑g, squeeze_zero (g := fun i ↦ w i * ‖f i‖ + w i * ‖g i‖)
    (fun i ↦ mul_nonneg (hw i).le (norm_nonneg _))
    (fun i ↦ (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw i).le).trans_eq (mul_add _ _ _))
    (by simpa only [add_zero] using f.tendsto_mul_norm.add g.tendsto_mul_norm)⟩
  neg f := ⟨-⇑f, by simpa only [Pi.neg_apply, norm_neg] using f.tendsto_mul_norm⟩
  sub f g := ⟨⇑f - ⇑g, squeeze_zero (g := fun i ↦ w i * ‖f i‖ + w i * ‖g i‖)
    (fun i ↦ mul_nonneg (hw i).le (norm_nonneg _))
    (fun i ↦ (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw i).le).trans_eq (mul_add _ _ _))
    (by simpa only [add_zero] using f.tendsto_mul_norm.add g.tendsto_mul_norm)⟩
  nsmul n f := ⟨n • ⇑f, squeeze_zero (g := fun i ↦ (n : ℝ) * (w i * ‖f i‖))
    (fun i ↦ mul_nonneg (hw i).le (norm_nonneg _))
    (fun i ↦ (mul_le_mul_of_nonneg_left norm_nsmul_le (hw i).le).trans_eq (by ring))
    (by simpa only [mul_zero] using tendsto_const_nhds.mul f.tendsto_mul_norm)⟩
  zsmul n f := ⟨n • ⇑f, squeeze_zero (g := fun i ↦ ‖n‖ * (w i * ‖f i‖))
    (fun i ↦ mul_nonneg (hw i).le (norm_nonneg _))
    (fun i ↦ (mul_le_mul_of_nonneg_left (norm_zsmul_le n (f i)) (hw i).le).trans_eq (by ring))
    (by simpa only [mul_zero] using tendsto_const_nhds.mul f.tendsto_mul_norm)⟩
  add_assoc f g h := ext fun i ↦ add_assoc (f i) (g i) (h i)
  zero_add f := ext fun i ↦ zero_add (f i)
  add_zero f := ext fun i ↦ add_zero (f i)
  nsmul_zero f := ext fun i ↦ zero_nsmul (f i)
  nsmul_succ n f := ext fun i ↦ succ_nsmul (f i) n
  zsmul_zero' f := ext fun i ↦ zero_zsmul (f i)
  zsmul_succ' n f := ext fun i ↦ by
    change (((n + 1 : ℕ) : ℤ) • f i) = (n : ℤ) • f i + f i
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n f := ext fun i ↦ by
    change (Int.negSucc n • f i) = -((n.succ : ℤ) • f i); rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel f := ext fun i ↦ neg_add_cancel (f i)
  add_comm f g := ext fun i ↦ add_comm (f i) (g i)
  sub_eq_add_neg f g := ext fun i ↦ sub_eq_add_neg (f i) (g i)

/-- Norm on `WeightedC0 w hw X` inherited from `WeightedLp ∞ w hw X`. -/
instance instNorm : Norm (WeightedC0 w hw X) where norm f := ‖f.toWeightedLp‖

/-- Diamond-free `NormedAddCommGroup` on `WeightedC0 w hw X` induced by `toWeightedLp`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedC0 w hw X) where
  dist f g := dist f.toWeightedLp g.toWeightedLp
  edist f g := edist f.toWeightedLp g.toWeightedLp
  dist_self f := dist_self f.toWeightedLp
  dist_comm f g := dist_comm f.toWeightedLp g.toWeightedLp
  dist_triangle f g h := dist_triangle f.toWeightedLp g.toWeightedLp h.toWeightedLp
  edist_dist f g := edist_dist f.toWeightedLp g.toWeightedLp
  eq_of_dist_eq_zero h := toWeightedLp_injective (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toWeightedLp g.toWeightedLp = ‖(-f + g).toWeightedLp‖
    have hfg : (-f + g).toWeightedLp = -f.toWeightedLp + g.toWeightedLp := by ext i; rfl
    rw [hfg]; exact dist_eq_norm_neg_add f.toWeightedLp g.toWeightedLp

/-- `𝕜`-module structure on `WeightedC0 w hw X` for any normed field `𝕜`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    Module 𝕜 (WeightedC0 w hw X) where
  smul c f := ⟨c • ⇑f, squeeze_zero (g := fun i ↦ ‖c‖ * (w i * ‖f i‖))
    (fun i ↦ mul_nonneg (hw i).le (norm_nonneg _))
    (fun i ↦ (mul_le_mul_of_nonneg_left (norm_smul_le c (f i)) (hw i).le).trans_eq (by ring))
    (by simpa only [mul_zero] using tendsto_const_nhds.mul f.tendsto_mul_norm)⟩
  one_smul f := ext fun i ↦ one_smul 𝕜 (f i)
  mul_smul a b f := ext fun i ↦ mul_smul a b (f i)
  smul_zero a := ext fun i ↦ smul_zero a
  smul_add a f g := ext fun i ↦ smul_add a (f i) (g i)
  add_smul a b f := ext fun i ↦ add_smul a b (f i)
  zero_smul f := ext fun i ↦ zero_smul 𝕜 (f i)

/-- Diamond-free `NormedSpace 𝕜` on `WeightedC0 w hw X` over any normed field `𝕜`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    NormedSpace 𝕜 (WeightedC0 w hw X) where
  norm_smul_le a f := by
    change ‖(a • f).toWeightedLp‖ ≤ ‖a‖ * ‖f.toWeightedLp‖
    have haf : (a • f).toWeightedLp = a • f.toWeightedLp := by ext i; rfl
    rw [haf]; exact norm_smul_le a f.toWeightedLp

/-- The zero element of `WeightedC0 w hw X` coerces to the zero function. -/
@[simp, grind =] theorem coe_zero : ⇑(0 : WeightedC0 w hw X) = 0 := rfl

/-- Addition in `WeightedC0 w hw X` coerces to pointwise addition. -/
@[simp, grind =] theorem coe_add (f g : WeightedC0 w hw X) : ⇑(f + g) = ⇑f + ⇑g := rfl

/-- Negation in `WeightedC0 w hw X` coerces to pointwise negation. -/
@[simp, grind =] theorem coe_neg (f : WeightedC0 w hw X) : ⇑(-f) = -⇑f := rfl

/-- Subtraction in `WeightedC0 w hw X` coerces to pointwise subtraction. -/
@[simp, grind =] theorem coe_sub (f g : WeightedC0 w hw X) : ⇑(f - g) = ⇑f - ⇑g := rfl

/-- Natural-number scalar multiplication in `WeightedC0 w hw X` coerces pointwise. -/
@[simp, grind =] theorem coe_nsmul (n : ℕ) (f : WeightedC0 w hw X) : ⇑(n • f) = n • ⇑f := rfl

/-- Integer scalar multiplication in `WeightedC0 w hw X` coerces pointwise. -/
@[simp, grind =] theorem coe_zsmul (n : ℤ) (f : WeightedC0 w hw X) : ⇑(n • f) = n • ⇑f := rfl

/-- Scalar multiplication in `WeightedC0 w hw X` coerces to pointwise scalar multiplication. -/
@[simp, grind =] theorem coe_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (c : 𝕜) (f : WeightedC0 w hw X) : ⇑(c • f) = c • ⇑f := rfl

/-- Finite sums in `WeightedC0 w hw X` coerce to pointwise finite sums. -/
@[simp, grind =] theorem coe_sum {κ : Type*} (s : Finset κ) (F : κ → WeightedC0 w hw X) :
    ⇑(∑ k ∈ s, F k) = ∑ k ∈ s, ⇑(F k) :=
  map_sum ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
    WeightedC0 w hw X →+ (ι → X)) F s

/-- Pointwise evaluation of `0 : WeightedC0 w hw X`. -/
@[grind =] theorem zero_apply (i : ι) : (0 : WeightedC0 w hw X) i = 0 := rfl

/-- Pointwise evaluation of `f + g` in `WeightedC0 w hw X`. -/
@[grind =] theorem add_apply (f g : WeightedC0 w hw X) (i : ι) : (f + g) i = f i + g i := rfl

/-- Pointwise evaluation of `-f` in `WeightedC0 w hw X`. -/
@[grind =] theorem neg_apply (f : WeightedC0 w hw X) (i : ι) : (-f) i = -f i := rfl

/-- Pointwise evaluation of `f - g` in `WeightedC0 w hw X`. -/
@[grind =] theorem sub_apply (f g : WeightedC0 w hw X) (i : ι) : (f - g) i = f i - g i := rfl

/-- Pointwise evaluation of `c • f` in `WeightedC0 w hw X`. -/
@[grind =] theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (c : 𝕜) (f : WeightedC0 w hw X) (i : ι) : (c • f) i = c • f i := rfl

/-- Pointwise evaluation of a finite sum in `WeightedC0 w hw X`. -/
@[grind =] theorem sum_apply {κ : Type*} (s : Finset κ) (F : κ → WeightedC0 w hw X) (i : ι) :
    (∑ k ∈ s, F k) i = ∑ k ∈ s, F k i := by simp [coe_sum]

/-- Definitional norm formula `‖f‖ = ‖f.toWeightedLp‖` on `WeightedC0 w hw X`. -/
theorem norm_def (f : WeightedC0 w hw X) : ‖f‖ = ‖f.toWeightedLp‖ := rfl

/-- Each weighted coordinate norm `w i * ‖f i‖` is bounded by `‖f‖`. -/
theorem norm_mul_apply_le_norm (f : WeightedC0 w hw X) (i : ι) : w i * ‖f i‖ ≤ ‖f‖ :=
  WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f.toWeightedLp i

/-- Each coordinate norm satisfies `‖f i‖ ≤ ‖f‖ / w i`. -/
theorem norm_apply_le_div (f : WeightedC0 w hw X) (i : ι) : ‖f i‖ ≤ ‖f‖ / w i :=
  WeightedLp.norm_apply_le_div ENNReal.top_ne_zero f.toWeightedLp i

/-- The range of weighted norms `w i * ‖f i‖` of `f : WeightedC0 w hw X` is bounded above. -/
theorem bddAbove_range_mul_norm (f : WeightedC0 w hw X) :
    BddAbove (Set.range fun i ↦ w i * ‖f i‖) :=
  WeightedLp.bddAbove_range_mul_norm f.toWeightedLp

/-- The norm of `f : WeightedC0 w hw X` equals `⨆ i, w i * ‖f i‖`. -/
theorem norm_eq_ciSup_mul (f : WeightedC0 w hw X) : ‖f‖ = ⨆ i, w i * ‖f i‖ :=
  WeightedLp.norm_eq_ciSup_mul f.toWeightedLp

/-- For `0 ≤ C`, `‖f‖ ≤ C` whenever `∀ i, w i * ‖f i‖ ≤ C`. -/
theorem norm_le_of_forall_mul_le (f : WeightedC0 w hw X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, w i * ‖f i‖ ≤ C) : ‖f‖ ≤ C :=
  WeightedLp.norm_le_of_forall_mul_le f.toWeightedLp hC h

/-- Canonical linear isometric embedding of `WeightedC0 w hw X` into `WeightedLp ∞ w hw X`. -/
def toWeightedLpLI (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] :
    WeightedC0 w hw X →ₗᵢ[𝕜] WeightedLp ∞ w hw X where
  toFun := toWeightedLp
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' _ := rfl

/-- Evaluation formula for `WeightedC0.toWeightedLpLI 𝕜`. -/
@[simp, grind =]
theorem toWeightedLpLI_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    (f : WeightedC0 w hw X) : toWeightedLpLI 𝕜 f = f.toWeightedLp := rfl

/-- The range of `toWeightedLp` is closed in `WeightedLp ∞ w hw X`. -/
theorem isClosed_range_toWeightedLp :
    IsClosed (Set.range (toWeightedLp : WeightedC0 w hw X → WeightedLp ∞ w hw X)) := by
  have hEq : Set.range (toWeightedLp : WeightedC0 w hw X → WeightedLp ∞ w hw X) =
      {g : WeightedLp ∞ w hw X | Tendsto (fun i ↦ w i * ‖g i‖) Filter.cofinite (𝓝 0)} := by
    ext g
    constructor
    · rintro ⟨f, rfl⟩
      exact f.tendsto_mul_norm
    · intro hg
      refine ⟨ofTendsto (⇑g) hg, ?_⟩
      ext i
      rfl
  rw [hEq]
  refine IsSeqClosed.isClosed fun u g hu hlim ↦ ?_
  rw [Set.mem_ofPred_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have hdist : ‖g - u N‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hN N le_rfl
  have hev := (hu N).eventually (gt_mem_nhds (half_pos hε))
  refine hev.mono fun i hi ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]
  have htri : w i * ‖g i‖ ≤ ‖g - u N‖ + w i * ‖u N i‖ := by
    calc w i * ‖g i‖ ≤ w i * (‖(g - u N) i‖ + ‖u N i‖) :=
          mul_le_mul_of_nonneg_left (by simpa using norm_le_norm_sub_add (g i) (u N i)) (hw i).le
      _ = w i * ‖(g - u N) i‖ + w i * ‖u N i‖ := mul_add _ _ _
      _ ≤ ‖g - u N‖ + w i * ‖u N i‖ := add_le_add
          (WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero (g - u N) i) le_rfl
  linarith

/-- Completeness of `WeightedC0 w hw X` whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (WeightedC0 w hw X) := by
  let S := Set.range (toWeightedLp : WeightedC0 w hw X → WeightedLp ∞ w hw X)
  let e : WeightedC0 w hw X ≃ᵢ S :=
    { toFun f := ⟨f.toWeightedLp, f, rfl⟩
      invFun g := ofTendsto (⇑g.val) (by
        obtain ⟨f, hf⟩ := g.property
        simpa [← hf] using f.tendsto_mul_norm)
      left_inv f := ext fun _ ↦ rfl
      right_inv g := Subtype.ext (by ext _; rfl)
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have hcomp : CompleteSpace S := isClosed_range_toWeightedLp.completeSpace_coe
  exact e.completeSpace_iff.2 hcomp

end Instances

/-! ### Section 2: Operators, unconditional basis, and diagonal isomorphism -/

section Operators

variable {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i} {X : Type*} [NormedAddCommGroup X]

/-- Continuous coordinate evaluation `f ↦ f i` as a bounded `𝕜`-linear map
`WeightedC0 w hw X →L[𝕜] X`. -/
def evalCLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] (i : ι) :
    WeightedC0 w hw X →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun f := f i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (w i)⁻¹ fun f ↦ by
      change ‖f i‖ ≤ (w i)⁻¹ * ‖f‖
      simpa only [inv_mul_eq_div] using norm_apply_le_div f i

/-- Evaluation formula for `WeightedC0.evalCLM 𝕜 i`. -/
@[simp, grind =] theorem evalCLM_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    (i : ι) (f : WeightedC0 w hw X) : evalCLM 𝕜 i f = f i := rfl

/-- Operator norm bound `‖evalCLM 𝕜 i‖ ≤ (w i)⁻¹`. -/
theorem norm_evalCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X] (i : ι) :
    ‖(evalCLM 𝕜 i : WeightedC0 w hw X →L[𝕜] X)‖ ≤ (w i)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (hw i).le) _

/-- The `WeightedC0 w hw X` element supported at `i : ι` with value `x : X`. -/
def single [DecidableEq ι] (i : ι) (x : X) : WeightedC0 w hw X :=
  ofTendsto (Pi.single i x) <| tendsto_const_nhds.congr' <|
    (eventually_cofinite_ne i).mono fun j hj ↦ by simp [Pi.single_eq_of_ne hj]

/-- Coordinate formula for `WeightedC0.single i x`. -/
@[simp, grind =] theorem single_apply [DecidableEq ι] (i : ι) (x : X) (j : ι) :
    (single i x : WeightedC0 w hw X) j = (Pi.single i x : ι → X) j := rfl

/-- Evaluation of `WeightedC0.single i x` at the supported index `i`. -/
theorem single_apply_self [DecidableEq ι] (i : ι) (x : X) :
    (single i x : WeightedC0 w hw X) i = x := by rw [single_apply, Pi.single_eq_same]

/-- Evaluation of `WeightedC0.single i x` away from the supported index `i`. -/
theorem single_apply_ne [DecidableEq ι] (i : ι) (x : X) {j : ι} (hji : j ≠ i) :
    (single i x : WeightedC0 w hw X) j = 0 := by rw [single_apply, Pi.single_eq_of_ne hji]

/-- Exact norm of `WeightedC0.single i x`: `‖single i x‖ = w i * ‖x‖`. -/
theorem norm_single [DecidableEq ι] (i : ι) (x : X) :
    ‖(single i x : WeightedC0 w hw X)‖ = w i * ‖x‖ := by
  change ‖(single (w := w) (hw := hw) i x).toWeightedLp‖ = w i * ‖x‖
  have hEq : (single (w := w) (hw := hw) i x).toWeightedLp = WeightedLp.single ∞ i x := by
    ext j; simp [WeightedLp.single_apply]
  rw [hEq, WeightedLp.norm_single ENNReal.zero_lt_top]

/-- Exact operator norm `‖evalCLM 𝕜 i‖ = (w i)⁻¹` when `X` is nontrivial. -/
theorem norm_evalCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    [Nontrivial X] (i : ι) :
    ‖(evalCLM 𝕜 i : WeightedC0 w hw X →L[𝕜] X)‖ = (w i)⁻¹ := by
  classical
  refine le_antisymm (norm_evalCLM_le 𝕜 i) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hpos : 0 < w i * ‖x‖ := mul_pos (hw i) (norm_pos_iff.mpr hx)
  have hle := (evalCLM 𝕜 i : WeightedC0 w hw X →L[𝕜] X).le_opNorm (single i x)
  rw [evalCLM_apply, single_apply_self, norm_single] at hle
  have hle' : (w i)⁻¹ * (w i * ‖x‖) ≤
      ‖(evalCLM 𝕜 i : WeightedC0 w hw X →L[𝕜] X)‖ * (w i * ‖x‖) := by
    simpa [inv_mul_cancel_left₀ (hw i).ne'] using hle
  exact le_of_mul_le_mul_right hle' hpos

/-- Continuous coordinate insertion `x ↦ single i x` as a bounded `𝕜`-linear map
`X →L[𝕜] WeightedC0 w hw X`. -/
def singleCLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    [DecidableEq ι] (i : ι) : X →L[𝕜] WeightedC0 w hw X :=
  LinearMap.mkContinuous
    { toFun x := single i x
      map_add' x y := ext fun j ↦ by
        simp only [single_apply, add_apply, Pi.single_add, Pi.add_apply]
      map_smul' c x := ext fun j ↦ by
        simp only [single_apply, RingHom.id_apply, smul_apply, Pi.single_smul, Pi.smul_apply] }
    (w i) fun x ↦ (norm_single i x).le

/-- Evaluation formula for `WeightedC0.singleCLM 𝕜 i`. -/
@[simp, grind =] theorem singleCLM_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    [DecidableEq ι] (i : ι) (x : X) :
    (singleCLM 𝕜 i : X →L[𝕜] WeightedC0 w hw X) x = single i x := rfl

/-- Operator norm bound `‖singleCLM 𝕜 i‖ ≤ w i`. -/
theorem norm_singleCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    [DecidableEq ι] (i : ι) :
    ‖(singleCLM 𝕜 i : X →L[𝕜] WeightedC0 w hw X)‖ ≤ w i :=
  LinearMap.mkContinuous_norm_le _ (hw i).le _

/-- Exact operator norm `‖singleCLM 𝕜 i‖ = w i` when `X` is nontrivial. -/
theorem norm_singleCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    [DecidableEq ι] [Nontrivial X] (i : ι) :
    ‖(singleCLM 𝕜 i : X →L[𝕜] WeightedC0 w hw X)‖ = w i := by
  refine le_antisymm (norm_singleCLM_le 𝕜 i) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hle := (singleCLM 𝕜 i : X →L[𝕜] WeightedC0 w hw X).le_opNorm x
  rw [singleCLM_apply, norm_single] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx)

/-- Continuous linear inclusion `WeightedC0 w₂ hw₂ X →L[𝕜] WeightedC0 w₁ hw₁ X` induced by
`∀ i, w₁ i ≤ C * w₂ i` (`0 ≤ C`). -/
def changeWeight (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ i, w₁ i ≤ C * w₂ i) :
    WeightedC0 w₂ hw₂ X →L[𝕜] WeightedC0 w₁ hw₁ X :=
  LinearMap.mkContinuous
    { toFun f := ofTendsto (⇑f) <| by
        refine squeeze_zero (g := fun i ↦ C * (w₂ i * ‖f i‖))
          (fun i ↦ mul_nonneg (hw₁ i).le (norm_nonneg _)) (fun i ↦ ?_) ?_
        · calc w₁ i * ‖f i‖ ≤ (C * w₂ i) * ‖f i‖ :=
                mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _)
            _ = C * (w₂ i * ‖f i‖) := mul_assoc _ _ _
        · simpa only [mul_zero] using tendsto_const_nhds.mul f.tendsto_mul_norm
      map_add' _ _ := ext fun _ ↦ rfl
      map_smul' _ _ := ext fun _ ↦ rfl }
    C fun f ↦ norm_le_of_forall_mul_le _ (mul_nonneg hC (norm_nonneg f)) fun i ↦ by
      change w₁ i * ‖f i‖ ≤ C * ‖f‖
      calc w₁ i * ‖f i‖ ≤ (C * w₂ i) * ‖f i‖ := mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _)
        _ = C * (w₂ i * ‖f i‖) := mul_assoc _ _ _
        _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (norm_mul_apply_le_norm f i) hC

/-- Coordinate evaluation of `WeightedC0.changeWeight`. -/
@[simp, grind =] theorem changeWeight_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ i, w₁ i ≤ C * w₂ i)
    (f : WeightedC0 w₂ hw₂ X) (i : ι) : changeWeight 𝕜 hw₁ hw₂ hC hle f i = f i := rfl

/-- Operator norm bound `‖changeWeight 𝕜 hw₁ hw₂ hC hle‖ ≤ C`. -/
theorem norm_changeWeight_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ i, w₁ i ≤ C * w₂ i) :
    ‖(changeWeight 𝕜 (X := X) hw₁ hw₂ hC hle :
      WeightedC0 w₂ hw₂ X →L[𝕜] WeightedC0 w₁ hw₁ X)‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Unconditional coordinate expansion `HasSum (fun i ↦ single i (f i)) f` in
`WeightedC0 w hw X`. -/
theorem hasSum_single [DecidableEq ι] (f : WeightedC0 w hw X) :
    HasSum (fun i ↦ single (w := w) (hw := hw) i (f i)) f := by
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hfin : {i : ι | ¬ w i * ‖f i‖ < ε / 2}.Finite :=
    eventually_cofinite.1 (f.tendsto_mul_norm.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨hfin.toFinset, fun s hs ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (norm_le_of_forall_mul_le (f - ∑ i ∈ s, single i (f i))
    (half_pos hε).le fun j ↦ ?_).trans_lt (half_lt_self hε)
  have hnorm : (f - ∑ i ∈ s, single (w := w) (hw := hw) i (f i)) j =
      if j ∈ s then 0 else f j := by
    rw [sub_apply, sum_apply]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [single_apply_ne k (f k) hkj.symm]
      · intro hmem; exact (hmem hj).elim
    · rw [ite_eq_right hj, Finset.sum_eq_zero, sub_zero]
      intro k hk; exact single_apply_ne k (f k) fun hjk ↦ hj (hjk ▸ hk)
  rw [hnorm]
  split_ifs with hj
  · simp [(half_pos hε).le]
  · have hmem : j ∉ hfin.toFinset := fun hmem ↦ hj (hs hmem)
    rw [Set.Finite.mem_toFinset] at hmem; exact (not_not.1 hmem).le

/-- Unconditional scalar coordinate expansion `HasSum (fun i ↦ f i • single i 1) f` in
`WeightedC0 w hw 𝕜`. -/
theorem hasSum_smul_single {𝕜 : Type*} [RCLike 𝕜] [DecidableEq ι] (f : WeightedC0 w hw 𝕜) :
    HasSum (fun i ↦ f i • single (w := w) (hw := hw) i (1 : 𝕜)) f := by
  have hfn : (fun i ↦ f i • single (w := w) (hw := hw) i (1 : 𝕜)) =
      fun i ↦ single (w := w) (hw := hw) i (f i) := by
    ext i j; by_cases hji : j = i <;> simp [hji, smul_eq_mul]
  rw [hfn]; exact hasSum_single f

end Operators

end WeightedC0

end SequenceSpace

end

public noncomputable section

open Filter Topology
open scoped ENNReal ZeroAtInfty BigOperators ComplexConjugate

namespace SequenceSpace

namespace WeightedC0

section DiagonalEquiv

variable {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}

/-- Diagonal isometric isomorphism `D_w : WeightedC0 w hw 𝕜 ≃ₗᵢ[𝕜] C₀(ι, 𝕜)` sending
`f` to `i ↦ (w i : 𝕜) * f i` on a discrete index type `ι`. -/
def toC0Equiv (𝕜 : Type*) [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι] :
    WeightedC0 w hw 𝕜 ≃ₗᵢ[𝕜] C₀(ι, 𝕜) where
  toFun f := ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ (w i : 𝕜) * f i) <| by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa only [norm_mul, RCLike.norm_ofReal, abs_of_pos (hw _)] using f.tendsto_mul_norm
  invFun g := ofTendsto (fun i ↦ ((w i)⁻¹ : 𝕜) * g i) <| by
    have hfn : (fun i ↦ w i * ‖((w i)⁻¹ : 𝕜) * g i‖) = fun i ↦ ‖g i‖ := by
      ext i; rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hw i),
        ← mul_assoc, mul_inv_cancel₀ (hw i).ne', one_mul]
    rw [hfn]; simpa only [norm_zero] using g.tendsto_cofinite.norm
  left_inv f := ext fun i ↦ by
    have hne : (w i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw i).ne'
    simp only [ofTendsto_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  right_inv g := by
    ext i; have hne : (w i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw i).ne'
    simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, ofTendsto_apply, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]
  norm_map' f := by
    let g : C₀(ι, 𝕜) := ZeroAtInftyContinuousMap.mkOfDiscrete (fun j ↦ (w j : 𝕜) * f j) (by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simpa only [norm_mul, RCLike.norm_ofReal, abs_of_pos (hw _)] using f.tendsto_mul_norm)
    change ‖g‖ = ‖f‖
    refine le_antisymm ?_ ?_
    · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun i ↦ ?_
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (hw i)]
      exact norm_mul_apply_le_norm f i
    · refine norm_le_of_forall_mul_le f (norm_nonneg g) fun i ↦ ?_
      have h := ZeroAtInftyContinuousMap.norm_coe_le_norm g i
      rwa [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (hw i)] at h

/-- Forward evaluation formula for `WeightedC0.toC0Equiv`. -/
@[simp, grind =] theorem toC0Equiv_apply (𝕜 : Type*) [RCLike 𝕜]
    [TopologicalSpace ι] [DiscreteTopology ι] (f : WeightedC0 w hw 𝕜) (i : ι) :
    toC0Equiv (hw := hw) 𝕜 f i = (w i : 𝕜) * f i := by simp [toC0Equiv]

/-- Inverse evaluation formula for `WeightedC0.toC0Equiv`. -/
@[simp, grind =] theorem toC0Equiv_symm_apply (𝕜 : Type*) [RCLike 𝕜]
    [TopologicalSpace ι] [DiscreteTopology ι] (g : C₀(ι, 𝕜)) (i : ι) :
    (toC0Equiv (hw := hw) 𝕜).symm g i = ((w i)⁻¹ : 𝕜) * g i := (rfl)

/-- Image of a single-coordinate vector under `WeightedC0.toC0Equiv`. -/
@[simp] theorem toC0Equiv_single (𝕜 : Type*) [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι]
    [DecidableEq ι] (i : ι) (x : 𝕜) :
    toC0Equiv (hw := hw) 𝕜 (single i x) = ZeroAtInftyContinuousMap.single i ((w i : 𝕜) * x) := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [single_apply_ne i x hji, ZeroAtInftyContinuousMap.single_eq_of_ne hji]

end DiagonalEquiv

/-! ### Section 3: Isometric dual $c_0(w)^* \simeq_{\mathrm{li}} \ell^1_{w^{-1}}$ -/

section Dual

/-- Positivity of the reciprocal weight `i ↦ (w i)⁻¹`. -/
theorem invPos {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 < w i) (i : ι) : 0 < (w i)⁻¹ :=
  inv_pos.mpr (hw i)

private lemma smul_single_one_eq {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {w : ι → ℝ} {hw : ∀ i, 0 < w i} (i : ι) (c : 𝕜) :
    c • (single i (1 : 𝕜) : WeightedC0 w hw 𝕜) = single i c := by
  ext j; by_cases hji : j = i
  · subst hji; simp [smul_eq_mul]
  · simp [single_apply_ne i _ hji]

/-- For any `Λ : StrongDual 𝕜 (WeightedC0 w hw 𝕜)`, finite sums of `(w i)⁻¹ * ‖Λ (single i 1)‖`
are bounded above by `‖Λ‖`. -/
theorem sum_inv_mul_norm_apply_single_one_le {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {w : ι → ℝ} {hw : ∀ i, 0 < w i} (Λ : StrongDual 𝕜 (WeightedC0 w hw 𝕜)) (s : Finset ι) :
    ∑ i ∈ s, (w i)⁻¹ * ‖Λ (single i (1 : 𝕜))‖ ≤ ‖Λ‖ := by
  set u : ι → 𝕜 := fun i ↦ conj (Λ (single i 1)) / (‖Λ (single i 1)‖ : 𝕜)
  have hu (i : ι) : ‖u i‖ ≤ 1 := by simpa [u] using div_self_le_one ‖Λ (single i (1 : 𝕜))‖
  have hΛu (i : ι) : Λ (single i (((w i)⁻¹ : 𝕜) * u i)) =
      (((w i)⁻¹ * ‖Λ (single i (1 : 𝕜))‖ : ℝ) : 𝕜) := by
    rw [← smul_single_one_eq, map_smul, smul_eq_mul, mul_assoc,
      show u i * Λ (single i 1) = (‖Λ (single i (1 : 𝕜))‖ : 𝕜) from by
        simp only [u, div_mul_eq_mul_div, RCLike.conj_mul]
        rcases eq_or_ne (‖Λ (single i (1 : 𝕜))‖ : 𝕜) 0 with h | h
        · simp [h]
        · rw [sq, mul_div_cancel_right₀ _ h]]
    push_cast; rfl
  set g : WeightedC0 w hw 𝕜 := ∑ i ∈ s, single i (((w i)⁻¹ : 𝕜) * u i)
  have hg : ‖g‖ ≤ 1 := norm_le_of_forall_mul_le g zero_le_one fun j ↦ by
    have hgj : g j = if j ∈ s then ((w j)⁻¹ : 𝕜) * u j else 0 := by
      rw [sum_apply]
      by_cases hj : j ∈ s
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [single_apply_ne k _ hkj.symm]
        · intro hmem; exact (hmem hj).elim
      · rw [ite_eq_right hj, Finset.sum_eq_zero]
        intro k hk; exact single_apply_ne k _ fun hjk ↦ hj (hjk ▸ hk)
    rw [hgj]
    split_ifs with hj
    · rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hw j), ← mul_assoc,
        mul_inv_cancel₀ (hw j).ne', one_mul]; exact hu j
    · simp
  have hΛg : Λ g = ((∑ i ∈ s, (w i)⁻¹ * ‖Λ (single i (1 : 𝕜))‖ : ℝ) : 𝕜) := by
    simp [g, map_sum, hΛu]
  have hnonneg : 0 ≤ ∑ i ∈ s, (w i)⁻¹ * ‖Λ (single i (1 : 𝕜))‖ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (invPos hw i).le (norm_nonneg _)
  calc ∑ i ∈ s, (w i)⁻¹ * ‖Λ (single i (1 : 𝕜))‖ = ‖Λ g‖ := by
        rw [hΛg, RCLike.norm_ofReal, abs_of_nonneg hnonneg]
    _ ≤ ‖Λ‖ * ‖g‖ := Λ.le_opNorm g
    _ ≤ ‖Λ‖ := mul_le_of_le_one_right (norm_nonneg Λ) hg

/-- The weighted coordinate norms `(w i)⁻¹ * ‖Λ (single i 1)‖` of any continuous linear
functional on `WeightedC0 w hw 𝕜` are summable. -/
theorem summable_inv_mul_norm_apply_single_one {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {w : ι → ℝ} {hw : ∀ i, 0 < w i} (Λ : StrongDual 𝕜 (WeightedC0 w hw 𝕜)) :
    Summable fun i ↦ (w i)⁻¹ * ‖Λ (single i (1 : 𝕜))‖ :=
  summable_of_sum_le (fun i ↦ mul_nonneg (invPos hw i).le (norm_nonneg _))
    (sum_inv_mul_norm_apply_single_one_le Λ)

private lemma summable_mul_of_weightedLp_one {𝕜 ι : Type*} [RCLike 𝕜]
    {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    (a : WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜) (f : WeightedC0 w hw 𝕜) :
    Summable fun i ↦ a i * f i := by
  refine ((WeightedLp.summable_mul_norm_one a).mul_right ‖f‖).of_norm_bounded fun i ↦ ?_
  rw [norm_mul]
  calc ‖a i‖ * ‖f i‖ = ((w i)⁻¹ * ‖a i‖) * (w i * ‖f i‖) := by
        rw [mul_assoc, mul_left_comm ‖a i‖ (w i) ‖f i‖, ← mul_assoc (w i)⁻¹ (w i),
          inv_mul_cancel₀ (hw i).ne', one_mul]
    _ ≤ ((w i)⁻¹ * ‖a i‖) * ‖f‖ := mul_le_mul_of_nonneg_left (norm_mul_apply_le_norm f i)
        (mul_nonneg (invPos hw i).le (norm_nonneg _))

private lemma norm_tsum_mul_le_of_weightedLp_one {𝕜 ι : Type*} [RCLike 𝕜]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (a : WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜) (f : WeightedC0 w hw 𝕜) :
    ‖∑' i, a i * f i‖ ≤ ‖a‖ * ‖f‖ := by
  have hnorm : Summable fun i ↦ ‖a i * f i‖ := (summable_mul_of_weightedLp_one a f).norm
  calc ‖∑' i, a i * f i‖ ≤ ∑' i, ‖a i * f i‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i, ((w i)⁻¹ * ‖a i‖) * ‖f‖ :=
        hnorm.tsum_le_tsum (fun i ↦ by
          rw [norm_mul]
          calc ‖a i‖ * ‖f i‖ = ((w i)⁻¹ * ‖a i‖) * (w i * ‖f i‖) := by
                rw [mul_assoc, mul_left_comm ‖a i‖ (w i) ‖f i‖, ← mul_assoc (w i)⁻¹ (w i),
                  inv_mul_cancel₀ (hw i).ne', one_mul]
            _ ≤ ((w i)⁻¹ * ‖a i‖) * ‖f‖ := mul_le_mul_of_nonneg_left
                (norm_mul_apply_le_norm f i) (mul_nonneg (invPos hw i).le (norm_nonneg _)))
          ((WeightedLp.summable_mul_norm_one a).mul_right ‖f‖)
    _ = (∑' i, (w i)⁻¹ * ‖a i‖) * ‖f‖ := tsum_mul_right
    _ = ‖a‖ * ‖f‖ := by rw [WeightedLp.norm_eq_tsum_mul_norm_one]

private def dualPairingCLM {𝕜 ι : Type*} [RCLike 𝕜] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (a : WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜) : StrongDual 𝕜 (WeightedC0 w hw 𝕜) :=
  LinearMap.mkContinuous
    { toFun f := ∑' i, a i * f i
      map_add' f g := by
        have hfn : (fun i ↦ a i * (f + g) i) = fun i ↦ a i * f i + a i * g i := by
          ext i; rw [add_apply, mul_add]
        rw [hfn]; exact (summable_mul_of_weightedLp_one a f).tsum_add
          (summable_mul_of_weightedLp_one a g)
      map_smul' c f := by
        have hfn : (fun i ↦ a i * (c • f) i) = fun i ↦ c * (a i * f i) := by
          ext i; rw [smul_apply, smul_eq_mul, mul_left_comm]
        rw [hfn, RingHom.id_apply, smul_eq_mul, tsum_mul_left] }
    ‖a‖ (norm_tsum_mul_le_of_weightedLp_one hw a)

/-- Isometric dual equivalence
`WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜 ≃ₗᵢ[𝕜] StrongDual 𝕜 (WeightedC0 w hw 𝕜)`
sending `a` to the continuous linear functional `f ↦ ∑' i, a i * f i`. -/
def dualEquiv {𝕜 ι : Type*} [RCLike 𝕜] {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜 ≃ₗᵢ[𝕜] StrongDual 𝕜 (WeightedC0 w hw 𝕜) := by
  classical
  have hsingle (a : WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜) (i : ι) :
      dualPairingCLM hw a (single i (1 : 𝕜)) = a i := by
    have hfn : (fun j ↦ a j * (single (w := w) (hw := hw) i (1 : 𝕜)) j) =
        fun j ↦ if j = i then a i else 0 := by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · rw [single_apply_ne i _ hji, mul_zero, ite_eq_right hji]
    change ∑' j, a j * (single (w := w) (hw := hw) i (1 : 𝕜)) j = a i; rw [hfn, tsum_ite_eq]
  let P : WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜 →ₗᵢ[𝕜]
      StrongDual 𝕜 (WeightedC0 w hw 𝕜) :=
    { toFun := dualPairingCLM hw
      map_add' a b := by
        ext f; change (∑' i, (a + b) i * f i) = (∑' i, a i * f i) + ∑' i, b i * f i
        have hfn : (fun i ↦ (a + b) i * f i) = fun i ↦ a i * f i + b i * f i := by
          ext i; simp [WeightedLp.add_apply, add_mul]
        rw [hfn]; exact (summable_mul_of_weightedLp_one a f).tsum_add
          (summable_mul_of_weightedLp_one b f)
      map_smul' c a := by
        ext f; change (∑' i, (c • a) i * f i) = c * ∑' i, a i * f i
        have hfn : (fun i ↦ (c • a) i * f i) = fun i ↦ c * (a i * f i) := by
          ext i; simp [WeightedLp.smul_apply, mul_assoc]
        rw [hfn, tsum_mul_left]
      norm_map' a := by
        refine le_antisymm
          (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
            (norm_tsum_mul_le_of_weightedLp_one hw a)) ?_
        rw [WeightedLp.norm_eq_tsum_mul_norm_one]
        exact le_of_tendsto (WeightedLp.summable_mul_norm_one a).hasSum
          (Eventually.of_forall fun s ↦ by
            simpa [hsingle a] using sum_inv_mul_norm_apply_single_one_le (dualPairingCLM hw a) s) }
  refine LinearIsometryEquiv.ofSurjective P fun Λ ↦ ?_
  let a : WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜 :=
    WeightedLp.ofSummableOne (fun i ↦ Λ (single i (1 : 𝕜)))
      (summable_inv_mul_norm_apply_single_one Λ)
  refine ⟨a, ?_⟩
  ext f
  have h1 : HasSum (fun i ↦ a i * f i) (P a f) := (summable_mul_of_weightedLp_one a f).hasSum
  have h2 : HasSum (fun i ↦ a i * f i) (Λ f) :=
    ((hasSum_smul_single f).mapL Λ).congr_fun fun i ↦ by simp [a, smul_eq_mul, mul_comm]
  exact h1.unique h2

/-- Forward evaluation formula for `WeightedC0.dualEquiv`:
`dualEquiv hw a f = ∑' i, a i * f i`. -/
theorem dualEquiv_apply {𝕜 ι : Type*} [RCLike 𝕜] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (a : WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜) (f : WeightedC0 w hw 𝕜) :
    dualEquiv hw a f = ∑' i, a i * f i := by rfl

/-- Evaluation of `WeightedC0.dualEquiv hw a` on a single coordinate vector. -/
@[simp] theorem dualEquiv_apply_single {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (a : WeightedLp 1 (fun i ↦ (w i)⁻¹) (invPos hw) 𝕜) (i : ι) (c : 𝕜) :
    dualEquiv hw a (single i c) = a i * c := by
  rw [dualEquiv_apply]
  have hfn : (fun j ↦ a j * (single (w := w) (hw := hw) i c) j) =
      fun j ↦ if j = i then a i * c else 0 := by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · rw [single_apply_ne i _ hji, mul_zero, ite_eq_right hji]
  rw [hfn, tsum_ite_eq]

/-- The inverse of `WeightedC0.dualEquiv hw` evaluates a functional on `single i 1`. -/
@[simp] theorem dualEquiv_symm_apply {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (Λ : StrongDual 𝕜 (WeightedC0 w hw 𝕜)) (i : ι) :
    (dualEquiv hw).symm Λ i = Λ (single i (1 : 𝕜)) := by
  have h := congrArg (fun g : StrongDual 𝕜 (WeightedC0 w hw 𝕜) ↦ g (single i (1 : 𝕜)))
    ((dualEquiv hw).apply_symm_apply Λ)
  rwa [dualEquiv_apply_single, mul_one] at h

/-- Exact strong-dual norm formula on `WeightedC0 w hw 𝕜`:
`‖Λ‖ = ∑' i, (w i)⁻¹ * ‖Λ (single i 1)‖`. -/
theorem norm_strongDual_eq_tsum_inv {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (Λ : StrongDual 𝕜 (WeightedC0 w hw 𝕜)) :
    ‖Λ‖ = ∑' i, (w i)⁻¹ * ‖Λ (single i (1 : 𝕜))‖ := by
  rw [← (dualEquiv hw).symm.norm_map Λ, WeightedLp.norm_eq_tsum_mul_norm_one]
  exact tsum_congr fun i ↦ by rw [dualEquiv_symm_apply]

end Dual

end WeightedC0

/-! ### Section 4: BK/AK structure and matrix classes $(c_0(r), c_0(s))$ on $\mathbb{N}$ -/

section BKAndAK

variable (𝕜 : Type*) [RCLike 𝕜] {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)

/-- Canonical linear injection embedding `WeightedC0 w hw 𝕜` into `ℕ → 𝕜`. -/
def weightedC0ToSeqLM : WeightedC0 w hw 𝕜 →ₗ[𝕜] (ℕ → 𝕜) where
  toFun f := ⇑f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate evaluation of `weightedC0ToSeqLM`. -/
@[simp]
theorem weightedC0ToSeqLM_apply (f : WeightedC0 w hw 𝕜) (n : ℕ) :
    weightedC0ToSeqLM 𝕜 hw f n = f n := (rfl)

/-- `weightedC0ToSeqLM 𝕜 hw` is injective. -/
theorem weightedC0ToSeqLM_injective : Function.Injective (weightedC0ToSeqLM 𝕜 hw) :=
  fun _ _ h ↦ WeightedC0.ext (congrFun h)

/-- The sequence range of `weightedC0ToSeqLM 𝕜 hw` is `{x | MemC0Seq fun n ↦ w n * ‖x n‖}`. -/
theorem range_weightedC0ToSeqLM :
    Set.range (weightedC0ToSeqLM 𝕜 hw) = {x | MemC0Seq fun n ↦ w n * ‖x n‖} := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    rw [Set.mem_ofPred_eq, memC0Seq_def, ← Nat.cofinite_eq_atTop]
    exact f.tendsto_mul_norm
  · intro hx
    rw [Set.mem_ofPred_eq, memC0Seq_def, ← Nat.cofinite_eq_atTop] at hx
    exact ⟨WeightedC0.ofTendsto x hx, rfl⟩

private lemma memC0Seq_mul_norm_iff {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (x : ℕ → 𝕜) :
    MemC0Seq (fun n ↦ w n * ‖x n‖) ↔ MemC0Seq (fun n ↦ (w n : 𝕜) * x n) := by
  have hnorm₁ : (fun n ↦ ‖w n * ‖x n‖‖) = fun n ↦ w n * ‖x n‖ := by
    ext n; exact Real.norm_of_nonneg (mul_nonneg (hw n).le (norm_nonneg _))
  have hnorm₂ : (fun n ↦ ‖(w n : 𝕜) * x n‖) = fun n ↦ w n * ‖x n‖ := by
    ext n; rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hw n)]
  rw [memC0Seq_def, memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero (f := fun n ↦ w n * ‖x n‖),
    tendsto_zero_iff_norm_tendsto_zero (f := fun n ↦ (w n : 𝕜) * x n), hnorm₁, hnorm₂]

/-- Equivalent characterization of `Set.range (weightedC0ToSeqLM 𝕜 hw)` via
`MemC0Seq fun n ↦ (w n : 𝕜) * x n`. -/
theorem range_weightedC0ToSeqLM_mul :
    Set.range (weightedC0ToSeqLM 𝕜 hw) = {x | MemC0Seq fun n ↦ (w n : 𝕜) * x n} := by
  rw [range_weightedC0ToSeqLM]
  ext x
  exact memC0Seq_mul_norm_iff 𝕜 hw x

/-- Canonical linear injection embedding `WeightedLp p w hw 𝕜` into `ℕ → 𝕜`. -/
def weightedLpToSeqLM {p : ℝ≥0∞} : WeightedLp p w hw 𝕜 →ₗ[𝕜] (ℕ → 𝕜) where
  toFun f := ⇑f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate evaluation of `weightedLpToSeqLM`. -/
@[simp] theorem weightedLpToSeqLM_apply {p : ℝ≥0∞} (f : WeightedLp p w hw 𝕜) (n : ℕ) :
    weightedLpToSeqLM 𝕜 hw f n = f n := (rfl)

/-- `weightedLpToSeqLM 𝕜 hw` is injective. -/
theorem weightedLpToSeqLM_injective {p : ℝ≥0∞} :
    Function.Injective (weightedLpToSeqLM 𝕜 hw (p := p)) :=
  fun _ _ h ↦ WeightedLp.ext (congrFun h)

private lemma memLInftySeq_mul_norm_iff {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (x : ℕ → 𝕜) :
    MemLInftySeq (fun n ↦ w n * ‖x n‖) ↔ BddAbove (Set.range fun n ↦ w n * ‖x n‖) := by
  have hnorm : (fun n ↦ ‖w n * ‖x n‖‖) = fun n ↦ w n * ‖x n‖ := by
    ext n; exact Real.norm_of_nonneg (mul_nonneg (hw n).le (norm_nonneg _))
  rw [memLInftySeq_def, hnorm]

/-- The sequence range of `weightedLpToSeqLM 𝕜 hw (p := ∞)` is
`{x | MemLInftySeq fun n ↦ w n * ‖x n‖}`. -/
theorem range_weightedLpToSeqLM_infty :
    Set.range (weightedLpToSeqLM 𝕜 hw (p := ∞)) = {x | MemLInftySeq fun n ↦ w n * ‖x n‖} := by
  ext x
  rw [Set.mem_range, Set.mem_ofPred_eq, memLInftySeq_mul_norm_iff 𝕜 hw x]
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ WeightedLp.bddAbove_range_mul_norm f,
    fun hx ↦ ⟨WeightedLp.ofBddAbove x hx, rfl⟩⟩

/-- `WeightedLp p w hw 𝕜` (`1 ≤ p`) is a BK-space under `weightedLpToSeqLM 𝕜 hw`. -/
theorem isBKSpace_weightedLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsBKSpace (weightedLpToSeqLM 𝕜 hw (p := p)) where
  injective := weightedLpToSeqLM_injective 𝕜 hw
  continuous_coord k := by
    have hfn : (fun f : WeightedLp p w hw 𝕜 ↦ weightedLpToSeqLM 𝕜 hw f k) =
        WeightedLp.evalCLM 𝕜 k := funext fun f ↦ by simp
    rw [hfn]
    exact (WeightedLp.evalCLM (p := p) (w := w) (hw := hw) (X := 𝕜) 𝕜 k).continuous

/-- `WeightedC0 w hw 𝕜` is a BK-space under `weightedC0ToSeqLM 𝕜 hw`. -/
theorem isBKSpace_weightedC0 : IsBKSpace (weightedC0ToSeqLM 𝕜 hw) where
  injective := weightedC0ToSeqLM_injective 𝕜 hw
  continuous_coord k := by
    have hfn : (fun f : WeightedC0 w hw 𝕜 ↦ weightedC0ToSeqLM 𝕜 hw f k) =
        WeightedC0.evalCLM 𝕜 k := funext fun f ↦ by simp
    rw [hfn]
    exact (WeightedC0.evalCLM (w := w) (hw := hw) (X := 𝕜) 𝕜 k).continuous

/-- `WeightedC0 w hw 𝕜` has the AK-property under `weightedC0ToSeqLM 𝕜 hw`. -/
theorem isAKSpace_weightedC0 : IsAKSpace (weightedC0ToSeqLM 𝕜 hw) where
  isBKSpace := isBKSpace_weightedC0 𝕜 hw
  unitSeq_mem_range k := ⟨WeightedC0.single k (1 : 𝕜), by
    ext n
    simp [weightedC0ToSeqLM_apply, WeightedC0.single_apply, Pi.single_apply, unitSeq_apply]⟩
  tendsto_section f e he := by
    have heb : ∀ k, e k = WeightedC0.single (w := w) (hw := hw) k (1 : 𝕜) := fun k ↦
      weightedC0ToSeqLM_injective 𝕜 hw <| by
        rw [he k]; ext n
        simp [weightedC0ToSeqLM_apply, WeightedC0.single_apply, Pi.single_apply, unitSeq_apply]
    have hfun : (fun n ↦ ∑ k ∈ Finset.range n, (weightedC0ToSeqLM 𝕜 hw f k) • e k) =
        fun n ↦ ∑ k ∈ Finset.range n, f k • WeightedC0.single (w := w) (hw := hw) k (1 : 𝕜) := by
      ext n j; simp [heb, weightedC0ToSeqLM_apply]
    rw [hfun]
    exact (WeightedC0.hasSum_smul_single f).tendsto_sum_nat

/-- Canonical Schauder basis `(single k 1)_{k : ℕ}` of `WeightedC0 w hw 𝕜`. -/
def weightedC0SchauderBasis : SchauderBasis 𝕜 (WeightedC0 w hw 𝕜) :=
  (isAKSpace_weightedC0 𝕜 hw).toSchauderBasis

/-- The `k`-th basis vector of `weightedC0SchauderBasis 𝕜 hw` is `WeightedC0.single k 1`. -/
@[simp] theorem weightedC0SchauderBasis_apply (k : ℕ) :
    weightedC0SchauderBasis 𝕜 hw k = WeightedC0.single k (1 : 𝕜) := by
  apply weightedC0ToSeqLM_injective 𝕜 hw
  rw [weightedC0SchauderBasis, IsAKSpace.toSchauderBasis_apply, IsAKSpace.apply_unitVec]
  ext n
  simp [weightedC0ToSeqLM_apply, WeightedC0.single_apply, Pi.single_apply, unitSeq_apply]

/-- The `k`-th coordinate functional of `weightedC0SchauderBasis 𝕜 hw` is
`WeightedC0.evalCLM 𝕜 k`. -/
@[simp] theorem weightedC0SchauderBasis_coord (k : ℕ) :
    (weightedC0SchauderBasis 𝕜 hw).coord k = WeightedC0.evalCLM 𝕜 k := by
  ext f
  rw [weightedC0SchauderBasis, IsAKSpace.toSchauderBasis_coord, IsBKSpace.coordCLM_apply,
    WeightedC0.evalCLM_apply, weightedC0ToSeqLM_apply]

end BKAndAK

section WeightedMatrixClasses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Diagonal-conjugated matrix `(diagConjMatrix r s A) n k = (s n : 𝕜) * A n k / (r k : 𝕜)`,
translating matrix operators from `c₀(r) → c₀(s)` to `c₀ → c₀`. -/
def diagConjMatrix (r s : ℕ → ℝ) (A : ℕ → ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ (s n : 𝕜) * A n k / (r k : 𝕜)

/-- Definitional unfolding of `diagConjMatrix`. -/
theorem diagConjMatrix_def (r s : ℕ → ℝ) (A : ℕ → ℕ → 𝕜) :
    diagConjMatrix r s A = fun n k ↦ (s n : 𝕜) * A n k / (r k : 𝕜) := (rfl)

/-- Entrywise evaluation formula for `diagConjMatrix`. -/
@[simp] theorem diagConjMatrix_apply (r s : ℕ → ℝ) (A : ℕ → ℕ → 𝕜) (n k : ℕ) :
    diagConjMatrix r s A n k = (s n : 𝕜) * A n k / (r k : 𝕜) := (rfl)

/-- Uniform weighted row-`ℓ¹` condition for `(c₀(r), ℓ_∞(s))`: every row satisfies
`∑ k, s n * ‖A n k‖ / r k < ∞` and the weighted row sums are uniformly bounded over `n`. -/
def HasBoundedWeightedRowL1 (r s : ℕ → ℝ) (A : ℕ → ℕ → 𝕜) : Prop :=
  (∀ n, Summable fun k ↦ s n * ‖A n k‖ / r k) ∧ ∃ M : ℝ, ∀ n, ∑' k, s n * ‖A n k‖ / r k ≤ M

/-- Definitional unfolding of `HasBoundedWeightedRowL1`. -/
theorem hasBoundedWeightedRowL1_def (r s : ℕ → ℝ) (A : ℕ → ℕ → 𝕜) :
    HasBoundedWeightedRowL1 r s A ↔
      (∀ n, Summable fun k ↦ s n * ‖A n k‖ / r k) ∧
        ∃ M : ℝ, ∀ n, ∑' k, s n * ‖A n k‖ / r k ≤ M := Iff.rfl

/-- Finset-partial-sum characterization of `HasBoundedWeightedRowL1` for positive weights. -/
theorem hasBoundedWeightedRowL1_iff_finset {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    (A : ℕ → ℕ → 𝕜) :
    HasBoundedWeightedRowL1 r s A ↔
      ∃ M : ℝ, ∀ n (t : Finset ℕ), ∑ k ∈ t, s n * ‖A n k‖ / r k ≤ M := by
  constructor
  · rintro ⟨hsum, M, hM⟩
    exact ⟨M, fun n t ↦ ((hsum n).sum_le_tsum t fun k _ ↦
      div_nonneg (mul_nonneg (hs n).le (norm_nonneg _)) (hr k).le).trans (hM n)⟩
  · rintro ⟨M, hM⟩
    have hsum (n : ℕ) : Summable fun k ↦ s n * ‖A n k‖ / r k := summable_of_sum_le
      (fun k ↦ div_nonneg (mul_nonneg (hs n).le (norm_nonneg _)) (hr k).le) (hM n)
    exact ⟨hsum, M, fun n ↦ le_of_tendsto (hsum n).hasSum (Eventually.of_forall (hM n))⟩

private lemma norm_diagConjMatrix_apply {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    (A : ℕ → ℕ → 𝕜) (n k : ℕ) : ‖diagConjMatrix r s A n k‖ = s n * ‖A n k‖ / r k := by
  rw [diagConjMatrix_apply, norm_div, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_pos (hs n), abs_of_pos (hr k)]

/-- `HasBoundedRowL1 (diagConjMatrix r s A)` is equivalent to `HasBoundedWeightedRowL1 r s A`. -/
theorem hasBoundedRowL1_diagConjMatrix_iff {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    (A : ℕ → ℕ → 𝕜) : HasBoundedRowL1 (diagConjMatrix r s A) ↔ HasBoundedWeightedRowL1 r s A := by
  rw [hasBoundedRowL1_def, hasBoundedWeightedRowL1_def]; simp_rw [norm_diagConjMatrix_apply hr hs]

private lemma diagConjMatrix_mul_scale {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (A : ℕ → ℕ → 𝕜) (x : ℕ → 𝕜) (n k : ℕ) :
    diagConjMatrix r s A n k * ((r k : 𝕜) * x k) = (s n : 𝕜) * (A n k * x k) := by
  have hne : (r k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hr k).ne'
  rw [diagConjMatrix_apply]; field_simp [hne]

private lemma scale_unscale_eq {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (u : ℕ → 𝕜) :
    (fun k ↦ (r k : 𝕜) * (((r k)⁻¹ : 𝕜) * u k)) = u := by
  ext k; have hne : (r k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hr k).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **$\beta$-dual of $c_0(r)$**: a sequence `a` lies in `c₀(r)^β` if and only if
`∑' k, ‖a k‖ / r k < ∞`. -/
theorem mem_betaDual_weightedC0_iff {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (a : ℕ → 𝕜) :
    a ∈ betaDual {x : ℕ → 𝕜 | MemC0Seq fun n ↦ r n * ‖x n‖} ↔
      Summable fun k ↦ ‖a k‖ / r k := by
  let a' : ℕ → 𝕜 := fun k ↦ a k / (r k : 𝕜)
  have ha'_norm (k : ℕ) : ‖a' k‖ = ‖a k‖ / r k := by simp [a', norm_div, abs_of_pos (hr k)]
  have hmem_iff (x : ℕ → 𝕜) : x ∈ {x : ℕ → 𝕜 | MemC0Seq fun n ↦ r n * ‖x n‖} ↔
      (fun n ↦ (r n : 𝕜) * x n) ∈ {y : ℕ → 𝕜 | MemC0Seq y} := memC0Seq_mul_norm_iff 𝕜 hr x
  have hmul_eq (x : ℕ → 𝕜) : (fun k ↦ a k * x k) = fun k ↦ a' k * ((r k : 𝕜) * x k) := by
    ext k; have hne : (r k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hr k).ne'
    simp only [a']; field_simp [hne]
  have hbeta : a ∈ betaDual {x : ℕ → 𝕜 | MemC0Seq fun n ↦ r n * ‖x n‖} ↔
      a' ∈ betaDual {y : ℕ → 𝕜 | MemC0Seq y} := by
    rw [mem_betaDual_iff, mem_betaDual_iff]
    constructor
    · intro ha y hy
      let x : ℕ → 𝕜 := fun n ↦ ((r n)⁻¹ : 𝕜) * y n
      have hscale : (fun n ↦ (r n : 𝕜) * x n) = y := scale_unscale_eq hr y
      have hscale_k (k : ℕ) : (r k : 𝕜) * x k = y k := congrFun hscale k
      have hcs := ha x (by rw [hmem_iff, hscale]; exact hy)
      rw [hmul_eq] at hcs; simpa only [hscale_k] using hcs
    · intro ha' x hx
      rw [hmul_eq]; exact ha' (fun n ↦ (r n : 𝕜) * x n) ((hmem_iff x).1 hx)
  rw [hbeta, mem_betaDual_c0_iff]; simp_rw [ha'_norm]

/-- Exact $\beta$-dual norm on $c_0(r)$:
`betaDualNorm (weightedC0ToSeqLM 𝕜 hr) a = ∑' k, ‖a k‖ / r k`. -/
theorem betaDualNorm_weightedC0_eq_tsum {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) {a : ℕ → 𝕜}
    (ha : Summable fun k ↦ ‖a k‖ / r k) :
    betaDualNorm (weightedC0ToSeqLM 𝕜 hr) a = ∑' k, ‖a k‖ / r k := by
  let a' : ℕ → 𝕜 := fun k ↦ a k / (r k : 𝕜)
  have ha' : Summable fun k ↦ ‖a' k‖ := ha.congr fun k ↦ by simp [a', norm_div, abs_of_pos (hr k)]
  let e := WeightedC0.toC0Equiv (hw := hr) 𝕜
  have hEq :
      (fun f : WeightedC0 r hr 𝕜 ↦ ‖seriesLim fun k ↦ a k * weightedC0ToSeqLM 𝕜 hr f k‖) ''
          Metric.closedBall (0 : WeightedC0 r hr 𝕜) 1 =
        (fun g : C₀(ℕ, 𝕜) ↦ ‖seriesLim fun k ↦ a' k * FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜) g k‖) ''
          Metric.closedBall (0 : C₀(ℕ, 𝕜)) 1 := by
    ext t; constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨e f, by simpa [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hf, ?_⟩
      have hlim : (seriesLim fun k ↦ a k * weightedC0ToSeqLM 𝕜 hr f k) =
          seriesLim fun k ↦ a' k * FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜) (e f) k :=
        congrArg seriesLim (funext fun k ↦ by
          have hne : (r k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hr k).ne'
          simp only [e, a', FunLike.coeLinearMap_apply, WeightedC0.toC0Equiv_apply,
            weightedC0ToSeqLM_apply]
          field_simp [hne])
      dsimp only; rw [hlim]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨e.symm g,
        by simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hg, ?_⟩
      have hlim : (seriesLim fun k ↦ a k * weightedC0ToSeqLM 𝕜 hr (e.symm g) k) =
          seriesLim fun k ↦ a' k * FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜) g k :=
        congrArg seriesLim (funext fun k ↦ by
          have hne : (r k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hr k).ne'
          simp only [e, a', FunLike.coeLinearMap_apply, WeightedC0.toC0Equiv_symm_apply,
            weightedC0ToSeqLM_apply]
          field_simp [hne])
      dsimp only; rw [hlim]
  rw [betaDualNorm_def, hEq, ← betaDualNorm_def, betaDualNorm_c0_eq_tsum ha']
  exact tsum_congr fun k ↦ by simp [a', norm_div, abs_of_pos (hr k)]

private lemma memCSSeq_diagConjMatrix_iff {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n)
    (A : ℕ → ℕ → 𝕜) (n : ℕ) (x : ℕ → 𝕜) : MemCSSeq (fun k ↦ A n k * x k) ↔
      MemCSSeq (fun k ↦ diagConjMatrix r s A n k * ((r k : 𝕜) * x k)) := by
  have hfn : (fun k ↦ diagConjMatrix r s A n k * ((r k : 𝕜) * x k)) =
      (s n : 𝕜) • fun k ↦ A n k * x k := by ext k; exact diagConjMatrix_mul_scale hr A x n k
  rw [hfn]
  refine ⟨fun h ↦ h.smul (s n : 𝕜), fun h ↦ ?_⟩
  have hne : (s n : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hs n).ne'
  have hsmul : ((s n : 𝕜)⁻¹ • ((s n : 𝕜) • fun k ↦ A n k * x k)) = fun k ↦ A n k * x k := by
    ext k; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  have h' := h.smul ((s n : 𝕜)⁻¹); rwa [hsmul] at h'

private lemma matrixTransform_diagConjMatrix_apply {r s : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (A : ℕ → ℕ → 𝕜) (x : ℕ → 𝕜) (n : ℕ) (hx : MemCSSeq fun k ↦ A n k * x k) :
    matrixTransform (diagConjMatrix r s A) (fun k ↦ (r k : 𝕜) * x k) n =
      (s n : 𝕜) * matrixTransform A x n := by
  have hfn : (fun k ↦ diagConjMatrix r s A n k * ((r k : 𝕜) * x k)) =
      (s n : 𝕜) • fun k ↦ A n k * x k := by ext k; exact diagConjMatrix_mul_scale hr A x n k
  rw [matrixTransform_apply, hfn, seriesLim_smul (s n : 𝕜) hx, smul_eq_mul, matrixTransform_apply]

private lemma memMatrixClass_weightedC0_conj_iff {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) (A : ℕ → ℕ → 𝕜) (Y Y' : Set (ℕ → 𝕜))
    (hY : ∀ y : ℕ → 𝕜, y ∈ Y ↔ (fun n ↦ (s n : 𝕜) * y n) ∈ Y') :
    MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr)) Y ↔
      MemMatrixClass (diagConjMatrix r s A) (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜))) Y' := by
  rw [memMatrixClass_iff, memMatrixClass_iff, range_weightedC0ToSeqLM_mul 𝕜 hr,
    range_coeLinearMap_c0 𝕜]
  have hscale_mem (x : ℕ → 𝕜) : x ∈ {x : ℕ → 𝕜 | MemC0Seq fun n ↦ (r n : 𝕜) * x n} ↔
      (fun n ↦ (r n : 𝕜) * x n) ∈ {y : ℕ → 𝕜 | MemC0Seq y} := Iff.rfl
  constructor
  · rintro ⟨hrow, hmap⟩
    refine ⟨fun n ↦ mem_betaDual_iff.2 fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · let x : ℕ → 𝕜 := fun k ↦ ((r k)⁻¹ : 𝕜) * u k
      have hrx : (fun k ↦ (r k : 𝕜) * x k) = u := scale_unscale_eq hr u
      have hrx_k (k : ℕ) : (r k : 𝕜) * x k = u k := congrFun hrx k
      have hcs := (memCSSeq_diagConjMatrix_iff hr hs A n x).1
        (mem_betaDual_iff.1 (hrow n) x (by rw [hscale_mem, hrx]; exact hu))
      simpa only [hrx_k] using hcs
    · let x : ℕ → 𝕜 := fun k ↦ ((r k)⁻¹ : 𝕜) * u k
      have hrx : (fun k ↦ (r k : 𝕜) * x k) = u := scale_unscale_eq hr u
      have hx : x ∈ {x : ℕ → 𝕜 | MemC0Seq fun n ↦ (r n : 𝕜) * x n} := by
        rw [hscale_mem, hrx]; exact hu
      have hmt : matrixTransform (diagConjMatrix r s A) u =
          fun n ↦ (s n : 𝕜) * matrixTransform A x n := by
        ext n; rw [← hrx]
        exact matrixTransform_diagConjMatrix_apply hr A x n (mem_betaDual_iff.1 (hrow n) x hx)
      rw [hmt]; exact (hY _).1 (hmap x hx)
  · rintro ⟨hrow', hmap'⟩
    refine ⟨fun n ↦ mem_betaDual_iff.2 fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (memCSSeq_diagConjMatrix_iff hr hs A n x).2
        (mem_betaDual_iff.1 (hrow' n) (fun k ↦ (r k : 𝕜) * x k) ((hscale_mem x).1 hx))
    · have hmt : (fun n ↦ (s n : 𝕜) * matrixTransform A x n) =
          matrixTransform (diagConjMatrix r s A) (fun k ↦ (r k : 𝕜) * x k) := by
        ext n; have hcs := (memCSSeq_diagConjMatrix_iff hr hs A n x).2
          (mem_betaDual_iff.1 (hrow' n) (fun k ↦ (r k : 𝕜) * x k) ((hscale_mem x).1 hx))
        exact (matrixTransform_diagConjMatrix_apply hr A x n hcs).symm
      rw [hY, hmt]; exact hmap' (fun k ↦ (r k : 𝕜) * x k) ((hscale_mem x).1 hx)

private lemma memMatrixClass_weightedC0_c0_conj_iff {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr)) (Set.range (weightedC0ToSeqLM 𝕜 hs)) ↔
      MemMatrixClass (diagConjMatrix r s A)
        (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))
        (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜))) :=
  memMatrixClass_weightedC0_conj_iff hr hs A _ _ fun y ↦ by
    rw [range_weightedC0ToSeqLM_mul 𝕜 hs, range_coeLinearMap_c0 𝕜]; rfl

private lemma memMatrixClass_weightedC0_lInfty_conj_iff {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr))
        (Set.range (weightedLpToSeqLM 𝕜 hs (p := ∞))) ↔
      MemMatrixClass (diagConjMatrix r s A)
        (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))
        (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))) :=
  memMatrixClass_weightedC0_conj_iff hr hs A _ _ fun y ↦ by
    rw [range_weightedLpToSeqLM_infty 𝕜 hs, range_coeLinearMap_lp_infty 𝕜]
    have hnorm₁ : (fun n ↦ ‖s n * ‖y n‖‖) = fun n ↦ s n * ‖y n‖ := by
      ext n; exact Real.norm_of_nonneg (mul_nonneg (hs n).le (norm_nonneg _))
    have hnorm₂ : (fun n ↦ ‖(s n : 𝕜) * y n‖) = fun n ↦ s n * ‖y n‖ := by
      ext n; rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hs n)]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, memLInftySeq_def, memLInftySeq_def, hnorm₁, hnorm₂]

/-- **Matrix class $(c_0(r), \ell_\infty(s))$**: `A ∈ (c₀(r), ℓ_∞(s))` if and only if
`HasBoundedWeightedRowL1 r s A`. -/
theorem memMatrixClass_weightedC0_lInfty_iff {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr))
        (Set.range (weightedLpToSeqLM 𝕜 hs (p := ∞))) ↔ HasBoundedWeightedRowL1 r s A := by
  rw [memMatrixClass_weightedC0_lInfty_conj_iff hr hs A, range_coeLinearMap_c0 𝕜,
    range_coeLinearMap_lp_infty 𝕜, memMatrixClass_c0_lInfty_iff,
    hasBoundedRowL1_diagConjMatrix_iff hr hs]

/-- **Matrix class $(c_0(r), c_0(s))$**: `A ∈ (c₀(r), c₀(s))` if and only if
`HasBoundedWeightedRowL1 r s A` and every column satisfies `s n * ‖A n k‖ → 0` as `n → ∞`. -/
theorem memMatrixClass_weightedC0_weightedC0_iff {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr)) (Set.range (weightedC0ToSeqLM 𝕜 hs)) ↔
      HasBoundedWeightedRowL1 r s A ∧ ∀ k, Tendsto (fun n ↦ s n * ‖A n k‖) atTop (𝓝 0) := by
  rw [memMatrixClass_weightedC0_c0_conj_iff hr hs A, range_coeLinearMap_c0 𝕜,
    memMatrixClass_c0_c0_iff, hasBoundedRowL1_diagConjMatrix_iff hr hs]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_diagConjMatrix_apply hr hs]
  exact ⟨fun h ↦ by simpa only [zero_mul, div_mul_cancel₀ _ (hr k).ne'] using h.mul_const (r k),
    fun h ↦ by simpa only [zero_div] using h.div_const (r k)⟩

private lemma toC0Equiv_comp_matrixTransformCLM {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr))
      (Set.range (weightedC0ToSeqLM 𝕜 hs))) :
    (WeightedC0.toC0Equiv (hw := hs) 𝕜).toLinearIsometry.toContinuousLinearMap.comp
        (matrixTransformCLM (isBKSpace_weightedC0 𝕜 hr) (isBKSpace_weightedC0 𝕜 hs) hA) =
      (matrixTransformCLM (isBKSpace_c0 𝕜) (isBKSpace_c0 𝕜)
          ((memMatrixClass_weightedC0_c0_conj_iff hr hs A).1 hA)).comp
        (WeightedC0.toC0Equiv (hw := hr) 𝕜).toLinearIsometry.toContinuousLinearMap := by
  ext f n
  have hL : weightedC0ToSeqLM 𝕜 hs
      (matrixTransformCLM (isBKSpace_weightedC0 𝕜 hr) (isBKSpace_weightedC0 𝕜 hs) hA f) n =
      matrixTransform A (weightedC0ToSeqLM 𝕜 hr f) n := by rw [matrixTransformCLM_apply]
  have hL' : (matrixTransformCLM (isBKSpace_c0 𝕜) (isBKSpace_c0 𝕜)
        ((memMatrixClass_weightedC0_c0_conj_iff hr hs A).1 hA) (WeightedC0.toC0Equiv 𝕜 f)) n =
      matrixTransform (diagConjMatrix r s A) ⇑(WeightedC0.toC0Equiv (hw := hr) 𝕜 f) n := by
    have h := congrFun (matrixTransformCLM_apply (isBKSpace_c0 𝕜) (isBKSpace_c0 𝕜)
      ((memMatrixClass_weightedC0_c0_conj_iff hr hs A).1 hA) (WeightedC0.toC0Equiv 𝕜 f)) n
    simpa only [FunLike.coeLinearMap_apply] using h
  change (WeightedC0.toC0Equiv (hw := hs) 𝕜
      (matrixTransformCLM (isBKSpace_weightedC0 𝕜 hr) (isBKSpace_weightedC0 𝕜 hs) hA f)) n =
    (matrixTransformCLM (isBKSpace_c0 𝕜) (isBKSpace_c0 𝕜)
      ((memMatrixClass_weightedC0_c0_conj_iff hr hs A).1 hA) (WeightedC0.toC0Equiv 𝕜 f)) n
  rw [WeightedC0.toC0Equiv_apply, ← weightedC0ToSeqLM_apply 𝕜 hs, hL, hL']
  have hc : (⇑(WeightedC0.toC0Equiv (hw := hr) 𝕜 f) : ℕ → 𝕜) =
      fun k ↦ (r k : 𝕜) * weightedC0ToSeqLM 𝕜 hr f k := by ext k; simp
  rw [hc]
  have hcs := mem_betaDual_iff.1 ((memMatrixClass_iff.1 hA).1 n) (weightedC0ToSeqLM 𝕜 hr f)
    ⟨f, rfl⟩
  exact (matrixTransform_diagConjMatrix_apply hr A (weightedC0ToSeqLM 𝕜 hr f) n hcs).symm

/-- Exact operator norm of a matrix map `WeightedC0 r hr 𝕜 →L[𝕜] WeightedC0 s hs 𝕜`:
`‖L_A‖ = ⨆ n, ∑' k, s n * ‖A n k‖ / r k`. -/
theorem norm_matrixTransformCLM_weightedC0 {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr))
      (Set.range (weightedC0ToSeqLM 𝕜 hs))) :
    ‖matrixTransformCLM (isBKSpace_weightedC0 𝕜 hr) (isBKSpace_weightedC0 𝕜 hs) hA‖ =
      ⨆ n : ℕ, ∑' k : ℕ, s n * ‖A n k‖ / r k := by
  let L := matrixTransformCLM (isBKSpace_weightedC0 𝕜 hr) (isBKSpace_weightedC0 𝕜 hs) hA
  let hA' := (memMatrixClass_weightedC0_c0_conj_iff hr hs A).1 hA
  let L' := matrixTransformCLM (isBKSpace_c0 𝕜) (isBKSpace_c0 𝕜) hA'
  let er := WeightedC0.toC0Equiv (hw := hr) 𝕜
  let es := WeightedC0.toC0Equiv (hw := hs) 𝕜
  have hnorm_left : ‖es.toLinearIsometry.toContinuousLinearMap.comp L‖ = ‖L‖ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun f ↦ by
      simpa [es.norm_map] using L.le_opNorm f)
    (ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun f ↦ by
      simpa [es.norm_map] using (es.toLinearIsometry.toContinuousLinearMap.comp L).le_opNorm f)
  have hnorm_right : ‖L'.comp er.toLinearIsometry.toContinuousLinearMap‖ = ‖L'‖ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L') fun f ↦ by
      simpa [er.norm_map] using L'.le_opNorm (er f))
    (ContinuousLinearMap.opNorm_le_bound L' (norm_nonneg _) fun g ↦ by
      simpa [er.symm.norm_map] using
        (L'.comp er.toLinearIsometry.toContinuousLinearMap).le_opNorm (er.symm g))
  have hnorm_eq : ‖L‖ = ‖L'‖ := by
    rw [← hnorm_left, toC0Equiv_comp_matrixTransformCLM hr hs hA, hnorm_right]
  have hrow' := ((memMatrixClass_weightedC0_weightedC0_iff hr hs A).1 hA).1.1
  have hsum : ∀ n, Summable fun k ↦ ‖diagConjMatrix r s A n k‖ := fun n ↦
    (hrow' n).congr fun k ↦ (norm_diagConjMatrix_apply hr hs A n k).symm
  rw [hnorm_eq, norm_matrixTransformCLM_c0 (isBKSpace_c0 𝕜) hA']
  refine iSup_congr fun n ↦ ?_
  rw [betaDualNorm_c0_eq_tsum (hsum n)]
  exact tsum_congr fun k ↦ norm_diagConjMatrix_apply hr hs A n k

private lemma limsup_iSup_gt_eq_limsup {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hbdd : BddAbove (Set.range f)) :
    limsup (fun m : ℕ ↦ ⨆ n : {n : ℕ // m < n}, f n.val) atTop = limsup f atTop := by
  let g : ℕ → ℝ := fun m ↦ ⨆ n : {n : ℕ // m < n}, f n.val
  have hg_ant : Antitone g := fun m₁ m₂ hm ↦ by
    obtain ⟨M, hM⟩ := hbdd
    have hbdd₁ : BddAbove (Set.range fun n : {n : ℕ // m₁ < n} ↦ f n.val) :=
      ⟨M, by rintro _ ⟨n, rfl⟩; exact hM ⟨n.val, rfl⟩⟩
    exact ciSup_le fun n ↦ le_ciSup hbdd₁ ⟨n.val, hm.trans_lt n.property⟩
  have hg_nonneg (m : ℕ) : 0 ≤ g m := Real.iSup_nonneg fun n ↦ hf0 n.val
  have hg_tend : Tendsto g atTop (𝓝 (⨅ m, g m)) :=
    tendsto_atTop_ciInf hg_ant ⟨0, by rintro _ ⟨m, rfl⟩; exact hg_nonneg m⟩
  rw [hg_tend.limsup_eq]
  have hfcob : IsCoboundedUnder (· ≤ ·) atTop f := isCoboundedUnder_le_of_le atTop hf0
  have hfbdd : IsBoundedUnder (· ≤ ·) atTop f := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, eventually_map.mpr (Eventually.of_forall fun n ↦ hM ⟨n, rfl⟩)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt
      (lt_add_of_pos_right (limsup f atTop) hε) hfbdd)
    refine (ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact hg_nonneg m⟩ M).trans ?_
    exact Real.iSup_le (fun n ↦ (hM n.val (Nat.le_of_lt n.property)).le)
      (by linarith [le_limsup_of_frequently_le (Eventually.of_forall hf0).frequently hfbdd])
  · refine le_ciInf fun m ↦ ?_
    obtain ⟨M, hM⟩ := hbdd
    have hbddm : BddAbove (Set.range fun n : {n : ℕ // m < n} ↦ f n.val) :=
      ⟨M, by rintro _ ⟨n, rfl⟩; exact hM ⟨n.val, rfl⟩⟩
    refine limsup_le_of_le hfcob ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    exact le_ciSup hbddm ⟨n, hn⟩

/-- **Exact Hausdorff measure of noncompactness for matrix operators in $(c_0(r), c_0(s))$**:
`χ(L_A) = limsup_n ∑' k, s n * ‖A n k‖ / r k`. -/
theorem hausdorffNoncompactness_matrixTransformCLM_weightedC0 {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr))
      (Set.range (weightedC0ToSeqLM 𝕜 hs))) :
    (matrixTransformCLM (isBKSpace_weightedC0 𝕜 hr) (isBKSpace_weightedC0 𝕜 hs)
        hA).hausdorffNoncompactness =
      limsup (fun n ↦ ∑' k : ℕ, s n * ‖A n k‖ / r k) atTop := by
  let L := matrixTransformCLM (isBKSpace_weightedC0 𝕜 hr) (isBKSpace_weightedC0 𝕜 hs) hA
  let hA' := (memMatrixClass_weightedC0_c0_conj_iff hr hs A).1 hA
  let L' := matrixTransformCLM (isBKSpace_c0 𝕜) (isBKSpace_c0 𝕜) hA'
  let er := WeightedC0.toC0Equiv (hw := hr) 𝕜
  let es := WeightedC0.toC0Equiv (hw := hs) 𝕜
  have hchi_eq : L.hausdorffNoncompactness = L'.hausdorffNoncompactness := calc
    L.hausdorffNoncompactness
        = (es.toLinearIsometry.toContinuousLinearMap.comp L).hausdorffNoncompactness :=
          (ContinuousLinearMap.hausdorffNoncompactness_comp_linearIsometryEquiv_left es L).symm
    _ = (L'.comp er.toLinearIsometry.toContinuousLinearMap).hausdorffNoncompactness := by
          rw [toC0Equiv_comp_matrixTransformCLM hr hs hA]
    _ = L'.hausdorffNoncompactness :=
          ContinuousLinearMap.hausdorffNoncompactness_comp_linearIsometryEquiv_right L' er
  have hrow' : HasBoundedWeightedRowL1 r s A :=
    ((memMatrixClass_weightedC0_weightedC0_iff hr hs A).1 hA).1
  have hsum : ∀ n, Summable fun k ↦ ‖diagConjMatrix r s A n k‖ := fun n ↦
    (hrow'.1 n).congr fun k ↦ (norm_diagConjMatrix_apply hr hs A n k).symm
  have htail : opTailBetaDualNorm (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)) (diagConjMatrix r s A) =
      fun m ↦ ⨆ n : {n : ℕ // m < n}, ∑' k : ℕ, s n.val * ‖A n.val k‖ / r k := by
    ext m; rw [opTailBetaDualNorm_def]
    refine iSup_congr fun n ↦ ?_
    rw [betaDualNorm_c0_eq_tsum (hsum n.val)]
    exact tsum_congr fun k ↦ norm_diagConjMatrix_apply hr hs A n.val k
  have hbdd : BddAbove (Set.range fun n ↦ ∑' k : ℕ, s n * ‖A n k‖ / r k) := by
    obtain ⟨M, hM⟩ := hrow'.2; exact ⟨M, Set.forall_mem_range.2 hM⟩
  have hf0 : ∀ n, 0 ≤ ∑' k : ℕ, s n * ‖A n k‖ / r k := fun n ↦
    tsum_nonneg fun k ↦ div_nonneg (mul_nonneg (hs n).le (norm_nonneg _)) (hr k).le
  rw [hchi_eq, hausdorffNoncompactness_matrixTransformCLM_c0 (isBKSpace_c0 𝕜) hA', htail,
    limsup_iSup_gt_eq_limsup hf0 hbdd]

/-- **Compactness characterization for matrix operators in $(c_0(r), c_0(s))$**:
`L_A : WeightedC0 r hr 𝕜 →L[𝕜] WeightedC0 s hs 𝕜` is compact if and only if
`∑' k, s n * ‖A n k‖ / r k → 0` as `n → ∞`. -/
theorem isCompactOperator_matrixTransformCLM_weightedC0_iff {r s : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hs : ∀ n, 0 < s n) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range (weightedC0ToSeqLM 𝕜 hr))
      (Set.range (weightedC0ToSeqLM 𝕜 hs))) :
    IsCompactOperator
        (matrixTransformCLM (isBKSpace_weightedC0 𝕜 hr) (isBKSpace_weightedC0 𝕜 hs) hA) ↔
      Tendsto (fun n ↦ ∑' k : ℕ, s n * ‖A n k‖ / r k) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun n ↦ ∑' k : ℕ, s n * ‖A n k‖ / r k
  have hrow' : HasBoundedWeightedRowL1 r s A :=
    ((memMatrixClass_weightedC0_weightedC0_iff hr hs A).1 hA).1
  have hfbdd : IsBoundedUnder (· ≤ ·) atTop f := by
    obtain ⟨M, hM⟩ := hrow'.2; exact ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩
  have hf0 (n : ℕ) : 0 ≤ f n :=
    tsum_nonneg fun k ↦ div_nonneg (mul_nonneg (hs n).le (norm_nonneg _)) (hr k).le
  rw [← ContinuousLinearMap.hausdorffNoncompactness_eq_zero_iff,
    hausdorffNoncompactness_matrixTransformCLM_weightedC0 hr hs hA]
  constructor
  · intro h0; rw [Metric.tendsto_atTop]; intro ε hε; rw [← h0] at hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hε hfbdd)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 n)]
    exact hN n hn
  · intro htend; exact htend.limsup_eq

end WeightedMatrixClasses

/-! ### Section 5: Non-vacuous vanishing-infimum witnesses -/

section Witnesses

/-- Reciprocal linear weight `n ↦ (n + 1)⁻¹` with `inf_n decayInvWeight n = 0`. -/
def decayInvWeight (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- Positivity of `decayInvWeight`. -/
theorem decayInvWeight_pos (n : ℕ) : 0 < decayInvWeight n := by rw [decayInvWeight]; positivity

/-- Geometric half weight `n ↦ (2⁻¹) ^ (n + 1)` with `inf_n geomHalfWeight n = 0`. -/
def geomHalfWeight (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (n + 1)

/-- Positivity of `geomHalfWeight`. -/
theorem geomHalfWeight_pos (n : ℕ) : 0 < geomHalfWeight n := by rw [geomHalfWeight]; positivity

/-- The infimum of `decayInvWeight` over `ℕ` is `0`. -/
theorem iInf_decayInvWeight : ⨅ n : ℕ, decayInvWeight n = 0 := by
  refine le_antisymm ?_ (le_ciInf fun n ↦ (decayInvWeight_pos n).le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  have hle : decayInvWeight N ≤ ε := by
    rw [decayInvWeight]; exact (inv_le_comm₀ (by positivity) hε).mpr (by linarith)
  exact (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (decayInvWeight_pos n).le⟩ N).trans
    (by linarith)

/-- The infimum of `geomHalfWeight` over `ℕ` is `0`. -/
theorem iInf_geomHalfWeight : ⨅ n : ℕ, geomHalfWeight n = 0 := by
  refine le_antisymm ?_ (le_ciInf fun n ↦ (geomHalfWeight_pos n).le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have ht : Tendsto geomHalfWeight atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  have hle : geomHalfWeight N < ε := by
    simpa [Real.dist_eq, abs_of_pos (geomHalfWeight_pos N)] using hN N le_rfl
  exact (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (geomHalfWeight_pos n).le⟩ N).trans
    (by linarith)

/-- Unbounded sequence `n ↦ √(n + 1)` belonging to
`WeightedC0 decayInvWeight decayInvWeight_pos ℂ`. -/
def decayInvSqrtWitness : WeightedC0 decayInvWeight decayInvWeight_pos ℂ :=
  WeightedC0.ofTendsto (fun n ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ)) <| by
    rw [Nat.cofinite_eq_atTop]
    have hfn : (fun n : ℕ ↦ decayInvWeight n * ‖(Real.sqrt ((n : ℝ) + 1) : ℂ)‖) =
        fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      ext n; rw [decayInvWeight, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      calc ((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1)
          = (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))⁻¹ * Real.sqrt ((n : ℝ) + 1) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
            rw [mul_inv, mul_assoc, inv_mul_cancel₀ hspos.ne', mul_one]
    rw [hfn]
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- `decayInvSqrtWitness` is not bounded (`∉ ℓ_∞`), separating `c₀(decayInvWeight)` from `c₀`
and `ℓ_∞`. -/
theorem not_memLInftySeq_decayInvSqrtWitness :
    ¬ MemLInftySeq (weightedC0ToSeqLM ℂ decayInvWeight_pos decayInvSqrtWitness) := by
  rw [memLInftySeq_def]; rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((max M 0) ^ 2)
  have hsqrt : max M 0 < Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.lt_sqrt (le_max_right M 0)]; linarith
  have hle : ‖weightedC0ToSeqLM ℂ decayInvWeight_pos decayInvSqrtWitness n‖ ≤ M := hM ⟨n, rfl⟩
  rw [weightedC0ToSeqLM_apply, decayInvSqrtWitness, WeightedC0.ofTendsto_apply,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hle
  linarith [le_max_left M 0]

/-- In particular, `decayInvSqrtWitness` does not belong to unweighted `c₀`. -/
theorem not_memC0Seq_decayInvSqrtWitness :
    ¬ MemC0Seq (weightedC0ToSeqLM ℂ decayInvWeight_pos decayInvSqrtWitness) :=
  fun h ↦ not_memLInftySeq_decayInvSqrtWitness h.memConvergentSeq.memLInftySeq

/-- The identity matrix maps `c₀(constOneWeight)` into `c₀(decayInvWeight)` as a compact
operator (`χ(L_I) = 0`), witnessing compactness under a decaying target weight. -/
theorem isCompactOperator_idMatrix_constOne_to_decayInv :
    ∃ hA : MemMatrixClass (idMatrix : ℕ → ℕ → ℂ)
        (Set.range (weightedC0ToSeqLM ℂ (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one))
        (Set.range (weightedC0ToSeqLM ℂ decayInvWeight_pos)),
      IsCompactOperator
        (matrixTransformCLM (isBKSpace_weightedC0 ℂ (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one)
          (isBKSpace_weightedC0 ℂ decayInvWeight_pos) hA) := by
  have hrow (n : ℕ) : (∑' k : ℕ, decayInvWeight n * ‖(idMatrix : ℕ → ℕ → ℂ) n k‖ /
      (1 : ℝ)) = decayInvWeight n := by
    rw [tsum_eq_single n (fun k hkn ↦ by simp [idMatrix_apply, Ne.symm hkn])]
    simp
  have htend : Tendsto (fun n ↦ ∑' k : ℕ, decayInvWeight n *
      ‖(idMatrix : ℕ → ℕ → ℂ) n k‖ / (1 : ℝ)) atTop (𝓝 0) := by
    simp_rw [hrow, decayInvWeight]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hA : MemMatrixClass (idMatrix : ℕ → ℕ → ℂ)
      (Set.range (weightedC0ToSeqLM ℂ (w := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one))
      (Set.range (weightedC0ToSeqLM ℂ decayInvWeight_pos)) := by
    refine (memMatrixClass_weightedC0_weightedC0_iff
      (fun _ ↦ zero_lt_one) decayInvWeight_pos _).2
      ⟨⟨fun n ↦ summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
        simp [idMatrix_apply, Ne.symm (Finset.mem_singleton.not.1 hk)], 1, fun n ↦ ?_⟩, fun k ↦ ?_⟩
    · rw [hrow n, decayInvWeight]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn; simp [idMatrix_apply, hn.ne']
  exact ⟨hA, (isCompactOperator_matrixTransformCLM_weightedC0_iff
    (fun _ ↦ zero_lt_one) decayInvWeight_pos hA).2 htend⟩

/-- By contrast, the identity matrix on `c₀(decayInvWeight)` is bounded with `‖L_I‖ = 1` and
noncompact with `χ(L_I) = 1`. -/
theorem hausdorffNoncompactness_idMatrix_decayInv_eq_one :
    ∃ hA : MemMatrixClass (idMatrix : ℕ → ℕ → ℂ)
        (Set.range (weightedC0ToSeqLM ℂ decayInvWeight_pos))
        (Set.range (weightedC0ToSeqLM ℂ decayInvWeight_pos)),
      ‖matrixTransformCLM (isBKSpace_weightedC0 ℂ decayInvWeight_pos)
          (isBKSpace_weightedC0 ℂ decayInvWeight_pos) hA‖ = 1 ∧
        (matrixTransformCLM (isBKSpace_weightedC0 ℂ decayInvWeight_pos)
          (isBKSpace_weightedC0 ℂ decayInvWeight_pos) hA).hausdorffNoncompactness = 1 := by
  have hrow (n : ℕ) : (∑' k : ℕ, decayInvWeight n * ‖(idMatrix : ℕ → ℕ → ℂ) n k‖ /
      decayInvWeight k) = 1 := by
    rw [tsum_eq_single n (fun k hkn ↦ by simp [idMatrix_apply, Ne.symm hkn])]
    simp [div_self (decayInvWeight_pos n).ne']
  have hA : MemMatrixClass (idMatrix : ℕ → ℕ → ℂ)
      (Set.range (weightedC0ToSeqLM ℂ decayInvWeight_pos))
      (Set.range (weightedC0ToSeqLM ℂ decayInvWeight_pos)) := by
    refine (memMatrixClass_weightedC0_weightedC0_iff decayInvWeight_pos decayInvWeight_pos _).2
      ⟨⟨fun n ↦ summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
        simp [idMatrix_apply, Ne.symm (Finset.mem_singleton.not.1 hk)],
        1, fun n ↦ (hrow n).le⟩, fun k ↦ ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn; simp [idMatrix_apply, hn.ne']
  refine ⟨hA, ?_, ?_⟩
  · rw [norm_matrixTransformCLM_weightedC0 decayInvWeight_pos decayInvWeight_pos hA]
    simp_rw [hrow]; exact ciSup_const
  · rw [hausdorffNoncompactness_matrixTransformCLM_weightedC0
      decayInvWeight_pos decayInvWeight_pos hA]
    simp_rw [hrow]; exact limsup_const 1

end Witnesses

end SequenceSpace
