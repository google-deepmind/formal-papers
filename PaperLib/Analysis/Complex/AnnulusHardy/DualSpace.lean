module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Dual Hardy–Hilbert Space on the Complement of an Annulus

For a radius parameter `r : ℝ` (primarily `r ∈ (0, 1)`), this module constructs the dual
Hardy–Hilbert space $H^2(A_r^c)$ as the metric completion of the space of complex Laurent
polynomials `LaurentPolynomial ℂ` under the weighted $\ell^2$ norm
$$\|f\|_{H^2(A_r^c)} = \sqrt{\sum_{k \in \mathbb{Z}} |c_k(f)|^2 w(r, k)^2},$$
where $w(r, k) = r^{|k|}$ when $0 < r$ (and $w(r, k) = 1$ otherwise, ensuring positive definiteness
for every real parameter `r`).

## Main declarations

* `Complex.dualHardyWeight`: positive Fourier weight `w r k = if 0 < r then r ^ k.natAbs else 1`.
* `Complex.PreAnnulusDualHardySpace`: pre-Hilbert space of complex Laurent polynomials under the
  weighted inner product `⟪p, q⟫ = ∑ k, star (p.coeff k) * q.coeff k * w r k ^ 2`.
* `Complex.AnnulusDualHardySpace`: completed Hilbert space $H^2(A_r^c)$ with canonical
  `NormedAddCommGroup`, `InnerProductSpace ℂ`, and `CompleteSpace` instances.
* `Complex.AnnulusDualHardySpace.ofLaurentPolynomial`,
  `Complex.AnnulusDualHardySpace.denseRange_ofLaurentPolynomial`: dense linear embedding of
  `LaurentPolynomial ℂ` into `AnnulusDualHardySpace r`.
* `Complex.AnnulusDualHardySpace.coeffCLM`: continuous `k`-th Laurent coefficient functional.
* `Complex.AnnulusDualHardySpace.onb`: canonical orthonormal
  `HilbertBasis ℤ ℂ (AnnulusDualHardySpace r)` given by $e_k^c = r^{-|k|} z^k$ for `0 < r`, with
  `inner_onb_left`, `inner_onb_right`, `inner_eq_tsum`, `norm_sq_eq_tsum`, `toWeightedL2`, and
  `not_finiteDimensional`.

## References

* Oscar F. Bandtlow, Wolfram Just, Julia Slipantschuk, *EDMD for expanding circle maps and their
  complex perturbations*, arXiv:2308.01467 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Metric TopologicalSpace Topology InnerProductSpace
open scoped ComplexConjugate

namespace Complex

/-! ### 1. Positive Fourier Weights and Pre-Hilbert Laurent Polynomials -/

/-- Positive Fourier weight `r ^ |k|` when `0 < r`, and `1` otherwise, ensuring positive
definiteness of the weighted Laurent inner product for every `r : ℝ`. -/
def dualHardyWeight (r : ℝ) (k : ℤ) : ℝ := if 0 < r then r ^ k.natAbs else 1

/-- Definitional unfolding of `Complex.dualHardyWeight`. -/
theorem dualHardyWeight_def (r : ℝ) (k : ℤ) :
    dualHardyWeight r k = if 0 < r then r ^ k.natAbs else 1 := rfl

/-- When `0 < r`, `dualHardyWeight r k` equals `r ^ k.natAbs`. -/
@[simp, grind =]
theorem dualHardyWeight_of_pos {r : ℝ} (hr : 0 < r) (k : ℤ) :
    dualHardyWeight r k = r ^ k.natAbs := by simp [dualHardyWeight, hr]

/-- The Fourier weight `dualHardyWeight r k` is strictly positive for all `r : ℝ` and `k : ℤ`. -/
theorem dualHardyWeight_pos (r : ℝ) (k : ℤ) : 0 < dualHardyWeight r k := by
  by_cases hr : 0 < r <;> simp [dualHardyWeight, hr, pow_pos]

/-- The Fourier weight `dualHardyWeight r k` is nonzero for all `r : ℝ` and `k : ℤ`. -/
theorem dualHardyWeight_ne_zero (r : ℝ) (k : ℤ) : dualHardyWeight r k ≠ 0 :=
  (dualHardyWeight_pos r k).ne'

/-- Symmetry of the Fourier weight under sign reversal. -/
@[simp]
theorem dualHardyWeight_neg (r : ℝ) (k : ℤ) :
    dualHardyWeight r (-k) = dualHardyWeight r k := by simp [dualHardyWeight]

/-- At frequency zero, the Fourier weight equals `1`. -/
@[simp]
theorem dualHardyWeight_zero (r : ℝ) : dualHardyWeight r 0 = 1 := by
  by_cases hr : 0 < r <;> simp [dualHardyWeight, hr]

/-- For `r ≤ 1`, the Fourier weight is bounded above by `1`. -/
theorem dualHardyWeight_le_one {r : ℝ} (hr1 : r ≤ 1) (k : ℤ) : dualHardyWeight r k ≤ 1 := by
  by_cases hr : 0 < r
  · rw [dualHardyWeight_of_pos hr]; exact pow_le_one₀ hr.le hr1
  · simp [dualHardyWeight, hr]

/-- Pre-Hilbert space of complex Laurent polynomials equipped with the weighted inner product
`∑ k, star (p.coeff k) * q.coeff k * (dualHardyWeight r k) ^ 2`. -/
@[ext]
structure PreAnnulusDualHardySpace (r : ℝ) where
  /-- The underlying Laurent polynomial. -/
  toLaurent : LaurentPolynomial ℂ

namespace PreAnnulusDualHardySpace

variable {r : ℝ}

/-- The projection `toLaurent` is injective. -/
theorem toLaurent_injective :
    Function.Injective (toLaurent : PreAnnulusDualHardySpace r → LaurentPolynomial ℂ) :=
  fun _ _ h ↦ PreAnnulusDualHardySpace.ext h

/-- Zero Laurent polynomial in `PreAnnulusDualHardySpace r`. -/
instance instZero : Zero (PreAnnulusDualHardySpace r) where zero := ⟨0⟩

/-- Addition on `PreAnnulusDualHardySpace r`. -/
instance instAdd : Add (PreAnnulusDualHardySpace r) where add p q := ⟨p.toLaurent + q.toLaurent⟩

/-- Negation on `PreAnnulusDualHardySpace r`. -/
instance instNeg : Neg (PreAnnulusDualHardySpace r) where neg p := ⟨-p.toLaurent⟩

/-- Subtraction on `PreAnnulusDualHardySpace r`. -/
instance instSub : Sub (PreAnnulusDualHardySpace r) where sub p q := ⟨p.toLaurent - q.toLaurent⟩

/-- Complex scalar multiplication on `PreAnnulusDualHardySpace r`. -/
instance instSMulComplex : SMul ℂ (PreAnnulusDualHardySpace r) where
  smul c p := ⟨c • p.toLaurent⟩

@[simp] theorem toLaurent_zero : (0 : PreAnnulusDualHardySpace r).toLaurent = 0 := rfl

@[simp] theorem toLaurent_add (p q : PreAnnulusDualHardySpace r) :
    (p + q).toLaurent = p.toLaurent + q.toLaurent := rfl

@[simp] theorem toLaurent_neg (p : PreAnnulusDualHardySpace r) :
    (-p).toLaurent = -p.toLaurent := rfl

@[simp] theorem toLaurent_sub (p q : PreAnnulusDualHardySpace r) :
    (p - q).toLaurent = p.toLaurent - q.toLaurent := rfl

@[simp] theorem toLaurent_smul (c : ℂ) (p : PreAnnulusDualHardySpace r) :
    (c • p).toLaurent = c • p.toLaurent := rfl

/-- Additive commutative group structure on `PreAnnulusDualHardySpace r`. -/
instance instAddCommGroup : AddCommGroup (PreAnnulusDualHardySpace r) where
  add_assoc _ _ _ := PreAnnulusDualHardySpace.ext (add_assoc _ _ _)
  zero_add _ := PreAnnulusDualHardySpace.ext (zero_add _)
  add_zero _ := PreAnnulusDualHardySpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := PreAnnulusDualHardySpace.ext (neg_add_cancel _)
  add_comm _ _ := PreAnnulusDualHardySpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := PreAnnulusDualHardySpace.ext (sub_eq_add_neg _ _)

/-- Complex vector space structure on `PreAnnulusDualHardySpace r`. -/
instance instModuleComplex : Module ℂ (PreAnnulusDualHardySpace r) where
  one_smul _ := PreAnnulusDualHardySpace.ext (one_smul _ _)
  mul_smul _ _ _ := PreAnnulusDualHardySpace.ext (mul_smul _ _ _)
  smul_zero _ := PreAnnulusDualHardySpace.ext (smul_zero _)
  smul_add _ _ _ := PreAnnulusDualHardySpace.ext (smul_add _ _ _)
  add_smul _ _ _ := PreAnnulusDualHardySpace.ext (add_smul _ _ _)
  zero_smul _ := PreAnnulusDualHardySpace.ext (zero_smul _ _)

private lemma preInner_eq_sum {s : Finset ℤ} (p q : PreAnnulusDualHardySpace r)
    (hp : p.toLaurent.coeff.support ⊆ s) :
    (p.toLaurent.coeff.sum fun k a ↦
        conj a * q.toLaurent.coeff k * ((dualHardyWeight r k ^ 2 : ℝ) : ℂ)) =
      ∑ k ∈ s, conj (p.toLaurent.coeff k) * q.toLaurent.coeff k *
        ((dualHardyWeight r k ^ 2 : ℝ) : ℂ) := by
  rw [Finsupp.sum]
  exact Finset.sum_subset hp fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]

private lemma re_conj_mul_self_mul_weight (a : ℂ) (w : ℝ) :
    RCLike.re (conj a * a * ((w ^ 2 : ℝ) : ℂ)) = ‖a‖ ^ 2 * w ^ 2 := by
  have h : conj a * a * ((w ^ 2 : ℝ) : ℂ) = ((‖a‖ ^ 2 * w ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  rw [h, RCLike.re_to_complex, Complex.ofReal_re]

end PreAnnulusDualHardySpace

namespace PreAnnulusDualHardySpace

/-- The `InnerProductSpace.Core` structure on `PreAnnulusDualHardySpace r`. -/
@[instance_reducible]
def preCore (r : ℝ) : InnerProductSpace.Core ℂ (PreAnnulusDualHardySpace r) where
  inner p q := p.toLaurent.coeff.sum fun k a ↦
    conj a * q.toLaurent.coeff k * ((dualHardyWeight r k ^ 2 : ℝ) : ℂ)
  conj_inner_symm p q := by
    let s := p.toLaurent.coeff.support ∪ q.toLaurent.coeff.support
    rw [preInner_eq_sum p q Finset.subset_union_left,
      preInner_eq_sum q p Finset.subset_union_right, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  re_inner_nonneg p := by
    rw [preInner_eq_sum p p Finset.Subset.rfl, map_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [re_conj_mul_self_mul_weight]
    positivity
  add_left p₁ p₂ q := by
    have hadd : (p₁ + p₂).toLaurent.coeff = p₁.toLaurent.coeff + p₂.toLaurent.coeff :=
      AddMonoidAlgebra.coeff_add _ _
    rw [hadd]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun k a b ↦ ?_)
    simp only [map_add]; ring
  smul_left p q c := by
    let s := p.toLaurent.coeff.support ∪ (c • p).toLaurent.coeff.support
    rw [preInner_eq_sum (c • p) q Finset.subset_union_right,
      preInner_eq_sum p q Finset.subset_union_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [toLaurent_smul, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, map_mul]
    ring
  definite p hp := by
    rw [preInner_eq_sum p p Finset.Subset.rfl] at hp
    have hre : ∑ k ∈ p.toLaurent.coeff.support,
        ‖p.toLaurent.coeff k‖ ^ 2 * dualHardyWeight r k ^ 2 = 0 := by
      have h := congrArg (RCLike.re (K := ℂ)) hp
      rw [map_sum, map_zero] at h
      simp_rw [re_conj_mul_self_mul_weight] at h
      exact h
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp hre
    ext1; ext k
    rw [toLaurent_zero]
    simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases hk : k ∈ p.toLaurent.coeff.support
    · have hw : dualHardyWeight r k ^ 2 ≠ 0 := pow_ne_zero 2 (dualHardyWeight_ne_zero r k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero k hk)).resolve_right hw))
    · exact Finsupp.notMem_support_iff.mp hk

variable {r : ℝ}

/-- Normed additive commutative group structure on `PreAnnulusDualHardySpace r`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PreAnnulusDualHardySpace r) :=
  (preCore r).toNormedAddCommGroup

/-- Complex inner product space structure on `PreAnnulusDualHardySpace r`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (PreAnnulusDualHardySpace r) where
  __ := instModuleComplex
  inner := (preCore r).inner
  norm_smul_le c p := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
    have hn (x : PreAnnulusDualHardySpace r) :
        ‖x‖ ^ 2 = RCLike.re ((preCore r).inner x x) :=
      Real.sq_sqrt ((preCore r).re_inner_nonneg x)
    rw [hn (c • p), (preCore r).smul_left, ← (preCore r).conj_inner_symm p (c • p),
      (preCore r).smul_left, map_mul (starRingEnd ℂ), Complex.conj_conj,
      (preCore r).conj_inner_symm]
    have hmul : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    rw [← mul_assoc, hmul, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      ← hn p]
  norm_sq_eq_re_inner p := Real.sq_sqrt ((preCore r).re_inner_nonneg p)
  conj_inner_symm := (preCore r).conj_inner_symm
  add_left := (preCore r).add_left
  smul_left := (preCore r).smul_left

/-- Explicit finite-sum formula for the inner product on `PreAnnulusDualHardySpace r`. -/
theorem inner_eq_sum (p q : PreAnnulusDualHardySpace r) :
    ⟪p, q⟫_ℂ = p.toLaurent.coeff.sum fun k a ↦
      conj a * q.toLaurent.coeff k * ((dualHardyWeight r k ^ 2 : ℝ) : ℂ) := rfl

/-- Explicit finite-sum formula for the squared norm on `PreAnnulusDualHardySpace r`. -/
theorem norm_sq_eq_sum (p : PreAnnulusDualHardySpace r) :
    ‖p‖ ^ 2 = ∑ k ∈ p.toLaurent.coeff.support,
      ‖p.toLaurent.coeff k‖ ^ 2 * dualHardyWeight r k ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) p, inner_eq_sum,
    preInner_eq_sum p p Finset.Subset.rfl, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ re_conj_mul_self_mul_weight _ _

end PreAnnulusDualHardySpace

/-! ### 2. The Dual Hardy–Hilbert Space `AnnulusDualHardySpace r` -/

/-- The dual Hardy–Hilbert space $H^2(A_r^c)$, defined as the metric completion of
`PreAnnulusDualHardySpace r` (complex Laurent polynomials under the weighted $\ell^2$ norm
`√(∑_k |c_k(f)|^2 w(r, k)^2)`). -/
@[ext]
structure AnnulusDualHardySpace (r : ℝ) where
  /-- The underlying element of the uniform completion of `PreAnnulusDualHardySpace r`. -/
  toCompletion : UniformSpace.Completion (PreAnnulusDualHardySpace r)

namespace AnnulusDualHardySpace

section CoreSpace

variable {r : ℝ}

/-- The projection `toCompletion` is injective. -/
theorem toCompletion_injective :
    Function.Injective (toCompletion :
      AnnulusDualHardySpace r → UniformSpace.Completion (PreAnnulusDualHardySpace r)) :=
  fun _ _ h ↦ AnnulusDualHardySpace.ext h

/-- Zero element of `AnnulusDualHardySpace r`. -/
instance instZero : Zero (AnnulusDualHardySpace r) where zero := ⟨0⟩

/-- Addition on `AnnulusDualHardySpace r`. -/
instance instAdd : Add (AnnulusDualHardySpace r) where
  add f g := ⟨f.toCompletion + g.toCompletion⟩

/-- Negation on `AnnulusDualHardySpace r`. -/
instance instNeg : Neg (AnnulusDualHardySpace r) where neg f := ⟨-f.toCompletion⟩

/-- Subtraction on `AnnulusDualHardySpace r`. -/
instance instSub : Sub (AnnulusDualHardySpace r) where
  sub f g := ⟨f.toCompletion - g.toCompletion⟩

/-- Complex scalar multiplication on `AnnulusDualHardySpace r`. -/
instance instSMulComplex : SMul ℂ (AnnulusDualHardySpace r) where
  smul c f := ⟨c • f.toCompletion⟩

@[simp] theorem toCompletion_zero : (0 : AnnulusDualHardySpace r).toCompletion = 0 := rfl

@[simp] theorem toCompletion_add (f g : AnnulusDualHardySpace r) :
    (f + g).toCompletion = f.toCompletion + g.toCompletion := rfl

@[simp] theorem toCompletion_neg (f : AnnulusDualHardySpace r) :
    (-f).toCompletion = -f.toCompletion := rfl

@[simp] theorem toCompletion_sub (f g : AnnulusDualHardySpace r) :
    (f - g).toCompletion = f.toCompletion - g.toCompletion := rfl

@[simp] theorem toCompletion_smul (c : ℂ) (f : AnnulusDualHardySpace r) :
    (c • f).toCompletion = c • f.toCompletion := rfl

/-- Additive commutative group structure on `AnnulusDualHardySpace r`. -/
instance instAddCommGroup : AddCommGroup (AnnulusDualHardySpace r) where
  add_assoc _ _ _ := AnnulusDualHardySpace.ext (add_assoc _ _ _)
  zero_add _ := AnnulusDualHardySpace.ext (zero_add _)
  add_zero _ := AnnulusDualHardySpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := AnnulusDualHardySpace.ext (neg_add_cancel _)
  add_comm _ _ := AnnulusDualHardySpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := AnnulusDualHardySpace.ext (sub_eq_add_neg _ _)

/-- Complex vector space structure on `AnnulusDualHardySpace r`. -/
instance instModuleComplex : Module ℂ (AnnulusDualHardySpace r) where
  one_smul _ := AnnulusDualHardySpace.ext (one_smul _ _)
  mul_smul _ _ _ := AnnulusDualHardySpace.ext (mul_smul _ _ _)
  smul_zero _ := AnnulusDualHardySpace.ext (smul_zero _)
  smul_add _ _ _ := AnnulusDualHardySpace.ext (smul_add _ _ _)
  add_smul _ _ _ := AnnulusDualHardySpace.ext (add_smul _ _ _)
  zero_smul _ := AnnulusDualHardySpace.ext (zero_smul _ _)

end CoreSpace

/-- Linear equivalence between `AnnulusDualHardySpace r` and the underlying uniform completion. -/
def toCompletionLinearEquiv (r : ℝ) :
    AnnulusDualHardySpace r ≃ₗ[ℂ] UniformSpace.Completion (PreAnnulusDualHardySpace r) where
  toFun := toCompletion
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toCompletionLinearEquiv_apply {r : ℝ} (f : AnnulusDualHardySpace r) :
    toCompletionLinearEquiv r f = f.toCompletion := rfl

@[simp] theorem toCompletionLinearEquiv_symm_apply {r : ℝ}
    (x : UniformSpace.Completion (PreAnnulusDualHardySpace r)) :
    (toCompletionLinearEquiv r).symm x = ⟨x⟩ := rfl

/-- Normed additive commutative group structure on `AnnulusDualHardySpace r`. -/
instance instNormedAddCommGroup {r : ℝ} : NormedAddCommGroup (AnnulusDualHardySpace r) where
  __ := instAddCommGroup
  __ := MetricSpace.induced toCompletion toCompletion_injective inferInstance
  norm f := ‖f.toCompletion‖
  dist_eq f g := NormedAddCommGroup.dist_eq f.toCompletion g.toCompletion

/-- Complex inner product space structure on `AnnulusDualHardySpace r`. -/
instance instInnerProductSpace {r : ℝ} : InnerProductSpace ℂ (AnnulusDualHardySpace r) where
  __ := instModuleComplex
  inner f g := ⟪f.toCompletion, g.toCompletion⟫_ℂ
  norm_smul_le c f := norm_smul_le c f.toCompletion
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner f.toCompletion
  conj_inner_symm f g := inner_conj_symm f.toCompletion g.toCompletion
  add_left f₁ f₂ g := inner_add_left f₁.toCompletion f₂.toCompletion g.toCompletion
  smul_left f g c := inner_smul_left f.toCompletion g.toCompletion c

/-- Linear isometric equivalence identifying `AnnulusDualHardySpace r` with
`UniformSpace.Completion (PreAnnulusDualHardySpace r)`. -/
def toCompletionIsometry (r : ℝ) :
    AnnulusDualHardySpace r ≃ₗᵢ[ℂ] UniformSpace.Completion (PreAnnulusDualHardySpace r) :=
  { toCompletionLinearEquiv r with norm_map' := fun _ ↦ rfl }

@[simp] theorem toCompletionIsometry_apply {r : ℝ} (f : AnnulusDualHardySpace r) :
    toCompletionIsometry r f = f.toCompletion := rfl

@[simp] theorem toCompletionIsometry_symm_apply {r : ℝ}
    (x : UniformSpace.Completion (PreAnnulusDualHardySpace r)) :
    (toCompletionIsometry r).symm x = ⟨x⟩ := rfl

/-- The norm on `AnnulusDualHardySpace r` is inherited from `toCompletion`. -/
theorem norm_def {r : ℝ} (f : AnnulusDualHardySpace r) : ‖f‖ = ‖f.toCompletion‖ := rfl

/-- The inner product on `AnnulusDualHardySpace r` is inherited from `toCompletion`. -/
theorem inner_def {r : ℝ} (f g : AnnulusDualHardySpace r) :
    ⟪f, g⟫_ℂ = ⟪f.toCompletion, g.toCompletion⟫_ℂ := rfl

/-- `AnnulusDualHardySpace r` is a complete Hilbert space. -/
instance instCompleteSpace {r : ℝ} : CompleteSpace (AnnulusDualHardySpace r) :=
  (toCompletionIsometry r).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-! ### 3. Laurent Polynomial Embedding, Coefficient Extraction, and Orthonormal Basis -/

/-- The canonical dense linear embedding of `LaurentPolynomial ℂ` into `AnnulusDualHardySpace r`. -/
def ofLaurentPolynomial (r : ℝ) :
    LaurentPolynomial ℂ →ₗ[ℂ] AnnulusDualHardySpace r where
  toFun p := ⟨((⟨p⟩ : PreAnnulusDualHardySpace r) :
    UniformSpace.Completion (PreAnnulusDualHardySpace r))⟩
  map_add' p q := by
    apply AnnulusDualHardySpace.ext
    rw [toCompletion_add]
    exact UniformSpace.Completion.coe_add (⟨p⟩ : PreAnnulusDualHardySpace r) ⟨q⟩
  map_smul' c p := by
    apply AnnulusDualHardySpace.ext
    rw [RingHom.id_apply, toCompletion_smul]
    exact UniformSpace.Completion.coe_smul c (⟨p⟩ : PreAnnulusDualHardySpace r)

/-- Definitional unfolding of `ofLaurentPolynomial`. -/
theorem ofLaurentPolynomial_def (r : ℝ) (p : LaurentPolynomial ℂ) :
    ofLaurentPolynomial r p = ⟨((⟨p⟩ : PreAnnulusDualHardySpace r) :
      UniformSpace.Completion (PreAnnulusDualHardySpace r))⟩ := rfl

@[simp]
theorem toCompletion_ofLaurentPolynomial (r : ℝ) (p : LaurentPolynomial ℂ) :
    (ofLaurentPolynomial r p).toCompletion =
      ((⟨p⟩ : PreAnnulusDualHardySpace r) :
        UniformSpace.Completion (PreAnnulusDualHardySpace r)) := rfl

/-- The image of `LaurentPolynomial ℂ` is dense in `AnnulusDualHardySpace r`. -/
theorem denseRange_ofLaurentPolynomial (r : ℝ) :
    DenseRange (ofLaurentPolynomial r) := by
  have hcomp : DenseRange
      ((toCompletionIsometry r).symm ∘
        ((↑) : PreAnnulusDualHardySpace r →
          UniformSpace.Completion (PreAnnulusDualHardySpace r))) :=
    (toCompletionIsometry r).symm.toHomeomorph.surjective.denseRange.comp
      UniformSpace.Completion.denseRange_coe (toCompletionIsometry r).symm.continuous
  refine hcomp.mono ?_
  rintro x ⟨p, rfl⟩
  exact ⟨p.toLaurent, rfl⟩

/-- Inner product of two embedded Laurent polynomials in `AnnulusDualHardySpace r`. -/
theorem inner_ofLaurentPolynomial (r : ℝ) (p q : LaurentPolynomial ℂ) :
    ⟪ofLaurentPolynomial r p, ofLaurentPolynomial r q⟫_ℂ =
      p.coeff.sum fun k a ↦
        conj a * q.coeff k * ((dualHardyWeight r k ^ 2 : ℝ) : ℂ) := by
  rw [inner_def, toCompletion_ofLaurentPolynomial,
    toCompletion_ofLaurentPolynomial, UniformSpace.Completion.inner_coe]
  exact PreAnnulusDualHardySpace.inner_eq_sum ⟨p⟩ ⟨q⟩

/-- Squared norm of an embedded Laurent polynomial in `AnnulusDualHardySpace r`. -/
theorem norm_sq_ofLaurentPolynomial (r : ℝ) (p : LaurentPolynomial ℂ) :
    ‖ofLaurentPolynomial r p‖ ^ 2 =
      ∑ k ∈ p.coeff.support, ‖p.coeff k‖ ^ 2 * dualHardyWeight r k ^ 2 := by
  rw [norm_def, toCompletion_ofLaurentPolynomial, UniformSpace.Completion.norm_coe]
  exact PreAnnulusDualHardySpace.norm_sq_eq_sum ⟨p⟩

/-- Inner product of a Laurent monomial `z^k` with an embedded Laurent polynomial `p`. -/
theorem inner_ofLaurentPolynomial_T_left (r : ℝ) (k : ℤ) (p : LaurentPolynomial ℂ) :
    ⟪ofLaurentPolynomial r (LaurentPolynomial.T k), ofLaurentPolynomial r p⟫_ℂ =
      ((dualHardyWeight r k ^ 2 : ℝ) : ℂ) * p.coeff k := by
  rw [inner_ofLaurentPolynomial]
  have hsingle : (LaurentPolynomial.T k : LaurentPolynomial ℂ).coeff = Finsupp.single k 1 := rfl
  rw [hsingle, Finsupp.sum_single_index (by simp)]
  simp [mul_comm]

@[simp]
theorem inner_ofLaurentPolynomial_T (r : ℝ) (m n : ℤ) :
    ⟪ofLaurentPolynomial r (LaurentPolynomial.T m),
      ofLaurentPolynomial r (LaurentPolynomial.T n)⟫_ℂ =
      if m = n then ((dualHardyWeight r m ^ 2 : ℝ) : ℂ) else 0 := by
  rw [inner_ofLaurentPolynomial_T_left, LaurentPolynomial.T_apply]
  by_cases h : m = n <;> simp [h]

/-- Norm of the Laurent monomial `z^k` in `AnnulusDualHardySpace r`. -/
theorem norm_ofLaurentPolynomial_T (r : ℝ) (k : ℤ) :
    ‖ofLaurentPolynomial r (LaurentPolynomial.T k)‖ = dualHardyWeight r k := by
  have hsq : ‖ofLaurentPolynomial r (LaurentPolynomial.T k)‖ ^ 2 =
      dualHardyWeight r k ^ 2 := by
    have hre := congrArg (RCLike.re (K := ℂ)) (inner_ofLaurentPolynomial_T r k k)
    simp only [↓reduceIte, ← norm_sq_eq_re_inner (𝕜 := ℂ),
      RCLike.re_to_complex, Complex.ofReal_re] at hre
    exact hre
  exact (sq_eq_sq₀ (norm_nonneg _) (dualHardyWeight_pos r k).le).mp hsq

/-- Continuous `k`-th Laurent/Fourier coefficient extraction on `AnnulusDualHardySpace r`. -/
def coeffCLM (r : ℝ) (k : ℤ) : AnnulusDualHardySpace r →L[ℂ] ℂ :=
  (((dualHardyWeight r k ^ 2)⁻¹ : ℝ) : ℂ) •
    innerSL ℂ (ofLaurentPolynomial r (LaurentPolynomial.T k))

/-- Definitional unfolding of `coeffCLM`. -/
theorem coeffCLM_def (r : ℝ) (k : ℤ) :
    coeffCLM r k = (((dualHardyWeight r k ^ 2)⁻¹ : ℝ) : ℂ) •
      innerSL ℂ (ofLaurentPolynomial r (LaurentPolynomial.T k)) := rfl

/-- Pointwise evaluation formula for `coeffCLM r k`. -/
theorem coeffCLM_apply (r : ℝ) (k : ℤ) (f : AnnulusDualHardySpace r) :
    coeffCLM r k f =
      (((dualHardyWeight r k ^ 2)⁻¹ : ℝ) : ℂ) *
        ⟪ofLaurentPolynomial r (LaurentPolynomial.T k), f⟫_ℂ := rfl

@[simp]
theorem coeffCLM_ofLaurentPolynomial (r : ℝ) (k : ℤ) (p : LaurentPolynomial ℂ) :
    coeffCLM r k (ofLaurentPolynomial r p) = p.coeff k := by
  rw [coeffCLM_apply, inner_ofLaurentPolynomial_T_left]
  have hw : (dualHardyWeight r k : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (dualHardyWeight_ne_zero r k))
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- Value of `coeffCLM r k` on the Laurent monomial `z^n`. -/
theorem coeffCLM_ofLaurentPolynomial_T (r : ℝ) (k n : ℤ) :
    coeffCLM r k (ofLaurentPolynomial r (LaurentPolynomial.T n)) =
      if k = n then 1 else 0 := by
  rw [coeffCLM_ofLaurentPolynomial, LaurentPolynomial.T_apply]

/-- Pointwise bound on `‖coeffCLM r k f‖` in terms of `‖f‖`. -/
theorem norm_coeffCLM_apply_le (r : ℝ) (k : ℤ) (f : AnnulusDualHardySpace r) :
    ‖coeffCLM r k f‖ ≤ (dualHardyWeight r k)⁻¹ * ‖f‖ := by
  rw [coeffCLM_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    (dualHardyWeight r k ^ 2)⁻¹ * ‖⟪ofLaurentPolynomial r (LaurentPolynomial.T k), f⟫_ℂ‖
        ≤ (dualHardyWeight r k ^ 2)⁻¹ *
            (‖ofLaurentPolynomial r (LaurentPolynomial.T k)‖ * ‖f‖) := by
          gcongr; exact norm_inner_le_norm _ _
    _ = (dualHardyWeight r k)⁻¹ * ‖f‖ := by
          rw [norm_ofLaurentPolynomial_T]
          field_simp [dualHardyWeight_ne_zero r k]

/-- Operator norm bound for `coeffCLM r k`. -/
theorem norm_coeffCLM_le (r : ℝ) (k : ℤ) :
    ‖coeffCLM r k‖ ≤ (dualHardyWeight r k)⁻¹ :=
  (coeffCLM r k).opNorm_le_bound (inv_nonneg.mpr (dualHardyWeight_pos r k).le)
    (norm_coeffCLM_apply_le r k)

/-- Orthonormality of the normalized Laurent monomials `w(r, k)⁻¹ z^k`. -/
theorem orthonormal_onbVec (r : ℝ) :
    Orthonormal ℂ (fun k : ℤ ↦
      (((dualHardyWeight r k)⁻¹ : ℝ) : ℂ) • ofLaurentPolynomial r (LaurentPolynomial.T k)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_smul_left, inner_smul_right, inner_ofLaurentPolynomial_T]
  split_ifs with h
  · subst h
    have hw : (dualHardyWeight r m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (dualHardyWeight_ne_zero r m)
    simp only [Complex.conj_ofReal]
    push_cast
    field_simp [hw]
  · simp

/-- Density of the linear span of normalized Laurent monomials in `AnnulusDualHardySpace r`. -/
theorem span_onbVec_topologicalClosure_eq_top (r : ℝ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun k : ℤ ↦
      (((dualHardyWeight r k)⁻¹ : ℝ) : ℂ) •
        ofLaurentPolynomial r (LaurentPolynomial.T k))).topologicalClosure := by
  let v : ℤ → AnnulusDualHardySpace r := fun k ↦
    (((dualHardyWeight r k)⁻¹ : ℝ) : ℂ) • ofLaurentPolynomial r (LaurentPolynomial.T k)
  have hsub : Set.range (ofLaurentPolynomial r) ⊆
      (Submodule.span ℂ (Set.range v) : Set (AnnulusDualHardySpace r)) := by
    rintro _ ⟨p, rfl⟩
    have hp : p = ∑ k ∈ p.coeff.support, p.coeff k • LaurentPolynomial.T k := by
      ext m
      rw [AddMonoidAlgebra.coeff_sum, sum_apply]
      by_cases hm : m ∈ p.coeff.support
      · simp [hm, AddMonoidAlgebra.coeff_smul, LaurentPolynomial.T_apply]
      · simp only [AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero, Finsupp.notMem_support_iff.mp hm]
        exact (Finset.sum_eq_zero fun k hk ↦ by
          have hmk : m ≠ k := fun h ↦ hm (h ▸ hk)
          simp [hmk]).symm
    rw [hp, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hT : ofLaurentPolynomial r (LaurentPolynomial.T k) =
        (dualHardyWeight r k : ℂ) • v k := by
      dsimp only [v]
      rw [smul_smul]
      push_cast
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (dualHardyWeight_ne_zero r k)), one_smul]
    rw [hT]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [top_le_iff]
  apply Submodule.eq_top_iff'.mpr
  intro f
  exact closure_mono hsub ((denseRange_ofLaurentPolynomial r).closure_eq ▸ Set.mem_univ f)

/-- The canonical orthonormal `HilbertBasis` of `AnnulusDualHardySpace r` for `0 < r`, given by
$e_k^c = r^{-|k|} z^k$. -/
def onb {r : ℝ} (_hr0 : 0 < r) : HilbertBasis ℤ ℂ (AnnulusDualHardySpace r) :=
  HilbertBasis.mk (orthonormal_onbVec r) (span_onbVec_topologicalClosure_eq_top r)

/-- Explicit formula for the `k`-th orthonormal basis vector $e_k^c = r^{-|k|} z^k$. -/
theorem onb_apply {r : ℝ} (hr0 : 0 < r) (k : ℤ) :
    onb hr0 k = ((r : ℂ) ^ k.natAbs)⁻¹ • ofLaurentPolynomial r (LaurentPolynomial.T k) := by
  rw [onb, HilbertBasis.coe_mk]
  simp [dualHardyWeight_of_pos hr0]

/-- Orthonormality identity `⟪onb hr0 m, onb hr0 n⟫_ℂ = if m = n then 1 else 0`. -/
@[simp]
theorem inner_onb_onb {r : ℝ} (hr0 : 0 < r) (m n : ℤ) :
    ⟪onb hr0 m, onb hr0 n⟫_ℂ = if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp (onb hr0).orthonormal m n

/-- Expression of the Laurent monomial `z^k` in terms of `onb hr0 k`. -/
theorem ofLaurentPolynomial_T_eq_smul_onb {r : ℝ} (hr0 : 0 < r) (k : ℤ) :
    ofLaurentPolynomial r (LaurentPolynomial.T k) = (r : ℂ) ^ k.natAbs • onb hr0 k := by
  rw [onb_apply hr0, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')), one_smul]

@[simp]
theorem coeffCLM_onb {r : ℝ} (hr0 : 0 < r) (k n : ℤ) :
    coeffCLM r k (onb hr0 n) = if k = n then ((r : ℂ) ^ k.natAbs)⁻¹ else 0 := by
  rw [onb_apply hr0, map_smul, coeffCLM_ofLaurentPolynomial_T, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

/-- Left inner product against `onb hr0 k` recovers `r ^ |k| * c_k(f)`. -/
theorem inner_onb_left {r : ℝ} (hr0 : 0 < r) (k : ℤ) (f : AnnulusDualHardySpace r) :
    ⟪onb hr0 k, f⟫_ℂ = (r : ℂ) ^ k.natAbs * coeffCLM r k f := by
  rw [onb_apply hr0, inner_smul_left, coeffCLM_apply, dualHardyWeight_of_pos hr0]
  have hpow : (r : ℂ) ^ k.natAbs ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')
  have hconj : starRingEnd ℂ ((r : ℂ) ^ k.natAbs)⁻¹ = ((r : ℂ) ^ k.natAbs)⁻¹ := by
    rw [map_inv₀, map_pow, Complex.conj_ofReal]
  rw [hconj]
  push_cast
  field_simp [hpow]

/-- Right inner product against `onb hr0 k` equals `r ^ |k| * conj (c_k(f))`. -/
theorem inner_onb_right {r : ℝ} (hr0 : 0 < r) (f : AnnulusDualHardySpace r) (k : ℤ) :
    ⟪f, onb hr0 k⟫_ℂ = (r : ℂ) ^ k.natAbs * star (coeffCLM r k f) := by
  rw [← inner_conj_symm, inner_onb_left hr0]
  simp

/-- Elements of `AnnulusDualHardySpace r` (`0 < r`) are uniquely determined by `coeffCLM r k`. -/
theorem ext_coeffCLM {r : ℝ} (hr0 : 0 < r) {f g : AnnulusDualHardySpace r}
    (h : ∀ k : ℤ, coeffCLM r k f = coeffCLM r k g) : f = g := by
  apply (onb hr0).repr.injective
  ext k
  simp only [HilbertBasis.repr_apply_apply, inner_onb_left hr0, h]

/-- Bounded linear maps out of `AnnulusDualHardySpace r` (`0 < r`) are determined on `onb hr0`. -/
theorem clm_ext_onb {r : ℝ} (hr0 : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : AnnulusDualHardySpace r →L[ℂ] E} (h : ∀ k : ℤ, S (onb hr0 k) = T (onb hr0 k)) :
    S = T := by
  ext f
  have hS := ((onb hr0).hasSum_repr f).mapL S
  have hT := ((onb hr0).hasSum_repr f).mapL T
  simp_rw [map_smul, h] at hS
  simp_rw [map_smul] at hT
  exact hS.unique hT

/-- Series expansion of the inner product on `AnnulusDualHardySpace r` (`0 < r`). -/
theorem hasSum_inner {r : ℝ} (hr0 : 0 < r) (f g : AnnulusDualHardySpace r) :
    HasSum (fun k : ℤ ↦ star (coeffCLM r k f) * coeffCLM r k g * (r : ℂ) ^ (2 * k.natAbs))
      ⟪f, g⟫_ℂ := by
  refine ((onb hr0).hasSum_inner_mul_inner f g).congr_fun fun k ↦ ?_
  rw [inner_onb_right hr0, inner_onb_left hr0, two_mul, pow_add]; ring

/-- Infinite-sum formula for the inner product on `AnnulusDualHardySpace r` (`0 < r`). -/
theorem inner_eq_tsum {r : ℝ} (hr0 : 0 < r) (f g : AnnulusDualHardySpace r) :
    ⟪f, g⟫_ℂ = ∑' k : ℤ, star (coeffCLM r k f) * coeffCLM r k g * (r : ℂ) ^ (2 * k.natAbs) :=
  (hasSum_inner hr0 f g).tsum_eq.symm

/-- Parseval identity for the squared norm on `AnnulusDualHardySpace r` (`0 < r`). -/
theorem hasSum_norm_sq {r : ℝ} (hr0 : 0 < r) (f : AnnulusDualHardySpace r) :
    HasSum (fun k : ℤ ↦ ‖coeffCLM r k f‖ ^ 2 * r ^ (2 * k.natAbs)) (‖f‖ ^ 2) := by
  have h := (hasSum_inner hr0 f f).mapL (RCLike.reCLM : ℂ →L[ℝ] ℝ)
  rw [RCLike.reCLM_apply, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  refine h.congr_fun fun k ↦ ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- Infinite-sum Parseval identity for `‖f‖ ^ 2` in `AnnulusDualHardySpace r` (`0 < r`). -/
theorem norm_sq_eq_tsum {r : ℝ} (hr0 : 0 < r) (f : AnnulusDualHardySpace r) :
    ‖f‖ ^ 2 = ∑' k : ℤ, ‖coeffCLM r k f‖ ^ 2 * r ^ (2 * k.natAbs) :=
  (hasSum_norm_sq hr0 f).tsum_eq.symm

/-- Laurent series expansion converging to `f` in `AnnulusDualHardySpace r` (`0 < r`). -/
theorem hasSum_coeffCLM_smul_T {r : ℝ} (hr0 : 0 < r) (f : AnnulusDualHardySpace r) :
    HasSum (fun k : ℤ ↦ coeffCLM r k f • ofLaurentPolynomial r (LaurentPolynomial.T k)) f := by
  refine ((onb hr0).hasSum_repr f).congr_fun fun k ↦ ?_
  rw [HilbertBasis.repr_apply_apply, inner_onb_left hr0, ofLaurentPolynomial_T_eq_smul_onb hr0,
    smul_smul, mul_comm (coeffCLM r k f)]

/-- Linear isometric equivalence between `AnnulusDualHardySpace r` (`0 < r`) and `ℓ²(ℤ, ℂ)` via the
weighted Fourier coefficients `k ↦ r ^ |k| * c_k(f)`. -/
def toWeightedL2 {r : ℝ} (hr0 : 0 < r) :
    AnnulusDualHardySpace r ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := (onb hr0).repr

/-- Definitional unfolding of `toWeightedL2`. -/
theorem toWeightedL2_def {r : ℝ} (hr0 : 0 < r) : toWeightedL2 hr0 = (onb hr0).repr := rfl

@[simp]
theorem toWeightedL2_apply {r : ℝ} (hr0 : 0 < r) (f : AnnulusDualHardySpace r) (k : ℤ) :
    toWeightedL2 hr0 f k = (r : ℂ) ^ k.natAbs * coeffCLM r k f := by
  rw [toWeightedL2_def, (onb hr0).repr_apply_apply, inner_onb_left hr0]

@[simp]
theorem toWeightedL2_symm_single {r : ℝ} (hr0 : 0 < r) (k : ℤ) :
    (toWeightedL2 hr0).symm (lp.single 2 k 1) = onb hr0 k := by
  rw [toWeightedL2_def, HilbertBasis.repr_symm_single]

@[simp]
theorem coeffCLM_toWeightedL2_symm {r : ℝ} (hr0 : 0 < r) (x : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    coeffCLM r k ((toWeightedL2 hr0).symm x) = ((r : ℂ) ^ k.natAbs)⁻¹ * x k := by
  have h := toWeightedL2_apply hr0 ((toWeightedL2 hr0).symm x) k
  simp only [LinearIsometryEquiv.apply_symm_apply] at h
  have hpow : (r : ℂ) ^ k.natAbs ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')
  calc
    coeffCLM r k ((toWeightedL2 hr0).symm x)
        = ((r : ℂ) ^ k.natAbs)⁻¹ * ((r : ℂ) ^ k.natAbs *
            coeffCLM r k ((toWeightedL2 hr0).symm x)) := by field_simp [hpow]
    _ = ((r : ℂ) ^ k.natAbs)⁻¹ * x k := by rw [← h]

/-- For every `r > 0`, `AnnulusDualHardySpace r` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional {r : ℝ} (hr0 : 0 < r) :
    ¬ FiniteDimensional ℂ (AnnulusDualHardySpace r) := by
  intro _
  exact Module.Finite.not_linearIndependent_of_infinite (onb hr0)
    (onb hr0).orthonormal.linearIndependent

end AnnulusDualHardySpace

end Complex
