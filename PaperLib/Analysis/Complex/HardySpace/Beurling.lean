/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Fourier.Hardy.Multiplier
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Beurling's Theorem and Inner Multipliers on $H^2(\mathbb{T})$

Shift-invariant subspace theory, analytic multiplier disk functions, atomic singular inner
multipliers, zero removal, and Beurling's theorem on `TauCeti.HardySpace` ($H^2(\mathbb{T})$ on
`UnitAddCircle`),

## References

* João Carmo, Ben-Hur Eidt, Waleed Noor, *Universal operators: topology and consequences of ISP
  failure*, arXiv:2610.22694 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

/-! ### Private circle and radial helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma cont_toC : Continuous toC := continuous_subtypeVal.comp AddCircle.continuous_toCircle

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : Circle) :
    (r : ℂ) * (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
    smul_eq_mul, mul_one]

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]

/-! ### Forward shift and analytic multiplier disk functions -/

section ShiftAndMultipliers

/-- The unilateral forward shift $S = T_{e_1}$ on `TauCeti.HardySpace`. -/
def hardyShift : HardySpace →L[ℂ] HardySpace := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)

/-- Explicit definition of `TauCeti.hardyShift`. -/
theorem hardyShift_def : hardyShift = toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) := (rfl)

/-- The forward shift raises the Hardy Hilbert basis index by one. -/
@[simp] theorem hardyShift_hardyBasis (n : ℕ) : hardyShift (hardyBasis n) = hardyBasis (n + 1) :=
  toeplitz_fourierLp_one_hardyBasis n

/-- The forward shift acts on ambient `L²` as multiplication by the first Fourier mode. -/
theorem coe_hardyShift_apply (f : HardySpace) :
    (hardyShift f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      AddCircle.fourierLp (T := 1) ∞ 1 • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  coe_toeplitz_fourierLp_one_apply f

/-- The forward shift preserves the Hardy space norm. -/
theorem norm_hardyShift_apply (f : HardySpace) : ‖hardyShift f‖ = ‖f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe f, hardyShift_def]
  exact_mod_cast norm_toeplitz_fourierLp_natCast_apply 1 f

/-- The forward shift is an isometry of `TauCeti.HardySpace`. -/
theorem isometry_hardyShift : Isometry hardyShift :=
  AddMonoidHomClass.isometry_of_norm hardyShift norm_hardyShift_apply

/-- Powers of the forward shift are the Toeplitz operators of nonnegative Fourier monomials. -/
theorem hardyShift_pow (n : ℕ) : hardyShift ^ n = toeplitz (AddCircle.fourierLp (T :=
    1) ∞ (n : ℤ)) :=
  (toeplitz_fourierLp_natCast n).symm

/-- Powers of the forward shift raise the Hardy basis by the exponent. -/
@[simp] theorem hardyShift_pow_hardyBasis (m n : ℕ) :
    (hardyShift ^ m) (hardyBasis n) = hardyBasis (m + n) := by
  rw [hardyShift_pow, toeplitz_fourierLp_natCast_hardyBasis]

private theorem fourierCoeff_toeplitz_nat_of_mem_hardyMultiplierAlgebra
    {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) (f : HardySpace) (n : ℕ) :
    AddCircle.fourierCoeff ((toeplitz a f : HardySpace) : L2T) n = ∑ k ∈ Finset.range (n + 1),
      AddCircle.fourierCoeff a (k : ℤ) * AddCircle.fourierCoeff (f : L2T) ((n - k : ℕ) : ℤ) := by
  have hcoe : ((toeplitz a f : HardySpace) : L2T) =ᵐ[μT]
      (a : UnitAddCircle → ℂ) * ((f : L2T) : UnitAddCircle → ℂ) := by
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha f]
    exact (Lp.multiplicationOperator_ae a _).mono fun t ht ↦ by
      rw [Pi.mul_apply]; exact ht.trans (smul_eq_mul _ _)
  rw [AddCircle.fourierCoeff_congr_ae hcoe,
    ← (((Lp.memLp a).mono_exponent le_top).hasSum_fourierCoeff_mul (Lp.memLp _) (n : ℤ)).tsum_eq,
    tsum_eq_sum (s := (Finset.range (n + 1)).image Int.ofNat) fun m hm ↦ by
      by_contra hne; rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
      have hm0 : 0 ≤ m := by
        by_contra hlt; exact h1 ((mem_hardyMultiplierAlgebra_iff a).mp ha m (by omega))
      have hmn : m ≤ (n : ℤ) := by
        by_contra hgt; exact h2 (HardySpace.fourierCoeff_eq_zero f (by omega))
      lift m to ℕ using hm0
      exact hm (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩),
    Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Int.ofNat_eq_natCast, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- The disk function of $T_a f$ ($a \in H^\infty(\mathbb{T})$) is the product of those of
$T_a e_0$ and $f$ on the open unit disc. -/
theorem diskFunction_toeplitz_apply
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    (f : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (toeplitz a f).diskFunction w =
      (toeplitz a (hardyBasis 0)).diskFunction w * f.diskFunction w := by
  have ha0 (k : ℕ) : AddCircle.fourierCoeff ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) k =
      AddCircle.fourierCoeff a k := by
    rw [← hardyBasis_repr, hardyBasis_repr_toeplitz_apply, coe_hardyBasis,
      fourierCoeff_smul_fourierBasis, Nat.cast_zero, sub_zero]
  rw [HardySpace.diskFunction_def, HardySpace.diskFunction_def, HardySpace.diskFunction_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      ((toeplitz a (hardyBasis 0)).summable_norm_fourierCoeff_mul_pow hw)
      (f.summable_norm_fourierCoeff_mul_pow hw)]
  refine tsum_congr fun n ↦ ?_
  rw [fourierCoeff_toeplitz_nat_of_mem_hardyMultiplierAlgebra ha f n, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [ha0 k, show w ^ n = w ^ k * w ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]; ring

/-- The disk function of the shifted Hardy function $S f$ is $w \cdot F_f(w)$ on the unit disc. -/
@[simp] theorem diskFunction_hardyShift (f : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (hardyShift f).diskFunction w = w * f.diskFunction w := by
  rw [hardyShift_def, diskFunction_toeplitz_apply
    ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) f hw,
    toeplitz_fourierLp_one_hardyBasis, HardySpace.diskFunction_hardyBasis, pow_one]

/-- Powers of the forward shift multiply the disk function by $w^n$ on the open unit disc. -/
theorem diskFunction_hardyShift_pow (n : ℕ) (f : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    ((hardyShift ^ n) f).diskFunction w = w ^ n * f.diskFunction w := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, diskFunction_hardyShift _ hw, ih, pow_succ', mul_assoc]

/-- The Szegő reproducing kernels are eigenvectors of $T_a^\dagger$ for analytic symbols $a$. -/
theorem adjoint_toeplitz_reproducingKernel
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    (w : Metric.ball (0 : ℂ) 1) :
    ContinuousLinearMap.adjoint (toeplitz a) (HardySpace.reproducingKernel w) =
      starRingEnd ℂ ((toeplitz a (hardyBasis 0)).diskFunction w) •
        HardySpace.reproducingKernel w := ext_inner_right ℂ fun f ↦ by
  rw [ContinuousLinearMap.adjoint_inner_left, HardySpace.inner_reproducingKernel,
    diskFunction_toeplitz_apply ha f (mem_ball_zero_iff.mp w.property), inner_smul_left,
    RingHomCompTriple.comp_apply, RingHom.id_apply, HardySpace.inner_reproducingKernel]

/-- The disk function of $a \in H^\infty(\mathbb{T})$ is bounded by $\|a\|_\infty$ on $B(0, 1)$. -/
theorem norm_diskFunction_toeplitz_hardyBasis_zero_le
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖(toeplitz a (hardyBasis 0)).diskFunction w‖ ≤ ‖a‖ :=
  le_of_mul_le_mul_right (calc
    ‖(toeplitz a (hardyBasis 0)).diskFunction w‖ * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖
        = ‖ContinuousLinearMap.adjoint (toeplitz a) (HardySpace.reproducingKernel ⟨w, hw⟩)‖ := by
          rw [adjoint_toeplitz_reproducingKernel ha ⟨w, hw⟩, norm_smul, Complex.norm_conj]
      _ ≤ ‖ContinuousLinearMap.adjoint (toeplitz a)‖ * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖a‖ * ‖HardySpace.reproducingKernel ⟨w, hw⟩‖ := by
          rw [LinearIsometryEquiv.norm_map, norm_toeplitz])
    (norm_pos_iff.mpr (HardySpace.reproducingKernel_ne_zero _))

/-- Two analytic multipliers in $H^\infty(\mathbb{T})$ with the same disk function are equal. -/
theorem eq_of_eqOn_diskFunction_toeplitz
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (hb : b ∈ hardyMultiplierAlgebra)
    (heq : Set.EqOn (toeplitz a (hardyBasis 0)).diskFunction
      (toeplitz b (hardyBasis 0)).diskFunction (Metric.ball 0 1)) : a = b := by
  have hsub : toeplitz (a - b) (hardyBasis 0) = 0 := (HardySpace.eqOn_diskFunction_zero_iff _).mp
    fun w hw ↦ by
      rw [show toeplitz (a - b) (hardyBasis 0) =
          toeplitz a (hardyBasis 0) + (-1 : ℂ) • toeplitz b (hardyBasis 0) by
            rw [map_sub, sub_apply, neg_one_smul, sub_eq_add_neg],
        HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hw),
        HardySpace.diskFunction_smul, heq hw]; simp
  have hae := coe_toeplitz_hardyBasis_zero_ae (sub_mem ha hb)
  rw [hsub, Submodule.coe_zero] at hae
  exact sub_eq_zero.mp <| Lp.ext <| by
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 μT, Lp.coeFn_zero ℂ ∞ μT] with t ht h2 hinf
    rw [hinf, ← ht, h2]

end ShiftAndMultipliers

/-! ### Inner multipliers, boundary lifting, atomic singular inner functions, and zero removal -/

section InnerAndAtomic

/-- An essentially bounded symbol $\theta \in L^\infty(\mathbb{T})$ is an *inner multiplier* if
$\theta \in H^\infty(\mathbb{T})$ and $\|\theta(t)\| = 1$ almost everywhere. -/
def IsInnerMultiplier (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  θ ∈ hardyMultiplierAlgebra ∧ ∀ᵐ t ∂AddCircle.haarAddCircle, ‖θ t‖ = 1

/-- Explicit propositional formula for `TauCeti.IsInnerMultiplier`. -/
theorem isInnerMultiplier_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsInnerMultiplier θ =
      (θ ∈ hardyMultiplierAlgebra ∧ ∀ᵐ t ∂AddCircle.haarAddCircle, ‖θ t‖ = 1) := (rfl)

/-- Definitional characterization of `TauCeti.IsInnerMultiplier`. -/
@[simp, grind =] theorem isInnerMultiplier_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsInnerMultiplier θ ↔
      θ ∈ hardyMultiplierAlgebra ∧ ∀ᵐ t ∂AddCircle.haarAddCircle, ‖θ t‖ = 1 := Iff.rfl

/-- Every inner multiplier belongs to the analytic multiplier algebra $H^\infty(\mathbb{T})$. -/
theorem IsInnerMultiplier.mem_hardyMultiplierAlgebra
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    θ ∈ hardyMultiplierAlgebra := hθ.1

/-- Every inner multiplier has modulus $1$ almost everywhere on $\mathbb{T}$. -/
theorem IsInnerMultiplier.ae_norm_eq_one
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, ‖θ t‖ = 1 := hθ.2

/-- Multiplication by an inner multiplier preserves the Hardy space norm. -/
theorem norm_toeplitz_apply_eq_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) (f : HardySpace) :
    ‖toeplitz θ f‖ = ‖f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe f,
    coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.1]
  exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hθ.2 _

/-- The Toeplitz operator of an inner multiplier is an isometry of `TauCeti.HardySpace`. -/
theorem isometry_toeplitz_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    Isometry (toeplitz θ) :=
  AddMonoidHomClass.isometry_of_norm (toeplitz θ) (norm_toeplitz_apply_eq_of_isInnerMultiplier hθ)

/-- Every inner multiplier has $L^\infty$ norm one. -/
theorem IsInnerMultiplier.norm_eq_one {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) : ‖θ‖ = 1 := by
  rw [← norm_toeplitz θ]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul, norm_toeplitz_apply_eq_of_isInnerMultiplier hθ f]) ?_
  have h := ContinuousLinearMap.le_opNorm (toeplitz θ) (hardyBasis 0)
  rwa [norm_toeplitz_apply_eq_of_isInnerMultiplier hθ, hardyBasis.orthonormal.1 0, mul_one] at h

/-- The range of an inner Toeplitz operator is a closed subspace of `TauCeti.HardySpace`. -/
theorem isClosed_range_toeplitz_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    IsClosed ((toeplitz θ).range : Set HardySpace) :=
  (isometry_toeplitz_of_isInnerMultiplier hθ).isClosedEmbedding.isClosed_range

/-- The multiplicative unit `1` is an inner multiplier. -/
theorem isInnerMultiplier_one :
    IsInnerMultiplier (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  ⟨one_mem hardyMultiplierAlgebra, (Lp.coeFn_one (E := ℂ) (μ := μT)).mono fun _ ht ↦ by simp [ht]⟩

/-- Every nonnegative Fourier monomial `fourierLp ∞ (n : ℤ)` is an inner multiplier. -/
theorem isInnerMultiplier_fourierLp_natCast (n : ℕ) :
    IsInnerMultiplier (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) :=
  ⟨(fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr (Int.natCast_nonneg n),
    ae_norm_fourierLp_eq_one ∞ (n : ℤ)⟩

/-- Negative witness: `0` is not an inner multiplier. -/
theorem not_isInnerMultiplier_zero :
    ¬ IsInnerMultiplier (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := fun h ↦ by
  have h1 := h.norm_eq_one; rw [norm_zero] at h1; exact zero_ne_one h1

/-- Inner multipliers are closed under multiplication. -/
theorem IsInnerMultiplier.mul {θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h₁ : IsInnerMultiplier θ₁) (h₂ : IsInnerMultiplier θ₂) : IsInnerMultiplier (θ₁ * θ₂) :=
  ⟨mul_mem h₁.1 h₂.1, by
    filter_upwards [Lp.coeFn_mul θ₁ θ₂, h₁.2, h₂.2] with t ht h1t h2t
    rw [ht, Pi.mul_apply, norm_mul, h1t, h2t, one_mul]⟩

/-- Scaling an inner multiplier by $u \in S^1$ yields an inner multiplier. -/
theorem IsInnerMultiplier.smul_circle (u : Circle)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    IsInnerMultiplier ((u : ℂ) • θ) :=
  ⟨Subalgebra.smul_mem hardyMultiplierAlgebra hθ.1 (u : ℂ), by
    filter_upwards [Lp.coeFn_smul (u : ℂ) θ, hθ.2] with t ht h1t
    rw [ht, Pi.smul_apply, norm_smul, Circle.norm_coe, one_mul, h1t]⟩

private lemma haarAddCircle_singleton_zero : μT ({0} : Set UnitAddCircle) = 0 := by
  rw [← haar_vol, ← AddCircle.volume_preimage_coe_eq_zero_iff,
    show (((↑) : ℝ → UnitAddCircle) ⁻¹' {0}) = Set.range (fun n : ℤ ↦ (n : ℝ)) by
      ext x; simp [AddSubgroup.mem_zmultiples_iff]]
  exact (Set.countable_range _).measure_zero volume

/-- **Power-series boundary lifting.** If $F : B(0, 1) \to \mathbb{C}$ is bounded and holomorphic
and $a \in L^\infty(\mathbb{T})$ is the almost-everywhere radial limit of $F$ along a sequence
$r_n \in (0, 1)$ converging to $1$, then $a \in H^\infty(\mathbb{T})$ and $F_{T_a e_0} = F$ on
$B(0, 1)$. -/
theorem mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    {M : ℝ} (hM : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ M)
    {r : ℕ → ℝ} (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1) (hr_lim : Tendsto r atTop (𝓝 1))
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hae : ∀ᵐ t ∂AddCircle.haarAddCircle,
      Tendsto (fun n ↦ F ((r n : ℂ) * (AddCircle.toCircle t : ℂ))) atTop (𝓝 (a t))) :
    a ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, (toeplitz a (hardyBasis 0)).diskFunction w = F w := by
  let p := cauchyPowerSeries F 0 (1 / 2 : ℝ≥0)
  let Fr (n : ℕ) (t : UnitAddCircle) : ℂ := F ((r n : ℂ) * toC t)
  have hp_R (R : ℝ≥0) (hR0 : 0 < R) (hR1 : (R : ℝ) < 1) : HasFPowerSeriesOnBall F p 0 R :=
    ((hF.mono (closedBall_subset_ball (by norm_num))).hasFPowerSeriesOnBall
      (by norm_num)).exchange_radius
      ((hF.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR0)
  have hp_hasSum {w : ℂ} (hw : ‖w‖ < 1) : HasSum (fun k : ℕ ↦ p.coeff k * w ^ k) (F w) := by
    let R : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
    have hR0 : 0 < (R : ℝ) := by change 0 < (‖w‖ + 1) / 2; linarith [norm_nonneg w]
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, mul_comm] using
      (hp_R R hR0 (by change (‖w‖ + 1) / 2 < 1; linarith)).hasSum (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.coe_nnreal_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hR0).mpr (by change ‖w‖ < (‖w‖ + 1) / 2; linarith))
  have hfc_n (n : ℕ) (m : ℤ) : AddCircle.fourierCoeff (Fr n) m =
    ∑' k : ℕ, (p.coeff k * (r n : ℂ) ^ k) *
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (AddCircle.fourier (T :=
        1) (k : ℤ) t : ℂ)) m := by
    let R : ℝ≥0 := ⟨(r n + 1) / 2, by linarith [hr0 n]⟩
    have hR := hp_R R (by change (0 : ℝ) < (r n + 1) / 2; linarith [hr0 n])
      (by change (r n + 1) / 2 < 1; linarith [hr1 n])
    have hsum : Summable (fun k : ℕ ↦ ‖p.coeff k‖ * (r n) ^ k) :=
      (p.summable_norm_mul_pow (lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr
        (show (⟨r n, (hr0 n).le⟩ : ℝ≥0) < R by change r n < (r n + 1) / 2; linarith [hr1 n]))
        hR.r_le)).of_nonneg_of_le
          (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (hr0 n).le k))
          fun k ↦ mul_le_mul_of_nonneg_right
            (((p k).le_opNorm (fun _ ↦ (1 : ℂ))).trans_eq (by simp)) (pow_nonneg (hr0 n).le k)
    have hpt (t : UnitAddCircle) : AddCircle.fourier (T := 1) (-m) t • Fr n t = ∑' k : ℕ,
        AddCircle.fourier (T := 1) (-m) t • ((p.coeff k * (r n : ℂ) ^ k) * AddCircle.fourier (T :=
          1) (k : ℤ) t) := by
      dsimp only [Fr]
      rw [← (hp_hasSum (mem_ball_zero_iff.mp (mul_circle_mem_ball (hr0 n) (hr1 n) _))).tsum_eq,
        ← tsum_const_smul'' (f := fun k ↦ p.coeff k * ((r n : ℂ) * toC t) ^ k)]
      refine tsum_congr fun k ↦ ?_
      have hf : AddCircle.fourier (T := 1) (k : ℤ) t = toC t ^ k := by
        rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]
      rw [hf, mul_pow, mul_assoc]
    rw [AddCircle.fourierCoeff]; simp_rw [hpt]
    rw [integral_tsum (f := fun k t ↦ AddCircle.fourier (T := 1) (-m) t •
        ((p.coeff k * (r n : ℂ) ^ k) * AddCircle.fourier (T := 1) (k : ℤ) t))
      (fun k ↦ ((AddCircle.fourier (-m)).continuous.smul
        (continuous_const.mul (AddCircle.fourier (k : ℤ)).continuous)).aestronglyMeasurable)]
    · exact tsum_congr fun k ↦ by
        rw [AddCircle.fourierCoeff, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
    · have hlt : (∑' k : ℕ, ∫⁻ t : UnitAddCircle, ‖AddCircle.fourier (T := 1) (-m) t •
          ((p.coeff k * (r n : ℂ) ^ k) * AddCircle.fourier (T := 1) (k : ℤ) t)‖ₑ ∂μT) =
          ENNReal.ofReal (∑' k : ℕ, ‖p.coeff k‖ * r n ^ k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (hr0 n).le k)) hsum]
        refine tsum_congr fun k ↦ ?_
        simp_rw [← ofReal_norm, smul_eq_mul, norm_mul, norm_pow, AddCircle.fourier_apply,
          Circle.norm_coe, one_mul, mul_one, Complex.norm_of_nonneg (hr0 n).le, lintegral_const,
          measure_univ, mul_one]
      rw [hlt]; exact ENNReal.ofReal_ne_top
  have hdct (m : ℤ) : Tendsto (fun n ↦ AddCircle.fourierCoeff (Fr n) m) atTop
      (𝓝 (AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) m)) := by
    simp_rw [AddCircle.fourierCoeff]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((AddCircle.fourier (-m)).continuous.smul (hF.continuousOn.comp_continuous
        (continuous_const.mul cont_toC) fun _ ↦ mul_circle_mem_ball (hr0 n) (hr1 n) _))
        |>.aestronglyMeasurable) (integrable_const M)
      (fun n ↦ Eventually.of_forall fun _ ↦ by
        rw [smul_eq_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
        exact hM _ (mul_circle_mem_ball (hr0 n) (hr1 n) _))
      (hae.mono fun _ ht ↦ tendsto_const_nhds.smul ht)
  refine ⟨(mem_hardyMultiplierAlgebra_iff a).mpr fun m hm ↦ tendsto_nhds_unique (hdct m) (by
    simp_rw [hfc_n _ m, congrFun (AddCircle.fourierCoeff_fourier (T := 1) _) m, Pi.single_apply,
      show ∀ n : ℕ, (∑' k : ℕ, (p.coeff k * (r n : ℂ) ^ k) *
        if m = (k : ℤ) then (1 : ℂ) else 0) = 0 from fun _ ↦
        (tsum_congr fun k ↦ by rw [ite_eq_right (by omega), mul_zero]).trans tsum_zero]
    exact tendsto_const_nhds), fun w hw ↦ ?_⟩
  have ha_coeff (k : ℕ) : AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) (k : ℤ) = p.coeff k :=
    tendsto_nhds_unique (hdct (k : ℤ)) (by
      simp_rw [show ∀ n : ℕ, AddCircle.fourierCoeff (Fr n) (k : ℤ) =
        p.coeff k * (r n : ℂ) ^ k from fun n ↦
        by rw [hfc_n n (k : ℤ), tsum_eq_single k fun j hj ↦ by
            rw [congrFun (AddCircle.fourierCoeff_fourier (T := 1) (j : ℤ)) (k : ℤ), Pi.single_apply,
              ite_eq_right (by omega), mul_zero],
            congrFun (AddCircle.fourierCoeff_fourier (T :=
              1) (k : ℤ)) (k : ℤ), Pi.single_eq_same, mul_one]]
      simpa using
        ((Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).pow k).const_mul (p.coeff k))
  rw [HardySpace.diskFunction_def, ← (hp_hasSum (mem_ball_zero_iff.mp hw)).tsum_eq]
  exact tsum_congr fun k ↦ by
    rw [← hardyBasis_repr, hardyBasis_repr_toeplitz_apply, coe_hardyBasis,
      fourierCoeff_smul_fourierBasis, Nat.cast_zero, sub_zero, ha_coeff k]

private def atomicSingularInnerFn (c : ℝ) (t : UnitAddCircle) : ℂ :=
  if t = 0 then 1 else Complex.exp (-(c : ℂ) * (1 + toC t) / (1 - toC t))

private lemma re_one_add_div_one_sub (z : ℂ) :
    ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, div_eq_mul_inv,
    show ((1 + z) * starRingEnd ℂ (1 - z)).re = 1 - ‖z‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]; ring]
  simp

private lemma norm_atomicSingularInnerFn (c : ℝ) (t : UnitAddCircle) :
    ‖atomicSingularInnerFn c t‖ = 1 := by
  unfold atomicSingularInnerFn; split_ifs with ht
  · exact norm_one
  · rw [Complex.norm_exp, mul_div_assoc, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, re_one_add_div_one_sub,
      Circle.norm_coe, one_pow, sub_self, zero_div, mul_zero, Real.exp_zero]

private lemma memLp_atomicSingularInnerFn (c : ℝ) : MemLp (atomicSingularInnerFn c) ∞ μT :=
  memLp_top_of_bound (Measurable.ite (measurableSet_singleton 0) measurable_const <|
    Complex.continuous_exp.measurable.comp ((measurable_const.mul
      (measurable_const.add cont_toC.measurable)).div
      (measurable_const.sub cont_toC.measurable))).aestronglyMeasurable
    1 (Eventually.of_forall fun t ↦ (norm_atomicSingularInnerFn c t).le)

/-- The atomic singular inner function $S_c \in L^\infty(\mathbb{T})$ ($c \ge 0$) with point mass
$c$ at $1 \in S^1$, extending to $w \mapsto \exp(-c \frac{1 + w}{1 - w})$ on $B(0, 1)$. -/
def atomicSingularInner (c : ℝ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_atomicSingularInnerFn c).toLp (atomicSingularInnerFn c)

/-- Almost-everywhere boundary formula for `TauCeti.atomicSingularInner`. -/
theorem ae_atomicSingularInner (c : ℝ) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle, t ≠ 0 →
      atomicSingularInner c t =
        Complex.exp (-(c : ℂ) * (1 + (AddCircle.toCircle t : ℂ)) /
          (1 - (AddCircle.toCircle t : ℂ))) := by
  filter_upwards [(memLp_atomicSingularInnerFn c).coeFn_toLp] with t ht ht0
  rw [atomicSingularInner, ht]; simp [atomicSingularInnerFn, ht0]

private lemma atomicSingularInner_spec (c : ℝ) (hc : 0 ≤ c) :
    atomicSingularInner c ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (atomicSingularInner c) (hardyBasis 0)).diskFunction w =
          Complex.exp (-(c : ℂ) * (1 + w) / (1 - w)) := by
  refine mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae (M := 1)
    ((((differentiableOn_const _).mul ((differentiableOn_const 1).add differentiableOn_id)).div
      ((differentiableOn_const 1).sub differentiableOn_id) fun w hw h ↦ by
        dsimp only [Pi.sub_apply] at h; rw [sub_eq_zero] at h
        rw [← h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl 1 hw
      ).cexp)
    (fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      rw [Complex.norm_exp, mul_div_assoc, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Real.exp_le_one_iff,
        re_one_add_div_one_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
        (div_nonneg (by nlinarith [norm_nonneg w]) (Complex.normSq_nonneg _)))
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq ?_
  filter_upwards [ae_atomicSingularInner c,
    (by rw [ae_iff]; simp : ∀ᵐ t : UnitAddCircle ∂μT, t ≠ 0)]
    with t ht ht0
  rw [ht ht0]
  have h1ne : 1 - toC t ≠ 0 := sub_ne_zero.mpr fun h ↦ ht0 <|
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
      (Circle.ext (by simpa [AddCircle.homeomorphCircle_apply] using h.symm))
  exact ((((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) h1ne)).cexp.tendsto).comp (by
    simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp tendsto_radialSeq).mul_const _)

/-- Every atomic singular inner function $S_c$ ($c \ge 0$) is an inner multiplier. -/
theorem isInnerMultiplier_atomicSingularInner (c : ℝ) (hc : 0 ≤ c) :
    IsInnerMultiplier (atomicSingularInner c) :=
  ⟨(atomicSingularInner_spec c hc).1, (memLp_atomicSingularInnerFn c).coeFn_toLp.mono fun t ht ↦ by
    rw [atomicSingularInner, ht]; exact norm_atomicSingularInnerFn c t⟩

/-- Disk function of $T_{S_c} f$: multiplying by $S_c$ multiplies by $\exp(-c\frac{1+w}{1-w})$. -/
theorem diskFunction_toeplitz_atomicSingularInner (c : ℝ) (hc : 0 ≤ c) (f : HardySpace)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (toeplitz (atomicSingularInner c) f).diskFunction w =
      Complex.exp (-(c : ℂ) * (1 + w) / (1 - w)) * f.diskFunction w := by
  rw [diskFunction_toeplitz_apply (atomicSingularInner_spec c hc).1 f hw,
    (atomicSingularInner_spec c hc).2 w (mem_ball_zero_iff.mpr hw)]

/-- At mass $c = 0$, the atomic singular inner function is the unit `1`. -/
@[simp] theorem atomicSingularInner_zero : atomicSingularInner 0 = 1 := Lp.ext <| by
  filter_upwards [(memLp_atomicSingularInnerFn 0).coeFn_toLp,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht h1
  rw [atomicSingularInner, ht, h1]; unfold atomicSingularInnerFn; split_ifs <;> simp

/-- Semigroup law for atomic singular inner functions: $S_{c_1 + c_2} = S_{c_1} S_{c_2}$. -/
theorem atomicSingularInner_add {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    atomicSingularInner (c₁ + c₂) = atomicSingularInner c₁ * atomicSingularInner c₂ :=
  eq_of_eqOn_diskFunction_toeplitz (atomicSingularInner_spec _ (add_nonneg hc₁ hc₂)).1
    (mul_mem (atomicSingularInner_spec _ hc₁).1 (atomicSingularInner_spec _ hc₂).1) fun w hw ↦ by
      rw [toeplitz_mul_analytic (atomicSingularInner_spec c₂ hc₂).1,
        diskFunction_toeplitz_atomicSingularInner c₁ hc₁ _ (mem_ball_zero_iff.mp hw),
        (atomicSingularInner_spec c₂ hc₂).2 w hw,
        (atomicSingularInner_spec _ (add_nonneg hc₁ hc₂)).2 w hw,
        ← Complex.exp_add]; congr 1; push_cast; ring

/-- **Zero removal in $H^2$.** If $f \in H^2(\mathbb{T})$ satisfies $F_f(w) = 0$ at $w \in B(0, 1)$,
then there exists a unique $h \in H^2(\mathbb{T})$ with $(S - w I) h = f$. -/
theorem exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero
    (f : HardySpace) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hf : f.diskFunction w = 0) :
    ∃! h : HardySpace, hardyShift h - w • h = f := by
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  let T : HardySpace →L[ℂ] HardySpace := hardyShift - w • ContinuousLinearMap.id ℂ HardySpace
  have hT_anti : AntilipschitzWith ⟨(1 - ‖w‖)⁻¹, inv_nonneg.mpr h1w.le⟩ T :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      change ‖x - y‖ ≤ (1 - ‖w‖)⁻¹ * ‖T (x - y)‖
      rw [← mul_le_mul_iff_right₀ h1w, ← mul_assoc, mul_inv_cancel₀ h1w.ne', one_mul]
      have htri := norm_sub_norm_le (hardyShift (x - y)) (w • (x - y))
      rw [norm_hardyShift_apply, norm_smul] at htri
      change (1 - ‖w‖) * ‖x - y‖ ≤ ‖hardyShift (x - y) - w • (x - y)‖; linarith
  have : CompleteSpace T.range :=
    (show IsClosed (Set.range T) from hT_anti.isClosed_range T.uniformContinuous).completeSpace_coe
  obtain ⟨h, hh⟩ : f ∈ T.range := by
    rw [← Submodule.orthogonal_orthogonal T.range]; intro g hg
    have hSadj : ContinuousLinearMap.adjoint hardyShift g = starRingEnd ℂ w • g := by
      have hg0 : ContinuousLinearMap.adjoint T g = 0 := ext_inner_right ℂ fun h ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal T.range g).mp hg (T h) ⟨h, rfl⟩)
      dsimp only [T] at hg0
      rwa [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, sub_eq_zero] at hg0
    have hcoeff : ∀ n : ℕ, hardyBasis.repr g n = (starRingEnd ℂ w) ^ n * hardyBasis.repr g 0 :=
      Nat.rec (by simp) fun k ih ↦ by
        rw [HilbertBasis.repr_apply_apply, ← hardyShift_hardyBasis,
          ← ContinuousLinearMap.adjoint_inner_right, hSadj, inner_smul_right,
          ← HilbertBasis.repr_apply_apply, ih, pow_succ']; ring
    rw [show g = hardyBasis.repr g 0 • HardySpace.reproducingKernel ⟨w, hw⟩ from
        hardyBasis.repr.injective <| by
          ext n; rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            HardySpace.hardyBasis_repr_reproducingKernel, hcoeff n, mul_comm],
      inner_smul_left, HardySpace.inner_reproducingKernel, hf, mul_zero]
  exact ⟨h, hh, fun h' hh' ↦ hT_anti.injective (hh'.trans hh.symm)⟩

/-- Disk function identity for the quotient produced by zero removal in $H^2$. -/
theorem diskFunction_eq_div_sub_of_hardyShift_sub_smul_eq
    {f h : HardySpace} {w z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzw : z ≠ w)
    (hh : hardyShift h - w • h = f) : h.diskFunction z = f.diskFunction z / (z - w) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [show f.diskFunction z = (z - w) * h.diskFunction z by
      rw [← hh, sub_eq_add_neg, ← neg_one_smul ℂ (w • h), HardySpace.diskFunction_add _ _ hz1,
        diskFunction_hardyShift _ hz1, HardySpace.diskFunction_smul, HardySpace.diskFunction_smul]
      ring,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hzw)]

end InnerAndAtomic

/-! ### Beurling's Theorem -/

section BeurlingTheorem

private lemma inner_hardyShift_pow_eq (x y : HardySpace) (n : ℕ) :
    ⟪x, (hardyShift ^ n) y⟫_ℂ =
      ∫ t : UnitAddCircle, AddCircle.fourier (T :=
        1) (n : ℤ) t • (star ((x : L2T) t) * (y : L2T) t) ∂μT := by
  change ⟪(x : L2T), (((hardyShift ^ n) y : HardySpace) : L2T)⟫_ℂ = _
  rw [L2.inner_def, hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
  refine integral_congr_ae <| (coeFn_fourierLp_smul (n : ℤ) (y : L2T)).mono fun t ht ↦ ?_
  dsimp only; rw [ht, RCLike.inner_apply, smul_eq_mul, RCLike.star_def]; ring

private lemma wandering_inner_of_orth (φ : HardySpace) (hφ_norm : ‖φ‖ = 1)
    (hφ_orth : ∀ n : ℕ, 0 < n → ⟪φ, (hardyShift ^ n) φ⟫_ℂ = 0) :
    ∃ θ : LinfT, IsInnerMultiplier θ ∧ (θ : UnitAddCircle → ℂ) =ᵐ[μT] (φ : L2T) := by
  let φ₂ : L2T := φ; let u : UnitAddCircle → ℂ := fun t ↦ star (φ₂ t) * φ₂ t - 1
  have hstar_int : Integrable (fun t : UnitAddCircle ↦ star (φ₂ t) * φ₂ t) μT :=
    ((Lp.memLp φ₂).star.integrable_mul (Lp.memLp φ₂)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hfc_neg (n : ℕ) (hn : 0 < n) : AddCircle.fourierCoeff u (-(n : ℤ)) = 0 := by
    rw [AddCircle.fourierCoeff]
    simp_rw [u, smul_sub]
    rw [integral_sub (hstar_int.fourier_smul _) ((integrable_const (1 : ℂ)).fourier_smul _)]
    change AddCircle.fourierCoeff (fun t ↦ star (φ₂ t) * φ₂ t) (-(n : ℤ)) -
      AddCircle.fourierCoeff (fun _ ↦ (1 : ℂ)) (-(n : ℤ)) = 0
    rw [show AddCircle.fourierCoeff (fun _ : UnitAddCircle ↦ (1 : ℂ)) (-(n : ℤ)) = 0 by
          rw [AddCircle.fourierCoeff_const, Pi.single_apply, ite_eq_right (by omega)],
      sub_zero, AddCircle.fourierCoeff, neg_neg, ← inner_hardyShift_pow_eq φ φ n, hφ_orth n hn]
  have hfc_all (k : ℤ) : AddCircle.fourierCoeff u k = 0 := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
      rw [show k = -(n : ℤ) by omega]; exact hfc_neg n (by omega)
    · rw [AddCircle.fourierCoeff]
      simp_rw [neg_zero, AddCircle.fourier_zero, one_smul, u]
      rw [integral_sub hstar_int (integrable_const (1 : ℂ)), integral_const,
        probReal_univ, one_smul]
      rw [show ∫ t : UnitAddCircle, star (φ₂ t) * φ₂ t ∂μT = (‖φ₂‖ ^ 2 : ℂ) from calc
          _ = ∫ t : UnitAddCircle, ((‖φ₂ t‖ ^ 2 : ℝ) : ℂ) ∂μT := integral_congr_ae <|
              Eventually.of_forall fun t ↦ by
                dsimp only; rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
          _ = ((∫ t, ‖φ₂ t‖ ^ 2 ∂μT : ℝ) : ℂ) := integral_ofReal
          _ = _ := by rw [Lp.integral_norm_sq_eq_norm_sq, Complex.ofReal_pow],
        show ‖φ₂‖ = ‖φ‖ from Submodule.norm_coe φ, hφ_norm]; simp
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      have hconj : starRingEnd ℂ (AddCircle.fourierCoeff u (n : ℤ)) =
        AddCircle.fourierCoeff u (-(n : ℤ)) := by
        rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_conj]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ by
          simp only [u, smul_eq_mul, map_mul, map_sub, map_one, AddCircle.fourier_neg, neg_neg,
            RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm])
      have h0 := hfc_neg n (by omega); rwa [← hconj, map_eq_zero] at h0
  have hφ_ae : ∀ᵐ t ∂μT, ‖φ₂ t‖ = 1 := by
    filter_upwards [(hstar_int.sub (integrable_const 1)).ae_eq_zero_of_forall_fourierCoeff_eq_zero
      hfc_all] with t ht
    have ht' : star (φ₂ t) * φ₂ t - 1 = 0 := ht
    rw [sub_eq_zero, RCLike.star_def, Complex.conj_mul'] at ht'
    have hsq : ‖φ₂ t‖ ^ 2 = 1 := by exact_mod_cast ht'
    nlinarith [norm_nonneg (φ₂ t)]
  have hmem : MemLp (φ₂ : UnitAddCircle → ℂ) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hφ_ae.mono fun _ ht ↦ ht.le)
  refine ⟨hmem.toLp _, ⟨(mem_hardyMultiplierAlgebra_iff _).mpr fun n hn ↦ ?_, ?_⟩, hmem.coeFn_toLp⟩
  · rw [AddCircle.fourierCoeff_congr_ae hmem.coeFn_toLp]; exact HardySpace.fourierCoeff_eq_zero φ hn
  · filter_upwards [hmem.coeFn_toLp, hφ_ae] with t ht h1; rwa [ht]

/-- **Beurling's Theorem.** Every nonzero closed subspace $M \subseteq H^2(\mathbb{T})$ invariant
under `hardyShift` is of the form $M = \theta H^2(\mathbb{T})$ for an inner multiplier $\theta$. -/
theorem exists_isInnerMultiplier_range_eq_of_hardyShift_invariant
    (M : Submodule ℂ HardySpace) (hM_ne : M ≠ ⊥) (hM_closed : IsClosed (M : Set HardySpace))
    (hM_inv : ∀ f ∈ M, hardyShift f ∈ M) :
    ∃ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier θ ∧ (toeplitz θ).range = M := by
  have hM_pow : ∀ (n : ℕ) {f : HardySpace}, f ∈ M → (hardyShift ^ n) f ∈ M :=
    Nat.rec (fun hf ↦ by simpa using hf) fun _ ih _ hf ↦ by
      rw [pow_succ', mul_apply_eq_comp]; exact hM_inv _ (ih hf)
  let SM : Submodule ℂ HardySpace := M.map hardyShift.toLinearMap
  have hSM_le : SM ≤ M := by rintro _ ⟨f, hf, rfl⟩; exact hM_inv f hf
  have : CompleteSpace SM :=
    (isometry_hardyShift.isClosedEmbedding.isClosedMap _ hM_closed).completeSpace_coe
  have hN_ne : M ⊓ SMᗮ ≠ ⊥ := fun hN_bot ↦ by
    have hM_eq_SM : M = SM := le_antisymm (fun x hx ↦ by
      have hs := Submodule.starProjection_add_starProjection_orthogonal (K := SM) x
      have hq : SMᗮ.starProjection x ∈ M ⊓ SMᗮ :=
        ⟨by rw [show SMᗮ.starProjection x = x - SM.starProjection x by
              rw [eq_sub_iff_add_eq, add_comm]; exact hs]
            exact M.sub_mem hx (hSM_le (Submodule.starProjection_apply_mem SM x)),
         Submodule.starProjection_apply_mem SMᗮ x⟩
      rw [hN_bot, Submodule.mem_bot] at hq; rw [hq, add_zero] at hs
      exact hs ▸ Submodule.starProjection_apply_mem SM x) hSM_le
    have hM_div : ∀ (n : ℕ) (x : HardySpace), x ∈ M → ∃ y ∈ M, (hardyShift ^ n) y = x :=
      Nat.rec (fun x hx ↦ ⟨x, hx, by simp⟩) fun k ih x hx ↦ by
        rcases hM_eq_SM ▸ hx with ⟨z, hz, rfl⟩
        obtain ⟨y, hy, rfl⟩ := ih z hz; exact ⟨y, hy, by rw [pow_succ', mul_apply_eq_comp]; rfl⟩
    exact hM_ne <| eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr <|
      hardyBasis.repr.injective <| by
        ext k; rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
        obtain ⟨y, _, hy⟩ := hM_div (k + 1) x hx
        rw [← hy, hardyShift_pow, hardyBasis_repr_toeplitz_apply, fourierCoeff_fourierLp_smul]
        exact HardySpace.fourierCoeff_eq_zero y (by omega)
  obtain ⟨φ₀, hφ₀_mem, hφ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_ne
  let φ : HardySpace := ((‖φ₀‖⁻¹ : ℝ) : ℂ) • φ₀
  have hφ_M : φ ∈ M := M.smul_mem _ hφ₀_mem.1
  have hφ_orth : φ ∈ SMᗮ := SMᗮ.smul_mem _ hφ₀_mem.2
  obtain ⟨θ, hθ_in, hθ_ae⟩ := wandering_inner_of_orth φ (by
    dsimp only [φ]; rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ₀_ne)]) fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ', mul_apply_eq_comp]
    exact inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal SM φ).mp hφ_orth _ ⟨(hardyShift ^ k) φ, hM_pow k hφ_M, rfl⟩)
  refine ⟨θ, hθ_in, ?_⟩
  have hθ_basis (n : ℕ) : toeplitz θ (hardyBasis n) = (hardyShift ^ n) φ := Subtype.ext <| by
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ_in.1, hardyShift_pow,
      coe_toeplitz_fourierLp_natCast_apply]
    exact Lp.ext <| by
      filter_upwards [Lp.multiplicationOperator_ae θ ((hardyBasis n : HardySpace) : L2T),
        hθ_ae, AddCircle.coeFn_fourierLp (T := 1) 2 (n : ℤ), coeFn_fourierLp_smul (n : ℤ) (φ : L2T)]
        with t h1 h2 h3 h4
      rw [h1, h4, h2, coe_hardyBasis, AddCircle.coe_fourierBasis, h3, smul_eq_mul, mul_comm]
  have hrange_le : (toeplitz θ).range ≤ M := by
    rintro _ ⟨f, rfl⟩
    refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
      (fun x hx ↦ ?_) (hM_closed.preimage (toeplitz θ).continuous) f
    induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨n, rfl⟩ := hy; change toeplitz θ (hardyBasis n) ∈ M
                  rw [hθ_basis n]; exact hM_pow n hφ_M
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    | smul c _ _ hx => rw [map_smul]; exact M.smul_mem c hx
  refine le_antisymm hrange_le ?_
  let R := (toeplitz θ).range
  have : CompleteSpace R := (isClosed_range_toeplitz_of_isInnerMultiplier hθ_in).completeSpace_coe
  intro g hg
  have hg_split := Submodule.starProjection_add_starProjection_orthogonal (K := R) g
  set q := Rᗮ.starProjection g
  have hq_M : q ∈ M := by
    rw [show q = g - R.starProjection g by rw [eq_sub_iff_add_eq, add_comm]; exact hg_split]
    exact M.sub_mem hg (hrange_le (Submodule.starProjection_apply_mem R g))
  have hq_orth : q ∈ Rᗮ := Submodule.starProjection_apply_mem Rᗮ g
  let q₂ : L2T := q; let v : UnitAddCircle → ℂ := fun t ↦ star (q₂ t) * θ t
  have hv_int : Integrable v μT :=
    ((Lp.memLp q₂).star.integrable_mul ((Lp.memLp θ).mono_exponent (p := 2) le_top)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hfc_v (k : ℤ) : AddCircle.fourierCoeff v k = 0 := by
    rcases le_or_gt k 0 with hk | hk
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
      rw [show k = -(n : ℤ) by omega, AddCircle.fourierCoeff, neg_neg, show ∫ t : UnitAddCircle,
          AddCircle.fourier (T := 1) (n : ℤ) t • v t ∂μT = ⟪q, toeplitz θ (hardyBasis n)⟫_ℂ from by
          change _ = ⟪q₂, ((toeplitz θ (hardyBasis n) : HardySpace) : L2T)⟫_ℂ
          rw [L2.inner_def, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ_in.1]
          refine integral_congr_ae ?_
          filter_upwards [Lp.multiplicationOperator_ae θ ((hardyBasis n : HardySpace) : L2T),
            AddCircle.coeFn_fourierLp (T := 1) 2 (n : ℤ)] with t h1 h2
          rw [h1, RCLike.inner_apply, coe_hardyBasis, AddCircle.coe_fourierBasis, h2]
          simp only [v, smul_eq_mul, RCLike.star_def]; ring]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal R q).mp hq_orth _ ⟨hardyBasis n, rfl⟩)
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hconj : starRingEnd ℂ (AddCircle.fourierCoeff v ((m + 1 : ℕ) : ℤ)) =
          ⟪φ, (hardyShift ^ (m + 1)) q⟫_ℂ := by
        rw [AddCircle.fourierCoeff, ← integral_conj, inner_hardyShift_pow_eq φ q (m + 1)]
        exact integral_congr_ae (hθ_ae.mono fun t h1 ↦ by
          simp only [v, q₂, smul_eq_mul, map_mul, AddCircle.fourier_neg, h1, RCLike.star_def,
            RingHomCompTriple.comp_apply, RingHom.id_apply]; ring)
      rw [pow_succ', mul_apply_eq_comp] at hconj
      have h0 : ⟪φ, hardyShift ((hardyShift ^ m) q)⟫_ℂ = 0 := inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal SM φ).mp hφ_orth _ ⟨(hardyShift ^ m) q, hM_pow m hq_M, rfl⟩)
      rw [h0, map_eq_zero] at hconj; exact hconj
  have hq0 : q = 0 := Subtype.ext <| by
    rw [Submodule.coe_zero, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hv_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc_v, hθ_in.2] with t ht h1
    exact star_eq_zero.mp ((mul_eq_zero.mp (ht : star (q₂ t) * θ t = 0)).resolve_right
      (norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)))
  rw [hq0, add_zero] at hg_split; exact hg_split ▸ Submodule.starProjection_apply_mem R g

end BeurlingTheorem

end TauCeti
