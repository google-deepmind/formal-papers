/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bosonic Weyl Unitary Operators, CCR, Difference Bounds, and Stone Generator

Unitary Weyl displacement operators `SymmetricFock.weylOp` on `SymFock H` characterized on
coherent vectors by `W(f) expVec g = exp (-‖f‖² / 2 - ⟪f, g⟫) • expVec (g + f)`, together with:

* The projective Weyl canonical commutation relations `weylOp_comp_apply` and `weylOp_comp`,
  unitarity / inversion identities (`weylOp_zero`, `weylOp_symm`, `weylOp_adjoint`), and coherent
  state displacement (`weylOp_vacuum`, `weylOp_vacuum_eq_coherentState`);
* Strong continuity of one-parameter Weyl lines `continuous_weylOp_line`;
* Quantitative difference bound on $\mathcal{D}(N^{1/2})$:
  `‖(W(f) - 1) Ψ‖ ≤ ‖antiFieldOp f Ψ‖ ≤ 2 ‖f‖ ‖(N + 1)^{1/2} Ψ‖`;
* Stone generator differentiability `hasDerivAt_weylOp_line` and differentiable trajectory
  differentiability `hasDerivAt_weylOp_comp` on $\mathcal{D}(N^{1/2})$;
* Non-vacuity and non-commutativity witnesses on `H = ℂ`.

## Main declarations

* `SymmetricFock.weylScalar`, `SymmetricFock.weylScalar_kernel_eq`, `SymmetricFock.weylCombo`,
  `SymmetricFock.norm_weylCombo_eq`, `SymmetricFock.denseRange_expCombo`
* `SymmetricFock.weylOp`, `SymmetricFock.weylOp_expVec`, `SymmetricFock.weylOp_zero`,
  `SymmetricFock.weylOp_comp_apply`, `SymmetricFock.weylOp_comp`, `SymmetricFock.weylOp_symm`,
  `SymmetricFock.weylOp_adjoint`, `SymmetricFock.weylOp_vacuum`,
  `SymmetricFock.weylOp_vacuum_eq_coherentState`, `SymmetricFock.continuous_weylOp_line`
* `SymmetricFock.norm_weylOp_sub_id_le`, `SymmetricFock.norm_weylOp_sub_id_le_shiftSqrt`,
  `SymmetricFock.hasDerivAt_weylOp_line_zero`, `SymmetricFock.hasDerivAt_weylOp_line`,
  `SymmetricFock.hasDerivAt_weylOp_comp`
* `SymmetricFock.nontrivial_symFock_complex`, `SymmetricFock.coherentState_one_ne_vacuum`,
  `SymmetricFock.weylOp_one_weylOp_I_ne_weylOp_I_weylOp_one`

## References

* Nour-Eddine Abouelkhir, Hanane EL Hadfi, Abdallah Slaoui, Rachid Ahl Laamara, *A simple
  analytical expression of quantum Fisher and Skew information and their dynamics under
  decoherence channels*, arXiv:2209.15593 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

section WeylUnitary

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

private theorem sub_conj_eq_two_im_I (z : ℂ) :
    z - conj z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]; ring

private theorem two_norm_sq_sub_sq_sub_conj_sq (z : ℂ) :
    2 * ((‖z‖ ^ 2 : ℝ) : ℂ) - z ^ 2 - conj z ^ 2 = ((4 * z.im ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext
  · simp [sq]; ring
  · simp [sq]; ring

private theorem re_mul_ofReal_mul_exp_neg_I (p q r θ : ℝ) :
    (((p : ℂ) + (q : ℂ) * Complex.I) *
      ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))).re =
      r * (p * Real.cos θ + q * Real.sin θ) := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by simp,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, zero_mul, sub_zero,
    add_zero, mul_one]
  ring

private theorem expCombo_eq_sum (c : H →₀ ℂ) :
    expCombo c = ∑ g ∈ c.support, c g • expVec g := by
  rw [show expCombo c = ((expComboDom c : (numberOpSqrt (H := H)).domain) : SymFock H) from rfl,
    expComboDom_eq_sum, Submodule.coe_sum]
  rfl

/-- Scalar prefactor $\exp(-\|f\|^2 / 2 - \langle f, g\rangle)$ in `weylOp f (expVec g)`. -/
def weylScalar (f g : H) : ℂ :=
  Complex.exp (-(((‖f‖ ^ 2 : ℝ) : ℂ) / 2) - ⟪f, g⟫_ℂ)

/-- Unfolding lemma for `weylScalar`. -/
theorem weylScalar_def (f g : H) :
    weylScalar f g = Complex.exp (-(((‖f‖ ^ 2 : ℝ) : ℂ) / 2) - ⟪f, g⟫_ℂ) := rfl

/-- Kernel cancellation identity for `weylScalar` under exponential inner products. -/
theorem weylScalar_kernel_eq (f g₁ g₂ : H) :
    conj (weylScalar f g₁) * weylScalar f g₂ * Complex.exp ⟪g₁ + f, g₂ + f⟫_ℂ =
      Complex.exp ⟪g₁, g₂⟫_ℂ := by
  rw [weylScalar_def, weylScalar_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [map_sub, map_neg, map_div₀, Complex.conj_ofReal, map_ofNat, inner_conj_symm,
    inner_add_left, inner_add_right, inner_add_right, inner_self_eq_ofReal_norm_sq]
  ring

private theorem weylScalar_comp (f g h : H) :
    weylScalar g h * weylScalar f (h + g) =
      Complex.exp (-Complex.I * ((⟪f, g⟫_ℂ).im : ℂ)) * weylScalar (f + g) h := by
  rw [weylScalar_def, weylScalar_def, weylScalar_def, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hnorm : ((‖f + g‖ ^ 2 : ℝ) : ℂ) =
      ((‖f‖ ^ 2 : ℝ) : ℂ) + ((‖g‖ ^ 2 : ℝ) : ℂ) + 2 * ((⟪f, g⟫_ℂ).re : ℂ) := by
    have hre := congrArg Complex.re (inner_self_eq_ofReal_norm_sq (f + g))
    rw [Complex.ofReal_re, inner_add_left, inner_add_right, inner_add_right,
      ← inner_conj_symm g f, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at hre
    simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re] at hre
    exact_mod_cast (by linarith : ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 + 2 * (⟪f, g⟫_ℂ).re)
  have hfg : ⟪f, g⟫_ℂ = ((⟪f, g⟫_ℂ).re : ℂ) + Complex.I * ((⟪f, g⟫_ℂ).im : ℂ) := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [inner_add_right, inner_add_left, hnorm]
  linear_combination -hfg

/-- Shifted coherent-vector linear combination defining `weylOp f` on `span (range expVec)`. -/
def weylCombo (f : H) : (H →₀ ℂ) →ₗ[ℂ] SymFock H :=
  Finsupp.linearCombination ℂ (fun g : H ↦ weylScalar f g • expVec (g + f))

theorem weylCombo_eq_sum (f : H) (c : H →₀ ℂ) :
    weylCombo f c = ∑ g ∈ c.support, (c g * weylScalar f g) • expVec (g + f) := by
  rw [weylCombo, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ ↦ by rw [smul_smul]

private theorem inner_weylCombo_eq (f : H) (c₁ c₂ : H →₀ ℂ) :
    ⟪weylCombo f c₁, weylCombo f c₂⟫_ℂ = ⟪expCombo c₁, expCombo c₂⟫_ℂ := by
  rw [weylCombo_eq_sum, weylCombo_eq_sum, expCombo_eq_sum, expCombo_eq_sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right, inner_expVec, map_mul]
  linear_combination conj (c₁ g₁) * c₂ g₂ * weylScalar_kernel_eq f g₁ g₂

/-- Norm-preserving property of `weylCombo f` relative to `expCombo`. -/
theorem norm_weylCombo_eq (f : H) (c : H →₀ ℂ) : ‖weylCombo f c‖ = ‖expCombo c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_weylCombo_eq]

section Complete

private theorem ext_expVec_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : SymFock H →L[ℂ] F} (h : ∀ g : H, S (expVec g) = T (expVec g)) : S = T := by
  refine ContinuousLinearMap.ext fun ψ ↦ closure_minimal (fun φ hφ ↦ ?_)
    (isClosed_eq S.continuous T.continuous) (dense_span_range_expVec ψ)
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hφ
  · rintro _ ⟨g, rfl⟩; exact h g
  · intro x y _ _ (hx : S x = T x) (hy : S y = T y)
    change S (x + y) = T (x + y); rw [map_add, map_add, hx, hy]
  · intro c x _ (hx : S x = T x)
    change S (c • x) = T (c • x); rw [map_smul, map_smul, hx]

/-- `expCombo : (H →₀ ℂ) →ₗ[ℂ] SymFock H` has dense range in `SymFock H`. -/
theorem denseRange_expCombo : DenseRange (expCombo (H := H)) := by
  change Dense (Set.range (expCombo (H := H)))
  have hrange : Set.range (expCombo (H := H)) =
      (Submodule.span ℂ (Set.range (expVec (H := H))) : Set (SymFock H)) := by
    ext x; constructor
    · rintro ⟨c, rfl⟩
      rw [expCombo_eq_sum]
      exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    · intro hx
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
      refine ⟨c, ?_⟩
      rw [expCombo_eq_sum, ← hc, Finsupp.sum]
  rw [hrange]
  exact dense_span_range_expVec

/-- Linear isometry extending `expCombo c ↦ weylCombo f c` to `SymFock H`. -/
def weylIsometry (f : H) : SymFock H →ₗᵢ[ℂ] SymFock H :=
  (weylCombo f).extendOfIsometry denseRange_expCombo (norm_weylCombo_eq f)

theorem weylIsometry_expVec (f g : H) :
    weylIsometry f (expVec g) = weylScalar f g • expVec (g + f) := by
  have h1 := (weylCombo f).extendOfIsometry_eq denseRange_expCombo (norm_weylCombo_eq f)
    (Finsupp.single g 1)
  have hexp : expCombo (Finsupp.single g (1 : ℂ)) = expVec g := by
    simp [expCombo_eq_sum]
  have hweyl : weylCombo f (Finsupp.single g (1 : ℂ)) = weylScalar f g • expVec (g + f) := by
    simp [weylCombo_eq_sum]
  change (weylCombo f).extendOfIsometry denseRange_expCombo (norm_weylCombo_eq f) (expVec g) = _
  rwa [hexp, hweyl] at h1

theorem weylIsometry_comp_apply (f g : H) (Ψ : SymFock H) :
    weylIsometry f (weylIsometry g Ψ) =
      Complex.exp (-Complex.I * ((⟪f, g⟫_ℂ).im : ℂ)) • weylIsometry (f + g) Ψ := by
  have hclm : (weylIsometry f).toContinuousLinearMap.comp (weylIsometry g).toContinuousLinearMap =
      Complex.exp (-Complex.I * ((⟪f, g⟫_ℂ).im : ℂ)) •
        (weylIsometry (f + g)).toContinuousLinearMap := by
    refine ext_expVec_clm fun h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      smul_apply, weylIsometry_expVec, map_smul, smul_smul, add_assoc, add_comm g f]
    rw [weylScalar_comp]
  exact DFunLike.congr_fun hclm Ψ

theorem weylIsometry_neg_comp_self (f : H) (Ψ : SymFock H) :
    weylIsometry (-f) (weylIsometry f Ψ) = Ψ := by
  rw [weylIsometry_comp_apply, neg_add_cancel, inner_neg_left]
  have him : (-⟪f, f⟫_ℂ).im = 0 := by
    rw [inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_neg, Complex.ofReal_im]
  rw [him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have hid : (weylIsometry (0 : H)).toContinuousLinearMap = ContinuousLinearMap.id ℂ (SymFock H) :=
    ext_expVec_clm fun h ↦ by simp [weylIsometry_expVec, weylScalar_def]
  exact DFunLike.congr_fun hid Ψ

/-- Unitary Weyl displacement operator $W(f) : \mathcal{F}_s(H) \simeq_{\ell i} \mathcal{F}_s(H)$
uniquely characterized by $W(f) E(g) = \exp(-\|f\|^2 / 2 - \langle f, g\rangle) E(g + f)$. -/
def weylOp (f : H) : SymFock H ≃ₗᵢ[ℂ] SymFock H :=
  LinearIsometryEquiv.ofLinearIsometry (weylIsometry f) (weylIsometry (-f))
    (LinearMap.ext fun Ψ ↦ by simpa using weylIsometry_neg_comp_self (-f) Ψ)
    (LinearMap.ext (weylIsometry_neg_comp_self f))

/-- Action of `weylOp f` on coherent vectors `expVec g`. -/
@[simp, grind =] theorem weylOp_expVec (f g : H) :
    weylOp f (expVec g) =
      Complex.exp (-(((‖f‖ ^ 2 : ℝ) : ℂ) / 2) - ⟪f, g⟫_ℂ) • expVec (g + f) := by
  change weylIsometry f (expVec g) = _
  rw [weylIsometry_expVec, weylScalar_def]

/-- `weylOp 0` is the identity unitary on `SymFock H`. -/
@[simp] theorem weylOp_zero : weylOp (0 : H) = LinearIsometryEquiv.refl ℂ (SymFock H) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  have hid : (weylOp (0 : H)).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (SymFock H) :=
    ext_expVec_clm fun g ↦ by simp
  exact DFunLike.congr_fun hid Ψ

/-- **Weyl canonical commutation relation**:
`weylOp f (weylOp g Ψ) = exp (-I * Im ⟪f, g⟫_ℂ) • weylOp (f + g) Ψ`. -/
theorem weylOp_comp_apply (f g : H) (Ψ : SymFock H) :
    weylOp f (weylOp g Ψ) =
      Complex.exp (-Complex.I * ((⟪f, g⟫_ℂ).im : ℂ)) • weylOp (f + g) Ψ :=
  weylIsometry_comp_apply f g Ψ

/-- Operator-level Weyl CCR: `W(f) ∘ W(g) = exp (-I * Im ⟪f, g⟫_ℂ) • W(f + g)`. -/
theorem weylOp_comp (f g : H) :
    (weylOp f).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (weylOp g).toContinuousLinearEquiv.toContinuousLinearMap =
      Complex.exp (-Complex.I * ((⟪f, g⟫_ℂ).im : ℂ)) •
        (weylOp (f + g)).toContinuousLinearEquiv.toContinuousLinearMap :=
  ContinuousLinearMap.ext (weylOp_comp_apply f g)

/-- Inverse of `weylOp f` is `weylOp (-f)`. -/
@[simp, grind =] theorem weylOp_symm (f : H) : (weylOp f).symm = weylOp (-f) := by
  refine LinearIsometryEquiv.ext fun Ψ ↦ ?_
  rw [(weylOp f).symm_apply_eq, weylOp_comp_apply, add_neg_cancel, inner_neg_right]
  have him : (-(⟪f, f⟫_ℂ)).im = 0 := by
    rw [inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_neg, Complex.ofReal_im]
  rw [him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, weylOp_zero]
  rfl

/-- Adjoint of `weylOp f` as a bounded operator is `weylOp (-f)`. -/
theorem weylOp_adjoint (f : H) :
    (weylOp f).toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      (weylOp (-f)).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [← weylOp_symm]; exact LinearIsometryEquiv.adjoint_eq_symm (weylOp f)

/-- `weylOp f` displaces the vacuum to `exp (-‖f‖ ^ 2 / 2) • expVec f`. -/
@[simp, grind =] theorem weylOp_vacuum (f : H) :
    weylOp f vacuum = Complex.exp (-(((‖f‖ ^ 2 : ℝ) : ℂ) / 2)) • expVec f := by
  rw [← expVec_zero_vec, weylOp_expVec, inner_zero_right, sub_zero, zero_add]

/-- `weylOp f` displaces the vacuum to the normalized coherent state `coherentState f`. -/
theorem weylOp_vacuum_eq_coherentState (f : H) :
    weylOp f vacuum = coherentState f := by
  rw [weylOp_vacuum, coherentState_def, neg_div]

/-- Strong continuity of one-parameter Weyl groups `t ↦ weylOp ((t : ℂ) • f) Ψ` for every
`Ψ : SymFock H`. -/
theorem continuous_weylOp_line (f : H) (Ψ : SymFock H) :
    Continuous (fun t : ℝ ↦ weylOp ((t : ℂ) • f) Ψ) := by
  let S : Submodule ℂ (SymFock H) :=
    { carrier := {Φ : SymFock H | Continuous (fun t : ℝ ↦ weylOp ((t : ℂ) • f) Φ)}
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact continuous_const
      add_mem' := fun {x y} hx hy ↦
        (hx.add hy).congr fun t ↦ (map_add (weylOp ((t : ℂ) • f)) x y).symm
      smul_mem' := fun c {x} hx ↦
        (Continuous.const_smul hx c).congr fun t ↦ (map_smul (weylOp ((t : ℂ) • f)) c x).symm }
  have hexp_mem : ∀ g : H, expVec g ∈ S := fun g ↦ by
    change Continuous (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (expVec g))
    have hfun : (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (expVec g)) = fun t : ℝ ↦
        Complex.exp (-(((t ^ 2 * ‖f‖ ^ 2 : ℝ) : ℂ) / 2) - (t : ℂ) * ⟪f, g⟫_ℂ) •
          expVec (g + (t : ℂ) • f) := by
      funext t
      rw [weylOp_expVec,
        show ‖(t : ℂ) • f‖ ^ 2 = t ^ 2 * ‖f‖ ^ 2 by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs],
        show ⟪(t : ℂ) • f, g⟫_ℂ = (t : ℂ) * ⟪f, g⟫_ℂ by
          rw [inner_smul_left, Complex.conj_ofReal]]
    rw [hfun]
    have hsc : Continuous (fun t : ℝ ↦
        Complex.exp (-(((t ^ 2 * ‖f‖ ^ 2 : ℝ) : ℂ) / 2) - (t : ℂ) * ⟪f, g⟫_ℂ)) := by fun_prop
    have hvec : Continuous (fun t : ℝ ↦ expVec (g + (t : ℂ) • f)) :=
      continuous_expVec.comp
        (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
    exact hsc.smul hvec
  have hspan_le : Submodule.span ℂ (Set.range (expVec (H := H))) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩; exact hexp_mem g
  have hclosed : IsClosed (S : Set (SymFock H)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u Φ hu hlim
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp ((hu N).continuousAt (x := t₀))
      (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    have d1 : dist (weylOp ((t : ℂ) • f) Φ) (weylOp ((t : ℂ) • f) (u N)) < ε / 3 := by
      rw [(weylOp ((t : ℂ) • f)).isometry.dist_eq, dist_comm]; exact hN N le_rfl
    have d2 : dist (weylOp ((t : ℂ) • f) (u N)) (weylOp ((t₀ : ℂ) • f) (u N)) < ε / 3 :=
      hcont ht
    have d3 : dist (weylOp ((t₀ : ℂ) • f) (u N)) (weylOp ((t₀ : ℂ) • f) Φ) < ε / 3 := by
      rw [(weylOp ((t₀ : ℂ) • f)).isometry.dist_eq]; exact hN N le_rfl
    linarith [dist_triangle4 (weylOp ((t : ℂ) • f) Φ) (weylOp ((t : ℂ) • f) (u N))
      (weylOp ((t₀ : ℂ) • f) (u N)) (weylOp ((t₀ : ℂ) • f) Φ)]
  have htop : S = ⊤ := top_unique <| by
    rw [← topologicalClosure_span_range_expVec]
    exact (Submodule.topologicalClosure_mono hspan_le).trans
      hclosed.submodule_topologicalClosure_eq.le
  have hmem : Ψ ∈ S := htop.symm ▸ Submodule.mem_top
  exact hmem

/-! ### 2. Quantitative Difference Bound and Stone Generator on $\mathcal{D}(N^{1/2})$ -/

private theorem hasDerivAt_weylOp_expVec_zero (f g : H) :
    HasDerivAt (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (expVec g))
      (antiFieldOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, Complex.ofReal_zero, zero_smul, weylOp_zero]
  change (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (expVec g) - expVec g -
    t • antiFieldOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩) =o[𝓝 0] id
  let eg : (numberOpSqrt (H := H)).domain := ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩
  let Aeg : SymFock H := antiFieldOp f eg
  have hAeg_eq : Aeg = createOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ -
      annihilOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ := antiFieldOp_apply f eg
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let a : ℝ := ‖f‖ ^ 2
  let b : ℝ := (⟪f, g⟫_ℂ).im
  let N₀ : ℝ := Real.exp (‖g‖ ^ 2)
  have hN₀_pos : 0 < N₀ := Real.exp_pos _
  let F : ℝ → ℝ := fun t ↦
    2 - 2 * Real.exp (-(t ^ 2 * a / 2)) * Real.cos (2 * b * t) + t ^ 2 * (a + 4 * b ^ 2) -
      2 * t * Real.exp (-(t ^ 2 * a / 2)) *
        (t * a * Real.cos (2 * b * t) + 2 * b * Real.sin (2 * b * t))
  have hnorm_sq : ∀ t : ℝ, ‖weylOp ((t : ℂ) • f) (expVec g) - expVec g - t • Aeg‖ ^ 2 =
      N₀ * F t := fun t ↦ by
    let wt := weylOp ((t : ℂ) • f) (expVec g)
    have hwt_def : wt =
        Complex.exp (-(((t ^ 2 * a : ℝ) : ℂ) / 2) - (t : ℂ) * ⟪f, g⟫_ℂ) •
          expVec (g + (t : ℂ) • f) := by
      dsimp [wt, a]
      rw [weylOp_expVec,
        show ‖t • f‖ ^ 2 = t ^ 2 * ‖f‖ ^ 2 by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs],
        show ⟪t • f, g⟫_ℂ = (t : ℂ) * ⟪f, g⟫_ℂ by
          rw [show t • f = (t : ℂ) • f from rfl, inner_smul_left, Complex.conj_ofReal]]
    have hwt_norm : ‖wt‖ ^ 2 = N₀ := by
      dsimp [wt, N₀]; rw [(weylOp _).norm_map, norm_sq_expVec]
    have heg_norm : ‖expVec g‖ ^ 2 = N₀ := norm_sq_expVec g
    have h_eg_wt : ⟪expVec g, wt⟫_ℂ =
        ((N₀ * Real.exp (-(t ^ 2 * a / 2)) : ℝ) : ℂ) *
          Complex.exp (-(((2 * b * t : ℝ) : ℂ) * Complex.I)) := by
      rw [hwt_def, inner_smul_right, inner_expVec, inner_add_right, inner_smul_right,
        inner_self_eq_ofReal_norm_sq g, ← Complex.exp_add]
      have hexp_eq : (-(((t ^ 2 * a : ℝ) : ℂ) / 2) - (t : ℂ) * ⟪f, g⟫_ℂ) +
          (((‖g‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * ⟪g, f⟫_ℂ) =
          (((‖g‖ ^ 2 - t ^ 2 * a / 2 : ℝ) : ℂ)) + (-(((2 * b * t : ℝ) : ℂ) * Complex.I)) := by
        rw [← inner_conj_symm g f]
        have hfg := sub_conj_eq_two_im_I ⟪f, g⟫_ℂ
        dsimp [b]; push_cast at hfg ⊢; linear_combination -(t : ℂ) * hfg
      rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_sub, div_eq_mul_inv,
        ← Real.exp_neg, Complex.ofReal_mul]
    have h_Aeg_wt : ⟪Aeg, wt⟫_ℂ =
        (((t * a : ℝ) : ℂ) + ((2 * b : ℝ) : ℂ) * Complex.I) * ⟪expVec g, wt⟫_ℂ := by
      let c_wt := Complex.exp (-(((t ^ 2 * a : ℝ) : ℂ) / 2) - (t : ℂ) * ⟪f, g⟫_ℂ)
      let ew_dom : (annihilOp f).domain :=
        ⟨expVec (g + (t : ℂ) • f), expVec_mem_numberOpSqrt_domain _⟩
      let wt_dom : (annihilOp f).domain := c_wt • ew_dom
      have hwt_dom_val : (wt_dom : SymFock H) = wt := hwt_def.symm
      have hcr : ⟪createOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩, wt⟫_ℂ =
          (⟪f, g⟫_ℂ + ((t * a : ℝ) : ℂ)) * ⟪expVec g, wt⟫_ℂ := by
        have hadj := (inner_annihilOp_eq_inner_createOp f wt_dom
          ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩).symm
        change ⟪(wt_dom : SymFock H), createOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩⟫_ℂ =
          ⟪annihilOp f wt_dom, expVec g⟫_ℂ at hadj
        rw [hwt_dom_val] at hadj
        rw [← inner_conj_symm, hadj, inner_conj_symm]
        have han_wt : annihilOp f wt_dom = (c_wt * ⟪f, g + (t : ℂ) • f⟫_ℂ) •
            expVec (g + (t : ℂ) • f) := by
          rw [show annihilOp f wt_dom = c_wt • annihilOp f ew_dom from
              (annihilOp f).map_smul c_wt ew_dom,
            annihilOp_expVec f, smul_smul]
        have h_ip : ⟪expVec g, expVec (g + (t : ℂ) • f)⟫_ℂ = c_wt⁻¹ * ⟪expVec g, wt⟫_ℂ := by
          rw [hwt_def, inner_smul_right,
            show Complex.exp (-(((t ^ 2 * a : ℝ) : ℂ) / 2) - (t : ℂ) * ⟪f, g⟫_ℂ) =
              c_wt from rfl,
            ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
        rw [han_wt, inner_smul_right, h_ip]
        have hcancel : (c_wt * ⟪f, g + (t : ℂ) • f⟫_ℂ) * (c_wt⁻¹ * ⟪expVec g, wt⟫_ℂ) =
            ⟪f, g + (t : ℂ) • f⟫_ℂ * ⟪expVec g, wt⟫_ℂ := by
          calc
            (c_wt * ⟪f, g + (t : ℂ) • f⟫_ℂ) * (c_wt⁻¹ * ⟪expVec g, wt⟫_ℂ)
              = (c_wt * c_wt⁻¹) * (⟪f, g + (t : ℂ) • f⟫_ℂ * ⟪expVec g, wt⟫_ℂ) := by ring
            _ = ⟪f, g + (t : ℂ) • f⟫_ℂ * ⟪expVec g, wt⟫_ℂ := by
                rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
        rw [hcancel]
        congr 1
        rw [inner_add_right, inner_smul_right, inner_self_eq_ofReal_norm_sq f]
        dsimp [a]; push_cast; ring
      have han : ⟪annihilOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩, wt⟫_ℂ =
          conj ⟪f, g⟫_ℂ * ⟪expVec g, wt⟫_ℂ := by
        rw [annihilOp_expVec f g, inner_smul_left]
      rw [hAeg_eq, inner_sub_left, hcr, han, ← sub_mul]
      congr 1
      have hfg := sub_conj_eq_two_im_I ⟪f, g⟫_ℂ
      dsimp [b]; push_cast at hfg ⊢; linear_combination hfg
    have h_Aeg_wt_re : (⟪Aeg, wt⟫_ℂ).re =
        N₀ * Real.exp (-(t ^ 2 * a / 2)) *
          (t * a * Real.cos (2 * b * t) + 2 * b * Real.sin (2 * b * t)) := by
      rw [h_Aeg_wt, h_eg_wt, re_mul_ofReal_mul_exp_neg_I]
    have h_eg_wt_re : (⟪expVec g, wt⟫_ℂ).re =
        N₀ * Real.exp (-(t ^ 2 * a / 2)) * Real.cos (2 * b * t) := by
      rw [h_eg_wt, show -(((2 * b * t : ℝ) : ℂ) * Complex.I) =
        ((-(2 * b * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_neg, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    have h_Aeg_eg_re : (⟪Aeg, expVec g⟫_ℂ).re = 0 := by
      let ceg : SymFock H := createOp f eg
      let aeg : SymFock H := annihilOp f eg
      have han_eg : aeg = ⟪f, g⟫_ℂ • expVec g := annihilOp_expVec f g
      have hcr0 : ⟪ceg, expVec g⟫_ℂ = ⟪f, g⟫_ℂ * (N₀ : ℂ) := by
        have hadj := (inner_annihilOp_eq_inner_createOp f eg eg).symm
        change ⟪(eg : SymFock H), ceg⟫_ℂ = ⟪aeg, (eg : SymFock H)⟫_ℂ at hadj
        rw [← inner_conj_symm ceg (expVec g),
          show ⟪expVec g, ceg⟫_ℂ = ⟪aeg, expVec g⟫_ℂ from hadj,
          han_eg, inner_smul_left, inner_expVec, inner_self_eq_ofReal_norm_sq,
          map_mul, Complex.conj_conj, ← Complex.ofReal_exp, Complex.conj_ofReal]
      have han0 : ⟪aeg, expVec g⟫_ℂ = conj ⟪f, g⟫_ℂ * (N₀ : ℂ) := by
        rw [han_eg, inner_smul_left, inner_expVec, inner_self_eq_ofReal_norm_sq,
          Complex.ofReal_exp]
      have hAeg_ceg : Aeg = ceg - aeg := antiFieldOp_apply f eg
      rw [hAeg_ceg, inner_sub_left, hcr0, han0, ← sub_mul, sub_conj_eq_two_im_I]
      simp
    have h_Aeg_norm : ‖Aeg‖ ^ 2 = N₀ * (a + 4 * b ^ 2) := by
      let z : ℂ := ⟪f, g⟫_ℂ
      let ceg : SymFock H := createOp f eg
      let aeg : SymFock H := annihilOp f eg
      have han_eg : aeg = z • expVec g := annihilOp_expVec f g
      have han_norm : ‖aeg‖ ^ 2 = ‖z‖ ^ 2 * N₀ := by
        rw [han_eg, norm_smul, mul_pow, heg_norm]
      have hcr_norm : ‖ceg‖ ^ 2 = ‖z‖ ^ 2 * N₀ + a * N₀ := by
        have h := norm_sq_createOp f eg
        change ‖ceg‖ ^ 2 = ‖aeg‖ ^ 2 + ‖f‖ ^ 2 * ‖(eg : SymFock H)‖ ^ 2 at h
        rw [h, han_norm, heg_norm]
      have hcr_an : ⟪ceg, aeg⟫_ℂ = z ^ 2 * (N₀ : ℂ) := by
        have h1 : ⟪ceg, expVec g⟫_ℂ = z * (N₀ : ℂ) := by
          have hadj := (inner_annihilOp_eq_inner_createOp f eg eg).symm
          change ⟪(eg : SymFock H), ceg⟫_ℂ = ⟪aeg, (eg : SymFock H)⟫_ℂ at hadj
          rw [← inner_conj_symm ceg (expVec g),
            show ⟪expVec g, ceg⟫_ℂ = ⟪aeg, expVec g⟫_ℂ from hadj,
            han_eg, inner_smul_left, inner_expVec, inner_self_eq_ofReal_norm_sq,
            map_mul, Complex.conj_conj, ← Complex.ofReal_exp, Complex.conj_ofReal]
        rw [han_eg, inner_smul_right, h1]
        ring
      have hAeg_ceg : Aeg = ceg - aeg := antiFieldOp_apply f eg
      have hc : ((‖Aeg‖ ^ 2 : ℝ) : ℂ) = ((N₀ * (a + 4 * b ^ 2) : ℝ) : ℂ) := by
        rw [← inner_self_eq_ofReal_norm_sq, hAeg_ceg, inner_sub_left, inner_sub_right,
          inner_sub_right, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq,
          hcr_norm, han_norm, ← inner_conj_symm aeg ceg, hcr_an]
        have hz4 := two_norm_sq_sub_sq_sub_conj_sq z
        have hb_eq : z.im = b := rfl
        rw [hb_eq] at hz4
        push_cast at hz4 ⊢
        rw [map_mul, map_pow, Complex.conj_ofReal]
        linear_combination (N₀ : ℂ) * hz4
      exact Complex.ofReal_injective hc
    have h_exp : ‖wt - expVec g - t • Aeg‖ ^ 2 =
        ‖wt‖ ^ 2 + ‖expVec g‖ ^ 2 - 2 * (⟪expVec g, wt⟫_ℂ).re + t ^ 2 * ‖Aeg‖ ^ 2 -
          2 * t * ((⟪Aeg, wt⟫_ℂ).re - (⟪Aeg, expVec g⟫_ℂ).re) := by
      have hc : ((‖wt - expVec g - t • Aeg‖ ^ 2 : ℝ) : ℂ) =
          ⟪wt - expVec g - t • Aeg, wt - expVec g - t • Aeg⟫_ℂ :=
        (inner_self_eq_ofReal_norm_sq _).symm
      have hre := congrArg Complex.re hc
      rw [show t • Aeg = (t : ℂ) • Aeg from rfl] at hre
      simp only [Complex.ofReal_re, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq, mul_sub] at hre
      have h1 : (⟪wt, expVec g⟫_ℂ).re = (⟪expVec g, wt⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have h2 : (⟪wt, Aeg⟫_ℂ).re = (⟪Aeg, wt⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have h3 : (⟪expVec g, Aeg⟫_ℂ).re = (⟪Aeg, expVec g⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      rw [show (t : ℂ) • Aeg = t • Aeg from rfl, h1, h2, h3] at hre
      rw [hre]
      ring
    rw [h_exp, hwt_norm, heg_norm, h_eg_wt_re, h_Aeg_wt_re, h_Aeg_eg_re, h_Aeg_norm]
    dsimp [F]; ring
  let R : ℝ → ℝ := fun t ↦
    (a + 4 * b ^ 2) - Real.exp (-(t ^ 2 * a / 2)) *
      ((a + 4 * b ^ 2 - t ^ 2 * a ^ 2) * Real.cos (2 * b * t) -
        4 * a * b * t * Real.sin (2 * b * t))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (2 * t * R t) t := fun t ↦ by
    have hE : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 * a / 2)))
        (Real.exp (-(t ^ 2 * a / 2)) * -(t * a)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 * a / 2)) (-(t * a)) t := by
        have := ((hasDerivAt_pow 2 t).mul_const a).div_const 2 |>.neg
        convert this using 1; ring
      exact h1.exp
    have hC : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * b * s))
        (-Real.sin (2 * b * t) * (2 * b)) t := by
      convert ((hasDerivAt_id' t).const_mul (2 * b)).cos using 1; ring
    have hS : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * b * s)) (Real.cos (2 * b * t) * (2 * b)) t := by
      convert ((hasDerivAt_id' t).const_mul (2 * b)).sin using 1; ring
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 - 2 * Real.exp (-(s ^ 2 * a / 2)) * Real.cos (2 * b * s))
        (-(2 * (Real.exp (-(t ^ 2 * a / 2)) * -(t * a)) * Real.cos (2 * b * t) +
          2 * Real.exp (-(t ^ 2 * a / 2)) * (-Real.sin (2 * b * t) * (2 * b)))) t :=
      (((hE.const_mul 2).mul hC).const_sub 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (a + 4 * b ^ 2)) (2 * t * (a + 4 * b ^ 2)) t := by
      convert (hasDerivAt_pow 2 t).mul_const (a + 4 * b ^ 2) using 1; ring
    have hG : HasDerivAt (fun s : ℝ ↦ s * a * Real.cos (2 * b * s) + 2 * b * Real.sin (2 * b * s))
        (((1 * a) * Real.cos (2 * b * t) + t * a * (-Real.sin (2 * b * t) * (2 * b))) +
          2 * b * (Real.cos (2 * b * t) * (2 * b))) t :=
      (((hasDerivAt_id' t).mul_const a).mul hC).add (hS.const_mul (2 * b))
    have h3 : HasDerivAt (fun s : ℝ ↦
        2 * s * Real.exp (-(s ^ 2 * a / 2)) *
          (s * a * Real.cos (2 * b * s) + 2 * b * Real.sin (2 * b * s)))
        ((2 * Real.exp (-(t ^ 2 * a / 2)) +
            2 * t * (Real.exp (-(t ^ 2 * a / 2)) * -(t * a))) *
            (t * a * Real.cos (2 * b * t) + 2 * b * Real.sin (2 * b * t)) +
          2 * t * Real.exp (-(t ^ 2 * a / 2)) *
            (((1 * a) * Real.cos (2 * b * t) + t * a * (-Real.sin (2 * b * t) * (2 * b))) +
              2 * b * (Real.cos (2 * b * t) * (2 * b)))) t := by
      convert (((hasDerivAt_id' t).const_mul 2).mul hE).mul hG using 1
      dsimp [Pi.mul_def]; ring
    convert (h1.add h2).sub h3 using 1
    dsimp [R]; ring
  have hR_cont : Continuous R := by dsimp [R]; fun_prop
  have hR_zero : R 0 = 0 := by dsimp [R]; simp
  have htend_R : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa [hR_zero] using (hR_cont.continuousAt (x := 0)).tendsto
  obtain ⟨δ, hδ, hR_bd⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp htend_R (ε ^ 2 / (2 * N₀)) (by positivity))
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hF0 : F 0 = 0 := by dsimp [F]; simp
  have hderiv_bd : ∀ s ∈ Set.uIcc 0 t, ‖2 * s * R s‖ ≤ 2 * |t| * (ε ^ 2 / (2 * N₀)) := fun s hs ↦ by
    have hs_abs : |s| ≤ |t| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [Set.uIcc_of_le ht0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg ht0]; exact hs.2
      · rw [Set.uIcc_of_ge ht0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
    have hs_ball : dist s 0 < δ := by rw [Real.dist_eq, sub_zero]; exact hs_abs.trans_lt ht
    have hRs : |R s| ≤ ε ^ 2 / (2 * N₀) := by
      simpa [Real.dist_eq] using (hR_bd hs_ball).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs_abs zero_le_two) hRs (abs_nonneg _)
      (by positivity)
  have hF_bd : ‖F t - F 0‖ ≤ (2 * |t| * (ε ^ 2 / (2 * N₀))) * ‖t - 0‖ :=
    (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hF_deriv s).hasDerivWithinAt) hderiv_bd
      (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  rw [hF0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hF_bd
  have hsq : ‖weylOp ((t : ℂ) • f) (expVec g) - expVec g - t • Aeg‖ ^ 2 ≤ (ε * ‖t‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, Real.norm_eq_abs]
    calc
      N₀ * F t ≤ N₀ * |F t| := mul_le_mul_of_nonneg_left (le_abs_self _) hN₀_pos.le
      _ ≤ N₀ * ((2 * |t| * (ε ^ 2 / (2 * N₀))) * |t|) := mul_le_mul_of_nonneg_left hF_bd hN₀_pos.le
      _ = ε ^ 2 * |t| ^ 2 := by field_simp [hN₀_pos.ne']
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg t))).mp hsq

private theorem hasDerivAt_weylOp_expCombo_zero (f : H) (c : H →₀ ℂ) :
    HasDerivAt (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (expCombo c))
      (antiFieldOp f (expComboDom c)) 0 := by
  have hfun : (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (expCombo c)) =
      fun t : ℝ ↦ ∑ g ∈ c.support, c g • weylOp ((t : ℂ) • f) (expVec g) := by
    funext t; rw [expCombo_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ map_smul _ _ _
  have hder : antiFieldOp f (expComboDom c) =
      ∑ g ∈ c.support, c g • antiFieldOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ := by
    let v : (antiFieldOp f).domain := expComboDom c
    have hv : v = ∑ g ∈ c.support,
        c g • (⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ : (antiFieldOp f).domain) :=
      Subtype.ext (congrArg Subtype.val (expComboDom_eq_sum c))
    change (antiFieldOp f).toFun v = _
    rw [hv, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ map_smul (antiFieldOp f).toFun _ _
  rw [hfun, hder]
  convert HasDerivAt.sum fun g _ ↦ (hasDerivAt_weylOp_expVec_zero f g).const_smul (c g)
  simp

private theorem hasDerivAt_weylOp_expCombo (f : H) (c : H →₀ ℂ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (expCombo c))
      (weylOp ((t₀ : ℂ) • f) (antiFieldOp f (expComboDom c))) t₀ := by
  have hshift : (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (expCombo c)) =
      fun t : ℝ ↦ (weylOp ((t₀ : ℂ) • f)).toContinuousLinearEquiv.toContinuousLinearMap
        (weylOp (((t - t₀ : ℝ) : ℂ) • f) (expCombo c)) := by
    funext t
    have him : (⟪(t₀ : ℂ) • f, ((t - t₀ : ℝ) : ℂ) • f⟫_ℂ).im = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_ofReal_norm_sq]
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
    change weylOp ((t : ℂ) • f) (expCombo c) =
      weylOp ((t₀ : ℂ) • f) (weylOp (((t - t₀ : ℝ) : ℂ) • f) (expCombo c))
    rw [weylOp_comp_apply, him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
  have hsub : HasDerivAt (fun t : ℝ ↦ weylOp (((t - t₀ : ℝ) : ℂ) • f) (expCombo c))
      (antiFieldOp f (expComboDom c)) t₀ := by
    convert (hasDerivAt_weylOp_expCombo_zero f c).scomp_of_eq (x := t₀)
      ((hasDerivAt_id' t₀).sub_const t₀) (sub_self t₀).symm using 1
    · rfl
    · simp
  rw [hshift]
  exact (((weylOp ((t₀ : ℂ) • f)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt).comp_hasDerivAt t₀ hsub

private theorem norm_weylOp_sub_id_expCombo_le (f : H) (c : H →₀ ℂ) :
    ‖weylOp f (expCombo c) - expCombo c‖ ≤ ‖antiFieldOp f (expComboDom c)‖ := by
  have h0 : weylOp (((0 : ℝ) : ℂ) • f) (expCombo c) = expCombo c := by simp
  have h1 : weylOp (((1 : ℝ) : ℂ) • f) (expCombo c) = weylOp f (expCombo c) := by simp
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖weylOp ((t : ℂ) • f) (antiFieldOp f (expComboDom c))‖ ≤
        ‖antiFieldOp f (expComboDom c)‖ := fun t _ ↦ by
    rw [(weylOp ((t : ℂ) • f)).norm_map]
  have hmvt := convex_Icc (0 : ℝ) 1 |>.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_weylOp_expCombo f c t).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [h0, h1] using hmvt

/-- Quantitative Weyl difference bound on $\mathcal{D}(N^{1/2})$:
`‖weylOp f Ψ - Ψ‖ ≤ ‖antiFieldOp f Ψ‖`. -/
theorem norm_weylOp_sub_id_le (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖weylOp f (Ψ : SymFock H) - (Ψ : SymFock H)‖ ≤ ‖antiFieldOp f Ψ‖ := by
  have hexists : ∀ n : ℕ, ∃ c : H →₀ ℂ,
      ‖shiftSqrtMap (Ψ - expComboDom c)‖ < (1 : ℝ) / ((n : ℝ) + 1) :=
    fun n ↦ exists_expCombo_approx_shiftSqrt Ψ (by positivity)
  choose c hc using hexists
  have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_shift : Tendsto (fun n : ℕ ↦ ‖shiftSqrtMap (Ψ - expComboDom (c n))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hc n).le) htend0
  have htend_val : Tendsto (fun n : ℕ ↦ expCombo (c n)) atTop (𝓝 (Ψ : SymFock H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend_shift
    rw [norm_sub_rev]
    exact norm_le_norm_numberOpShiftSqrt (Ψ - expComboDom (c n))
  have htend_lhs : Tendsto (fun n : ℕ ↦ ‖weylOp f (expCombo (c n)) - expCombo (c n)‖)
      atTop (𝓝 ‖weylOp f (Ψ : SymFock H) - (Ψ : SymFock H)‖) :=
    (((weylOp f).continuous.continuousAt.tendsto.comp htend_val).sub htend_val).norm
  have htend_rhs : Tendsto (fun n : ℕ ↦ ‖antiFieldOp f (expComboDom (c n))‖)
      atTop (𝓝 ‖antiFieldOp f Ψ‖) := by
    refine Tendsto.norm ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using htend_shift.const_mul (2 * ‖f‖))
    rw [norm_sub_rev,
      show antiFieldOp f Ψ - antiFieldOp f (expComboDom (c n)) =
        antiFieldOp f (Ψ - expComboDom (c n)) from ((antiFieldOp f).map_sub _ _).symm]
    exact norm_antiFieldOp_le f (Ψ - expComboDom (c n))
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Eventually.of_forall fun n ↦ norm_weylOp_sub_id_expCombo_le f (c n))

/-- Dressing-estimate Weyl difference bound on $\mathcal{D}(N^{1/2})$:
`‖weylOp f Ψ - Ψ‖ ≤ 2 * ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖`. -/
theorem norm_weylOp_sub_id_le_shiftSqrt (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖weylOp f (Ψ : SymFock H) - (Ψ : SymFock H)‖ ≤
      2 * ‖f‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ :=
  (norm_weylOp_sub_id_le f Ψ).trans (norm_antiFieldOp_le f Ψ)

/-- Strong differentiability at `t = 0` of `t ↦ weylOp ((t : ℂ) • f) Ψ` for every
`Ψ ∈ numberOpSqrt.domain`, with derivative `antiFieldOp f Ψ`. -/
theorem hasDerivAt_weylOp_line_zero (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    HasDerivAt (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (Ψ : SymFock H)) (antiFieldOp f Ψ) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, Complex.ofReal_zero, zero_smul, weylOp_zero]
  change (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (Ψ : SymFock H) - (Ψ : SymFock H) -
    t • antiFieldOp f Ψ) =o[𝓝 0] id
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨c, hc⟩ := exists_expCombo_approx_shiftSqrt Ψ
    (by positivity : 0 < ε / (8 * (‖f‖ + 1)))
  let Φ : (numberOpSqrt (H := H)).domain := Ψ - expComboDom c
  have hΦ_val : (Φ : SymFock H) = (Ψ : SymFock H) - expCombo c := rfl
  have h1 : ∀ t : ℝ, ‖weylOp ((t : ℂ) • f) (Φ : SymFock H) - (Φ : SymFock H)‖ ≤
      2 * |t| * ‖f‖ * ‖shiftSqrtMap Φ‖ := fun t ↦ by
    have hb := norm_weylOp_sub_id_le_shiftSqrt ((t : ℂ) • f) Φ
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at hb
    simpa [shiftSqrtMap_apply, mul_assoc] using hb
  have h2 : ∀ t : ℝ, ‖t • (antiFieldOp f Ψ - antiFieldOp f (expComboDom c))‖ ≤
      2 * |t| * ‖f‖ * ‖shiftSqrtMap Φ‖ := fun t ↦ by
    rw [norm_smul, Real.norm_eq_abs,
      show antiFieldOp f Ψ - antiFieldOp f (expComboDom c) =
        antiFieldOp f Φ from ((antiFieldOp f).map_sub _ _).symm]
    have hb := norm_antiFieldOp_le f Φ
    have hmul := mul_le_mul_of_nonneg_left hb (abs_nonneg t)
    simpa [shiftSqrtMap_apply, mul_assoc, mul_left_comm] using hmul
  have h0_c := (Asymptotics.isLittleO_iff.mp
    (hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_weylOp_expCombo_zero f c)))
    (c := ε / 2) (by positivity)
  filter_upwards [h0_c] with t ht
  simp only [zero_add, Complex.ofReal_zero, zero_smul, weylOp_zero] at ht
  have hsplit : weylOp ((t : ℂ) • f) (Ψ : SymFock H) - (Ψ : SymFock H) - t • antiFieldOp f Ψ =
      (weylOp ((t : ℂ) • f) (Φ : SymFock H) - (Φ : SymFock H)) +
      (weylOp ((t : ℂ) • f) (expCombo c) - expCombo c - t • antiFieldOp f (expComboDom c)) -
      t • (antiFieldOp f Ψ - antiFieldOp f (expComboDom c)) := by
    rw [hΦ_val, map_sub, smul_sub]; abel
  have htail : 4 * |t| * ‖f‖ * ‖shiftSqrtMap Φ‖ ≤ (ε / 2) * ‖t‖ := by
    rw [Real.norm_eq_abs]
    have hpos : 0 < ‖f‖ + 1 := by positivity
    have h1_bd : 4 * |t| * ‖f‖ * ‖shiftSqrtMap Φ‖ ≤
        4 * |t| * (‖f‖ + 1) * (ε / (8 * (‖f‖ + 1))) := by
      gcongr
      · linarith
    calc
      4 * |t| * ‖f‖ * ‖shiftSqrtMap Φ‖
        ≤ 4 * |t| * (‖f‖ + 1) * (ε / (8 * (‖f‖ + 1))) := h1_bd
      _ = (ε / 2) * |t| := by field_simp [hpos.ne']; ring
  rw [hsplit]
  calc
    ‖(weylOp ((t : ℂ) • f) (Φ : SymFock H) - (Φ : SymFock H)) +
      (weylOp ((t : ℂ) • f) (expCombo c) - expCombo c - t • antiFieldOp f (expComboDom c)) -
      t • (antiFieldOp f Ψ - antiFieldOp f (expComboDom c))‖
      ≤ ‖(weylOp ((t : ℂ) • f) (Φ : SymFock H) - (Φ : SymFock H)) +
        (weylOp ((t : ℂ) • f) (expCombo c) - expCombo c - t • antiFieldOp f (expComboDom c))‖ +
        ‖t • (antiFieldOp f Ψ - antiFieldOp f (expComboDom c))‖ := norm_sub_le _ _
    _ ≤ ‖weylOp ((t : ℂ) • f) (Φ : SymFock H) - (Φ : SymFock H)‖ +
        ‖weylOp ((t : ℂ) • f) (expCombo c) - expCombo c - t • antiFieldOp f (expComboDom c)‖ +
        ‖t • (antiFieldOp f Ψ - antiFieldOp f (expComboDom c))‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 2 * |t| * ‖f‖ * ‖shiftSqrtMap Φ‖ + (ε / 2) * ‖t‖ +
        2 * |t| * ‖f‖ * ‖shiftSqrtMap Φ‖ :=
      add_le_add (add_le_add (h1 t) ht) (h2 t)
    _ = 4 * |t| * ‖f‖ * ‖shiftSqrtMap Φ‖ + (ε / 2) * ‖t‖ := by ring
    _ ≤ (ε / 2) * ‖t‖ + (ε / 2) * ‖t‖ := add_le_add htail le_rfl
    _ = ε * ‖t‖ := by ring

/-- **Stone generator differentiability of the Weyl unitary group** on $\mathcal{D}(N^{1/2})$:
for every `Ψ ∈ numberOpSqrt.domain` and `t₀ : ℝ`,
`HasDerivAt (fun t ↦ weylOp ((t : ℂ) • f) Ψ) (weylOp ((t₀ : ℂ) • f) (antiFieldOp f Ψ)) t₀`. -/
theorem hasDerivAt_weylOp_line (f : H) (Ψ : (numberOpSqrt (H := H)).domain) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (Ψ : SymFock H))
      (weylOp ((t₀ : ℂ) • f) (antiFieldOp f Ψ)) t₀ := by
  have hshift : (fun t : ℝ ↦ weylOp ((t : ℂ) • f) (Ψ : SymFock H)) =
      fun t : ℝ ↦ (weylOp ((t₀ : ℂ) • f)).toContinuousLinearEquiv.toContinuousLinearMap
        (weylOp (((t - t₀ : ℝ) : ℂ) • f) (Ψ : SymFock H)) := by
    funext t
    have him : (⟪(t₀ : ℂ) • f, ((t - t₀ : ℝ) : ℂ) • f⟫_ℂ).im = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_ofReal_norm_sq]
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
    change weylOp ((t : ℂ) • f) (Ψ : SymFock H) =
      weylOp ((t₀ : ℂ) • f) (weylOp (((t - t₀ : ℝ) : ℂ) • f) (Ψ : SymFock H))
    rw [weylOp_comp_apply, him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
  have hsub : HasDerivAt (fun t : ℝ ↦ weylOp (((t - t₀ : ℝ) : ℂ) • f) (Ψ : SymFock H))
      (antiFieldOp f Ψ) t₀ := by
    convert (hasDerivAt_weylOp_line_zero f Ψ).scomp_of_eq (x := t₀)
      ((hasDerivAt_id' t₀).sub_const t₀) (sub_self t₀).symm using 1
    · rfl
    · simp
  rw [hshift]
  exact (((weylOp ((t₀ : ℂ) • f)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt).comp_hasDerivAt t₀ hsub

/-- Strong differentiability along a differentiable one-particle trajectory `γ : ℝ → H` on
$\mathcal{D}(N^{1/2})$:
`(d/dt)|_{t=t₀} W(γ(t)) Ψ = W(γ(t₀)) (antiFieldOp (γ'(t₀)) Ψ) + i Im ⟪γ(t₀), γ'(t₀)⟫ W(γ(t₀)) Ψ`. -/
theorem hasDerivAt_weylOp_comp {γ : ℝ → H} {γ' : H} {t₀ : ℝ} (hγ : HasDerivAt γ γ' t₀)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    HasDerivAt (fun t : ℝ ↦ weylOp (γ t) (Ψ : SymFock H))
      (weylOp (γ t₀) (antiFieldOp γ' Ψ) +
        (Complex.I * ((⟪γ t₀, γ'⟫_ℂ).im : ℂ)) • weylOp (γ t₀) (Ψ : SymFock H)) t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  let Δ : ℝ → H := fun h ↦ γ (t₀ + h) - γ t₀
  let r : ℝ → H := fun h ↦ Δ h - (h : ℝ) • γ'
  have hr_o : r =o[𝓝 0] fun h : ℝ ↦ h := by
    have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp hγ
    simpa only [Δ, r] using h0
  have h0_line : (fun h : ℝ ↦ weylOp ((h : ℂ) • γ') (Ψ : SymFock H) - (Ψ : SymFock H) -
      h • antiFieldOp γ' Ψ) =o[𝓝 0] fun h : ℝ ↦ h := by
    simpa using hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_weylOp_line_zero γ' Ψ)
  have hrem_o : (fun h : ℝ ↦ weylOp (r h) (Ψ : SymFock H) - (Ψ : SymFock H)) =o[𝓝 0]
      fun h : ℝ ↦ h := by
    rw [Asymptotics.isLittleO_iff] at hr_o ⊢
    intro ε hε
    let S := ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ + 1
    have hS : 0 < S := by positivity
    filter_upwards [hr_o (c := ε / (2 * S)) (by positivity)] with h hh
    have hb := norm_weylOp_sub_id_le_shiftSqrt (r h) Ψ
    calc
      ‖weylOp (r h) (Ψ : SymFock H) - (Ψ : SymFock H)‖
        ≤ 2 * ‖r h‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := hb
      _ ≤ 2 * ‖r h‖ * S := by gcongr; dsimp [S]; linarith
      _ ≤ 2 * ((ε / (2 * S)) * ‖h‖) * S := by gcongr
      _ = ε * ‖h‖ := by field_simp [hS.ne']
  have hphase_deriv : HasDerivAt (fun h : ℝ ↦
      Complex.exp (Complex.I * ((⟪γ t₀, Δ h⟫_ℂ).im : ℂ) +
        Complex.I * ((⟪(h : ℝ) • γ', r h⟫_ℂ).im : ℂ)))
      (Complex.I * ((⟪γ t₀, γ'⟫_ℂ).im : ℂ)) 0 := by
    have him1 : HasDerivAt (fun h : ℝ ↦ (⟪γ t₀, Δ h⟫_ℂ).im) (⟪γ t₀, γ'⟫_ℂ).im 0 := by
      have hΔ : HasDerivAt Δ γ' 0 := by
        convert (hγ.scomp_of_eq (x := 0) ((hasDerivAt_id' 0).const_add t₀)
          (add_zero t₀).symm).sub_const (γ t₀) using 1
        · rfl
        · simp
      have hclm : HasDerivAt (fun h : ℝ ↦ ⟪γ t₀, Δ h⟫_ℂ) ⟪γ t₀, γ'⟫_ℂ 0 :=
        ((innerSL ℂ (γ t₀)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hΔ
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hclm
    have him2 : HasDerivAt (fun h : ℝ ↦ (⟪(h : ℝ) • γ', r h⟫_ℂ).im) 0 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, zero_smul, inner_zero_left, Complex.zero_im, smul_zero, sub_zero]
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have hr0 : Tendsto r (𝓝 0) (𝓝 0) := hr_o.tendsto_zero_of_tendsto tendsto_id
      obtain ⟨δ, hδ, hr_bd⟩ := Metric.eventually_nhds_iff.mp
        (Metric.tendsto_nhds.mp hr0 (ε / (‖γ'‖ + 1)) (by positivity))
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with h hh
      have hr_norm : ‖r h‖ < ε / (‖γ'‖ + 1) := by simpa [Real.dist_eq] using hr_bd hh
      have hcs : ‖(⟪(h : ℝ) • γ', r h⟫_ℂ).im‖ ≤ ‖(h : ℝ) • γ'‖ * ‖r h‖ :=
        (Real.norm_eq_abs _).trans_le ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))
      rw [norm_smul, Real.norm_eq_abs] at hcs
      have hpos : 0 < ‖γ'‖ + 1 := by positivity
      calc
        ‖(⟪(h : ℝ) • γ', r h⟫_ℂ).im‖ ≤ |h| * ‖γ'‖ * ‖r h‖ := hcs
        _ ≤ |h| * (‖γ'‖ + 1) * (ε / (‖γ'‖ + 1)) := by gcongr; linarith
        _ = ε * ‖h‖ := by rw [Real.norm_eq_abs]; field_simp [hpos.ne']
    have hsum : HasDerivAt (fun h : ℝ ↦ Complex.I * ((⟪γ t₀, Δ h⟫_ℂ).im : ℂ) +
        Complex.I * ((⟪(h : ℝ) • γ', r h⟫_ℂ).im : ℂ))
        (Complex.I * ((⟪γ t₀, γ'⟫_ℂ).im : ℂ)) 0 := by
      have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 him1).const_mul Complex.I)
      have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 him2).const_mul Complex.I)
      convert h1.add h2 using 1
      · funext h; simp
      · simp
    simpa [Δ, r] using hsum.cexp
  have hW_eq : ∀ h : ℝ, weylOp (γ (t₀ + h)) (Ψ : SymFock H) =
      Complex.exp (Complex.I * ((⟪γ t₀, Δ h⟫_ℂ).im : ℂ) +
        Complex.I * ((⟪(h : ℝ) • γ', r h⟫_ℂ).im : ℂ)) •
        weylOp (γ t₀) (weylOp ((h : ℂ) • γ') (weylOp (r h) (Ψ : SymFock H))) := fun h ↦ by
    have hW1 : weylOp ((h : ℝ) • γ') (weylOp (r h) (Ψ : SymFock H)) =
        Complex.exp (-Complex.I * ((⟪(h : ℝ) • γ', r h⟫_ℂ).im : ℂ)) •
          weylOp ((h : ℝ) • γ' + r h) (Ψ : SymFock H) :=
      weylOp_comp_apply _ _ _
    have hW2 : weylOp (γ t₀) (weylOp ((h : ℝ) • γ' + r h) (Ψ : SymFock H)) =
        Complex.exp (-Complex.I * ((⟪γ t₀, Δ h⟫_ℂ).im : ℂ)) •
          weylOp (γ (t₀ + h)) (Ψ : SymFock H) := by
      have hΔ_eq : (h : ℝ) • γ' + r h = Δ h := by dsimp [r]; abel
      rw [hΔ_eq, weylOp_comp_apply, show γ t₀ + Δ h = γ (t₀ + h) from by dsimp [Δ]; abel]
    rw [show (h : ℂ) • γ' = (h : ℝ) • γ' from rfl, hW1, map_smul, hW2, smul_smul, smul_smul,
      ← Complex.exp_add, ← Complex.exp_add]
    have hzero : Complex.I * ((⟪γ t₀, Δ h⟫_ℂ).im : ℂ) +
        Complex.I * ((⟪(h : ℝ) • γ', r h⟫_ℂ).im : ℂ) +
        -Complex.I * ((⟪(h : ℝ) • γ', r h⟫_ℂ).im : ℂ) +
        -Complex.I * ((⟪γ t₀, Δ h⟫_ℂ).im : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero, one_smul]
  have hprod_o : (fun h : ℝ ↦ weylOp ((h : ℂ) • γ') (weylOp (r h) (Ψ : SymFock H)) -
      (Ψ : SymFock H) - h • antiFieldOp γ' Ψ) =o[𝓝 0] fun h : ℝ ↦ h := by
    have hdiff_r : (fun h : ℝ ↦
        weylOp ((h : ℂ) • γ') (weylOp (r h) (Ψ : SymFock H) - (Ψ : SymFock H))) =o[𝓝 0]
        fun h : ℝ ↦ h := by
      rw [Asymptotics.isLittleO_iff] at hrem_o ⊢
      intro ε hε
      filter_upwards [hrem_o (c := ε) hε] with h hh
      rw [(weylOp ((h : ℂ) • γ')).norm_map]
      exact hh
    have heq : (fun h : ℝ ↦ weylOp ((h : ℂ) • γ') (weylOp (r h) (Ψ : SymFock H)) -
        (Ψ : SymFock H) - h • antiFieldOp γ' Ψ) =
        fun h : ℝ ↦ weylOp ((h : ℂ) • γ') (weylOp (r h) (Ψ : SymFock H) - (Ψ : SymFock H)) +
          (weylOp ((h : ℂ) • γ') (Ψ : SymFock H) - (Ψ : SymFock H) - h • antiFieldOp γ' Ψ) := by
      funext h; rw [map_sub]; abel
    rw [heq]
    exact hdiff_r.add h0_line
  have hinner_deriv : HasDerivAt
      (fun h : ℝ ↦ weylOp (γ t₀) (weylOp ((h : ℂ) • γ') (weylOp (r h) (Ψ : SymFock H))))
      (weylOp (γ t₀) (antiFieldOp γ' Ψ)) 0 := by
    have h0' : HasDerivAt (fun h : ℝ ↦ weylOp ((h : ℂ) • γ') (weylOp (r h) (Ψ : SymFock H)))
        (antiFieldOp γ' Ψ) 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hr0_eq : weylOp (r 0) (Ψ : SymFock H) = (Ψ : SymFock H) := by simp [r, Δ]
      simpa only [zero_add, Complex.ofReal_zero, zero_smul, weylOp_zero,
        LinearIsometryEquiv.coe_refl, _root_.id, hr0_eq] using hprod_o
    exact (((weylOp (γ t₀)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ).hasFDerivAt).comp_hasDerivAt 0 h0'
  have hfull := hphase_deriv.smul hinner_deriv
  have hfull' : HasDerivAt (fun h : ℝ ↦ weylOp (γ (t₀ + h)) (Ψ : SymFock H))
      (weylOp (γ t₀) (antiFieldOp γ' Ψ) +
        (Complex.I * ((⟪γ t₀, γ'⟫_ℂ).im : ℂ)) • weylOp (γ t₀) (Ψ : SymFock H)) 0 := by
    convert hfull.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ by
      simp only [Δ, r]; exact hW_eq h) using 1
    simp only [Δ, r, add_zero, sub_self, zero_smul, Complex.ofReal_zero, inner_zero_right,
      Complex.zero_im, mul_zero, weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq,
      Complex.exp_zero, one_smul]
  simpa only [zero_add, add_zero] using hasDerivAt_iff_isLittleO_nhds_zero.mp hfull'

end Complete

/-! ### 3. Non-Vacuity and Non-Commutativity Witnesses on `H = ℂ` -/

/-- `SymFock ℂ` is nontrivial. -/
theorem nontrivial_symFock_complex : Nontrivial (SymFock ℂ) :=
  ⟨⟨vacuum, 0, vacuum_ne_zero⟩⟩

/-- On `H = ℂ`, the displaced coherent state `coherentState (1 : ℂ)` differs from `vacuum`. -/
theorem coherentState_one_ne_vacuum : coherentState (1 : ℂ) ≠ vacuum := by
  intro h
  have h0 := congrArg (fun Ψ : SymFock ℂ ↦ Ψ 0) h
  rw [coherentState_def, FunLike.coe_smul, Pi.smul_apply, expVec_apply, Nat.factorial_zero,
    Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul, symPow_zero_eq_const 1 0,
    vacuum_zero] at h0
  have hnorm := congrArg norm h0
  rw [norm_smul, norm_symPow, pow_zero, mul_one, norm_one, one_pow, Complex.ofReal_one,
    show -(1 : ℂ) / 2 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
    at hnorm
  have hlt : Real.exp (-(1 / 2 : ℝ)) < Real.exp 0 := Real.exp_strictMono (by norm_num)
  rw [Real.exp_zero] at hlt; linarith

/-- Non-commutativity witness for Weyl unitaries on `H = ℂ`: `W(1) W(i) ≠ W(i) W(1)`. -/
theorem weylOp_one_weylOp_I_ne_weylOp_I_weylOp_one :
    weylOp (1 : ℂ) (weylOp Complex.I vacuum) ≠ weylOp Complex.I (weylOp (1 : ℂ) vacuum) := by
  intro heq
  rw [weylOp_comp_apply, weylOp_comp_apply, add_comm Complex.I 1] at heq
  have him1 : (⟪(1 : ℂ), Complex.I⟫_ℂ).im = 1 := by simp
  have him2 : (⟪Complex.I, (1 : ℂ)⟫_ℂ).im = -1 := by simp
  rw [him1, him2] at heq
  have hnorm : weylOp ((1 : ℂ) + Complex.I) (vacuum : SymFock ℂ) ≠ 0 := by
    intro h0
    have hn := (weylOp ((1 : ℂ) + Complex.I)).norm_map (vacuum : SymFock ℂ)
    rw [h0, norm_zero, norm_vacuum] at hn; exact one_ne_zero hn.symm
  have hsc := smul_left_injective ℂ hnorm heq
  have him_eq := congrArg Complex.im hsc
  simp only [show (-Complex.I * ((1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    show (-Complex.I * ((-1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_im, Complex.I_re,
    Real.sin_neg, mul_one, mul_zero, add_zero] at him_eq
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith

end WeylUnitary

end SymmetricFock

end
