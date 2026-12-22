module

public import PaperLib.NumberTheory.ModularForms.MockModular
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Maass Raising and Lowering Operators

This module develops the differential and automorphic calculus of the Maass raising operator
$R_{\tau, k} = 2i\,\partial_\tau + k / v$, its $(4\pi)^{-1}$-normalized counterpart
$\widetilde{R}_{\tau, k}$ and weight-shifting iterates $\widetilde{R}^r_{\tau, k}$, and the Maass
lowering operator $L_\tau = -2i v^2\,\partial_{\bar\tau}$ on the Poincaré upper half-plane
$\mathbb{H}$, following.

## Main declarations

- `ModularForm.maassRaising`, `ModularForm.normMaassRaising`,
  `ModularForm.iterNormMaassRaising`, `ModularForm.maassLowering`: Maass raising, $(4\pi)^{-1}$
  normalized raising, weight-shifting iterated raising $\widetilde{R}^r_{\tau, k}$, and lowering
  operators on $\mathbb{H} \to \mathbb{C}$.
- `ModularForm.maassLowering_eq_zero_of_holomorphic`,
  `ModularForm.normMaassRaising_eq_of_holomorphic`,
  `ModularForm.iterNormMaassRaising_one_sub_of_holomorphic`: holomorphic Cauchy–Riemann vanishing,
  relation to the normalized derivative $D$, and the non-holomorphic Bol specialization
  $\widetilde{R}^r_{\tau, 1 - r} f = (-1)^r D^r f$.
- `ModularForm.maassRaising_mul`, `ModularForm.normMaassRaising_mul`,
  `ModularForm.iterNormMaassRaising_mul`, `ModularForm.maassLowering_mul`: first-order and iterated
  graded Leibniz rules.
- `ModularForm.neg_maassRaising_maassLowering`,
  `ModularForm.neg_maassLowering_maassRaising_sub`,
  `ModularForm.weightLaplacian_eq_neg_maassRaising_maassLowering`,
  `ModularForm.weightLaplacian_eq_neg_maassLowering_maassRaising_sub`,
  `ModularForm.maassLowering_maassRaising`,
  `ModularForm.maassLowering_iterNormMaassRaising_succ`: weight-$k$ hyperbolic Laplacian
  factorizations and lowering–raising commutation formulas.
- `ModularForm.iterNormMaassRaising_eq_sum_dUpperHalfPlane`,
  `ModularForm.maassRaising_slash`, `ModularForm.normMaassRaising_slash`,
  `ModularForm.iterNormMaassRaising_slash`, `ModularForm.maassLowering_slash`: explicit Wirtinger
  expansion and $\mathrm{GL}_2^+(\mathbb{R})$, $\mathrm{SL}_2(\mathbb{R})$, and
  $\mathrm{SL}_2(\mathbb{Z})$ slash equivariance.
- `ModularForm.maassRaising_im_zpow`, `ModularForm.maassLowering_im_zpow`,
  `ModularForm.maassLowering_im_at_I`, `ModularForm.maassRaising_coe_at_I`,
  `ModularForm.iterNormMaassRaising_two_coe_at_I`: explicit imaginary-part power laws and concrete
  evaluations at `UpperHalfPlane.I`.

## References

* Yingkun Li, *Algebraicity of higher Green functions at a CM point*, arXiv:2106.13653 (2021)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex Filter
open scoped ContDiff Derivative Manifold MatrixGroups ModularForm Topology UpperHalfPlane

namespace ModularForm

/-! ### 1. Real Fréchet Bridge, Smoothness Preservation, and Maass Operators on `ℍ` -/

private abbrev upperSet : Set ℂ := {w : ℂ | 0 < w.im}

private lemma upperSet_mem_nhds (τ : ℍ) : upperSet ∈ 𝓝 (τ : ℂ) :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos

private lemma coe_re_add_im_mul_I (τ : ℍ) : (τ.re : ℂ) + (τ.im : ℂ) * I = (τ : ℂ) :=
  Complex.re_add_im (τ : ℂ)

private lemma hasDerivAt_horiz (y t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (1 : ℂ) t := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * I)

private lemma hasDerivAt_vert (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) I t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)

private lemma deriv_xSlice_eq_fderiv {G : ℂ → ℂ} {τ : ℍ} (hG : DifferentiableAt ℝ G τ) :
    deriv (fun x : ℝ ↦ G ((x : ℂ) + (τ.im : ℂ) * I)) τ.re = fderiv ℝ G τ 1 := by
  have h1 : DifferentiableAt ℝ G ((τ.re : ℂ) + (τ.im : ℂ) * I) := by rwa [coe_re_add_im_mul_I]
  have hc := (h1.hasFDerivAt.comp τ.re (hasDerivAt_horiz τ.im τ.re).hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, coe_re_add_im_mul_I] using hc.deriv

private lemma deriv_ySlice_eq_fderiv {G : ℂ → ℂ} {τ : ℍ} (hG : DifferentiableAt ℝ G τ) :
    deriv (fun y : ℝ ↦ G ((τ.re : ℂ) + (y : ℂ) * I)) τ.im = fderiv ℝ G τ I := by
  have h1 : DifferentiableAt ℝ G ((τ.re : ℂ) + (τ.im : ℂ) * I) := by rwa [coe_re_add_im_mul_I]
  have hc := (h1.hasFDerivAt.comp τ.im (hasDerivAt_vert τ.re τ.im).hasFDerivAt).hasDerivAt
  simpa [Function.comp_def, coe_re_add_im_mul_I] using hc.deriv

private lemma differentiableAt_ofComplex_comp {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    DifferentiableAt ℝ (f ∘ UpperHalfPlane.ofComplex) τ :=
  (((isC1OnUpperHalfPlane_iff f).mp hf).contDiffAt (upperSet_mem_nhds τ)).differentiableAt
    one_ne_zero

private lemma dUpperHalfPlane_eq_fderiv {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dUpperHalfPlane f τ =
      (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ 1 -
        I * fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ I) := by
  have hd := differentiableAt_ofComplex_comp hf τ
  rw [dUpperHalfPlane_def, deriv_xSlice_eq_fderiv hd, deriv_ySlice_eq_fderiv hd]

private lemma dbarUpperHalfPlane_eq_fderiv {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dbarUpperHalfPlane f τ =
      (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ 1 +
        I * fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ I) := by
  have hd := differentiableAt_ofComplex_comp hf τ
  rw [dbarUpperHalfPlane_def, deriv_xSlice_eq_fderiv hd, deriv_ySlice_eq_fderiv hd]

private lemma fderiv_apply_eq_wirtinger {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ)
    (w : ℂ) :
    fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ w =
      dUpperHalfPlane f τ * w + dbarUpperHalfPlane f τ * star w := by
  set L := fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ
  have hL : L w = (w.re : ℂ) * L 1 + (w.im : ℂ) * L I := by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hL, dUpperHalfPlane_eq_fderiv hf τ, dbarUpperHalfPlane_eq_fderiv hf τ]
  conv_rhs => rw [← Complex.re_add_im w]
  simp only [star_add, star_mul', RCLike.star_def, conj_ofReal, conj_I]
  linear_combination (w.im : ℂ) * L I * I_sq

theorem IsC1OnUpperHalfPlane.add {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) : IsC1OnUpperHalfPlane (f + g) :=
  (isC1OnUpperHalfPlane_iff _).mpr (((isC1OnUpperHalfPlane_iff f).mp hf).add
    ((isC1OnUpperHalfPlane_iff g).mp hg))

theorem IsC1OnUpperHalfPlane.smul (c : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (c • f) :=
  (isC1OnUpperHalfPlane_iff _).mpr (contDiffOn_const.mul ((isC1OnUpperHalfPlane_iff f).mp hf))

theorem IsC1OnUpperHalfPlane.neg {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (-f) :=
  (isC1OnUpperHalfPlane_iff _).mpr (((isC1OnUpperHalfPlane_iff f).mp hf).neg)

theorem IsC1OnUpperHalfPlane.sub {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) : IsC1OnUpperHalfPlane (f - g) :=
  (isC1OnUpperHalfPlane_iff _).mpr (((isC1OnUpperHalfPlane_iff f).mp hf).sub
    ((isC1OnUpperHalfPlane_iff g).mp hg))

theorem IsC1OnUpperHalfPlane.mul {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) : IsC1OnUpperHalfPlane (f * g) :=
  (isC1OnUpperHalfPlane_iff _).mpr (((isC1OnUpperHalfPlane_iff f).mp hf).mul
    ((isC1OnUpperHalfPlane_iff g).mp hg))

/-- Product rule for `dUpperHalfPlane` on real `C¹` functions on `ℍ`. -/
theorem dUpperHalfPlane_mul {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    dUpperHalfPlane (f * g) τ = dUpperHalfPlane f τ * g τ + f τ * dUpperHalfPlane g τ := by
  have hm : HasFDerivAt ((f * g) ∘ UpperHalfPlane.ofComplex)
      ((f τ) • fderiv ℝ (g ∘ UpperHalfPlane.ofComplex) τ +
        (g τ) • fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ) τ := by
    simpa [Function.comp_def, Pi.mul_def] using
      (differentiableAt_ofComplex_comp hf τ).hasFDerivAt.mul
        (differentiableAt_ofComplex_comp hg τ).hasFDerivAt
  rw [dUpperHalfPlane_eq_fderiv (hf.mul hg) τ, dUpperHalfPlane_eq_fderiv hf τ,
    dUpperHalfPlane_eq_fderiv hg τ, hm.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Explicit `∂ / ∂τ` of integer powers of `Im τ`: `∂(y^n)/∂τ = -(i n / 2) y^(n - 1)`. -/
theorem dUpperHalfPlane_im_zpow (n : ℤ) (τ : ℍ) :
    dUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ n) τ =
      -(2 : ℂ)⁻¹ * I * (n : ℂ) * (τ.im : ℂ) ^ (n - 1) := by
  have hx : (fun x : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ n) ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (τ.im : ℂ) * I)) = fun _ : ℝ ↦ (τ.im : ℂ) ^ n := by
    ext x; simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((x : ℂ) + (τ.im : ℂ) * I).im by simp [τ.im_pos])]
  have hy_ev : (fun y : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ n) ∘ UpperHalfPlane.ofComplex)
      ((τ.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 τ.im] fun y : ℝ ↦ (y : ℂ) ^ n := by
    filter_upwards [isOpen_Ioi.mem_nhds τ.im_pos] with y hy
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((τ.re : ℂ) + (y : ℂ) * I).im by simp [show 0 < y from hy])]
  have hy_d : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ n) ((n : ℂ) * (τ.im : ℂ) ^ (n - 1)) τ.im := by
    simpa [Function.comp_def] using (((hasDerivAt_zpow n (τ.im : ℂ) (Or.inl
      (Complex.ofReal_ne_zero.mpr τ.im_ne_zero))).hasFDerivAt.restrictScalars ℝ).comp τ.im
      (Complex.ofRealCLM.hasDerivAt (x := τ.im)).hasFDerivAt).hasDerivAt
  rw [dUpperHalfPlane_def, hx, deriv_const, hy_ev.deriv_eq, hy_d.deriv]; ring

@[simp] theorem dUpperHalfPlane_im (τ : ℍ) :
    dUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ)) τ = -(2 : ℂ)⁻¹ * I := by
  simpa using dUpperHalfPlane_im_zpow 1 τ

theorem isSmoothOnUpperHalfPlane_const (c : ℂ) : IsSmoothOnUpperHalfPlane (fun _ ↦ c) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr contDiffOn_const

theorem isSmoothOnUpperHalfPlane_zero : IsSmoothOnUpperHalfPlane 0 :=
  isSmoothOnUpperHalfPlane_const 0

theorem IsSmoothOnUpperHalfPlane.add {f g : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (hg : IsSmoothOnUpperHalfPlane g) : IsSmoothOnUpperHalfPlane (f + g) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr (((isSmoothOnUpperHalfPlane_iff f).mp hf).add
    ((isSmoothOnUpperHalfPlane_iff g).mp hg))

theorem IsSmoothOnUpperHalfPlane.smul (c : ℂ) {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (c • f) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr
    (contDiffOn_const.mul ((isSmoothOnUpperHalfPlane_iff f).mp hf))

theorem IsSmoothOnUpperHalfPlane.neg {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (-f) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr (((isSmoothOnUpperHalfPlane_iff f).mp hf).neg)

theorem IsSmoothOnUpperHalfPlane.sub {f g : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (hg : IsSmoothOnUpperHalfPlane g) : IsSmoothOnUpperHalfPlane (f - g) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr (((isSmoothOnUpperHalfPlane_iff f).mp hf).sub
    ((isSmoothOnUpperHalfPlane_iff g).mp hg))

theorem IsSmoothOnUpperHalfPlane.mul {f g : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (hg : IsSmoothOnUpperHalfPlane g) : IsSmoothOnUpperHalfPlane (f * g) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr (((isSmoothOnUpperHalfPlane_iff f).mp hf).mul
    ((isSmoothOnUpperHalfPlane_iff g).mp hg))

theorem IsSmoothOnUpperHalfPlane.finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, IsSmoothOnUpperHalfPlane (F i)) :
    IsSmoothOnUpperHalfPlane (fun τ ↦ ∑ i ∈ s, F i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isSmoothOnUpperHalfPlane_zero
  | insert a t ha ih =>
    simpa [Finset.sum_insert ha, Pi.add_def] using
      (hF a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem isSmoothOnUpperHalfPlane_im_zpow (n : ℤ) :
    IsSmoothOnUpperHalfPlane (fun τ : ℍ ↦ (τ.im : ℂ) ^ n) := by
  rw [isSmoothOnUpperHalfPlane_iff]
  have him : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (w.im : ℂ)) upperSet :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn Complex.imCLM.contDiff.contDiffOn
  have hpow : ContDiffOn ℝ ∞ (fun w : ℂ ↦ (w.im : ℂ) ^ n) upperSet := by
    rcases n with m | m
    · simpa using him.pow m
    · refine ((him.pow (m + 1)).inv fun w hw ↦
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hw))).congr fun w _ ↦ ?_
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]; rfl
  exact hpow.congr fun w hw ↦ by
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem isC1OnUpperHalfPlane_im_zpow (n : ℤ) :
    IsC1OnUpperHalfPlane (fun τ : ℍ ↦ (τ.im : ℂ) ^ n) :=
  (isSmoothOnUpperHalfPlane_im_zpow n).isC1

private lemma contDiffOn_wirtinger_combo {k : WithTop ℕ∞} {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ (k + 1) (f ∘ UpperHalfPlane.ofComplex) upperSet) (c : ℂ) :
    ContDiffOn ℝ k
      (fun w : ℂ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) w 1 +
        c * fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) w I)) upperSet := by
  have hF := hf.fderiv_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet le_rfl
  exact (contDiffOn_const (c := (2 : ℂ)⁻¹)).mul
    ((hF.clm_apply contDiffOn_const).add ((contDiffOn_const (c := c)).mul
      (hF.clm_apply contDiffOn_const)))

private lemma contDiffOn_dUpperHalfPlane {k : WithTop ℕ∞} {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ (k + 1) (f ∘ UpperHalfPlane.ofComplex) upperSet) :
    ContDiffOn ℝ k (dUpperHalfPlane f ∘ UpperHalfPlane.ofComplex) upperSet := by
  have h1 : IsC1OnUpperHalfPlane f := (isC1OnUpperHalfPlane_iff f).mpr
    (hf.of_le (le_add_of_nonneg_left zero_le))
  exact (contDiffOn_wirtinger_combo hf (-I)).congr fun w hw ↦ by
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, sub_eq_add_neg,
      neg_mul] using dUpperHalfPlane_eq_fderiv h1 ⟨w, hw⟩

private lemma contDiffOn_dbarUpperHalfPlane {k : WithTop ℕ∞} {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ (k + 1) (f ∘ UpperHalfPlane.ofComplex) upperSet) :
    ContDiffOn ℝ k (dbarUpperHalfPlane f ∘ UpperHalfPlane.ofComplex) upperSet := by
  have h1 : IsC1OnUpperHalfPlane f := (isC1OnUpperHalfPlane_iff f).mpr
    (hf.of_le (le_add_of_nonneg_left zero_le))
  exact (contDiffOn_wirtinger_combo hf I).congr fun w hw ↦ by
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw] using
      dbarUpperHalfPlane_eq_fderiv h1 ⟨w, hw⟩

theorem IsC2OnUpperHalfPlane.isC1_dUpperHalfPlane {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (dUpperHalfPlane f) :=
  (isC1OnUpperHalfPlane_iff _).mpr (contDiffOn_dUpperHalfPlane ((isC2OnUpperHalfPlane_iff f).mp hf))

theorem IsC2OnUpperHalfPlane.isC1_dbarUpperHalfPlane {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (dbarUpperHalfPlane f) :=
  (isC1OnUpperHalfPlane_iff _).mpr
    (contDiffOn_dbarUpperHalfPlane ((isC2OnUpperHalfPlane_iff f).mp hf))

/-- `dUpperHalfPlane` preserves `IsSmoothOnUpperHalfPlane`. -/
theorem IsSmoothOnUpperHalfPlane.dUpperHalfPlane {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (ModularForm.dUpperHalfPlane f) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr
    (contDiffOn_dUpperHalfPlane (by simpa using (isSmoothOnUpperHalfPlane_iff f).mp hf))

/-- `dbarUpperHalfPlane` preserves `IsSmoothOnUpperHalfPlane`. -/
theorem IsSmoothOnUpperHalfPlane.dbarUpperHalfPlane {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (ModularForm.dbarUpperHalfPlane f) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr
    (contDiffOn_dbarUpperHalfPlane (by simpa using (isSmoothOnUpperHalfPlane_iff f).mp hf))

theorem IsSmoothOnUpperHalfPlane.iterate_dUpperHalfPlane {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (n : ℕ) :
    IsSmoothOnUpperHalfPlane (ModularForm.dUpperHalfPlane^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => simpa [Function.iterate_succ_apply'] using ih.dUpperHalfPlane

/-- The weight-`k` Maass raising operator `R_{τ, k} f (τ) = 2 i (∂_τ f)(τ) + (k / Im τ) f(τ)` on
`ℍ → ℂ` for `k : ℂ`. -/
def maassRaising (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  2 * I * dUpperHalfPlane f τ + k / (τ.im : ℂ) * f τ

/-- The `(4π)⁻¹`-normalized weight-`k` Maass raising operator
`R̃_{τ, k} f (τ) = (4π)⁻¹ R_{τ, k} f (τ)` on `ℍ → ℂ` for `k : ℂ`. -/
def normMaassRaising (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (4 * Real.pi : ℂ)⁻¹ * maassRaising k f τ

/-- The `r`-th iterated normalized Maass raising operator `R̃^r_{τ, k}`, shifting the weight by
`+2` at each step: `R̃^0_{τ, k} f = f` and
`R̃^(r + 1)_{τ, k} f = R̃_{τ, k + 2r} (R̃^r_{τ, k} f)`. -/
def iterNormMaassRaising (k : ℂ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | r + 1, f => normMaassRaising (k + 2 * (r : ℂ)) (iterNormMaassRaising k r f)

/-- The Maass lowering operator `L_τ f (τ) = -2 i (Im τ)^2 (∂_{τ̄} f)(τ)` on `ℍ → ℂ`. -/
def maassLowering (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  -2 * I * (τ.im : ℂ) ^ 2 * dbarUpperHalfPlane f τ

theorem maassRaising_def (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    maassRaising k f τ = 2 * I * dUpperHalfPlane f τ + k / (τ.im : ℂ) * f τ := by rfl

theorem normMaassRaising_def (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    normMaassRaising k f τ = (4 * Real.pi : ℂ)⁻¹ * maassRaising k f τ := by rfl

theorem maassLowering_def (f : ℍ → ℂ) (τ : ℍ) :
    maassLowering f τ = -2 * I * (τ.im : ℂ) ^ 2 * dbarUpperHalfPlane f τ := by rfl

/-- Equivalent `-(2πi)⁻¹` presentation of `normMaassRaising`:
`R̃_{τ, k} f (τ) = -(2πi)⁻¹ (∂_τ f (τ) + (k / (2 i Im τ)) f(τ))`. -/
theorem normMaassRaising_eq_neg_two_pi_I_inv (k : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    normMaassRaising k f τ =
      -(2 * Real.pi * I)⁻¹ * (dUpperHalfPlane f τ + k / (2 * I * (τ.im : ℂ)) * f τ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  have hinv : -(2 * Real.pi * I)⁻¹ = 2 * I * (4 * Real.pi : ℂ)⁻¹ := by
    field_simp [hpi, I_ne_zero]; norm_num [I_sq]
  rw [hinv, normMaassRaising_def, maassRaising_def]; field_simp [hpi, him, I_ne_zero]

@[simp, grind =] theorem iterNormMaassRaising_zero (k : ℂ) (f : ℍ → ℂ) :
    iterNormMaassRaising k 0 f = f := by rfl

@[simp, grind =] theorem iterNormMaassRaising_succ (k : ℂ) (r : ℕ) (f : ℍ → ℂ) :
    iterNormMaassRaising k (r + 1) f =
      normMaassRaising (k + 2 * (r : ℂ)) (iterNormMaassRaising k r f) := by rfl

theorem iterNormMaassRaising_one (k : ℂ) (f : ℍ → ℂ) :
    iterNormMaassRaising k 1 f = normMaassRaising k f := by simp

@[simp, grind =] theorem maassRaising_zero (k : ℂ) (τ : ℍ) : maassRaising k 0 τ = 0 := by
  simp [maassRaising_def]

@[simp] theorem maassRaising_const (k c : ℂ) (τ : ℍ) :
    maassRaising k (fun _ ↦ c) τ = k / (τ.im : ℂ) * c := by simp [maassRaising_def]

@[simp, grind =] theorem normMaassRaising_zero (k : ℂ) (τ : ℍ) : normMaassRaising k 0 τ = 0 := by
  simp [normMaassRaising_def]

@[simp] theorem normMaassRaising_const (k c : ℂ) (τ : ℍ) :
    normMaassRaising k (fun _ ↦ c) τ = (4 * Real.pi : ℂ)⁻¹ * (k / (τ.im : ℂ) * c) := by
  simp [normMaassRaising_def]

@[simp, grind =] theorem iterNormMaassRaising_zero_right (k : ℂ) (r : ℕ) (τ : ℍ) :
    iterNormMaassRaising k r 0 τ = 0 := by
  induction r generalizing τ with
  | zero => rfl
  | succ r ih => simp [iterNormMaassRaising_succ, funext ih]

@[simp] theorem maassLowering_const (c : ℂ) (τ : ℍ) : maassLowering (fun _ ↦ c) τ = 0 := by
  simp [maassLowering_def]

@[simp, grind =] theorem maassLowering_zero (τ : ℍ) : maassLowering 0 τ = 0 :=
  maassLowering_const 0 τ

theorem maassRaising_add (k : ℂ) {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    maassRaising k (f + g) τ = maassRaising k f τ + maassRaising k g τ := by
  rw [maassRaising_def, maassRaising_def, maassRaising_def, dUpperHalfPlane_add hf hg τ,
    Pi.add_apply]; ring

theorem maassRaising_smul (k c : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    maassRaising k (c • f) τ = c * maassRaising k f τ := by
  rw [maassRaising_def, maassRaising_def, dUpperHalfPlane_smul c hf τ, Pi.smul_apply, smul_eq_mul]
  ring

theorem maassRaising_neg (k : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    maassRaising k (-f) τ = -maassRaising k f τ := by
  simpa using maassRaising_smul k (-1 : ℂ) hf τ

theorem maassRaising_sub (k : ℂ) {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    maassRaising k (f - g) τ = maassRaising k f τ - maassRaising k g τ := by
  rw [sub_eq_add_neg, maassRaising_add k hf hg.neg τ, maassRaising_neg k hg τ, sub_eq_add_neg]

theorem normMaassRaising_add (k : ℂ) {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    normMaassRaising k (f + g) τ = normMaassRaising k f τ + normMaassRaising k g τ := by
  rw [normMaassRaising_def, normMaassRaising_def, normMaassRaising_def,
    maassRaising_add k hf hg τ, mul_add]

theorem normMaassRaising_smul (k c : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    normMaassRaising k (c • f) τ = c * normMaassRaising k f τ := by
  rw [normMaassRaising_def, normMaassRaising_def, maassRaising_smul k c hf τ]; ring

theorem normMaassRaising_neg (k : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    normMaassRaising k (-f) τ = -normMaassRaising k f τ := by
  simpa using normMaassRaising_smul k (-1 : ℂ) hf τ

theorem normMaassRaising_sub (k : ℂ) {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    normMaassRaising k (f - g) τ = normMaassRaising k f τ - normMaassRaising k g τ := by
  rw [sub_eq_add_neg, normMaassRaising_add k hf hg.neg τ, normMaassRaising_neg k hg τ,
    sub_eq_add_neg]

theorem maassLowering_add {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    maassLowering (f + g) τ = maassLowering f τ + maassLowering g τ := by
  rw [maassLowering_def, maassLowering_def, maassLowering_def, dbarUpperHalfPlane_add hf hg τ,
    mul_add]

theorem maassLowering_smul (c : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    maassLowering (c • f) τ = c * maassLowering f τ := by
  rw [maassLowering_def, maassLowering_def, dbarUpperHalfPlane_smul c hf τ]; ring

theorem maassLowering_neg {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    maassLowering (-f) τ = -maassLowering f τ := by
  simpa using maassLowering_smul (-1 : ℂ) hf τ

theorem maassLowering_sub {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    maassLowering (f - g) τ = maassLowering f τ - maassLowering g τ := by
  rw [sub_eq_add_neg, maassLowering_add hf hg.neg τ, maassLowering_neg hg τ, sub_eq_add_neg]

theorem IsC2OnUpperHalfPlane.isC1_maassRaising (k : ℂ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (maassRaising k f) := by
  have heq : maassRaising k f =
      (2 * I) • dUpperHalfPlane f + (k • fun τ : ℍ ↦ (τ.im : ℂ) ^ (-1 : ℤ)) * f := by
    ext τ; simp [maassRaising_def, div_eq_mul_inv, mul_assoc]
  exact heq ▸ (hf.isC1_dUpperHalfPlane.smul _).add
    (((isC1OnUpperHalfPlane_im_zpow (-1)).smul k).mul hf.isC1)

theorem IsC2OnUpperHalfPlane.isC1_maassLowering {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (maassLowering f) := by
  have heq : maassLowering f =
      ((-2 * I) • fun τ : ℍ ↦ (τ.im : ℂ) ^ (2 : ℤ)) * dbarUpperHalfPlane f := by
    ext τ; simp [maassLowering_def, mul_assoc]
  exact heq ▸ ((isC1OnUpperHalfPlane_im_zpow 2).smul (-2 * I)).mul hf.isC1_dbarUpperHalfPlane

theorem IsSmoothOnUpperHalfPlane.maassRaising (k : ℂ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (ModularForm.maassRaising k f) := by
  have heq : ModularForm.maassRaising k f =
      (2 * I) • ModularForm.dUpperHalfPlane f + (k • fun τ : ℍ ↦ (τ.im : ℂ) ^ (-1 : ℤ)) * f := by
    ext τ; simp [maassRaising_def, div_eq_mul_inv, mul_assoc]
  exact heq ▸ (hf.dUpperHalfPlane.smul (2 * I)).add
    (((isSmoothOnUpperHalfPlane_im_zpow (-1)).smul k).mul hf)

theorem IsSmoothOnUpperHalfPlane.normMaassRaising (k : ℂ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (ModularForm.normMaassRaising k f) :=
  (hf.maassRaising k).smul (4 * Real.pi : ℂ)⁻¹

theorem IsSmoothOnUpperHalfPlane.iterNormMaassRaising (k : ℂ) (r : ℕ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (ModularForm.iterNormMaassRaising k r f) := by
  induction r with
  | zero => exact hf
  | succ r ih => exact ih.normMaassRaising (k + 2 * (r : ℂ))

theorem IsSmoothOnUpperHalfPlane.maassLowering {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnUpperHalfPlane (ModularForm.maassLowering f) := by
  have heq : ModularForm.maassLowering f =
      ((-2 * I) • fun τ : ℍ ↦ (τ.im : ℂ) ^ (2 : ℤ)) * ModularForm.dbarUpperHalfPlane f := by
    ext τ; simp [maassLowering_def, mul_assoc]
  exact heq ▸ ((isSmoothOnUpperHalfPlane_im_zpow 2).smul (-2 * I)).mul hf.dbarUpperHalfPlane

theorem iterNormMaassRaising_add (k : ℂ) (r : ℕ) {f g : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (hg : IsSmoothOnUpperHalfPlane g) (τ : ℍ) :
    iterNormMaassRaising k r (f + g) τ =
      iterNormMaassRaising k r f τ + iterNormMaassRaising k r g τ := by
  induction r generalizing τ with
  | zero => rfl
  | succ r ih =>
    rw [iterNormMaassRaising_succ, show iterNormMaassRaising k r (f + g) =
        iterNormMaassRaising k r f + iterNormMaassRaising k r g from funext ih,
      normMaassRaising_add _ (hf.iterNormMaassRaising k r).isC1
        (hg.iterNormMaassRaising k r).isC1 τ]; rfl

theorem iterNormMaassRaising_smul (k c : ℂ) (r : ℕ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (τ : ℍ) :
    iterNormMaassRaising k r (c • f) τ = c * iterNormMaassRaising k r f τ := by
  induction r generalizing τ with
  | zero => rfl
  | succ r ih =>
    rw [iterNormMaassRaising_succ, show iterNormMaassRaising k r (c • f) =
        c • iterNormMaassRaising k r f from funext ih,
      normMaassRaising_smul _ c (hf.iterNormMaassRaising k r).isC1 τ]; rfl

theorem iterNormMaassRaising_neg (k : ℂ) (r : ℕ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (τ : ℍ) :
    iterNormMaassRaising k r (-f) τ = -iterNormMaassRaising k r f τ := by
  simpa using iterNormMaassRaising_smul k (-1 : ℂ) r hf τ

theorem iterNormMaassRaising_sub (k : ℂ) (r : ℕ) {f g : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (hg : IsSmoothOnUpperHalfPlane g) (τ : ℍ) :
    iterNormMaassRaising k r (f - g) τ =
      iterNormMaassRaising k r f τ - iterNormMaassRaising k r g τ := by
  rw [sub_eq_add_neg, iterNormMaassRaising_add k r hf hg.neg τ, iterNormMaassRaising_neg k r hg τ,
    sub_eq_add_neg]

theorem iterNormMaassRaising_finset_sum {ι : Type*} (k : ℂ) (r : ℕ) (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, IsSmoothOnUpperHalfPlane (F i)) (τ : ℍ) :
    iterNormMaassRaising k r (fun z ↦ ∑ i ∈ s, F i z) τ =
      ∑ i ∈ s, iterNormMaassRaising k r (F i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using iterNormMaassRaising_zero_right k r τ
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, IsSmoothOnUpperHalfPlane (F i) :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [show (fun z ↦ ∑ i ∈ insert a t, F i z) = F a + fun z ↦ ∑ i ∈ t, F i z by
        ext z; simp [Finset.sum_insert ha],
      iterNormMaassRaising_add k r (hF a (Finset.mem_insert_self a t))
        (IsSmoothOnUpperHalfPlane.finset_sum t F ht) τ, Finset.sum_insert ha, ih ht]

/-- Cauchy–Riemann vanishing of the Maass lowering operator on holomorphic functions. -/
theorem maassLowering_eq_zero_of_holomorphic {f : ℍ → ℂ} (hf : IsHolomorphicOnUpperHalfPlane f)
    (τ : ℍ) : maassLowering f τ = 0 := by
  rw [maassLowering_def, dbarUpperHalfPlane_eq_zero_of_holomorphic hf τ, mul_zero]

/-- On holomorphic functions on `ℍ`, `normMaassRaising k f` equals
`-D f + (k / (4π Im τ)) f`. -/
theorem normMaassRaising_eq_of_holomorphic (k : ℂ) {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (τ : ℍ) :
    normMaassRaising k f τ = -D f τ + k / (4 * Real.pi * (τ.im : ℂ)) * f τ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  have hD : D f τ = (2 * Real.pi * I)⁻¹ * deriv (f ∘ UpperHalfPlane.ofComplex) τ := by rfl
  rw [normMaassRaising_eq_neg_two_pi_I_inv, dUpperHalfPlane_eq_deriv_of_holomorphic hf τ, hD]
  field_simp [hpi, him, I_ne_zero]; linear_combination -4 * k * f τ * I_sq

/-- At weight `0`, `normMaassRaising 0 f = -D f` on holomorphic functions. -/
theorem normMaassRaising_zero_weight_of_holomorphic {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (τ : ℍ) :
    normMaassRaising 0 f τ = -D f τ := by
  simp [normMaassRaising_eq_of_holomorphic 0 hf τ]

/-! ### 2. Graded Leibniz Rules, Laplacian Factorizations, and Lowering–Raising Commutation -/

/-- Graded Leibniz rule for `maassRaising`: `R_{k₁ + k₂}(f g) = (R_{k₁} f) g + f (R_{k₂} g)`. -/
theorem maassRaising_mul (k₁ k₂ : ℂ) {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    maassRaising (k₁ + k₂) (f * g) τ =
      maassRaising k₁ f τ * g τ + f τ * maassRaising k₂ g τ := by
  rw [maassRaising_def, maassRaising_def, maassRaising_def, dUpperHalfPlane_mul hf hg τ,
    Pi.mul_apply, add_div]; ring

/-- Graded Leibniz rule for `normMaassRaising`:
`R̃_{k₁ + k₂}(f g) = (R̃_{k₁} f) g + f (R̃_{k₂} g)`. -/
theorem normMaassRaising_mul (k₁ k₂ : ℂ) {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    normMaassRaising (k₁ + k₂) (f * g) τ =
      normMaassRaising k₁ f τ * g τ + f τ * normMaassRaising k₂ g τ := by
  rw [normMaassRaising_def, normMaassRaising_def, normMaassRaising_def,
    maassRaising_mul k₁ k₂ hf hg τ]; ring

/-- Iterated graded Leibniz rule for `iterNormMaassRaising` on smooth functions:
`R̃^r_{k₁ + k₂}(f g) = ∑_{j=0}^r C(r, j) (R̃^j_{k₁} f) (R̃^(r - j)_{k₂} g)`. -/
theorem iterNormMaassRaising_mul (k₁ k₂ : ℂ) (r : ℕ) {f g : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (hg : IsSmoothOnUpperHalfPlane g) (τ : ℍ) :
    iterNormMaassRaising (k₁ + k₂) r (f * g) τ =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℂ) * iterNormMaassRaising k₁ j f τ *
          iterNormMaassRaising k₂ (r - j) g τ := by
  induction r generalizing τ with
  | zero => simp
  | succ r ih =>
    have hfun : iterNormMaassRaising (k₁ + k₂) r (f * g) =
        fun z ↦ ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℂ) * iterNormMaassRaising k₁ j f z *
            iterNormMaassRaising k₂ (r - j) g z := funext ih
    have hsm : ∀ j ∈ Finset.range (r + 1), IsSmoothOnUpperHalfPlane
        (fun z ↦ (r.choose j : ℂ) * iterNormMaassRaising k₁ j f z *
          iterNormMaassRaising k₂ (r - j) g z) := fun j _ ↦
      (((hf.iterNormMaassRaising k₁ j).smul (r.choose j : ℂ)).mul
        (hg.iterNormMaassRaising k₂ (r - j)))
    have hsum := iterNormMaassRaising_finset_sum (k₁ + k₂ + 2 * (r : ℂ)) 1 (Finset.range (r + 1))
      (fun j z ↦ (r.choose j : ℂ) * iterNormMaassRaising k₁ j f z *
        iterNormMaassRaising k₂ (r - j) g z) hsm τ
    simp only [iterNormMaassRaising_one] at hsum
    rw [iterNormMaassRaising_succ, hfun, hsum]
    have hstep :
        ∑ j ∈ Finset.range (r + 1),
          normMaassRaising (k₁ + k₂ + 2 * (r : ℂ))
            (fun z ↦ (r.choose j : ℂ) * iterNormMaassRaising k₁ j f z *
              iterNormMaassRaising k₂ (r - j) g z) τ =
        ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℂ) * iterNormMaassRaising k₁ (j + 1) f τ *
            iterNormMaassRaising k₂ (r + 1 - (j + 1)) g τ +
        ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℂ) * iterNormMaassRaising k₁ j f τ *
            iterNormMaassRaising k₂ (r + 1 - j) g τ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hw : k₁ + k₂ + 2 * (r : ℂ) =
          (k₁ + 2 * (j : ℂ)) + (k₂ + 2 * ((r - j : ℕ) : ℂ)) := by rw [Nat.cast_sub hjle]; ring
      have hprod : (fun z ↦ (r.choose j : ℂ) * iterNormMaassRaising k₁ j f z *
          iterNormMaassRaising k₂ (r - j) g z) =
          (r.choose j : ℂ) • (iterNormMaassRaising k₁ j f *
            iterNormMaassRaising k₂ (r - j) g) := by
        ext z; simp [Pi.mul_apply, Pi.smul_apply, mul_assoc]
      rw [hprod, normMaassRaising_smul _ _
        ((hf.iterNormMaassRaising k₁ j).isC1.mul (hg.iterNormMaassRaising k₂ (r - j)).isC1) τ,
        hw, normMaassRaising_mul _ _ (hf.iterNormMaassRaising k₁ j).isC1
          (hg.iterNormMaassRaising k₂ (r - j)).isC1 τ,
        Nat.succ_sub_succ_eq_sub, show r + 1 - j = r - j + 1 by omega]
      simp only [iterNormMaassRaising_succ]; ring
    rw [hstep, Finset.sum_range_succ _ r, Finset.sum_range_succ' _ r,
      Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ _ r]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.sub_zero]
    have hmid :
        (∑ k ∈ Finset.range r,
          (r.choose k : ℂ) * iterNormMaassRaising k₁ (k + 1) f τ *
            iterNormMaassRaising k₂ (r + 1 - (k + 1)) g τ) +
        (∑ k ∈ Finset.range r,
          (r.choose (k + 1) : ℂ) * iterNormMaassRaising k₁ (k + 1) f τ *
            iterNormMaassRaising k₂ (r + 1 - (k + 1)) g τ) =
        ∑ k ∈ Finset.range r,
          ((r + 1).choose (k + 1) : ℂ) * iterNormMaassRaising k₁ (k + 1) f τ *
            iterNormMaassRaising k₂ (r + 1 - (k + 1)) g τ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    linear_combination hmid

/-- Leibniz rule for `maassLowering` on real `C¹` functions on `ℍ`. -/
theorem maassLowering_mul {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    maassLowering (f * g) τ = maassLowering f τ * g τ + f τ * maassLowering g τ := by
  rw [maassLowering_def, maassLowering_def, maassLowering_def, dbarUpperHalfPlane_mul hf hg τ]
  ring

/-- Right-holomorphic specialization of `maassLowering_mul`: `L_τ(f g) = (L_τ f) g`. -/
theorem maassLowering_mul_of_holomorphic_right {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsHolomorphicOnUpperHalfPlane g) (τ : ℍ) :
    maassLowering (f * g) τ = maassLowering f τ * g τ := by
  rw [maassLowering_mul hf hg.isC1 τ, maassLowering_eq_zero_of_holomorphic hg τ, mul_zero,
    add_zero]

/-- Left-holomorphic specialization of `maassLowering_mul`: `L_τ(f g) = f (L_τ g)`. -/
theorem maassLowering_mul_of_holomorphic_left {f g : ℍ → ℂ} (hf : IsHolomorphicOnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) (τ : ℍ) :
    maassLowering (f * g) τ = f τ * maassLowering g τ := by
  rw [maassLowering_mul hf.isC1 hg τ, maassLowering_eq_zero_of_holomorphic hf τ, zero_mul,
    zero_add]

private lemma dUpper_dbar_and_dbar_dUpper_eq_laplacian {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (τ : ℍ) :
    4 * dUpperHalfPlane (dbarUpperHalfPlane f) τ =
      (deriv (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)))
          τ.re +
        deriv (deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)))
          τ.im) ∧
    4 * dbarUpperHalfPlane (dUpperHalfPlane f) τ =
      (deriv (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)))
          τ.re +
        deriv (deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)))
          τ.im) := by
  set G := f ∘ UpperHalfPlane.ofComplex
  have hG2 : ContDiffAt ℝ 2 G τ :=
    ((isC2OnUpperHalfPlane_iff f).mp hf).contDiffAt (upperSet_mem_nhds τ)
  have hsymm : fderiv ℝ (fderiv ℝ G) τ 1 I = fderiv ℝ (fderiv ℝ G) τ I 1 :=
    (hG2.isSymmSndFDerivAt (by norm_num)).eq 1 I
  have hdiffG : ∀ᶠ w in 𝓝 (τ : ℂ), DifferentiableAt ℝ G w :=
    (hG2.eventually (by norm_num)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hdiffF : DifferentiableAt ℝ (fderiv ℝ G) τ :=
    (hG2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfderiv_clm : ∀ u v : ℂ, fderiv ℝ (fun w ↦ fderiv ℝ G w u) τ v =
      fderiv ℝ (fderiv ℝ G) τ v u := fun u v ↦ by
    have hc : HasFDerivAt (fun w ↦ (ContinuousLinearMap.apply ℝ ℂ u) (fderiv ℝ G w))
        ((ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ G) τ)) (τ : ℂ) :=
      (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp (τ : ℂ) hdiffF.hasFDerivAt
    simpa using DFunLike.congr_fun hc.fderiv v
  have hd1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ G w 1) τ :=
    hdiffF.clm_apply (differentiableAt_const (1 : ℂ))
  have hdI : DifferentiableAt ℝ (fun w ↦ fderiv ℝ G w I) τ :=
    hdiffF.clm_apply (differentiableAt_const I)
  have hxx : deriv (deriv (fun x : ℝ ↦ G ((x : ℂ) + (τ.im : ℂ) * I))) τ.re =
      fderiv ℝ (fderiv ℝ G) τ 1 1 := by
    have hev : deriv (fun x : ℝ ↦ G ((x : ℂ) + (τ.im : ℂ) * I)) =ᶠ[𝓝 τ.re]
        fun x : ℝ ↦ fderiv ℝ G ((x : ℂ) + (τ.im : ℂ) * I) 1 := by
      have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) + (τ.im : ℂ) * I) := by fun_prop
      filter_upwards [(hcont.tendsto τ.re).eventually (by rwa [coe_re_add_im_mul_I])] with x hx
      let τx : ℍ := ⟨(x : ℂ) + (τ.im : ℂ) * I, by simp [τ.im_pos]⟩
      simpa [τx] using deriv_xSlice_eq_fderiv (τ := τx) hx
    rw [hev.deriv_eq, deriv_xSlice_eq_fderiv hd1, hfderiv_clm]
  have hyy : deriv (deriv (fun y : ℝ ↦ G ((τ.re : ℂ) + (y : ℂ) * I))) τ.im =
      fderiv ℝ (fderiv ℝ G) τ I I := by
    have hev : deriv (fun y : ℝ ↦ G ((τ.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 τ.im]
        fun y : ℝ ↦ fderiv ℝ G ((τ.re : ℂ) + (y : ℂ) * I) I := by
      have hcont : Continuous (fun y : ℝ ↦ (τ.re : ℂ) + (y : ℂ) * I) := by fun_prop
      filter_upwards [((hcont.tendsto τ.im).eventually (by rwa [coe_re_add_im_mul_I])).and
        (isOpen_Ioi.mem_nhds τ.im_pos)] with y ⟨hy, hypos⟩
      let τy : ℍ := ⟨(τ.re : ℂ) + (y : ℂ) * I, by simp [hypos]⟩
      simpa [τy] using deriv_ySlice_eq_fderiv (τ := τy) hy
    rw [hev.deriv_eq, deriv_ySlice_eq_fderiv hdI, hfderiv_clm]
  have hfderiv_combo : ∀ (g : ℍ → ℂ) (c : ℂ),
      (∀ z : ℍ, g z = (2 : ℂ)⁻¹ * (fderiv ℝ G z 1 + c * fderiv ℝ G z I)) →
      ∀ v : ℂ, fderiv ℝ (g ∘ UpperHalfPlane.ofComplex) τ v =
        (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ G) τ v 1 + c * fderiv ℝ (fderiv ℝ G) τ v I) := by
    intro g c hg v
    have hev : (g ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun w : ℂ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 + c * fderiv ℝ G w I) := by
      filter_upwards [upperSet_mem_nhds τ] with w hw
      simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw] using hg ⟨w, hw⟩
    have hsum : HasFDerivAt (fun w : ℂ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 + c * fderiv ℝ G w I))
        ((2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ G w 1) τ +
          c • fderiv ℝ (fun w ↦ fderiv ℝ G w I) τ)) τ :=
      (hd1.hasFDerivAt.add (hdI.hasFDerivAt.const_mul c)).const_mul (2 : ℂ)⁻¹
    rw [hev.fderiv_eq, hsum.fderiv]; simp [hfderiv_clm, mul_add]
  have h_dbar := hfderiv_combo (dbarUpperHalfPlane f) I (dbarUpperHalfPlane_eq_fderiv hf.isC1)
  have h_d := hfderiv_combo (dUpperHalfPlane f) (-I) fun z ↦ by
    simpa [sub_eq_add_neg, neg_mul] using dUpperHalfPlane_eq_fderiv hf.isC1 z
  constructor
  · rw [dUpperHalfPlane_eq_fderiv hf.isC1_dbarUpperHalfPlane τ, h_dbar 1, h_dbar I, hxx, hyy]
    linear_combination I * hsymm - fderiv ℝ (fderiv ℝ G) τ I I * I_sq
  · rw [dbarUpperHalfPlane_eq_fderiv hf.isC1_dUpperHalfPlane τ, h_d 1, h_d I, hxx, hyy]
    linear_combination -I * hsymm - fderiv ℝ (fderiv ℝ G) τ I I * I_sq

/-- Complex-weight lowering-then-raising factorization of the hyperbolic Laplacian plus first-order
`∂ / ∂τ̄` drift on real `C²` functions. -/
theorem neg_maassRaising_maassLowering (k : ℂ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    -maassRaising (k - 2) (maassLowering f) τ =
      hyperbolicLaplacian f τ + 2 * I * k * (τ.im : ℂ) * dbarUpperHalfPlane f τ := by
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  have heq : maassLowering f =
      ((-2 * I) • fun z : ℍ ↦ (z.im : ℂ) ^ (2 : ℤ)) * dbarUpperHalfPlane f := by
    ext z; simp [maassLowering_def, mul_assoc]
  have hd : dUpperHalfPlane (maassLowering f) τ =
      -2 * (τ.im : ℂ) * dbarUpperHalfPlane f τ -
        2 * I * (τ.im : ℂ) ^ 2 * dUpperHalfPlane (dbarUpperHalfPlane f) τ := by
    rw [heq, dUpperHalfPlane_mul ((isC1OnUpperHalfPlane_im_zpow 2).smul (-2 * I))
      hf.isC1_dbarUpperHalfPlane τ, dUpperHalfPlane_smul (-2 * I) (isC1OnUpperHalfPlane_im_zpow 2)
      τ, dUpperHalfPlane_im_zpow 2 τ, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
    simp only [Pi.smul_apply, smul_eq_mul, zpow_ofNat, Int.cast_ofNat]
    linear_combination 2 * (τ.im : ℂ) * dbarUpperHalfPlane f τ * I_sq
  have hv : (k - 2) / (τ.im : ℂ) * (-2 * I * (τ.im : ℂ) ^ 2 * dbarUpperHalfPlane f τ) =
      -2 * I * (k - 2) * (τ.im : ℂ) * dbarUpperHalfPlane f τ := by field_simp [him]
  have hlap := (dUpper_dbar_and_dbar_dUpper_eq_laplacian hf τ).1
  rw [maassRaising_def, hd, maassLowering_def, hv, hyperbolicLaplacian_def, ← hlap]
  linear_combination 4 * (τ.im : ℂ) ^ 2 * dUpperHalfPlane (dbarUpperHalfPlane f) τ * I_sq

/-- Complex-weight raising-then-lowering factorization of the hyperbolic Laplacian plus first-order
`∂ / ∂τ̄` drift on real `C²` functions. -/
theorem neg_maassLowering_maassRaising_sub (k : ℂ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (τ : ℍ) :
    -maassLowering (maassRaising k f) τ - k * f τ =
      hyperbolicLaplacian f τ + 2 * I * k * (τ.im : ℂ) * dbarUpperHalfPlane f τ := by
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  have heq : maassRaising k f =
      (2 * I) • dUpperHalfPlane f + (k • fun z : ℍ ↦ (z.im : ℂ) ^ (-1 : ℤ)) * f := by
    ext z; simp [maassRaising_def, div_eq_mul_inv, mul_assoc]
  have hd : dbarUpperHalfPlane (maassRaising k f) τ =
      2 * I * dbarUpperHalfPlane (dUpperHalfPlane f) τ -
        (2 : ℂ)⁻¹ * I * k * ((τ.im : ℂ) ^ 2)⁻¹ * f τ +
        k * (τ.im : ℂ)⁻¹ * dbarUpperHalfPlane f τ := by
    rw [heq, dbarUpperHalfPlane_add (hf.isC1_dUpperHalfPlane.smul (2 * I))
      (((isC1OnUpperHalfPlane_im_zpow (-1)).smul k).mul hf.isC1) τ,
      dbarUpperHalfPlane_smul (2 * I) hf.isC1_dUpperHalfPlane τ,
      dbarUpperHalfPlane_mul ((isC1OnUpperHalfPlane_im_zpow (-1)).smul k) hf.isC1 τ,
      dbarUpperHalfPlane_smul k (isC1OnUpperHalfPlane_im_zpow (-1)) τ,
      dbarUpperHalfPlane_im_zpow (-1) τ]
    simp only [Pi.smul_apply, smul_eq_mul, show (-1 : ℤ) - 1 = -2 by norm_num,
      zpow_neg, zpow_ofNat, Int.cast_neg, Int.cast_one]; ring
  have hv : -2 * I * (τ.im : ℂ) ^ 2 *
      (2 * I * dbarUpperHalfPlane (dUpperHalfPlane f) τ -
        (2 : ℂ)⁻¹ * I * k * ((τ.im : ℂ) ^ 2)⁻¹ * f τ +
        k * (τ.im : ℂ)⁻¹ * dbarUpperHalfPlane f τ) =
      4 * (τ.im : ℂ) ^ 2 * dbarUpperHalfPlane (dUpperHalfPlane f) τ - k * f τ -
        2 * I * k * (τ.im : ℂ) * dbarUpperHalfPlane f τ := by
    field_simp [him]
    linear_combination (-4 * (τ.im : ℂ) ^ 2 * dbarUpperHalfPlane (dUpperHalfPlane f) τ +
      k * f τ) * I_sq
  have hlap := (dUpper_dbar_and_dbar_dUpper_eq_laplacian hf τ).2
  rw [maassLowering_def, hd, hv, hyperbolicLaplacian_def, ← hlap]; ring

/-- First Maass operator factorization of `weightLaplacian`:
`Δ_k f = -R_{τ, k - 2}(L_τ f)` for `k : ℤ` and real `C²` functions on `ℍ`. -/
theorem weightLaplacian_eq_neg_maassRaising_maassLowering (k : ℤ) {f : ℍ → ℂ}
    (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    weightLaplacian k f τ = -maassRaising ((k : ℂ) - 2) (maassLowering f) τ := by
  rw [weightLaplacian_def, neg_maassRaising_maassLowering (k : ℂ) hf τ]

/-- Second Maass operator factorization of `weightLaplacian`:
`Δ_k f = -L_τ(R_{τ, k} f) - k f` for `k : ℤ` and real `C²` functions on `ℍ`. -/
theorem weightLaplacian_eq_neg_maassLowering_maassRaising_sub (k : ℤ) {f : ℍ → ℂ}
    (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    weightLaplacian k f τ = -maassLowering (maassRaising (k : ℂ) f) τ - (k : ℂ) * f τ := by
  rw [weightLaplacian_def, neg_maassLowering_maassRaising_sub (k : ℂ) hf τ]

/-- Commutation of `maassLowering` and `maassRaising` on real `C²` functions:
`L_τ(R_{τ, k} f) = R_{τ, k - 2}(L_τ f) - k f`. -/
theorem maassLowering_maassRaising (k : ℂ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    maassLowering (maassRaising k f) τ =
      maassRaising (k - 2) (maassLowering f) τ - k * f τ := by
  linear_combination neg_maassRaising_maassLowering k hf τ -
    neg_maassLowering_maassRaising_sub k hf τ

/-- Commutation of `maassLowering` and `normMaassRaising` on real `C²` functions:
`L_τ(R̃_{τ, k} f) = R̃_{τ, k - 2}(L_τ f) - (k / (4π)) f`. -/
theorem maassLowering_normMaassRaising (k : ℂ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    maassLowering (normMaassRaising k f) τ =
      normMaassRaising (k - 2) (maassLowering f) τ - (k / (4 * Real.pi : ℂ)) * f τ := by
  have hsmul : normMaassRaising k f = (4 * Real.pi : ℂ)⁻¹ • maassRaising k f := rfl
  rw [hsmul, maassLowering_smul _ (hf.isC1_maassRaising k) τ, maassLowering_maassRaising k hf τ,
    normMaassRaising_def]; ring

/-- Commutation of `maassLowering` with `iterNormMaassRaising` on smooth functions:
`L_τ(R̃^(r + 1)_{τ, k} f) = R̃^(r + 1)_{τ, k - 2}(L_τ f)`
`- ((r + 1)(k + r) / (4π)) R̃^r_{τ, k} f`. -/
theorem maassLowering_iterNormMaassRaising_succ (k : ℂ) (r : ℕ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (τ : ℍ) :
    maassLowering (iterNormMaassRaising k (r + 1) f) τ =
      iterNormMaassRaising (k - 2) (r + 1) (maassLowering f) τ -
        (((r + 1 : ℂ) * (k + (r : ℂ))) / (4 * Real.pi : ℂ)) * iterNormMaassRaising k r f τ := by
  induction r generalizing τ with
  | zero =>
    simpa [iterNormMaassRaising_one, iterNormMaassRaising_zero] using
      maassLowering_normMaassRaising k hf.isC2 τ
  | succ r ih =>
    have hg : IsSmoothOnUpperHalfPlane (iterNormMaassRaising k (r + 1) f) :=
      hf.iterNormMaassRaising k (r + 1)
    rw [iterNormMaassRaising_succ k (r + 1) f,
      maassLowering_normMaassRaising (k + 2 * ((r + 1 : ℕ) : ℂ)) hg.isC2 τ]
    have hfun : maassLowering (iterNormMaassRaising k (r + 1) f) =
        iterNormMaassRaising (k - 2) (r + 1) (maassLowering f) -
          ((((r + 1 : ℂ) * (k + (r : ℂ))) / (4 * Real.pi : ℂ)) • iterNormMaassRaising k r f) :=
      funext ih
    have hw : k + 2 * ((r + 1 : ℕ) : ℂ) - 2 = k - 2 + 2 * ((r + 1 : ℕ) : ℂ) := by push_cast; ring
    have hw2 : k + 2 * (r : ℂ) = k + 2 * ((r + 1 : ℕ) : ℂ) - 2 := by push_cast; ring
    rw [hfun, normMaassRaising_sub _ (hf.maassLowering.iterNormMaassRaising (k - 2) (r + 1)).isC1
      ((hf.iterNormMaassRaising k r).smul _).isC1 τ,
      normMaassRaising_smul _ _ (hf.iterNormMaassRaising k r).isC1 τ, hw,
      ← iterNormMaassRaising_succ (k - 2) (r + 1) (maassLowering f), ← hw, ← hw2,
      ← iterNormMaassRaising_succ k r f]
    push_cast; ring

/-! ### 3. Wirtinger Expansion and `GL₂⁺(ℝ)` / `SL₂(ℝ)` / `SL₂(ℤ)` Slash Equivariance -/

private lemma mul_ringChoose_succ {R : Type*} [CommRing R] [BinomialRing R] (x : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * Ring.choose x (n + 1) = (x - (n : R)) * Ring.choose x n := by
  have h := Ring.choose_smul_choose x (Nat.le_succ n)
  simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul] at h
  linear_combination h

private lemma dUpperHalfPlane_two_I_im_zpow (a : ℤ) (τ : ℍ) :
    dUpperHalfPlane (fun z : ℍ ↦ (2 * I * (z.im : ℂ)) ^ a) τ =
      (a : ℂ) * (2 * I * (τ.im : ℂ)) ^ (a - 1) := by
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hfun : (fun z : ℍ ↦ (2 * I * (z.im : ℂ)) ^ a) =
      (2 * I) ^ a • fun z : ℍ ↦ (z.im : ℂ) ^ a := funext fun z ↦ mul_zpow (2 * I) (z.im : ℂ) a
  rw [hfun, dUpperHalfPlane_smul _ (isC1OnUpperHalfPlane_im_zpow a) τ, dUpperHalfPlane_im_zpow,
    mul_zpow (2 * I) (τ.im : ℂ) (a - 1), zpow_sub_one₀ h2I]
  field_simp [h2I]; rw [I_sq]; ring

/-- Explicit Wirtinger expansion of `iterNormMaassRaising k m f` on smooth functions:
`R̃^m_{τ, k} f (τ) = (-(2πi)⁻¹)^m ∑_{j=0}^m (m!/j!) Ring.choose(k + m - 1, m - j)`
`* (2 i Im τ)^{-(m - j)} (∂_τ^j f)(τ)`. -/
theorem iterNormMaassRaising_eq_sum_dUpperHalfPlane (k : ℂ) (m : ℕ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (τ : ℍ) :
    iterNormMaassRaising k m f τ =
      (-(2 * Real.pi * I)⁻¹) ^ m *
        ∑ j ∈ Finset.range (m + 1),
          ((m.factorial : ℂ) / (j.factorial : ℂ)) *
            Ring.choose (k + (m : ℂ) - 1) (m - j) *
            (2 * I * (τ.im : ℂ)) ^ (-(m - j : ℤ)) *
            (dUpperHalfPlane^[j] f) τ := by
  induction m generalizing τ with
  | zero => simp
  | succ m ih =>
    set c : ℂ := -(2 * Real.pi * I)⁻¹
    let coeff (j : ℕ) : ℂ :=
      ((m.factorial : ℂ) / (j.factorial : ℂ)) * Ring.choose (k + (m : ℂ) - 1) (m - j)
    let T (j : ℕ) (z : ℍ) : ℂ :=
      coeff j * (2 * I * (z.im : ℂ)) ^ (-(m - j : ℤ)) * (dUpperHalfPlane^[j] f) z
    have hTsm : ∀ j ∈ Finset.range (m + 1), IsSmoothOnUpperHalfPlane (T j) := fun j _ ↦ by
      have hp : IsSmoothOnUpperHalfPlane (fun z : ℍ ↦ (2 * I * (z.im : ℂ)) ^ (-(m - j : ℤ))) :=
        (funext fun z : ℍ ↦ mul_zpow (2 * I) (z.im : ℂ) _).symm ▸
          (isSmoothOnUpperHalfPlane_im_zpow _).smul _
      exact (show T j = (coeff j • fun z : ℍ ↦ (2 * I * (z.im : ℂ)) ^ (-(m - j : ℤ))) *
          (dUpperHalfPlane^[j] f) by ext z; simp [T, mul_assoc]) ▸
        (hp.smul (coeff j)).mul (hf.iterate_dUpperHalfPlane j)
    have hfun : iterNormMaassRaising k m f =
        c ^ m • fun z : ℍ ↦ ∑ j ∈ Finset.range (m + 1), T j z := funext ih
    have hsum1 := iterNormMaassRaising_finset_sum (k + 2 * (m : ℂ)) 1 (Finset.range (m + 1)) T
      hTsm τ
    simp only [iterNormMaassRaising_one] at hsum1
    rw [iterNormMaassRaising_succ, hfun,
      normMaassRaising_smul _ _ (IsSmoothOnUpperHalfPlane.finset_sum _ _ hTsm).isC1 τ, hsum1]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        normMaassRaising (k + 2 * (m : ℂ)) (T j) τ =
          c * (coeff j * (2 * I * (τ.im : ℂ)) ^ (-(m + 1 - (j + 1) : ℤ)) *
              (dUpperHalfPlane^[j + 1] f) τ +
            (k + (m : ℂ) + (j : ℂ)) * coeff j *
              (2 * I * (τ.im : ℂ)) ^ (-(m + 1 - j : ℤ)) * (dUpperHalfPlane^[j] f) τ) := fun j _ ↦ by
      have h2Iv : (2 * I * (τ.im : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr τ.im_ne_zero)
      have hpC1 : IsC1OnUpperHalfPlane (fun z : ℍ ↦ (2 * I * (z.im : ℂ)) ^ (-(m - j : ℤ))) :=
        (funext fun z : ℍ ↦ mul_zpow (2 * I) (z.im : ℂ) _).symm ▸
          (isC1OnUpperHalfPlane_im_zpow _).smul _
      have heqT : T j = coeff j • ((fun z : ℍ ↦ (2 * I * (z.im : ℂ)) ^ (-(m - j : ℤ))) *
          (dUpperHalfPlane^[j] f)) := by ext z; simp [T, mul_assoc]
      rw [heqT, normMaassRaising_smul _ _ (hpC1.mul (hf.iterate_dUpperHalfPlane j).isC1) τ,
        normMaassRaising_eq_neg_two_pi_I_inv, ← show c = -(2 * Real.pi * I)⁻¹ from rfl,
        dUpperHalfPlane_mul hpC1 (hf.iterate_dUpperHalfPlane j).isC1 τ,
        dUpperHalfPlane_two_I_im_zpow (-(m - j : ℤ)) τ, Function.iterate_succ_apply']
      simp only [Pi.mul_apply, div_eq_mul_inv]
      have hzsub : (2 * I * (τ.im : ℂ))⁻¹ * (2 * I * (τ.im : ℂ)) ^ (-(m - j : ℤ)) =
          (2 * I * (τ.im : ℂ)) ^ (-(m - j : ℤ) - 1) := by rw [zpow_sub_one₀ h2Iv, mul_comm]
      have hcast : ((-(m - j : ℤ) : ℤ) : ℂ) = -(m : ℂ) + (j : ℂ) := by push_cast; ring
      rw [hcast, show (k + 2 * (m : ℂ)) * (2 * I * (τ.im : ℂ))⁻¹ *
          ((2 * I * (τ.im : ℂ)) ^ (-(m - j : ℤ)) * (dUpperHalfPlane^[j] f) τ) =
          (k + 2 * (m : ℂ)) * ((2 * I * (τ.im : ℂ))⁻¹ *
            (2 * I * (τ.im : ℂ)) ^ (-(m - j : ℤ))) * (dUpperHalfPlane^[j] f) τ by ring, hzsub,
        show (-(m - j : ℤ) - 1 : ℤ) = -(m + 1 - j : ℤ) by omega,
        show (-(m - j : ℤ) : ℤ) = -(m + 1 - (j + 1) : ℤ) by omega]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, ← pow_succ]
    congr 1; rw [Finset.sum_add_distrib, Finset.sum_range_succ _ m, Finset.sum_range_succ' _ m,
      Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
    have htop : coeff m = (((m + 1).factorial : ℂ) / ((m + 1).factorial : ℂ)) *
        Ring.choose (k + ((m + 1 : ℕ) : ℂ) - 1) 0 := by
      have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1 : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      simp [coeff, div_self hm0, div_self hm1]
    have hbot : (k + (m : ℂ) + (0 : ℕ)) * coeff 0 =
        (((m + 1).factorial : ℂ) / ((0 : ℕ).factorial : ℂ)) *
          Ring.choose (k + ((m + 1 : ℕ) : ℂ) - 1) (m + 1) := by
      simp only [coeff, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
        add_zero]
      have hx := mul_ringChoose_succ (k + (m : ℂ) - 1) m
      have hp := Ring.choose_succ_succ (k + (m : ℂ) - 1) m
      rw [show k + ((m + 1 : ℕ) : ℂ) - 1 = k + (m : ℂ) - 1 + 1 by push_cast; ring, hp,
        Nat.factorial_succ]
      push_cast at hx ⊢; linear_combination -(m.factorial : ℂ) * hx
    have hmid :
        (∑ j ∈ Finset.range m,
          coeff j * (2 * I * (τ.im : ℂ)) ^ (-(m + 1 - (j + 1) : ℤ)) *
            (dUpperHalfPlane^[j + 1] f) τ) +
        (∑ j ∈ Finset.range m,
          (k + (m : ℂ) + ((j + 1 : ℕ) : ℂ)) * coeff (j + 1) *
            (2 * I * (τ.im : ℂ)) ^ (-(m + 1 - (j + 1) : ℤ)) *
            (dUpperHalfPlane^[j + 1] f) τ) =
        ∑ j ∈ Finset.range m,
          (((m + 1).factorial : ℂ) / ((j + 1).factorial : ℂ)) *
            Ring.choose (k + ((m + 1 : ℕ) : ℂ) - 1) (m + 1 - (j + 1)) *
            (2 * I * (τ.im : ℂ)) ^ (-(m + 1 - (j + 1) : ℤ)) *
            (dUpperHalfPlane^[j + 1] f) τ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      set x : ℂ := k + (m : ℂ) - 1
      set n : ℕ := m - (j + 1)
      have hmj : m - j = n + 1 := by omega
      have hx := mul_ringChoose_succ x n
      have hp := Ring.choose_succ_succ x n
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hmn : (n : ℂ) + (j : ℂ) + 2 = (m : ℂ) + 1 :=
        by exact_mod_cast (by omega : n + j + 2 = m + 1)
      have hc_id : coeff j + (k + (m : ℂ) + ((j + 1 : ℕ) : ℂ)) * coeff (j + 1) =
          (((m + 1).factorial : ℂ) / ((j + 1).factorial : ℂ)) *
            Ring.choose (k + ((m + 1 : ℕ) : ℂ) - 1) (m - j) := by
        have h1 : coeff j = ((j + 1 : ℕ) : ℂ) * ((m.factorial : ℂ) / ((j + 1).factorial : ℂ)) *
            Ring.choose x (n + 1) := by
          dsimp only [coeff, x]; rw [hmj, Nat.factorial_succ j, Nat.cast_mul]; field_simp [hjf, hj1]
        have h2 : coeff (j + 1) = ((m.factorial : ℂ) / ((j + 1).factorial : ℂ)) *
            Ring.choose x n := rfl
        rw [h1, h2, hmj, show k + ((m + 1 : ℕ) : ℂ) - 1 = x + 1 by simp [x]; ring, hp,
          show k + (m : ℂ) = x + 1 by simp [x], Nat.factorial_succ m, Nat.cast_mul, mul_div_assoc]
        push_cast at hx ⊢
        linear_combination ((m.factorial : ℂ) / ((j + 1).factorial : ℂ)) *
          ((Ring.choose x (n + 1) + Ring.choose x n) * hmn - hx)
      rw [Nat.succ_sub_succ_eq_sub, ← add_mul, ← add_mul, hc_id]
    have hexp_mid : ∀ j : ℕ, (-(↑(m + 1) - ↑(j + 1)) : ℤ) = -(m + 1 - (j + 1) : ℤ) := fun _ ↦ by
      push_cast; rfl
    have hexp_cast : ∀ j : ℕ, (-(↑m + 1 - ↑(j + 1)) : ℤ) = -(m + 1 - (j + 1) : ℤ) := fun _ ↦ by
      push_cast; rfl
    simp_rw [Nat.sub_self, Nat.sub_zero, hexp_mid, hexp_cast]
    rw [show (-(↑(m + 1) - ↑(0 : ℕ)) : ℤ) = -(m + 1 - (0 : ℕ) : ℤ) by push_cast; rfl, htop, hbot]
    linear_combination hmid

/-- Iterated `dUpperHalfPlane` on a holomorphic function equals `(2πi)^n D^n`. -/
theorem iterate_dUpperHalfPlane_eq_of_holomorphic {f : ℍ → ℂ} (hf : IsHolomorphicOnUpperHalfPlane f)
    (n : ℕ) (τ : ℍ) :
    (dUpperHalfPlane^[n] f) τ = (2 * Real.pi * I) ^ n * (D^[n] f) τ := by
  induction n generalizing f τ with
  | zero => simp
  | succ n ih =>
    have hDf : IsHolomorphicOnUpperHalfPlane (D f) :=
      (isHolomorphicOnUpperHalfPlane_iff _).mpr
        (Derivative.normalizedDerivOfComplex_mdifferentiable
          ((isHolomorphicOnUpperHalfPlane_iff _).mp hf))
    have h1 : dUpperHalfPlane f = (2 * Real.pi * I) • D f := by
      ext z
      have hD : D f z = (2 * Real.pi * I)⁻¹ * deriv (f ∘ UpperHalfPlane.ofComplex) z := by rfl
      have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      rw [dUpperHalfPlane_eq_deriv_of_holomorphic hf z, Pi.smul_apply, smul_eq_mul, hD,
        mul_inv_cancel_left₀ h2piI]
    have hsm : ∀ m : ℕ, ∀ {g : ℍ → ℂ}, IsHolomorphicOnUpperHalfPlane g → ∀ (a : ℂ),
        dUpperHalfPlane^[m] (a • g) = a • (dUpperHalfPlane^[m] g) := fun m ↦ by
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro g hg a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm hg a]
        exact funext fun z ↦ dUpperHalfPlane_smul a (hg.isSmooth.iterate_dUpperHalfPlane m).isC1 z
    rw [Function.iterate_succ_apply, h1, hsm n hDf (2 * Real.pi * I), Pi.smul_apply, smul_eq_mul,
      ih hDf τ, Function.iterate_succ_apply, pow_succ']; ring

/-- Non-holomorphic Bol specialization: on holomorphic functions on `ℍ`,
`R̃^r_{τ, 1 - r} f = (-1)^r D^r f` for all `r : ℕ`. -/
theorem iterNormMaassRaising_one_sub_of_holomorphic {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (r : ℕ) (τ : ℍ) :
    iterNormMaassRaising (1 - (r : ℂ)) r f τ = (-1 : ℂ) ^ r * (D^[r] f) τ := by
  rw [iterNormMaassRaising_eq_sum_dUpperHalfPlane (1 - (r : ℂ)) r hf.isSmooth τ,
    show (1 - (r : ℂ)) + (r : ℂ) - 1 = 0 by ring, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range r,
      ((r.factorial : ℂ) / (j.factorial : ℂ)) * Ring.choose (0 : ℂ) (r - j) *
        (2 * I * (τ.im : ℂ)) ^ (-(r - j : ℤ)) * (dUpperHalfPlane^[j] f) τ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Ring.choose_zero_pos ℂ (Nat.sub_pos_of_lt (Finset.mem_range.mp hj))]; ring
  have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have h2piI : (2 * Real.pi * I : ℂ) ^ r ≠ 0 := pow_ne_zero r <|
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [hzero, zero_add, Nat.sub_self, Ring.choose_zero_right, div_self hrf,
    iterate_dUpperHalfPlane_eq_of_holomorphic hf r τ, sub_self, neg_zero, zpow_zero, neg_pow,
    inv_pow]
  field_simp [h2piI]

private lemma hasDerivAt_num (g : GL (Fin 2) ℝ) (w : ℂ) :
    HasDerivAt (UpperHalfPlane.num g) (g 0 0 : ℂ) w := by
  change HasDerivAt (fun z : ℂ ↦ (g 0 0 : ℂ) * z + (g 0 1 : ℂ)) (g 0 0 : ℂ) w
  simpa only [mul_one, id_eq] using ((hasDerivAt_id w).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)

private lemma hasDerivAt_denom (g : GL (Fin 2) ℝ) (w : ℂ) :
    HasDerivAt (UpperHalfPlane.denom g) (g 1 0 : ℂ) w := by
  change HasDerivAt (fun z : ℂ ↦ (g 1 0 : ℂ) * z + (g 1 1 : ℂ)) (g 1 0 : ℂ) w
  simpa only [mul_one, id_eq] using ((hasDerivAt_id w).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)

private lemma hasDerivAt_moebius (g : GL (Fin 2) ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ UpperHalfPlane.num g z / UpperHalfPlane.denom g z)
      ((g.det.val : ℂ) / UpperHalfPlane.denom g w ^ 2) w := by
  refine ((hasDerivAt_num g w).div (hasDerivAt_denom g w)
    (UpperHalfPlane.denom_ne_zero_of_im g hw)).congr_deriv ?_
  have hnum : UpperHalfPlane.num g w = (g 0 0 : ℂ) * w + (g 0 1 : ℂ) := rfl
  have hdenom : UpperHalfPlane.denom g w = (g 1 0 : ℂ) * w + (g 1 1 : ℂ) := rfl
  rw [hnum, hdenom, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  push_cast; ring

private lemma contDiffOn_moebius (g : GL (Fin 2) ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℂ ↦ UpperHalfPlane.num g z / UpperHalfPlane.denom g z) upperSet := by
  have hn : ContDiffOn ℂ ∞ (UpperHalfPlane.num g) upperSet :=
    ((contDiffOn_const (c := (g 0 0 : ℂ))).mul contDiffOn_id).add
      (contDiffOn_const (c := (g 0 1 : ℂ)))
  have hd : ContDiffOn ℂ ∞ (UpperHalfPlane.denom g) upperSet :=
    ((contDiffOn_const (c := (g 1 0 : ℂ))).mul contDiffOn_id).add
      (contDiffOn_const (c := (g 1 1 : ℂ)))
  exact (hn.div hd fun w hw ↦
    UpperHalfPlane.denom_ne_zero_of_im g (ne_of_gt hw)).restrict_scalars ℝ

private lemma mapsTo_moebius_upperSet {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    Set.MapsTo (fun z : ℂ ↦ UpperHalfPlane.num g z / UpperHalfPlane.denom g z)
      upperSet upperSet := fun w hw ↦ by
  change 0 < (UpperHalfPlane.num g w / UpperHalfPlane.denom g w).im
  rw [UpperHalfPlane.moebius_im]
  exact div_pos (mul_pos hg hw) (UpperHalfPlane.normSq_denom_pos g (ne_of_gt hw))

private lemma isHolomorphic_denom_zpow (g : GL (Fin 2) ℝ) (n : ℤ) :
    IsHolomorphicOnUpperHalfPlane (fun τ : ℍ ↦ UpperHalfPlane.denom g τ ^ n) :=
  (isHolomorphicOnUpperHalfPlane_iff _).mpr (UpperHalfPlane.mdifferentiable_denom_zpow g n)

private lemma dUpperHalfPlane_denom_zpow (g : GL (Fin 2) ℝ) (n : ℤ) (τ : ℍ) :
    dUpperHalfPlane (fun z : ℍ ↦ UpperHalfPlane.denom g z ^ n) τ =
      (n : ℂ) * (g 1 0 : ℂ) * UpperHalfPlane.denom g τ ^ (n - 1) := by
  rw [dUpperHalfPlane_eq_deriv_of_holomorphic (isHolomorphic_denom_zpow g n) τ]
  have hev : ((fun z : ℍ ↦ UpperHalfPlane.denom g z ^ n) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ UpperHalfPlane.denom g w ^ n := by
    filter_upwards [upperSet_mem_nhds τ] with w hw
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rw [hev.deriv_eq, UpperHalfPlane.deriv_denom_zpow]

private lemma slash_apply_pos (k : ℤ) (f : ℍ → ℂ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (τ : ℍ) :
    (f ∣[k] g) τ =
      (g.det.val : ℂ) ^ (k - 1) * UpperHalfPlane.denom g τ ^ (-k) * f (g • τ) := by
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hg, ContinuousAlgEquiv.refl_apply,
    abs_of_pos hg]; ring

private lemma slash_eq_smul_denom_mul (k : ℤ) (f : ℍ → ℂ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    f ∣[k] g = ((g.det.val : ℂ) ^ (k - 1)) •
      ((fun z : ℍ ↦ UpperHalfPlane.denom g z ^ (-k)) * fun z : ℍ ↦ f (g • z)) := by
  ext z; simp [slash_apply_pos k f hg z, mul_assoc]

private lemma ofComplex_moebius_of_im_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {w : ℂ}
    (hw : 0 < w.im) :
    UpperHalfPlane.ofComplex (UpperHalfPlane.num g w / UpperHalfPlane.denom g w) =
      g • (⟨w, hw⟩ : ℍ) := by
  rw [← UpperHalfPlane.coe_smul_of_det_pos hg ⟨w, hw⟩, UpperHalfPlane.ofComplex_apply]

/-- `IsC1OnUpperHalfPlane` is preserved under precomposition with `g • ·` for `0 < det g`. -/
theorem IsC1OnUpperHalfPlane.comp_smul {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    IsC1OnUpperHalfPlane (fun τ : ℍ ↦ f (g • τ)) := by
  rw [isC1OnUpperHalfPlane_iff]
  refine (((isC1OnUpperHalfPlane_iff f).mp hf).comp ((contDiffOn_moebius g).of_le (by simp))
    (mapsTo_moebius_upperSet hg)).congr fun w hw ↦ ?_
  simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    ofComplex_moebius_of_im_pos hg hw]

/-- `IsC1OnUpperHalfPlane` is preserved under the weight-`k` slash action for `0 < det g`. -/
theorem IsC1OnUpperHalfPlane.slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    IsC1OnUpperHalfPlane (f ∣[k] g) := by
  rw [slash_eq_smul_denom_mul k f hg]
  exact ((isHolomorphic_denom_zpow g (-k)).isC1.mul (hf.comp_smul hg)).smul _

/-- `IsSmoothOnUpperHalfPlane` is preserved under precomposition with `g • ·` for `0 < det g`. -/
theorem IsSmoothOnUpperHalfPlane.comp_smul {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    IsSmoothOnUpperHalfPlane (fun τ : ℍ ↦ f (g • τ)) := by
  rw [isSmoothOnUpperHalfPlane_iff]
  refine (((isSmoothOnUpperHalfPlane_iff f).mp hf).comp (contDiffOn_moebius g)
    (mapsTo_moebius_upperSet hg)).congr fun w hw ↦ ?_
  simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    ofComplex_moebius_of_im_pos hg hw]

/-- `IsSmoothOnUpperHalfPlane` is preserved under the weight-`k` slash action for `0 < det g`. -/
theorem IsSmoothOnUpperHalfPlane.slash (k : ℤ) {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    IsSmoothOnUpperHalfPlane (f ∣[k] g) := by
  rw [slash_eq_smul_denom_mul k f hg]
  exact ((isHolomorphic_denom_zpow g (-k)).isSmooth.mul (hf.comp_smul hg)).smul _

private lemma wirtinger_comp_smul {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (τ : ℍ) :
    dUpperHalfPlane (fun z : ℍ ↦ f (g • z)) τ =
      dUpperHalfPlane f (g • τ) * ((g.det.val : ℂ) / UpperHalfPlane.denom g τ ^ 2) ∧
    dbarUpperHalfPlane (fun z : ℍ ↦ f (g • z)) τ =
      dbarUpperHalfPlane f (g • τ) * ((g.det.val : ℂ) / star (UpperHalfPlane.denom g τ) ^ 2) := by
  set φ : ℂ → ℂ := fun z ↦ UpperHalfPlane.num g z / UpperHalfPlane.denom g z
  set q : ℂ := (g.det.val : ℂ) / UpperHalfPlane.denom g τ ^ 2
  have hev : ((fun z : ℍ ↦ f (g • z)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      (f ∘ UpperHalfPlane.ofComplex) ∘ φ := by
    filter_upwards [upperSet_mem_nhds τ] with w hw
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, φ,
      ofComplex_moebius_of_im_pos hg hw]
  have hφτ : φ τ = ((g • τ : ℍ) : ℂ) := (UpperHalfPlane.coe_smul_of_det_pos hg τ).symm
  have hdF : HasFDerivAt (f ∘ UpperHalfPlane.ofComplex)
      (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) ((g • τ : ℍ) : ℂ)) (φ τ) := by
    rw [hφτ]; exact (differentiableAt_ofComplex_comp hf (g • τ)).hasFDerivAt
  have hdφ : HasFDerivAt φ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) q).restrictScalars ℝ)
      τ := (hasDerivAt_moebius g τ.im_ne_zero).hasFDerivAt.restrictScalars ℝ
  have hcomp := (hdF.comp (τ : ℂ) hdφ).fderiv
  have hf1 : fderiv ℝ ((fun z : ℍ ↦ f (g • z)) ∘ UpperHalfPlane.ofComplex) τ 1 =
      dUpperHalfPlane f (g • τ) * q + dbarUpperHalfPlane f (g • τ) * star q := by
    rw [hev.fderiv_eq, hcomp]
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using
      fderiv_apply_eq_wirtinger hf (g • τ) q
  have hfI : fderiv ℝ ((fun z : ℍ ↦ f (g • z)) ∘ UpperHalfPlane.ofComplex) τ I =
      dUpperHalfPlane f (g • τ) * (I * q) + dbarUpperHalfPlane f (g • τ) * (-I * star q) := by
    rw [hev.fderiv_eq, hcomp]
    have hIq : star (I * q) = -I * star q := by simp [star_mul', RCLike.star_def]
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, hIq] using
      fderiv_apply_eq_wirtinger hf (g • τ) (I * q)
  have hstar_q : star q = (g.det.val : ℂ) / star (UpperHalfPlane.denom g τ) ^ 2 := by
    simp [q, star_div₀, star_pow, RCLike.star_def]
  constructor
  · rw [dUpperHalfPlane_eq_fderiv (hf.comp_smul hg) τ, hf1, hfI]
    linear_combination -(2 : ℂ)⁻¹ * q * dUpperHalfPlane f (g • τ) * I_sq +
      (2 : ℂ)⁻¹ * star q * dbarUpperHalfPlane f (g • τ) * I_sq
  · rw [dbarUpperHalfPlane_eq_fderiv (hf.comp_smul hg) τ, hf1, hfI, hstar_q]
    linear_combination (2 : ℂ)⁻¹ * q * dUpperHalfPlane f (g • τ) * I_sq -
      (2 : ℂ)⁻¹ * ((g.det.val : ℂ) / star (UpperHalfPlane.denom g τ) ^ 2) *
        dbarUpperHalfPlane f (g • τ) * I_sq

private lemma im_smul_eq_div_denom_mul_star {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (τ : ℍ) :
    ((g • τ).im : ℂ) =
      (g.det.val : ℂ) * (τ.im : ℂ) /
        (UpperHalfPlane.denom g τ * star (UpperHalfPlane.denom g τ)) := by
  have hnorm : (Complex.normSq (UpperHalfPlane.denom g τ) : ℂ) =
      UpperHalfPlane.denom g τ * star (UpperHalfPlane.denom g τ) := by
    simpa [RCLike.star_def] using (Complex.mul_conj (UpperHalfPlane.denom g τ)).symm
  rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg, Complex.ofReal_div,
    Complex.ofReal_mul, hnorm]

/-- `GL₂⁺(ℝ)` slash equivariance of `maassLowering` on real `C¹` functions:
`L_τ(f ∣[k] g) = (det g) • ((L_τ f) ∣[k - 2] g)` for `0 < det g`. -/
theorem maassLowering_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) :
    maassLowering (f ∣[k] g) = (g.det.val : ℂ) • (maassLowering f ∣[k - 2] g) := by
  ext τ
  have hdet : (g.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hg)
  have hden : UpperHalfPlane.denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
  have hsden : star (UpperHalfPlane.denom g τ) ≠ 0 := star_ne_zero.mpr hden
  rw [slash_eq_smul_denom_mul k f hg,
    maassLowering_smul _ ((isHolomorphic_denom_zpow g (-k)).isC1.mul (hf.comp_smul hg)) τ,
    maassLowering_mul_of_holomorphic_left (isHolomorphic_denom_zpow g (-k)) (hf.comp_smul hg) τ,
    maassLowering_def (fun z : ℍ ↦ f (g • z)) τ, (wirtinger_comp_smul hf hg τ).2,
    Pi.smul_apply, smul_eq_mul, slash_apply_pos (k - 2) (maassLowering f) hg τ,
    maassLowering_def f (g • τ), im_smul_eq_div_denom_mul_star hg τ]
  have hzdet : (g.det.val : ℂ) ^ (k - 1) =
      (g.det.val : ℂ) ^ (k - 2 - 1) * (g.det.val : ℂ) ^ 2 := by
    rw [show k - 1 = k - 2 - 1 + (2 : ℤ) by omega, zpow_add₀ hdet, zpow_ofNat]
  have hzden : UpperHalfPlane.denom g τ ^ (-(k - 2)) =
      UpperHalfPlane.denom g τ ^ (-k) * UpperHalfPlane.denom g τ ^ 2 := by
    rw [show -(k - 2) = -k + (2 : ℤ) by omega, zpow_add₀ hden, zpow_ofNat]
  rw [hzdet, hzden]; field_simp [hdet, hden, hsden]

/-- `GL₂⁺(ℝ)` slash equivariance of `maassRaising` on real `C¹` functions:
`R_{τ, k}(f ∣[k] g) = (det g)⁻¹ • ((R_{τ, k} f) ∣[k + 2] g)` for `0 < det g`. -/
theorem maassRaising_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) :
    maassRaising (k : ℂ) (f ∣[k] g) =
      (g.det.val : ℂ)⁻¹ • (maassRaising (k : ℂ) f ∣[k + 2] g) := by
  ext τ
  have hdet : (g.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hg)
  have hden : UpperHalfPlane.denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
  have hsden : star (UpperHalfPlane.denom g τ) ≠ 0 := star_ne_zero.mpr hden
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  have hsden_eq : star (UpperHalfPlane.denom g τ) =
      UpperHalfPlane.denom g τ - 2 * I * (g 1 0 : ℂ) * (τ.im : ℂ) := by
    have hτ : star (τ : ℂ) = (τ : ℂ) - 2 * I * (τ.im : ℂ) := by
      conv_lhs => rw [← coe_re_add_im_mul_I τ]
      conv_rhs => rw [← coe_re_add_im_mul_I τ]
      simp only [star_add, star_mul', RCLike.star_def, conj_ofReal, conj_I]; ring
    simp only [UpperHalfPlane.denom, star_add, star_mul', hτ, RCLike.star_def, conj_ofReal]; ring
  rw [slash_eq_smul_denom_mul k f hg,
    maassRaising_smul _ _ ((isHolomorphic_denom_zpow g (-k)).isC1.mul (hf.comp_smul hg)) τ,
    maassRaising_def, dUpperHalfPlane_mul (isHolomorphic_denom_zpow g (-k)).isC1
      (hf.comp_smul hg) τ, dUpperHalfPlane_denom_zpow g (-k) τ, (wirtinger_comp_smul hf hg τ).1,
    Pi.smul_apply, smul_eq_mul, slash_apply_pos (k + 2) (maassRaising (k : ℂ) f) hg τ,
    maassRaising_def (k : ℂ) f (g • τ), im_smul_eq_div_denom_mul_star hg τ]
  simp only [Pi.mul_apply, Int.cast_neg]
  have hzdet : (g.det.val : ℂ) ^ (k + 2 - 1) =
      (g.det.val : ℂ) ^ (k - 1) * (g.det.val : ℂ) ^ 2 := by
    rw [show k + 2 - 1 = k - 1 + (2 : ℤ) by omega, zpow_add₀ hdet, zpow_ofNat]
  have hzden1 : UpperHalfPlane.denom g τ ^ (-k - 1) =
      UpperHalfPlane.denom g τ ^ (-(k + 2)) * UpperHalfPlane.denom g τ := by
    rw [← zpow_add_one₀ hden]; congr 1; omega
  have hzden2 : UpperHalfPlane.denom g τ ^ (-k) =
      UpperHalfPlane.denom g τ ^ (-(k + 2)) * UpperHalfPlane.denom g τ ^ 2 := by
    rw [show -k = -(k + 2) + (2 : ℤ) by omega, zpow_add₀ hden, zpow_ofNat]
  rw [hzdet, hzden1, hzden2]
  have him_ne : (g.det.val : ℂ) * (τ.im : ℂ) /
      (UpperHalfPlane.denom g τ * star (UpperHalfPlane.denom g τ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hdet him) (mul_ne_zero hden hsden)
  field_simp [hdet, hden, hsden, him, him_ne]; rw [hsden_eq]; ring

/-- `GL₂⁺(ℝ)` slash equivariance of `normMaassRaising` on real `C¹` functions (`0 < det g`). -/
theorem normMaassRaising_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    normMaassRaising (k : ℂ) (f ∣[k] g) =
      (g.det.val : ℂ)⁻¹ • (normMaassRaising (k : ℂ) f ∣[k + 2] g) := by
  ext τ
  have h1 := congrFun (maassRaising_slash k hf hg) τ
  simp only [normMaassRaising_def, slash_apply_pos _ _ hg, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  linear_combination (4 * Real.pi : ℂ)⁻¹ * h1

/-- `GL₂⁺(ℝ)` slash equivariance of `iterNormMaassRaising` on smooth functions (`0 < det g`). -/
theorem iterNormMaassRaising_slash (k : ℤ) (r : ℕ) {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    iterNormMaassRaising (k : ℂ) r (f ∣[k] g) =
      ((g.det.val : ℂ) ^ (-(r : ℤ))) • (iterNormMaassRaising (k : ℂ) r f ∣[k + 2 * (r : ℤ)] g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdet : (g.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hg)
    have hsm : IsSmoothOnUpperHalfPlane (iterNormMaassRaising (k : ℂ) r f ∣[k + 2 * (r : ℤ)] g) :=
      (hf.iterNormMaassRaising (k : ℂ) r).slash (k + 2 * (r : ℤ)) hg
    have hw : (k : ℂ) + 2 * (r : ℂ) = ((k + 2 * (r : ℤ) : ℤ) : ℂ) := by push_cast; ring
    ext τ
    rw [iterNormMaassRaising_succ, ih, normMaassRaising_smul _ _ hsm.isC1 τ, hw,
      congrFun (normMaassRaising_slash (k + 2 * (r : ℤ))
        (hf.iterNormMaassRaising (k : ℂ) r).isC1 hg) τ,
      ← hw, ← iterNormMaassRaising_succ]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (g.det.val : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) =
        (g.det.val : ℂ) ^ (-(r : ℤ)) * (g.det.val : ℂ)⁻¹ by
        rw [← zpow_neg_one, ← zpow_add₀ hdet]; congr 1; push_cast; omega,
      show k + 2 * (r : ℤ) + 2 = k + 2 * ((r + 1 : ℕ) : ℤ) by push_cast; omega]; ring

private lemma det_pos_toGL (γ : SL(2, ℝ)) : 0 < (γ : GL (Fin 2) ℝ).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]; simp

private lemma det_toGL_eq_one (γ : SL(2, ℝ)) : ((γ : GL (Fin 2) ℝ).det.val : ℂ) = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]; simp

/-- `SL₂(ℝ)` slash equivariance of `maassRaising` on real `C¹` functions. -/
theorem maassRaising_SL2R_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (γ : SL(2, ℝ)) :
    maassRaising (k : ℂ) (f ∣[k] (γ : GL (Fin 2) ℝ)) =
      maassRaising (k : ℂ) f ∣[k + 2] (γ : GL (Fin 2) ℝ) := by
  rw [maassRaising_slash k hf (det_pos_toGL γ), det_toGL_eq_one, inv_one, one_smul]

/-- `SL₂(ℝ)` slash equivariance of `normMaassRaising` on real `C¹` functions. -/
theorem normMaassRaising_SL2R_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (γ : SL(2, ℝ)) :
    normMaassRaising (k : ℂ) (f ∣[k] (γ : GL (Fin 2) ℝ)) =
      normMaassRaising (k : ℂ) f ∣[k + 2] (γ : GL (Fin 2) ℝ) := by
  rw [normMaassRaising_slash k hf (det_pos_toGL γ), det_toGL_eq_one, inv_one, one_smul]

/-- `SL₂(ℝ)` slash equivariance of `iterNormMaassRaising` on smooth functions. -/
theorem iterNormMaassRaising_SL2R_slash (k : ℤ) (r : ℕ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (γ : SL(2, ℝ)) :
    iterNormMaassRaising (k : ℂ) r (f ∣[k] (γ : GL (Fin 2) ℝ)) =
      iterNormMaassRaising (k : ℂ) r f ∣[k + 2 * (r : ℤ)] (γ : GL (Fin 2) ℝ) := by
  rw [iterNormMaassRaising_slash k r hf (det_pos_toGL γ), det_toGL_eq_one, one_zpow, one_smul]

/-- `SL₂(ℝ)` slash equivariance of `maassLowering` on real `C¹` functions. -/
theorem maassLowering_SL2R_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (γ : SL(2, ℝ)) :
    maassLowering (f ∣[k] (γ : GL (Fin 2) ℝ)) =
      maassLowering f ∣[k - 2] (γ : GL (Fin 2) ℝ) := by
  rw [maassLowering_slash k hf (det_pos_toGL γ), det_toGL_eq_one, one_smul]

/-- `SL₂(ℤ)` slash equivariance of `maassRaising` on real `C¹` functions. -/
theorem maassRaising_SL_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (γ : SL(2, ℤ)) :
    maassRaising (k : ℂ) (f ∣[k] γ) = maassRaising (k : ℂ) f ∣[k + 2] γ := by
  rw [ModularForm.SL_slash, ModularForm.SL_slash]; exact maassRaising_SL2R_slash k hf _

/-- `SL₂(ℤ)` slash equivariance of `normMaassRaising` on real `C¹` functions. -/
theorem normMaassRaising_SL_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (γ : SL(2, ℤ)) :
    normMaassRaising (k : ℂ) (f ∣[k] γ) = normMaassRaising (k : ℂ) f ∣[k + 2] γ := by
  rw [ModularForm.SL_slash, ModularForm.SL_slash]; exact normMaassRaising_SL2R_slash k hf _

/-- `SL₂(ℤ)` slash equivariance of `iterNormMaassRaising` on smooth functions. -/
theorem iterNormMaassRaising_SL_slash (k : ℤ) (r : ℕ) {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (γ : SL(2, ℤ)) :
    iterNormMaassRaising (k : ℂ) r (f ∣[k] γ) =
      iterNormMaassRaising (k : ℂ) r f ∣[k + 2 * (r : ℤ)] γ := by
  rw [ModularForm.SL_slash, ModularForm.SL_slash]; exact iterNormMaassRaising_SL2R_slash k r hf _

/-- `SL₂(ℤ)` slash equivariance of `maassLowering` on real `C¹` functions. -/
theorem maassLowering_SL_slash (k : ℤ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (γ : SL(2, ℤ)) :
    maassLowering (f ∣[k] γ) = maassLowering f ∣[k - 2] γ := by
  rw [ModularForm.SL_slash, ModularForm.SL_slash]; exact maassLowering_SL2R_slash k hf _

/-! ### 4. Explicit Evaluations and Non-Vacuity Witnesses -/

/-- The holomorphic Wirtinger derivative of `τ ↦ (τ : ℂ)` is identically `1`. -/
@[simp] theorem dUpperHalfPlane_coe (τ : ℍ) :
    dUpperHalfPlane (fun z : ℍ ↦ (z : ℂ)) τ = 1 := by
  have hhol : IsHolomorphicOnUpperHalfPlane (fun z : ℍ ↦ (z : ℂ)) :=
    (isHolomorphicOnUpperHalfPlane_iff _).mpr UpperHalfPlane.mdifferentiable_coe
  have hev : ((fun z : ℍ ↦ (z : ℂ)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)] id := by
    filter_upwards [upperSet_mem_nhds τ] with w hw
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rw [dUpperHalfPlane_eq_deriv_of_holomorphic hhol τ, hev.deriv_eq, deriv_id]

/-- Action of `maassRaising k` on powers of the imaginary part:
`R_{τ, k}((Im τ)^n) = (k + n) (Im τ)^(n - 1)`. -/
theorem maassRaising_im_zpow (k : ℂ) (n : ℤ) (τ : ℍ) :
    maassRaising k (fun z : ℍ ↦ (z.im : ℂ) ^ n) τ =
      (k + (n : ℂ)) * (τ.im : ℂ) ^ (n - 1) := by
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  rw [maassRaising_def, dUpperHalfPlane_im_zpow,
    show (τ.im : ℂ) ^ n = (τ.im : ℂ) ^ (n - 1) * (τ.im : ℂ) by
      rw [← zpow_add_one₀ him, sub_add_cancel]]
  field_simp [him]; rw [I_sq]; ring

/-- Action of `maassLowering` on powers of the imaginary part:
`L_τ((Im τ)^n) = n (Im τ)^(n + 1)`. -/
theorem maassLowering_im_zpow (n : ℤ) (τ : ℍ) :
    maassLowering (fun z : ℍ ↦ (z.im : ℂ) ^ n) τ =
      (n : ℂ) * (τ.im : ℂ) ^ (n + 1) := by
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  rw [maassLowering_def, dbarUpperHalfPlane_im_zpow,
    show (τ.im : ℂ) ^ (n + 1) = (τ.im : ℂ) ^ 2 * (τ.im : ℂ) ^ (n - 1) by
      rw [← zpow_ofNat, ← zpow_add₀ him]; congr 1; omega]
  linear_combination -(n : ℂ) * (τ.im : ℂ) ^ 2 * (τ.im : ℂ) ^ (n - 1) * I_sq

/-- Explicit evaluation of `maassLowering` on `τ ↦ Im τ` at `UpperHalfPlane.I`, witnessing
non-vanishing on non-holomorphic smooth functions. -/
theorem maassLowering_im_at_I :
    maassLowering (fun z : ℍ ↦ (z.im : ℂ)) UpperHalfPlane.I = 1 := by
  simpa [UpperHalfPlane.I_im] using maassLowering_im_zpow 1 UpperHalfPlane.I

/-- Explicit evaluation of `maassRaising k` on `τ ↦ (τ : ℂ)` at `UpperHalfPlane.I`:
`(R_{τ, k} id)(i) = (2 + k) i`. -/
theorem maassRaising_coe_at_I (k : ℂ) :
    maassRaising k (fun z : ℍ ↦ (z : ℂ)) UpperHalfPlane.I = (2 + k) * I := by
  simp only [maassRaising_def, dUpperHalfPlane_coe, UpperHalfPlane.I_im, UpperHalfPlane.coe_I,
    Complex.ofReal_one, div_one]; ring

/-- Explicit evaluation of the second iterated normalized Maass raising operator at weight `0` on
`τ ↦ (τ : ℂ)` at `UpperHalfPlane.I`: `(R̃^2_{τ, 0} id)(i) = i / (4 π^2)`. -/
theorem iterNormMaassRaising_two_coe_at_I :
    iterNormMaassRaising 0 2 (fun z : ℍ ↦ (z : ℂ)) UpperHalfPlane.I =
      I / (4 * (Real.pi : ℂ) ^ 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : iterNormMaassRaising 0 1 (fun z : ℍ ↦ (z : ℂ)) =
      fun _ ↦ (4 * Real.pi : ℂ)⁻¹ * (2 * I) := by
    ext z; simp [normMaassRaising_def, maassRaising_def]
  rw [iterNormMaassRaising_succ 0 1, h1]
  simp only [Nat.cast_one, mul_one, zero_add, normMaassRaising_const, UpperHalfPlane.I_im,
    Complex.ofReal_one, div_one]
  field_simp [hpi]; ring

end ModularForm
