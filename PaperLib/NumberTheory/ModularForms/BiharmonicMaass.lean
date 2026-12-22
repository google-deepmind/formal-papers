module

public import PaperLib.NumberTheory.ModularForms.MockModular

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Biharmonic Maass Forms and Wirtinger Factorizations

Layer 3 analytic theory on the Poincaré upper half-plane `ℍ` for `C⁴` functions, Wirtinger
factorizations of the hyperbolic and weight-`k` Laplacians, the `GL(2, ℝ)⁺` weight-`2` slash
transformation of `∂/∂τ`, and biharmonic Maass forms `IsBiharmonicMaassForm` annihilated by
`Δ_k^2`.

## Main declarations

- `ModularForm.IsC4OnUpperHalfPlane`: real `C⁴` regularity on `ℍ`, closure under `+`, `-`, `•`,
  and embeddings into `IsC2OnUpperHalfPlane` and `IsC1OnUpperHalfPlane`.
- `ModularForm.isHolomorphicOnUpperHalfPlane_of_dbar_eq_zero`: `C¹` functions annihilated by
  `∂/∂τ̄` are holomorphic on `ℍ`.
- `ModularForm.hyperbolicLaplacian_eq_neg_four_mul_dbar_d`, `ModularForm.dbarUpperHalfPlane_conj`,
  `ModularForm.xiOperator_two_sub_comp_xiOperator`,
  `ModularForm.xiOperator_zero_comp_xiOperator_two`,
  `ModularForm.xiOperator_zero_comp_xiOperator_two_twice`,
  `ModularForm.xiOperator_two_two_mul_I_dUpperHalfPlane`,
  `ModularForm.xiOperator_zero_comp_two_two_mul_I_dUpperHalfPlane`,
  `ModularForm.biharmonic_two_mul_I_dUpperHalfPlane`: unconditional Wirtinger–Laplacian
  factorizations and `ξ_0 ∘ ξ_2 = -Δ_2` identities via Schwarz mixed-partial symmetry.
- `ModularForm.dUpperHalfPlane_comp_moebius`, `ModularForm.dUpperHalfPlane_slash_two_of_invariant`:
  weight-`2` automorphy of `∂h / ∂τ` and `2i ∂h / ∂τ` for `GL(2, ℝ)⁺`- and `SL(2, ℤ)`-invariant `C¹`
  functions.
- `ModularForm.IsBiharmonicMaassForm`, `ModularForm.IsHarmonicWeakMaassForm.isBiharmonicMaassForm`,
  `ModularForm.isBiharmonicMaassForm_zpowers_T_inv_im_mul_log_im`,
  `ModularForm.not_isHarmonicWeakMaassForm_zpowers_T_inv_im_mul_log_im`,
  `ModularForm.not_isBiharmonicMaassForm_top_coe`: weight-`k` biharmonic Maass forms, linear
  closure, subgroup monotonicity, and strict non-harmonic and negative witnesses.

## References

* James Cogdell, Jay Jorgenson, Lejla Smajlovic, *Kronecker limit functions and an extension of
  the Rohrlich-Jensen formula*, arXiv:2101.09599 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Matrix.SpecialLinearGroup
open scoped ContDiff Manifold MatrixGroups ModularForm Topology UpperHalfPlane

namespace ModularForm

/-! ### 1. `C⁴` Regularity and Derivative Regularity Propagation -/

/-- A function `f : ℍ → ℂ` is `C⁴` on `ℍ` if `f ∘ UpperHalfPlane.ofComplex` is real `C⁴` on
`{w : ℂ | 0 < w.im}`. -/
def IsC4OnUpperHalfPlane (f : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ 4 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}

/-- Unfolding characterization of `IsC4OnUpperHalfPlane` in terms of `ContDiffOn ℝ 4`. -/
theorem isC4OnUpperHalfPlane_iff (f : ℍ → ℂ) :
    IsC4OnUpperHalfPlane f ↔ ContDiffOn ℝ 4 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
  Iff.rfl

/-- Every `C⁴` function on `ℍ` is `C²` on `ℍ`. -/
theorem IsC4OnUpperHalfPlane.isC2 {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f) :
    IsC2OnUpperHalfPlane f :=
  (isC2OnUpperHalfPlane_iff f).mpr (((isC4OnUpperHalfPlane_iff f).mp hf).of_le (by norm_num))

/-- Every `C⁴` function on `ℍ` is `C¹` on `ℍ`. -/
theorem IsC4OnUpperHalfPlane.isC1 {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane f := hf.isC2.isC1

/-- Every smooth (`C^∞`) function on `ℍ` is `C⁴` on `ℍ`. -/
theorem IsSmoothOnUpperHalfPlane.isC4 {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsC4OnUpperHalfPlane f :=
  (isC4OnUpperHalfPlane_iff f).mpr (((isSmoothOnUpperHalfPlane_iff f).mp hf).of_le (by simp))

/-- Every holomorphic function on `ℍ` is real `C⁴` on `ℍ`. -/
theorem IsHolomorphicOnUpperHalfPlane.isC4 {f : ℍ → ℂ} (hf : IsHolomorphicOnUpperHalfPlane f) :
    IsC4OnUpperHalfPlane f := hf.isSmooth.isC4

/-- Every constant function on `ℍ` is `C⁴` on `ℍ`. -/
theorem isC4OnUpperHalfPlane_const (c : ℂ) : IsC4OnUpperHalfPlane (fun _ ↦ c) :=
  (isC4OnUpperHalfPlane_iff _).mpr contDiffOn_const

/-- The zero function on `ℍ` is `C⁴` on `ℍ`. -/
theorem isC4OnUpperHalfPlane_zero : IsC4OnUpperHalfPlane (0 : ℍ → ℂ) := isC4OnUpperHalfPlane_const 0

/-- Closure of `C⁴` functions on `ℍ` under addition. -/
theorem IsC4OnUpperHalfPlane.add {f g : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f)
    (hg : IsC4OnUpperHalfPlane g) : IsC4OnUpperHalfPlane (f + g) :=
  (isC4OnUpperHalfPlane_iff _).mpr
    (((isC4OnUpperHalfPlane_iff f).mp hf).add ((isC4OnUpperHalfPlane_iff g).mp hg))

/-- Closure of `C⁴` functions on `ℍ` under `ℂ`-scalar multiplication. -/
theorem IsC4OnUpperHalfPlane.smul (c : ℂ) {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f) :
    IsC4OnUpperHalfPlane (c • f) :=
  (isC4OnUpperHalfPlane_iff _).mpr (contDiffOn_const.smul ((isC4OnUpperHalfPlane_iff f).mp hf))

/-- Closure of `C⁴` functions on `ℍ` under negation. -/
theorem IsC4OnUpperHalfPlane.neg {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f) :
    IsC4OnUpperHalfPlane (-f) :=
  (isC4OnUpperHalfPlane_iff _).mpr (((isC4OnUpperHalfPlane_iff f).mp hf).neg)

/-- Closure of `C⁴` functions on `ℍ` under subtraction. -/
theorem IsC4OnUpperHalfPlane.sub {f g : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f)
    (hg : IsC4OnUpperHalfPlane g) : IsC4OnUpperHalfPlane (f - g) :=
  (isC4OnUpperHalfPlane_iff _).mpr
    (((isC4OnUpperHalfPlane_iff f).mp hf).sub ((isC4OnUpperHalfPlane_iff g).mp hg))

private lemma isC1OnUpperHalfPlane_smul (c : ℂ) {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (c • f) :=
  (isC1OnUpperHalfPlane_iff _).mpr (contDiffOn_const.smul ((isC1OnUpperHalfPlane_iff f).mp hf))

private lemma isC1OnUpperHalfPlane_mul {f g : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hg : IsC1OnUpperHalfPlane g) : IsC1OnUpperHalfPlane (f * g) :=
  (isC1OnUpperHalfPlane_iff _).mpr
    (((isC1OnUpperHalfPlane_iff f).mp hf).mul ((isC1OnUpperHalfPlane_iff g).mp hg))

private lemma contDiffAt_of_contDiffOn {n : ℕ∞} {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ n G {w : ℂ | 0 < w.im}) {w : ℂ} (hw : 0 < w.im) : ContDiffAt ℝ n G w :=
  hG.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)

private lemma contDiffOn_fderiv_apply {n m : ℕ∞} {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ n G {w : ℂ | 0 < w.im}) (hmn : (m : WithTop ℕ∞) + 1 ≤ n) (v : ℂ) :
    ContDiffOn ℝ m (fun w ↦ fderiv ℝ G w v) {w : ℂ | 0 < w.im} := fun _w hw ↦
  (((contDiffAt_of_contDiffOn hG hw).fderiv_right hmn).clm_apply contDiffAt_const).contDiffWithinAt

private lemma hasDerivAt_xSlice (y t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) 1 t := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * I)

private lemma hasDerivAt_ySlice (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) I t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)

private lemma deriv_line_eq_fderiv {G : ℂ → ℂ} {n : ℕ∞}
    (hG : ContDiffOn ℝ n G {w : ℂ | 0 < w.im}) (hn : 1 ≤ n) {x y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦ G ((t : ℂ) + (y : ℂ) * I)) x = fderiv ℝ G ((x : ℂ) + (y : ℂ) * I) 1 ∧
      deriv (fun t : ℝ ↦ G ((x : ℂ) + (t : ℂ) * I)) y = fderiv ℝ G ((x : ℂ) + (y : ℂ) * I) I := by
  have hd : DifferentiableAt ℝ G ((x : ℂ) + (y : ℂ) * I) :=
    (contDiffAt_of_contDiffOn hG (by simp [hy])).differentiableAt
      (by exact_mod_cast (zero_lt_one.trans_le hn).ne')
  exact ⟨(hd.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_xSlice y x)).deriv,
    (hd.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_ySlice x y)).deriv⟩

private lemma deriv_slice_fderiv_eq {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G {w : ℂ | 0 < w.im}) {x y : ℝ} (hy : 0 < y) (v : ℂ) :
    deriv (fun t : ℝ ↦ fderiv ℝ G ((t : ℂ) + (y : ℂ) * I) v) x =
        fderiv ℝ (fderiv ℝ G) ((x : ℂ) + (y : ℂ) * I) 1 v ∧
      deriv (fun t : ℝ ↦ fderiv ℝ G ((x : ℂ) + (t : ℂ) * I) v) y =
        fderiv ℝ (fderiv ℝ G) ((x : ℂ) + (y : ℂ) * I) I v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) ((x : ℂ) + (y : ℂ) * I) :=
    ((contDiffAt_of_contDiffOn hG (by simp [hy])).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hev := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp _ hd.hasFDerivAt
  exact ⟨by simpa [Function.comp_def] using (hev.comp_hasDerivAt x (hasDerivAt_xSlice y x)).deriv,
    by simpa [Function.comp_def] using (hev.comp_hasDerivAt y (hasDerivAt_ySlice x y)).deriv⟩

private lemma deriv_deriv_slice_eq {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G {w : ℂ | 0 < w.im}) {x y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun t : ℝ ↦ G ((t : ℂ) + (y : ℂ) * I))) x =
        fderiv ℝ (fderiv ℝ G) ((x : ℂ) + (y : ℂ) * I) 1 1 ∧
      deriv (deriv (fun t : ℝ ↦ G ((x : ℂ) + (t : ℂ) * I))) y =
        fderiv ℝ (fderiv ℝ G) ((x : ℂ) + (y : ℂ) * I) I I := by
  have hx : deriv (fun t : ℝ ↦ G ((t : ℂ) + (y : ℂ) * I)) =
      fun t : ℝ ↦ fderiv ℝ G ((t : ℂ) + (y : ℂ) * I) 1 :=
    funext fun t ↦ (deriv_line_eq_fderiv hG (by norm_num) hy).1
  have hy' : deriv (fun t : ℝ ↦ G ((x : ℂ) + (t : ℂ) * I)) =ᶠ[𝓝 y]
      fun t : ℝ ↦ fderiv ℝ G ((x : ℂ) + (t : ℂ) * I) I := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact (deriv_line_eq_fderiv hG (by norm_num) ht).2
  exact ⟨by rw [hx, (deriv_slice_fderiv_eq hG hy 1).1],
    by rw [hy'.deriv_eq, (deriv_slice_fderiv_eq hG hy I).2]⟩

private lemma dbarUpperHalfPlane_eq_fderiv {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) {w : ℂ}
    (hw : 0 < w.im) :
    dbarUpperHalfPlane f (UpperHalfPlane.ofComplex w) =
      (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) w 1 +
        I * fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) w I) := by
  have hG : ContDiffOn ℝ 1 (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    (isC1OnUpperHalfPlane_iff f).mp hf
  have hre : (UpperHalfPlane.ofComplex w).re = w.re := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have him : (UpperHalfPlane.ofComplex w).im = w.im := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rw [dbarUpperHalfPlane_def, hre, him, (deriv_line_eq_fderiv hG le_rfl hw).1,
    (deriv_line_eq_fderiv hG le_rfl hw).2, Complex.re_add_im]

private lemma dUpperHalfPlane_eq_fderiv {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) {w : ℂ}
    (hw : 0 < w.im) :
    dUpperHalfPlane f (UpperHalfPlane.ofComplex w) =
      (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) w 1 -
        I * fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) w I) := by
  have hG : ContDiffOn ℝ 1 (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    (isC1OnUpperHalfPlane_iff f).mp hf
  have hre : (UpperHalfPlane.ofComplex w).re = w.re := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have him : (UpperHalfPlane.ofComplex w).im = w.im := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  rw [dUpperHalfPlane_def, hre, him, (deriv_line_eq_fderiv hG le_rfl hw).1,
    (deriv_line_eq_fderiv hG le_rfl hw).2, Complex.re_add_im]

private lemma contDiffOn_im_zpow (n : ℕ∞) (k : ℤ) :
    ContDiffOn ℝ n (fun w : ℂ ↦ (w.im : ℂ) ^ k) {w : ℂ | 0 < w.im} := by
  have him : ContDiff ℝ n (fun w : ℂ ↦ (w.im : ℂ)) :=
    (Complex.ofRealCLM.comp Complex.imCLM).contDiff
  cases k with
  | ofNat m => simpa using him.contDiffOn.pow m
  | negSucc m =>
    simp only [zpow_negSucc]
    exact (him.contDiffOn.pow (m + 1)).inv fun w hw ↦
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hw))

private lemma contDiffOn_dbar_of_contDiffOn {n m : ℕ∞} {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ n (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    (hm1 : (1 : ℕ∞) ≤ n) (hmn : (m : WithTop ℕ∞) + 1 ≤ n) :
    ContDiffOn ℝ m (dbarUpperHalfPlane f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} := by
  have hf1 : IsC1OnUpperHalfPlane f :=
    (isC1OnUpperHalfPlane_iff f).mpr (hf.of_le (by exact_mod_cast hm1))
  exact (contDiffOn_const.mul ((contDiffOn_fderiv_apply hf hmn 1).add
    (contDiffOn_const.mul (contDiffOn_fderiv_apply hf hmn I)))).congr fun w hw ↦ by
    simpa [Function.comp_apply] using dbarUpperHalfPlane_eq_fderiv hf1 hw

private lemma contDiffOn_d_of_contDiffOn {n m : ℕ∞} {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ n (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    (hm1 : (1 : ℕ∞) ≤ n) (hmn : (m : WithTop ℕ∞) + 1 ≤ n) :
    ContDiffOn ℝ m (dUpperHalfPlane f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} := by
  have hf1 : IsC1OnUpperHalfPlane f :=
    (isC1OnUpperHalfPlane_iff f).mpr (hf.of_le (by exact_mod_cast hm1))
  exact (contDiffOn_const.mul ((contDiffOn_fderiv_apply hf hmn 1).sub
    (contDiffOn_const.mul (contDiffOn_fderiv_apply hf hmn I)))).congr fun w hw ↦ by
    simpa [Function.comp_apply] using dUpperHalfPlane_eq_fderiv hf1 hw

/-- If `f` is `C²` on `ℍ`, then `∂f / ∂τ̄` is `C¹` on `ℍ`. -/
theorem IsC2OnUpperHalfPlane.dbar {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (dbarUpperHalfPlane f) :=
  (isC1OnUpperHalfPlane_iff _).mpr
    (contDiffOn_dbar_of_contDiffOn ((isC2OnUpperHalfPlane_iff f).mp hf) (by norm_num) (by norm_num))

/-- If `f` is `C²` on `ℍ`, then `∂f / ∂τ` is `C¹` on `ℍ`. -/
theorem IsC2OnUpperHalfPlane.d {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (dUpperHalfPlane f) :=
  (isC1OnUpperHalfPlane_iff _).mpr
    (contDiffOn_d_of_contDiffOn ((isC2OnUpperHalfPlane_iff f).mp hf) (by norm_num) (by norm_num))

/-- If `f` is `C⁴` on `ℍ`, then `∂f / ∂τ̄` is `C²` on `ℍ`. -/
theorem IsC4OnUpperHalfPlane.dbar {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f) :
    IsC2OnUpperHalfPlane (dbarUpperHalfPlane f) :=
  (isC2OnUpperHalfPlane_iff _).mpr
    (contDiffOn_dbar_of_contDiffOn ((isC4OnUpperHalfPlane_iff f).mp hf) (by norm_num) (by norm_num))

/-- If `f` is `C⁴` on `ℍ`, then `∂f / ∂τ` is `C²` on `ℍ`. -/
theorem IsC4OnUpperHalfPlane.d {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f) :
    IsC2OnUpperHalfPlane (dUpperHalfPlane f) :=
  (isC2OnUpperHalfPlane_iff _).mpr
    (contDiffOn_d_of_contDiffOn ((isC4OnUpperHalfPlane_iff f).mp hf) (by norm_num) (by norm_num))

/-- If `f` is `C²` on `ℍ`, then `ξ_k f` is `C¹` on `ℍ`. -/
theorem IsC2OnUpperHalfPlane.xi_isC1 (k : ℤ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) :
    IsC1OnUpperHalfPlane (xiOperator k f) := by
  rw [isC1OnUpperHalfPlane_iff]
  have hdbar : ContDiffOn ℝ 1 (Complex.conjCLE ∘ (dbarUpperHalfPlane f ∘ UpperHalfPlane.ofComplex))
      {w : ℂ | 0 < w.im} :=
    Complex.conjCLE.contDiff.comp_contDiffOn ((isC1OnUpperHalfPlane_iff _).mp hf.dbar)
  refine (((contDiffOn_const (c := (2 * I : ℂ))).mul (contDiffOn_im_zpow 1 k)).mul hdbar).congr
    fun w hw ↦ ?_
  simp only [Function.comp_apply, xiOperator_def, UpperHalfPlane.ofComplex_apply_of_im_pos hw]; rfl

/-- If `f` is `C⁴` on `ℍ`, then `ξ_k f` is `C²` on `ℍ`. -/
theorem IsC4OnUpperHalfPlane.xi_isC2 (k : ℤ) {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f) :
    IsC2OnUpperHalfPlane (xiOperator k f) := by
  rw [isC2OnUpperHalfPlane_iff]
  have hdbar : ContDiffOn ℝ 2 (Complex.conjCLE ∘ (dbarUpperHalfPlane f ∘ UpperHalfPlane.ofComplex))
      {w : ℂ | 0 < w.im} :=
    Complex.conjCLE.contDiff.comp_contDiffOn ((isC2OnUpperHalfPlane_iff _).mp hf.dbar)
  refine (((contDiffOn_const (c := (2 * I : ℂ))).mul (contDiffOn_im_zpow 2 k)).mul hdbar).congr
    fun w hw ↦ ?_
  simp only [Function.comp_apply, xiOperator_def, UpperHalfPlane.ofComplex_apply_of_im_pos hw]; rfl

/-- Every `C¹` function on `ℍ` with vanishing `∂ / ∂τ̄` is holomorphic on `ℍ`. -/
theorem isHolomorphicOnUpperHalfPlane_of_dbar_eq_zero {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f)
    (hdbar : ∀ τ : ℍ, dbarUpperHalfPlane f τ = 0) : IsHolomorphicOnUpperHalfPlane f := by
  rw [isHolomorphicOnUpperHalfPlane_iff_differentiableOn]
  intro w hw
  have hG : ContDiffOn ℝ 1 (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    (isC1OnUpperHalfPlane_iff f).mp hf
  have hdiff : DifferentiableAt ℝ (f ∘ UpperHalfPlane.ofComplex) w :=
    (contDiffAt_of_contDiffOn hG hw).differentiableAt one_ne_zero
  set L : ℂ →L[ℝ] ℂ := fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) w
  have h0 : (2 : ℂ)⁻¹ * (L 1 + I * L I) = 0 := by
    simpa [L, dbarUpperHalfPlane_eq_fderiv hf hw] using hdbar (UpperHalfPlane.ofComplex w)
  have hLI : L I = I * L 1 := by
    have h1 : L 1 + I * L I = 0 := by simpa using congrArg ((2 : ℂ) * ·) h0
    linear_combination -I * h1 + L I * I_sq
  have hL : (ContinuousLinearMap.toSpanSingleton ℂ (L 1)).restrictScalars ℝ = L := by
    ext1 z
    change z * L 1 = L z
    have hz : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
    have hlhs : z * L 1 = (z.re : ℂ) * L 1 + (z.im : ℂ) * (I * L 1) := by
      conv_lhs => rw [← Complex.re_add_im z]
      ring
    conv_rhs => rw [hz]
    rw [map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul, hLI, hlhs]
  have hfd : HasFDerivAt (f ∘ UpperHalfPlane.ofComplex) L w := hdiff.hasFDerivAt
  rw [← hL, hasFDerivAt_iff_isLittleO_nhds_zero] at hfd
  have hC : HasDerivAt (f ∘ UpperHalfPlane.ofComplex) (L 1) w :=
    hasDerivAt_iff_isLittleO_nhds_zero.mpr (by simpa using hfd)
  exact hC.differentiableAt.differentiableWithinAt

/-! ### 2. Wirtinger–Laplacian Factorizations and Shadow Identities -/

/-- Conjugate relation for Wirtinger derivatives: `∂(conj f)/∂τ̄ = conj(∂f/∂τ)` for `C¹` `f`. -/
theorem dbarUpperHalfPlane_conj {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dbarUpperHalfPlane (fun z ↦ star (f z)) τ = star (dUpperHalfPlane f τ) := by
  have hG : ContDiffOn ℝ 1 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
    (isC1OnUpperHalfPlane_iff f).mp hf
  have hdx : DifferentiableAt ℝ
      (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re :=
    ((contDiffAt_of_contDiffOn hG (by simp [τ.im_pos])).comp τ.re
      ((Complex.ofRealCLM.contDiff.contDiffAt).add contDiffAt_const)).differentiableAt one_ne_zero
  have hdy : DifferentiableAt ℝ
      (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im :=
    ((contDiffAt_of_contDiffOn hG (by simp [τ.im_pos])).comp τ.im
      (contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt).mul
        contDiffAt_const))).differentiableAt one_ne_zero
  have hcx : deriv (fun x : ℝ ↦ ((fun z ↦ star (f z)) ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (τ.im : ℂ) * I)) τ.re =
      star (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (τ.im : ℂ) * I)) τ.re) :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ.re hdx.hasDerivAt).deriv
  have hcy : deriv (fun y : ℝ ↦ ((fun z ↦ star (f z)) ∘ UpperHalfPlane.ofComplex)
      ((τ.re : ℂ) + (y : ℂ) * I)) τ.im =
      star (deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex)
      ((τ.re : ℂ) + (y : ℂ) * I)) τ.im) :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ.im hdy.hasDerivAt).deriv
  rw [dbarUpperHalfPlane_def, dUpperHalfPlane_def, hcx, hcy]
  simp only [Complex.star_def, map_mul, map_sub, map_inv₀, conj_I, map_ofNat]
  ring

/-- Conjugate relation `∂(conj f)/∂τ = conj(∂f/∂τ̄)` for `C¹` `f`. -/
theorem dUpperHalfPlane_conj {f : ℍ → ℂ} (hf : IsC1OnUpperHalfPlane f) (τ : ℍ) :
    dUpperHalfPlane (fun z ↦ star (f z)) τ = star (dbarUpperHalfPlane f τ) := by
  have hfbar : IsC1OnUpperHalfPlane (fun z ↦ star (f z)) :=
    (isC1OnUpperHalfPlane_iff _).mpr
      (Complex.conjCLE.contDiff.comp_contDiffOn ((isC1OnUpperHalfPlane_iff f).mp hf))
  simpa [star_star] using (congrArg star (dbarUpperHalfPlane_conj hfbar τ)).symm

private lemma deriv_slices_linear_fderiv {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 2 G {w : ℂ | 0 < w.im}) (a : ℂ) (τ : ℍ) :
    deriv (fun x : ℝ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G ((x : ℂ) + (τ.im : ℂ) * I) 1 +
        a * fderiv ℝ G ((x : ℂ) + (τ.im : ℂ) * I) I)) τ.re =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ G) (τ : ℂ) 1 1 +
        a * fderiv ℝ (fderiv ℝ G) (τ : ℂ) 1 I) ∧
    deriv (fun y : ℝ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G ((τ.re : ℂ) + (y : ℂ) * I) 1 +
        a * fderiv ℝ G ((τ.re : ℂ) + (y : ℂ) * I) I)) τ.im =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ G) (τ : ℂ) I 1 +
        a * fderiv ℝ (fderiv ℝ G) (τ : ℂ) I I) := by
  have h1 := contDiffOn_fderiv_apply hG (m := 1) (n := 2) (by norm_num) 1
  have hI := contDiffOn_fderiv_apply hG (m := 1) (n := 2) (by norm_num) I
  have hτ : (τ.re : ℂ) + (τ.im : ℂ) * I = (τ : ℂ) := Complex.re_add_im (τ : ℂ)
  have hd_x (v : ℂ) (hv : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ G w v) {w : ℂ | 0 < w.im}) :
      DifferentiableAt ℝ (fun x : ℝ ↦ fderiv ℝ G ((x : ℂ) + (τ.im : ℂ) * I) v) τ.re :=
    ((contDiffAt_of_contDiffOn hv (by simp [τ.im_pos])).comp τ.re
      ((Complex.ofRealCLM.contDiff.contDiffAt).add contDiffAt_const)).differentiableAt one_ne_zero
  have hd_y (v : ℂ) (hv : ContDiffOn ℝ 1 (fun w ↦ fderiv ℝ G w v) {w : ℂ | 0 < w.im}) :
      DifferentiableAt ℝ (fun y : ℝ ↦ fderiv ℝ G ((τ.re : ℂ) + (y : ℂ) * I) v) τ.im :=
    ((contDiffAt_of_contDiffOn hv (by simp [τ.im_pos])).comp τ.im
      (contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt).mul
        contDiffAt_const))).differentiableAt one_ne_zero
  have hx1 := (hd_x 1 h1).hasDerivAt
  have hxI := (hd_x I hI).hasDerivAt
  have hy1 := (hd_y 1 h1).hasDerivAt
  have hyI := (hd_y I hI).hasDerivAt
  rw [(deriv_slice_fderiv_eq hG τ.im_pos 1).1, hτ] at hx1
  rw [(deriv_slice_fderiv_eq hG τ.im_pos I).1, hτ] at hxI
  rw [(deriv_slice_fderiv_eq hG τ.im_pos 1).2, hτ] at hy1
  rw [(deriv_slice_fderiv_eq hG τ.im_pos I).2, hτ] at hyI
  exact ⟨((hx1.add (hxI.const_mul a)).const_mul (2 : ℂ)⁻¹).deriv,
    ((hy1.add (hyI.const_mul a)).const_mul (2 : ℂ)⁻¹).deriv⟩

private lemma dbar_d_eq_quarter_laplacian {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    dbarUpperHalfPlane (dUpperHalfPlane f) τ =
      (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex)) (τ : ℂ) 1 1 +
        fderiv ℝ (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex)) (τ : ℂ) I I) := by
  set G := f ∘ UpperHalfPlane.ofComplex
  have hG : ContDiffOn ℝ 2 G {w : ℂ | 0 < w.im} := (isC2OnUpperHalfPlane_iff f).mp hf
  have hsymm : fderiv ℝ (fderiv ℝ G) (τ : ℂ) 1 I = fderiv ℝ (fderiv ℝ G) (τ : ℂ) I 1 :=
    (contDiffAt_of_contDiffOn hG τ.im_pos).isSymmSndFDerivAt (by norm_num) 1 I
  have hlin := deriv_slices_linear_fderiv hG (-I) τ
  have hx_eq : (fun x : ℝ ↦ (dUpperHalfPlane f ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (τ.im : ℂ) * I)) =
      fun x : ℝ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G ((x : ℂ) + (τ.im : ℂ) * I) 1 +
        (-I) * fderiv ℝ G ((x : ℂ) + (τ.im : ℂ) * I) I) := by
    ext x; rw [Function.comp_apply, dUpperHalfPlane_eq_fderiv hf.isC1 (by simp [τ.im_pos])]; ring
  have hy_ev : (fun y : ℝ ↦ (dUpperHalfPlane f ∘ UpperHalfPlane.ofComplex)
      ((τ.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 τ.im]
      fun y : ℝ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G ((τ.re : ℂ) + (y : ℂ) * I) 1 +
        (-I) * fderiv ℝ G ((τ.re : ℂ) + (y : ℂ) * I) I) := by
    filter_upwards [isOpen_Ioi.mem_nhds τ.im_pos] with y hy0
    rw [Function.comp_apply, dUpperHalfPlane_eq_fderiv hf.isC1 (by simp [show 0 < y from hy0])]
    ring
  rw [dbarUpperHalfPlane_def, hx_eq, hy_ev.deriv_eq, hlin.1, hlin.2, hsymm]
  linear_combination (-(4 : ℂ)⁻¹ * fderiv ℝ (fderiv ℝ G) (τ : ℂ) I I) * I_sq

private lemma d_dbar_eq_quarter_laplacian {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    dUpperHalfPlane (dbarUpperHalfPlane f) τ =
      (4 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex)) (τ : ℂ) 1 1 +
        fderiv ℝ (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex)) (τ : ℂ) I I) := by
  set G := f ∘ UpperHalfPlane.ofComplex
  have hG : ContDiffOn ℝ 2 G {w : ℂ | 0 < w.im} := (isC2OnUpperHalfPlane_iff f).mp hf
  have hsymm : fderiv ℝ (fderiv ℝ G) (τ : ℂ) 1 I = fderiv ℝ (fderiv ℝ G) (τ : ℂ) I 1 :=
    (contDiffAt_of_contDiffOn hG τ.im_pos).isSymmSndFDerivAt (by norm_num) 1 I
  have hlin := deriv_slices_linear_fderiv hG I τ
  have hx_eq : (fun x : ℝ ↦ (dbarUpperHalfPlane f ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (τ.im : ℂ) * I)) =
      fun x : ℝ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G ((x : ℂ) + (τ.im : ℂ) * I) 1 +
        I * fderiv ℝ G ((x : ℂ) + (τ.im : ℂ) * I) I) := by
    ext x; exact dbarUpperHalfPlane_eq_fderiv hf.isC1 (by simp [τ.im_pos])
  have hy_ev : (fun y : ℝ ↦ (dbarUpperHalfPlane f ∘ UpperHalfPlane.ofComplex)
      ((τ.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 τ.im]
      fun y : ℝ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G ((τ.re : ℂ) + (y : ℂ) * I) 1 +
        I * fderiv ℝ G ((τ.re : ℂ) + (y : ℂ) * I) I) := by
    filter_upwards [isOpen_Ioi.mem_nhds τ.im_pos] with y hy0
    exact dbarUpperHalfPlane_eq_fderiv hf.isC1 (by simp [show 0 < y from hy0])
  rw [dUpperHalfPlane_def, hx_eq, hy_ev.deriv_eq, hlin.1, hlin.2, hsymm]
  linear_combination (-(4 : ℂ)⁻¹ * fderiv ℝ (fderiv ℝ G) (τ : ℂ) I I) * I_sq

/-- Factorization of the hyperbolic Laplacian via Wirtinger derivatives: for every `C²` function
`f : ℍ → ℂ`, `Δ_hyp f = -4 y² ∂_{τ̄} ∂_τ f`. -/
theorem hyperbolicLaplacian_eq_neg_four_mul_dbar_d {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (τ : ℍ) :
    hyperbolicLaplacian f τ = -4 * (τ.im : ℂ) ^ 2 * dbarUpperHalfPlane (dUpperHalfPlane f) τ := by
  have hG : ContDiffOn ℝ 2 (f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
    (isC2OnUpperHalfPlane_iff f).mp hf
  have hτ : (τ.re : ℂ) + (τ.im : ℂ) * I = (τ : ℂ) := Complex.re_add_im (τ : ℂ)
  rw [hyperbolicLaplacian_def, dbar_d_eq_quarter_laplacian hf τ,
    (deriv_deriv_slice_eq hG τ.im_pos).1, (deriv_deriv_slice_eq hG τ.im_pos).2, hτ]
  ring

/-- Schwarz symmetry in Wirtinger form: `∂_τ ∂_{τ̄} f = ∂_{τ̄} ∂_τ f` for every `C²` function
`f : ℍ → ℂ`. -/
theorem dUpperHalfPlane_dbarUpperHalfPlane_eq {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    dUpperHalfPlane (dbarUpperHalfPlane f) τ = dbarUpperHalfPlane (dUpperHalfPlane f) τ := by
  rw [d_dbar_eq_quarter_laplacian hf τ, dbar_d_eq_quarter_laplacian hf τ]

/-- Factorization `Δ_hyp f = -4 y² ∂_τ ∂_{τ̄} f` for every `C²` function `f : ℍ → ℂ`. -/
theorem hyperbolicLaplacian_eq_neg_four_mul_d_dbar {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (τ : ℍ) :
    hyperbolicLaplacian f τ = -4 * (τ.im : ℂ) ^ 2 * dUpperHalfPlane (dbarUpperHalfPlane f) τ := by
  rw [hyperbolicLaplacian_eq_neg_four_mul_dbar_d hf τ, dUpperHalfPlane_dbarUpperHalfPlane_eq hf τ]

/-- If `f` is `C⁴` on `ℍ`, then `Δ_hyp f` is `C²` on `ℍ`. -/
theorem IsC4OnUpperHalfPlane.hyperbolicLaplacian_isC2 {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f) :
    IsC2OnUpperHalfPlane (hyperbolicLaplacian f) := by
  rw [isC2OnUpperHalfPlane_iff]
  have hd : ContDiffOn ℝ 3 (dUpperHalfPlane f ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
    contDiffOn_d_of_contDiffOn (n := 4) (m := 3) ((isC4OnUpperHalfPlane_iff f).mp hf)
      (by norm_num) (by norm_num)
  have hdd : ContDiffOn ℝ 2 (dbarUpperHalfPlane (dUpperHalfPlane f) ∘ UpperHalfPlane.ofComplex)
      {w : ℂ | 0 < w.im} :=
    contDiffOn_dbar_of_contDiffOn (n := 3) (m := 2) hd (by norm_num) (by norm_num)
  refine (((contDiffOn_const (c := (-4 : ℂ))).mul (contDiffOn_im_zpow 2 2)).mul hdd).congr
    fun w hw ↦ ?_
  simp only [Function.comp_apply, hyperbolicLaplacian_eq_neg_four_mul_dbar_d hf.isC2,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw, zpow_two, sq]
  rfl

/-- If `f` is `C⁴` on `ℍ`, then `Δ_k f` is `C²` on `ℍ`. -/
theorem IsC4OnUpperHalfPlane.weightLaplacian_isC2 (k : ℤ) {f : ℍ → ℂ}
    (hf : IsC4OnUpperHalfPlane f) : IsC2OnUpperHalfPlane (weightLaplacian k f) := by
  rw [isC2OnUpperHalfPlane_iff]
  have hhyp := (isC2OnUpperHalfPlane_iff _).mp hf.hyperbolicLaplacian_isC2
  have hdbar := (isC2OnUpperHalfPlane_iff _).mp hf.dbar
  have him := contDiffOn_im_zpow 2 1
  refine (hhyp.add ((contDiffOn_const (c := 2 * I * (k : ℂ)) |>.mul him).mul hdbar)).congr
    fun w hw ↦ ?_
  simp only [Function.comp_apply, weightLaplacian_def,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw, zpow_one]
  rfl

/-- Shadow-operator factorization: for every integer weight `k` and every `C²` function
`f : ℍ → ℂ`, `ξ_{2 - k} (ξ_k f) = -Δ_k f`. -/
theorem xiOperator_two_sub_comp_xiOperator (k : ℤ) {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f)
    (τ : ℍ) :
    xiOperator (2 - k) (xiOperator k f) τ = -weightLaplacian k f τ := by
  have hy : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have hpowC1 : IsC1OnUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ k) := by
    rw [isC1OnUpperHalfPlane_iff]
    exact (contDiffOn_im_zpow 1 k).congr fun w hw ↦ by
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hstarC1 : IsC1OnUpperHalfPlane (fun z : ℍ ↦ star (dbarUpperHalfPlane f z)) := by
    rw [isC1OnUpperHalfPlane_iff]
    exact Complex.conjCLE.contDiff.comp_contDiffOn ((isC1OnUpperHalfPlane_iff _).mp hf.dbar)
  have hxi_eq : xiOperator k f =
      (2 * I) • ((fun z : ℍ ↦ (z.im : ℂ) ^ k) * (fun z : ℍ ↦ star (dbarUpperHalfPlane f z))) := by
    ext z; simp [xiOperator_def, mul_assoc]
  have hdbar_xi : dbarUpperHalfPlane (xiOperator k f) τ =
      (2 * I) * (((2 : ℂ)⁻¹ * I * (k : ℂ) * (τ.im : ℂ) ^ (k - 1)) *
        star (dbarUpperHalfPlane f τ) +
        (τ.im : ℂ) ^ k * star (dUpperHalfPlane (dbarUpperHalfPlane f) τ)) := by
    rw [hxi_eq, dbarUpperHalfPlane_smul _ (isC1OnUpperHalfPlane_mul hpowC1 hstarC1) τ,
      dbarUpperHalfPlane_mul hpowC1 hstarC1 τ, dbarUpperHalfPlane_im_zpow k τ,
      dbarUpperHalfPlane_conj hf.dbar τ]
  have hd_dbar : dUpperHalfPlane (dbarUpperHalfPlane f) τ =
      -(4 : ℂ)⁻¹ * (τ.im : ℂ) ^ (-2 : ℤ) * hyperbolicLaplacian f τ := by
    rw [hyperbolicLaplacian_eq_neg_four_mul_d_dbar hf τ, zpow_neg, zpow_two]
    field_simp [hy]
  rw [xiOperator_def, hdbar_xi, hd_dbar]
  have hstar_val :
      star (2 * I * ((2 : ℂ)⁻¹ * I * (k : ℂ) * (τ.im : ℂ) ^ (k - 1) *
        star (dbarUpperHalfPlane f τ) + (τ.im : ℂ) ^ k *
        star (-(4 : ℂ)⁻¹ * (τ.im : ℂ) ^ (-2 : ℤ) * hyperbolicLaplacian f τ))) =
      (-((k : ℂ) * (τ.im : ℂ) ^ (k - 1) * dbarUpperHalfPlane f τ) +
        (2 : ℂ)⁻¹ * I * (τ.im : ℂ) ^ (k - 2) * hyperbolicLaplacian f τ) := by
    simp only [Complex.star_def, map_mul, map_add, map_neg, map_inv₀, map_zpow₀, map_intCast,
      conj_ofReal, conj_I, map_ofNat, starRingEnd_self_apply]
    have hpow1 : (τ.im : ℂ) ^ k * (τ.im : ℂ) ^ (-2 : ℤ) = (τ.im : ℂ) ^ (k - 2) := by
      rw [sub_eq_add_neg, zpow_add₀ hy]
    linear_combination ((k : ℂ) * (τ.im : ℂ) ^ (k - 1) * dbarUpperHalfPlane f τ) * I_sq +
      ((2 : ℂ)⁻¹ * I * hyperbolicLaplacian f τ) * hpow1
  rw [hstar_val, weightLaplacian_def]
  have hp1 : (τ.im : ℂ) ^ (2 - k) * (τ.im : ℂ) ^ (k - 1) = (τ.im : ℂ) := by
    rw [← zpow_add₀ hy, show (2 - k) + (k - 1) = 1 by ring, zpow_one]
  have hp2 : (τ.im : ℂ) ^ (2 - k) * (τ.im : ℂ) ^ (k - 2) = 1 := by
    rw [← zpow_add₀ hy, show (2 - k) + (k - 2) = 0 by ring, zpow_zero]
  linear_combination (-(2 * I * (k : ℂ) * dbarUpperHalfPlane f τ)) * hp1 +
    (I ^ 2 * hyperbolicLaplacian f τ) * hp2 + hyperbolicLaplacian f τ * I_sq

/-- Specialization at weight `k = 2`: `ξ_0 (ξ_2 f) = -Δ_2 f` for `C²` functions `f : ℍ → ℂ`. -/
theorem xiOperator_zero_comp_xiOperator_two {f : ℍ → ℂ} (hf : IsC2OnUpperHalfPlane f) (τ : ℍ) :
    xiOperator 0 (xiOperator 2 f) τ = -weightLaplacian 2 f τ := by
  simpa using xiOperator_two_sub_comp_xiOperator 2 hf τ

/-- Fourfold shadow iteration at weight `2`: `ξ_0 (ξ_2 (ξ_0 (ξ_2 f))) = Δ_2 (Δ_2 f)` for `C⁴`
functions `f : ℍ → ℂ`. -/
theorem xiOperator_zero_comp_xiOperator_two_twice {f : ℍ → ℂ} (hf : IsC4OnUpperHalfPlane f)
    (τ : ℍ) :
    xiOperator 0 (xiOperator 2 (xiOperator 0 (xiOperator 2 f))) τ =
      weightLaplacian 2 (weightLaplacian 2 f) τ := by
  have hfun : xiOperator 0 (xiOperator 2 f) = -weightLaplacian 2 f :=
    funext (xiOperator_zero_comp_xiOperator_two hf.isC2)
  have hwC2 : IsC2OnUpperHalfPlane (weightLaplacian 2 f) := hf.weightLaplacian_isC2 2
  have hnegC2 : IsC2OnUpperHalfPlane (-weightLaplacian 2 f) :=
    (isC2OnUpperHalfPlane_iff _).mpr (((isC2OnUpperHalfPlane_iff _).mp hwC2).neg)
  rw [hfun, xiOperator_zero_comp_xiOperator_two hnegC2 τ, weightLaplacian_neg 2 hwC2 τ, neg_neg]

/-- Action of `ξ_2` on `2 i ∂h / ∂τ`: `ξ_2 (2 i ∂h / ∂τ) = -conj(Δ_hyp h)` for `C²` `h`. -/
theorem xiOperator_two_two_mul_I_dUpperHalfPlane {h : ℍ → ℂ} (hh : IsC2OnUpperHalfPlane h)
    (τ : ℍ) :
    xiOperator 2 (fun z ↦ 2 * I * dUpperHalfPlane h z) τ = -star (hyperbolicLaplacian h τ) := by
  have hy : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have hdbar : dbarUpperHalfPlane (fun z ↦ 2 * I * dUpperHalfPlane h z) τ =
      2 * I * dbarUpperHalfPlane (dUpperHalfPlane h) τ :=
    dbarUpperHalfPlane_smul (2 * I) hh.d τ
  have hdd : dbarUpperHalfPlane (dUpperHalfPlane h) τ =
      -(4 : ℂ)⁻¹ * (τ.im : ℂ) ^ (-2 : ℤ) * hyperbolicLaplacian h τ := by
    rw [hyperbolicLaplacian_eq_neg_four_mul_dbar_d hh τ, zpow_neg, zpow_two]; field_simp [hy]
  rw [xiOperator_def, hdbar, hdd]
  simp only [Complex.star_def, map_mul, map_neg, map_inv₀, map_zpow₀, conj_ofReal, conj_I,
    map_ofNat]
  have hp : (τ.im : ℂ) ^ (2 : ℤ) * (τ.im : ℂ) ^ (-2 : ℤ) = 1 := by
    rw [← zpow_add₀ hy, add_neg_cancel, zpow_zero]
  linear_combination (I ^ 2 * (starRingEnd ℂ) (hyperbolicLaplacian h τ)) * hp +
    (starRingEnd ℂ) (hyperbolicLaplacian h τ) * I_sq

/-- Iterated shadow `ξ_0 ∘ ξ_2` on `2 i ∂h / ∂τ`: for `C⁴` `h`,
`ξ_0 (ξ_2 (2 i ∂h / ∂τ)) = -2 i ∂(Δ_hyp h) / ∂τ`. -/
theorem xiOperator_zero_comp_two_two_mul_I_dUpperHalfPlane {h : ℍ → ℂ}
    (hh : IsC4OnUpperHalfPlane h) (τ : ℍ) :
    xiOperator 0 (xiOperator 2 (fun z ↦ 2 * I * dUpperHalfPlane h z)) τ =
      -(2 * I * dUpperHalfPlane (hyperbolicLaplacian h) τ) := by
  have hfun : xiOperator 2 (fun z ↦ 2 * I * dUpperHalfPlane h z) =
      fun z ↦ -star (hyperbolicLaplacian h z) :=
    funext (xiOperator_two_two_mul_I_dUpperHalfPlane hh.isC2)
  have hhypC2 : IsC2OnUpperHalfPlane (hyperbolicLaplacian h) := hh.hyperbolicLaplacian_isC2
  have hstarC1 : IsC1OnUpperHalfPlane (fun z ↦ star (hyperbolicLaplacian h z)) := by
    rw [isC1OnUpperHalfPlane_iff]
    exact Complex.conjCLE.contDiff.comp_contDiffOn ((isC1OnUpperHalfPlane_iff _).mp hhypC2.isC1)
  have hneg_eq : (fun z ↦ -star (hyperbolicLaplacian h z)) =
      -(fun z ↦ star (hyperbolicLaplacian h z)) := rfl
  rw [hfun, xiOperator_def, hneg_eq, dbarUpperHalfPlane_neg hstarC1 τ,
    dbarUpperHalfPlane_conj hhypC2.isC1 τ]
  simp only [zpow_zero, mul_one, star_neg, star_star]; ring

/-- Biharmonic lifting theorem: if `h` is `C⁴` and biharmonic (`Δ_hyp^2 h = 0`), then
`2 i ∂h / ∂τ` is annihilated by both `(ξ_0 ∘ ξ_2)^2` and `Δ_2^2`. -/
theorem biharmonic_two_mul_I_dUpperHalfPlane {h : ℍ → ℂ} (hh : IsC4OnUpperHalfPlane h)
    (hbih : ∀ z : ℍ, hyperbolicLaplacian (hyperbolicLaplacian h) z = 0) (τ : ℍ) :
    xiOperator 0 (xiOperator 2 (xiOperator 0 (xiOperator 2
        (fun z ↦ 2 * I * dUpperHalfPlane h z)))) τ = 0 ∧
      weightLaplacian 2 (weightLaplacian 2 (fun z ↦ 2 * I * dUpperHalfPlane h z)) τ = 0 := by
  have hstep : xiOperator 0 (xiOperator 2 (fun z ↦ 2 * I * dUpperHalfPlane h z)) =
      fun z ↦ -(2 * I * dUpperHalfPlane (hyperbolicLaplacian h) z) :=
    funext (xiOperator_zero_comp_two_two_mul_I_dUpperHalfPlane hh)
  have hhypC2 : IsC2OnUpperHalfPlane (hyperbolicLaplacian h) := hh.hyperbolicLaplacian_isC2
  have hxi2_zero : ∀ z : ℍ, xiOperator 2 (fun w ↦ 2 * I * dUpperHalfPlane (hyperbolicLaplacian h) w)
      z = 0 := fun z ↦ by
    rw [xiOperator_two_two_mul_I_dUpperHalfPlane hhypC2 z, hbih z, star_zero, neg_zero]
  refine ⟨?_, ?_⟩
  · have hxi2_neg : xiOperator 2 (xiOperator 0 (xiOperator 2
        (fun z ↦ 2 * I * dUpperHalfPlane h z))) = 0 := by
      ext z
      rw [hstep, show (fun w ↦ -(2 * I * dUpperHalfPlane (hyperbolicLaplacian h) w)) =
          -((2 * I) • dUpperHalfPlane (hyperbolicLaplacian h)) from rfl,
        xiOperator_neg 2 (isC1OnUpperHalfPlane_smul (2 * I) hhypC2.d) z]
      change -(xiOperator 2 (fun w ↦ 2 * I * dUpperHalfPlane (hyperbolicLaplacian h) w) z) = 0
      rw [hxi2_zero z, neg_zero]
    rw [hxi2_neg, xiOperator_zero]
  · have hdC2 : IsC2OnUpperHalfPlane (fun z ↦ 2 * I * dUpperHalfPlane h z) := by
      rw [show (fun z ↦ 2 * I * dUpperHalfPlane h z) = (2 * I) • dUpperHalfPlane h from rfl,
        isC2OnUpperHalfPlane_iff]
      exact contDiffOn_const.smul ((isC2OnUpperHalfPlane_iff _).mp hh.d)
    have hwl1 : weightLaplacian 2 (fun z ↦ 2 * I * dUpperHalfPlane h z) =
        fun z ↦ 2 * I * dUpperHalfPlane (hyperbolicLaplacian h) z := by
      ext z
      have h1 := xiOperator_zero_comp_xiOperator_two hdC2 z
      rw [xiOperator_zero_comp_two_two_mul_I_dUpperHalfPlane hh z] at h1
      exact neg_inj.mp h1.symm
    have hvC1 : IsC1OnUpperHalfPlane (fun z ↦ 2 * I * dUpperHalfPlane (hyperbolicLaplacian h) z) :=
      isC1OnUpperHalfPlane_smul (2 * I) hhypC2.d
    have hv_dbar : ∀ z : ℍ,
        dbarUpperHalfPlane (fun w ↦ 2 * I * dUpperHalfPlane (hyperbolicLaplacian h) w) z = 0 := by
      intro z
      have hxz := hxi2_zero z; rw [xiOperator_def] at hxz
      have hyz : (2 * I * (z.im : ℂ) ^ (2 : ℤ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
          (zpow_ne_zero 2 (Complex.ofReal_ne_zero.mpr z.im_pos.ne'))
      exact star_eq_zero.mp (mul_eq_zero.mp hxz |>.resolve_left hyz)
    rw [hwl1, weightLaplacian_eq_zero_of_holomorphic 2
      (isHolomorphicOnUpperHalfPlane_of_dbar_eq_zero hvC1 hv_dbar) τ]

/-! ### 3. Weight-2 Slash Transformation of `∂ / ∂τ` -/

/-- Möbius transformation law for `∂ / ∂τ`: for `g ∈ GL(2, ℝ)⁺` and `C¹` `h : ℍ → ℂ`,
`∂(h ∘ g)/∂τ(τ) = det(g) * (cτ + d)^(-2) * (∂h/∂τ)(g • τ)`. -/
theorem dUpperHalfPlane_comp_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {h : ℍ → ℂ}
    (hh : IsC1OnUpperHalfPlane h) (τ : ℍ) :
    dUpperHalfPlane (fun z ↦ h (g • z)) τ =
      (g.det.val : ℂ) * UpperHalfPlane.denom g τ ^ (-2 : ℤ) * dUpperHalfPlane h (g • τ) := by
  set H : ℂ → ℂ := h ∘ UpperHalfPlane.ofComplex
  set μ : ℂ → ℂ := fun z ↦ ↑(g • UpperHalfPlane.ofComplex z)
  set c : ℂ := (g.det.val : ℂ) / UpperHalfPlane.denom g τ ^ 2
  have hμ : HasFDerivAt μ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ) (τ : ℂ) :=
    (UpperHalfPlane.hasStrictDerivAt_smul hg τ).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hH_c1 : ContDiffOn ℝ 1 H {w : ℂ | 0 < w.im} := (isC1OnUpperHalfPlane_iff h).mp hh
  have hμ_tau : μ (τ : ℂ) = ((g • τ : ℍ) : ℂ) := by simp [μ]
  have hH_diff : DifferentiableAt ℝ H (μ (τ : ℂ)) := by
    rw [hμ_tau]; exact (contDiffAt_of_contDiffOn hH_c1 (g • τ).im_pos).differentiableAt one_ne_zero
  set L₀ : ℂ →L[ℝ] ℂ := fderiv ℝ H ((g • τ : ℍ) : ℂ)
  have hcomp : HasFDerivAt (H ∘ μ)
      (L₀.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)) (τ : ℂ) := by
    simpa [L₀, hμ_tau] using hH_diff.hasFDerivAt.comp (τ : ℂ) hμ
  have hev : ((fun z ↦ h (g • z)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)] H ∘ μ := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp [H, μ, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hτ : (τ.re : ℂ) + (τ.im : ℂ) * I = (τ : ℂ) := Complex.re_add_im (τ : ℂ)
  have hK' : HasFDerivAt ((fun z ↦ h (g • z)) ∘ UpperHalfPlane.ofComplex)
      (L₀.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ))
      ((τ.re : ℂ) + (τ.im : ℂ) * I) := by
    rw [hτ]; exact hcomp.congr_of_eventuallyEq hev
  have hx : deriv (fun x : ℝ ↦
      ((fun z ↦ h (g • z)) ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re =
      L₀ c := by
    simpa [Function.comp_def] using (hK'.comp_hasDerivAt τ.re (hasDerivAt_xSlice τ.im τ.re)).deriv
  have hy : deriv (fun y : ℝ ↦
      ((fun z ↦ h (g • z)) ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im =
      L₀ (I * c) := by
    simpa [Function.comp_def, mul_comm c I] using
      (hK'.comp_hasDerivAt τ.im (hasDerivAt_ySlice τ.re τ.im)).deriv
  have hLc : L₀ c = (c.re : ℂ) * L₀ 1 + (c.im : ℂ) * L₀ I := by
    have hc : c = (c.re : ℝ) • (1 : ℂ) + (c.im : ℝ) • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hc]
    rw [map_add, L₀.map_smul, L₀.map_smul, Complex.real_smul, Complex.real_smul]
  have hLIc : L₀ (I * c) = (-c.im : ℂ) * L₀ 1 + (c.re : ℂ) * L₀ I := by
    have hIc : I * c = (-c.im : ℝ) • (1 : ℂ) + (c.re : ℝ) • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hIc]
    rw [map_add, L₀.map_smul, L₀.map_smul, Complex.real_smul, Complex.real_smul]; simp
  have hd_val : dUpperHalfPlane h (g • τ) = (2 : ℂ)⁻¹ * (L₀ 1 - I * L₀ I) := by
    simpa [L₀, H, UpperHalfPlane.ofComplex_apply] using dUpperHalfPlane_eq_fderiv hh (g • τ).im_pos
  have hc_re_im : (c.re : ℂ) + (c.im : ℂ) * I = c := Complex.re_add_im c
  have halg : (2 : ℂ)⁻¹ * (L₀ c - I * L₀ (I * c)) = c * ((2 : ℂ)⁻¹ * (L₀ 1 - I * L₀ I)) := by
    rw [hLc, hLIc]
    linear_combination ((2 : ℂ)⁻¹ * (c.im : ℂ) * L₀ I) * I_sq +
      ((2 : ℂ)⁻¹ * (L₀ 1 - I * L₀ I)) * hc_re_im
  rw [dUpperHalfPlane_def, hx, hy, halg, ← hd_val]
  simp [c, div_eq_mul_inv, zpow_neg]

/-- Function-level weight-`2` slash transformation of `∂ / ∂τ` under `GL(2, ℝ)⁺`:
`∂(h ∘ g)/∂τ = (∂h / ∂τ) ∣[2] g`. -/
theorem dUpperHalfPlane_comp_moebius_eq_slash_two {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    {h : ℍ → ℂ} (hh : IsC1OnUpperHalfPlane h) :
    dUpperHalfPlane (fun z ↦ h (g • z)) = (dUpperHalfPlane h) ∣[(2 : ℤ)] g := by
  ext τ
  rw [dUpperHalfPlane_comp_moebius hg hh τ, ModularForm.slash_apply]
  have hdet_pos : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := hg
  have hσ : UpperHalfPlane.σ g (dUpperHalfPlane h (g • τ)) = dUpperHalfPlane h (g • τ) := by
    simp [UpperHalfPlane.σ, hdet_pos]
  have hdet : |g.det.val| ^ ((2 : ℤ) - 1) = g.det.val := by rw [abs_of_pos hg]; norm_num
  rw [hσ, show ((|g.det.val| : ℝ) : ℂ) ^ ((2 : ℤ) - 1) = (g.det.val : ℂ) by exact_mod_cast hdet]
  ring

/-- Weight-`2` slash invariance of `∂h / ∂τ` whenever `h` is `C¹` and invariant under
`g ∈ GL(2, ℝ)⁺`. -/
theorem dUpperHalfPlane_slash_two_of_invariant {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    {h : ℍ → ℂ} (hh : IsC1OnUpperHalfPlane h) (hinv : ∀ z : ℍ, h (g • z) = h z) :
    (dUpperHalfPlane h) ∣[(2 : ℤ)] g = dUpperHalfPlane h := by
  rw [← dUpperHalfPlane_comp_moebius_eq_slash_two hg hh]
  congr 1; funext z; exact hinv z

/-- Weight-`2` slash invariance of `∂h / ∂τ` under `γ ∈ SL(2, ℤ)` whenever `h` is `C¹` and
`γ`-invariant. -/
theorem dUpperHalfPlane_SL_slash_two_of_invariant (γ : SL(2, ℤ)) {h : ℍ → ℂ}
    (hh : IsC1OnUpperHalfPlane h) (hinv : ∀ z : ℍ, h (γ • z) = h z) :
    (dUpperHalfPlane h) ∣[(2 : ℤ)] γ = dUpperHalfPlane h := by
  change (dUpperHalfPlane h) ∣[(2 : ℤ)] (mapGL ℝ γ) = dUpperHalfPlane h
  exact dUpperHalfPlane_slash_two_of_invariant (by simp) hh hinv

/-- Weight-`2` slash invariance of `2 i ∂h / ∂τ` under `g ∈ GL(2, ℝ)⁺` whenever `h` is `C¹` and
`g`-invariant. -/
theorem two_mul_I_dUpperHalfPlane_slash_two_of_invariant {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    {h : ℍ → ℂ} (hh : IsC1OnUpperHalfPlane h) (hinv : ∀ z : ℍ, h (g • z) = h z) :
    ((2 * I) • dUpperHalfPlane h) ∣[(2 : ℤ)] g = (2 * I) • dUpperHalfPlane h := by
  rw [ModularForm.smul_slash, dUpperHalfPlane_slash_two_of_invariant hg hh hinv]
  have hdet_pos : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := hg
  have hσ : UpperHalfPlane.σ g (2 * I) = 2 * I := by simp [UpperHalfPlane.σ, hdet_pos]
  rw [hσ]

/-- Weight-`2` slash invariance of `2 i ∂h / ∂τ` under `γ ∈ SL(2, ℤ)` whenever `h` is `C¹` and
`γ`-invariant. -/
theorem two_mul_I_dUpperHalfPlane_SL_slash_two_of_invariant (γ : SL(2, ℤ)) {h : ℍ → ℂ}
    (hh : IsC1OnUpperHalfPlane h) (hinv : ∀ z : ℍ, h (γ • z) = h z) :
    ((2 * I) • dUpperHalfPlane h) ∣[(2 : ℤ)] γ = (2 * I) • dUpperHalfPlane h := by
  rw [SL_smul_slash, dUpperHalfPlane_SL_slash_two_of_invariant γ hh hinv]

/-! ### 4. Biharmonic Maass Forms and Witnesses -/

/-- A weight-`k` *biharmonic Maass form* for `Γ ≤ SL(2, ℤ)` is a real `C⁴` function `F : ℍ → ℂ`
that is weight-`k` slash-invariant under `Γ`, annihilated by the squared weight-`k` hyperbolic
Laplacian `Δ_k^2`, and of at most linear exponential growth at every cusp of `Γ`. -/
def IsBiharmonicMaassForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) : Prop :=
  IsC4OnUpperHalfPlane F ∧
    (∀ γ ∈ Γ, F ∣[k] γ = F) ∧
    (∀ τ : ℍ, weightLaplacian k (weightLaplacian k F) τ = 0) ∧
    HasLinearExponentialGrowthAtCusps Γ k F

/-- Unfolding characterization of `IsBiharmonicMaassForm`. -/
theorem isBiharmonicMaassForm_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (F : ℍ → ℂ) :
    IsBiharmonicMaassForm Γ k F ↔
      IsC4OnUpperHalfPlane F ∧ (∀ γ ∈ Γ, F ∣[k] γ = F) ∧
        (∀ τ : ℍ, weightLaplacian k (weightLaplacian k F) τ = 0) ∧
        HasLinearExponentialGrowthAtCusps Γ k F := Iff.rfl

/-- The zero function is a biharmonic Maass form of every weight `k` and level `Γ`. -/
theorem isBiharmonicMaassForm_zero (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    IsBiharmonicMaassForm Γ k 0 :=
  ⟨isC4OnUpperHalfPlane_zero, fun _ _ ↦ SlashAction.zero_slash _ _,
    fun τ ↦ by rw [show weightLaplacian k 0 = 0 from funext (weightLaplacian_zero k),
      weightLaplacian_zero],
    hasLinearExponentialGrowthAtCusps_zero Γ k⟩

/-- Closure of biharmonic Maass forms under addition. -/
theorem IsBiharmonicMaassForm.add {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F G : ℍ → ℂ}
    (hF : IsBiharmonicMaassForm Γ k F) (hG : IsBiharmonicMaassForm Γ k G) :
    IsBiharmonicMaassForm Γ k (F + G) := by
  refine ⟨hF.1.add hG.1, fun γ hγ ↦ by rw [SlashAction.add_slash, hF.2.1 γ hγ, hG.2.1 γ hγ],
    fun τ ↦ ?_, hF.2.2.2.add hG.2.2.2⟩
  have hsum : weightLaplacian k (F + G) = weightLaplacian k F + weightLaplacian k G := by
    ext z; exact weightLaplacian_add k hF.1.isC2 hG.1.isC2 z
  rw [hsum, weightLaplacian_add k (hF.1.weightLaplacian_isC2 k) (hG.1.weightLaplacian_isC2 k) τ,
    hF.2.2.1 τ, hG.2.2.1 τ, add_zero]

/-- Closure of biharmonic Maass forms under `ℂ`-scalar multiplication. -/
theorem IsBiharmonicMaassForm.smul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (c : ℂ) {F : ℍ → ℂ}
    (hF : IsBiharmonicMaassForm Γ k F) : IsBiharmonicMaassForm Γ k (c • F) := by
  refine ⟨hF.1.smul c, fun γ hγ ↦ by rw [SL_smul_slash, hF.2.1 γ hγ], fun τ ↦ ?_,
    hF.2.2.2.smul c⟩
  have hsm : weightLaplacian k (c • F) = c • weightLaplacian k F := by
    ext z; exact weightLaplacian_smul k c hF.1.isC2 z
  rw [hsm, weightLaplacian_smul k c (hF.1.weightLaplacian_isC2 k) τ, hF.2.2.1 τ, mul_zero]

/-- Closure of biharmonic Maass forms under negation. -/
theorem IsBiharmonicMaassForm.neg {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : ℍ → ℂ}
    (hF : IsBiharmonicMaassForm Γ k F) : IsBiharmonicMaassForm Γ k (-F) := by
  simpa using hF.smul (-1 : ℂ)

/-- Closure of biharmonic Maass forms under subtraction. -/
theorem IsBiharmonicMaassForm.sub {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F G : ℍ → ℂ}
    (hF : IsBiharmonicMaassForm Γ k F) (hG : IsBiharmonicMaassForm Γ k G) :
    IsBiharmonicMaassForm Γ k (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

/-- Subgroup monotonicity for biharmonic Maass forms. -/
theorem IsBiharmonicMaassForm.mono {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) {k : ℤ}
    {F : ℍ → ℂ} (hF : IsBiharmonicMaassForm Γ₂ k F) : IsBiharmonicMaassForm Γ₁ k F :=
  ⟨hF.1, fun γ hγ ↦ hF.2.1 γ (h hγ), hF.2.2.1, hF.2.2.2.mono h⟩

/-- Every `C⁴` harmonic weak Maass form is a biharmonic Maass form. -/
theorem IsHarmonicWeakMaassForm.isBiharmonicMaassForm {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {F : ℍ → ℂ} (hF : IsHarmonicWeakMaassForm Γ k F) (hC4 : IsC4OnUpperHalfPlane F) :
    IsBiharmonicMaassForm Γ k F := by
  obtain ⟨_, hinv, hlap, hcusp⟩ := (isHarmonicWeakMaassForm_iff Γ k F).mp hF
  refine ⟨hC4, hinv, fun τ ↦ ?_, hcusp⟩
  rw [show weightLaplacian k F = 0 from funext hlap, weightLaplacian_zero]

private lemma mapGL_T_zpow_matrix' (m : ℤ) :
    ((mapGL ℝ (ModularGroup.T ^ m) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, (m : ℝ); 0, 1] := by
  ext i j
  have h : ((mapGL ℝ (ModularGroup.T ^ m) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (((ModularGroup.T ^ m : SL(2, ℤ)) i j : ℤ) : ℝ) := by
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]; rfl
  rw [h, ModularGroup.coe_T_zpow m]
  fin_cases i <;> fin_cases j <;> simp

private lemma isCusp_zpowers_T_iff' {c : OnePoint ℝ} :
    IsCusp c ((Subgroup.zpowers ModularGroup.T).map (mapGL ℝ)) ↔ c = OnePoint.infty := by
  constructor
  · rintro ⟨_, ⟨γ, ⟨m, rfl⟩, rfl⟩, hpar, hc⟩
    have hm : m ≠ 0 := by
      rintro rfl
      change ((mapGL ℝ (ModularGroup.T ^ (0 : ℤ))) : GL (Fin 2) ℝ).IsParabolic at hpar
      rw [zpow_zero, map_one] at hpar; exact hpar.1 ⟨1, by simp⟩
    cases c with
    | infty => rfl
    | coe x =>
      have hfix : (mapGL ℝ (ModularGroup.T ^ m)) • (x : OnePoint ℝ) =
          ((x + m : ℝ) : OnePoint ℝ) := by
        rw [OnePoint.smul_some_eq_ite, mapGL_T_zpow_matrix' m]; simp
      rw [hfix] at hc
      exact absurd (Int.cast_eq_zero.mp (by linarith [OnePoint.coe_eq_coe.mp hc] : (m : ℝ) = 0)) hm
  · rintro rfl
    have hT1 : ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, 1; 0, 1] := by simpa using mapGL_T_zpow_matrix' 1
    refine ⟨mapGL ℝ ModularGroup.T, ⟨ModularGroup.T, Subgroup.mem_zpowers _, rfl⟩,
      ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩, by rw [OnePoint.smul_infty_eq_self_iff, hT1]; rfl⟩
    · have h01 := congrFun (congrFun ha 0) 1
      change ((Matrix.scalar (Fin 2) a : Matrix (Fin 2) (Fin 2) ℝ) 0 1) =
          ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 at h01
      rw [hT1] at h01; simp at h01
    · change Matrix.discr ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 0
      rw [hT1, Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num

private lemma deriv_ofReal_comp {f : ℝ → ℝ} {f' y : ℝ} (hf : HasDerivAt f f' y) :
    deriv (fun t : ℝ ↦ (f t : ℂ)) y = (f' : ℂ) :=
  (by simpa [Function.comp_def, Complex.real_smul] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hf :
    HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) y).deriv

/-- Explicit weight-`2` Laplacian of `τ ↦ (Im τ)⁻¹ * log (Im τ)`:
`Δ_2(y⁻¹ log y) = y⁻¹`. -/
theorem weightLaplacian_two_inv_im_mul_log_im (τ : ℍ) :
    weightLaplacian 2 (fun z : ℍ ↦ (z.im : ℂ) ^ (-1 : ℤ) * (Real.log z.im : ℂ)) τ =
      (τ.im : ℂ)⁻¹ := by
  have hy : 0 < τ.im := τ.im_pos
  have hyne : τ.im ≠ 0 := hy.ne'
  have hx_eq : (fun x : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ (-1 : ℤ) * (Real.log z.im : ℂ)) ∘
      UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) =
      fun _ : ℝ ↦ (τ.im : ℂ) ^ (-1 : ℤ) * (Real.log τ.im : ℂ) := by
    ext x; simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((x : ℂ) + (τ.im : ℂ) * I).im by simp [hy])]
  have hy_ev : (fun y : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ (-1 : ℤ) * (Real.log z.im : ℂ)) ∘
      UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 τ.im]
      fun y : ℝ ↦ ((y⁻¹ * Real.log y : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with y hy0
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((τ.re : ℂ) + (y : ℂ) * I).im by simp [show 0 < y from hy0])]
  have hd1_real : ∀ {y : ℝ}, 0 < y → HasDerivAt (fun t : ℝ ↦ t⁻¹ * Real.log t)
      ((y ^ 2)⁻¹ * (1 - Real.log y)) y := fun {y} hy0 ↦ by
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(y ^ 2)⁻¹) y := by simpa using hasDerivAt_inv hy0.ne'
    convert hinv.mul (Real.hasDerivAt_log hy0.ne') using 1; field_simp [hy0.ne']; ring
  have hd1_ev : deriv (fun y : ℝ ↦ ((y⁻¹ * Real.log y : ℝ) : ℂ)) =ᶠ[𝓝 τ.im]
      fun y : ℝ ↦ (((y ^ 2)⁻¹ * (1 - Real.log y) : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with y hy0; exact deriv_ofReal_comp (hd1_real hy0)
  have hd2_real : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹ * (1 - Real.log t))
      ((τ.im ^ 3)⁻¹ * (2 * Real.log τ.im - 3)) τ.im := by
    have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 * (τ.im ^ 3)⁻¹) τ.im := by
      convert (hasDerivAt_pow 2 τ.im).inv (pow_ne_zero 2 hyne) using 1; norm_num; field_simp [hyne]
    have hlog : HasDerivAt (fun t : ℝ ↦ 1 - Real.log t) (-τ.im⁻¹) τ.im := by
      simpa [Pi.sub_def] using (hasDerivAt_const τ.im (1 : ℝ)).sub (Real.hasDerivAt_log hyne)
    convert hpow.mul hlog using 1; field_simp [hyne]; ring
  have hy1 : deriv (fun y : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ (-1 : ℤ) * (Real.log z.im : ℂ)) ∘
      UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im =
      (((τ.im ^ 2)⁻¹ * (1 - Real.log τ.im) : ℝ) : ℂ) := by
    rw [hy_ev.deriv_eq]; exact deriv_ofReal_comp (hd1_real hy)
  have hy2 : deriv (deriv (fun y : ℝ ↦
      ((fun z : ℍ ↦ (z.im : ℂ) ^ (-1 : ℤ) * (Real.log z.im : ℂ)) ∘
      UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I))) τ.im =
      (((τ.im ^ 3)⁻¹ * (2 * Real.log τ.im - 3) : ℝ) : ℂ) := by
    rw [hy_ev.deriv.deriv_eq, hd1_ev.deriv_eq]; exact deriv_ofReal_comp hd2_real
  have hx1 : (deriv fun _ : ℝ ↦ (τ.im : ℂ) ^ (-1 : ℤ) * (Real.log τ.im : ℂ)) = 0 :=
    funext fun _ ↦ deriv_const _ _
  have hx2 : deriv (0 : ℝ → ℂ) τ.re = 0 := deriv_const _ _
  rw [weightLaplacian_eq_partials, hx_eq, hx1, hx2, hy1, hy2]; simp only [Pi.zero_apply]
  have hyC : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyne
  push_cast
  linear_combination (2 * (τ.im : ℂ) * ((τ.im : ℂ) ^ 2)⁻¹ * (1 - (Real.log τ.im : ℂ))) * I_sq +
    (by field_simp [hyC]; ring :
      -((τ.im : ℂ) ^ 2) * (0 + ((τ.im : ℂ) ^ 3)⁻¹ * (2 * (Real.log τ.im : ℂ) - 3)) +
        (-2 * (τ.im : ℂ) * ((τ.im : ℂ) ^ 2)⁻¹ * (1 - (Real.log τ.im : ℂ))) = (τ.im : ℂ)⁻¹)

/-- Positive strictly-biharmonic non-harmonic witness: on the parabolic subgroup
`Γ_∞ = ⟨T⟩ ≤ SL(2, ℤ)` (where `∞` is an active cusp), `τ ↦ (Im τ)⁻¹ * log (Im τ)` is a
weight-`2` biharmonic Maass form. -/
theorem isBiharmonicMaassForm_zpowers_T_inv_im_mul_log_im :
    IsBiharmonicMaassForm (Subgroup.zpowers ModularGroup.T) 2
      (fun τ : ℍ ↦ (τ.im : ℂ) ^ (-1 : ℤ) * (Real.log τ.im : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isC4OnUpperHalfPlane_iff]
    have hlog : ContDiffOn ℝ 4 (fun w : ℂ ↦ (Real.log w.im : ℂ)) {w : ℂ | 0 < w.im} :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiffOn_log.comp Complex.imCLM.contDiff.contDiffOn fun w hw ↦ ne_of_gt hw)
    exact ((contDiffOn_im_zpow 4 (-1)).mul hlog).congr fun w hw ↦ by
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  · intro γ hγ; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ; ext τ
    have hden : UpperHalfPlane.denom (mapGL ℝ (ModularGroup.T ^ m)) τ = 1 := by
      rw [UpperHalfPlane.denom, mapGL_T_zpow_matrix' m]; simp
    rw [SL_slash_apply, UpperHalfPlane.modular_T_zpow_smul]
    change (((m : ℝ) +ᵥ τ).im : ℂ) ^ (-1 : ℤ) * (Real.log ((m : ℝ) +ᵥ τ).im : ℂ) *
      UpperHalfPlane.denom (mapGL ℝ (ModularGroup.T ^ m)) τ ^ (-(2 : ℤ)) = _
    rw [hden]; simp
  · intro τ
    rw [show weightLaplacian 2 (fun z : ℍ ↦ (z.im : ℂ) ^ (-1 : ℤ) * (Real.log z.im : ℂ)) =
        fun z : ℍ ↦ ((z.im : ℂ))⁻¹ from funext weightLaplacian_two_inv_im_mul_log_im,
      weightLaplacian_inv_im_two τ]
  · rw [hasLinearExponentialGrowthAtCusps_iff]
    intro c hc g hg; rw [isCusp_zpowers_T_iff'] at hc; subst hc
    have hg10 : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hg
    have hg11 : g 1 1 ≠ 0 := fun h0 ↦ g.det_ne_zero (by rw [Matrix.det_fin_two, hg10, h0]; ring)
    set α : ℝ := |g.det.val| / (g 1 1) ^ 2
    have hα_pos : 0 < α := div_pos (abs_pos.mpr g.det_ne_zero) (sq_pos_of_ne_zero hg11)
    refine hasLinearExponentialGrowthAtImInfty_of_isBoundedAtImInfty ?_
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨|Real.log α| + 1, 1, fun τ hτ ↦ ?_⟩
    have hden : UpperHalfPlane.denom g τ = (g 1 1 : ℂ) := by simp [UpperHalfPlane.denom, hg10]
    have him_smul : (g • τ).im = α * τ.im := by
      rw [UpperHalfPlane.im_smul_eq_div_normSq, hden, Complex.normSq_ofReal]
      simp [α, sq, div_mul_eq_mul_div]
    rw [ModularForm.slash_apply, hden, him_smul]
    have hsig : UpperHalfPlane.σ g (((α * τ.im : ℝ) : ℂ) ^ (-1 : ℤ) *
        (Real.log (α * τ.im) : ℂ)) =
        ((α * τ.im : ℝ) : ℂ) ^ (-1 : ℤ) * (Real.log (α * τ.im) : ℂ) := by
      rw [map_mul, map_zpow₀, UpperHalfPlane.σ_ofReal, UpperHalfPlane.σ_ofReal]
    have hτpos : 0 < τ.im := lt_of_lt_of_le zero_lt_one hτ
    have h_eq : (((α * τ.im : ℝ) : ℂ) ^ (-1 : ℤ) * (Real.log (α * τ.im) : ℂ)) *
        ((|g.det.val| : ℝ) : ℂ) ^ ((2 : ℤ) - 1) * (g 1 1 : ℂ) ^ (-(2 : ℤ)) =
        (τ.im : ℂ)⁻¹ * ((Real.log α : ℂ) + (Real.log τ.im : ℂ)) := by
      have hdet0 : ((|g.det.val| : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (abs_pos.mpr g.det_ne_zero).ne'
      have hg11C : ((g 1 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg11
      have hτC : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτpos.ne'
      rw [Real.log_mul hα_pos.ne' hτpos.ne', zpow_neg_one, show ((2 : ℤ) - 1 : ℤ) = 1 by norm_num,
        zpow_one, zpow_neg, zpow_two, Complex.ofReal_add, Complex.ofReal_mul,
        show ((α : ℝ) : ℂ) = ((|g.det.val| : ℝ) : ℂ) / ((g 1 1 : ℝ) : ℂ) ^ 2 by simp [α]]
      field_simp [hdet0, hg11C, hτC]
    rw [hsig, h_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτpos.le]
    have hlog_le : ‖(Real.log α : ℂ) + (Real.log τ.im : ℂ)‖ ≤ |Real.log α| + τ.im :=
      (norm_add_le _ _).trans (by
        simp [abs_of_nonneg (Real.log_nonneg hτ)]; linarith [Real.log_le_sub_one_of_pos hτpos])
    calc τ.im⁻¹ * ‖(Real.log α : ℂ) + (Real.log τ.im : ℂ)‖
        ≤ τ.im⁻¹ * (|Real.log α| + τ.im) :=
          mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hτpos.le)
      _ = τ.im⁻¹ * |Real.log α| + 1 := by rw [mul_add, inv_mul_cancel₀ hτpos.ne']
      _ ≤ 1 * |Real.log α| + 1 := by gcongr; exact inv_le_one_of_one_le₀ hτ
      _ = |Real.log α| + 1 := by ring

/-- Strict non-harmonicity of the witness `τ ↦ (Im τ)⁻¹ * log (Im τ)` at weight `2`. -/
theorem not_isHarmonicWeakMaassForm_zpowers_T_inv_im_mul_log_im :
    ¬ IsHarmonicWeakMaassForm (Subgroup.zpowers ModularGroup.T) 2
      (fun τ : ℍ ↦ (τ.im : ℂ) ^ (-1 : ℤ) * (Real.log τ.im : ℂ)) := by
  intro h
  obtain ⟨_, _, hlap, _⟩ := (isHarmonicWeakMaassForm_iff _ _ _).mp h
  have hI := hlap UpperHalfPlane.I
  rw [weightLaplacian_two_inv_im_mul_log_im UpperHalfPlane.I] at hI
  simp at hI

/-- Negative witness: `τ ↦ (τ : ℂ)` is not a weight-`2` biharmonic Maass form for `SL(2, ℤ)`. -/
theorem not_isBiharmonicMaassForm_top_coe :
    ¬ IsBiharmonicMaassForm ⊤ 2 (fun τ : ℍ ↦ (τ : ℂ)) := by
  intro h
  have hT := congrFun (h.2.1 ModularGroup.T (Subgroup.mem_top _)) UpperHalfPlane.I
  have hden : UpperHalfPlane.denom (mapGL ℝ ModularGroup.T) UpperHalfPlane.I = 1 := by
    have hT1 : ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, 1; 0, 1] := by simpa using mapGL_T_zpow_matrix' 1
    rw [UpperHalfPlane.denom, hT1]; simp
  rw [SL_slash_apply] at hT
  change ((ModularGroup.T • UpperHalfPlane.I : ℍ) : ℂ) *
      UpperHalfPlane.denom (mapGL ℝ ModularGroup.T) UpperHalfPlane.I ^ (-(2 : ℤ)) =
      (UpperHalfPlane.I : ℂ) at hT
  rw [hden, UpperHalfPlane.modular_T_smul] at hT
  simp at hT

end ModularForm

end
