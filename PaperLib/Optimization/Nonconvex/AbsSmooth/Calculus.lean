module

public import PaperLib.Optimization.Nonconvex.AbsSmooth.Forms
public import PaperLib.Optimization.Nonconvex.DirectionalStationarity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Abs-Linearization, Directional Derivatives, and Quadratic Approximation

First- and second-order tangent calculus for $C^d$ abs-smooth forms on finite-dimensional real
Euclidean spaces `EuclideanSpace ℝ (Fin n)` (Griewank, *Optim. Methods Softw.* 28, 2013,
pp. 1139–1178). Given a $C^d$ abs-smooth form `R = (F, g)` and a base point `xBar`, linearizing
the smooth maps `F` and `g` at `(xBar, zBar, |zBar|)` and `(xBar, zBar)` with
`zBar = R.switchVec xBar` while keeping the nonsmooth absolute-value operator exact produces the
abs-linear model form `R.absLinearModelForm xBar` and incremental abs-linearization
`R.absLinearizeForm xBar`.

## Main declarations

- `PaperLib.Optimization.AbsSmoothForm.absLinearModelForm`,
  `PaperLib.Optimization.AbsSmoothForm.absLinearizeForm`,
  `PaperLib.Optimization.AbsSmoothForm.absLinearize`,
  `PaperLib.Optimization.AbsSmoothForm.absLinearize_def`,
  `PaperLib.Optimization.AbsSmoothForm.absLinearize_eq_model_sub`,
  `PaperLib.Optimization.AbsSmoothForm.switchVec_absLinearizeForm_zero`,
  `PaperLib.Optimization.AbsSmoothForm.absLinearize_zero`,
  `PaperLib.Optimization.AbsSmoothForm.exists_lipschitzWith_absLinearize`,
  `PaperLib.Optimization.AbsSmoothForm.continuous_absLinearize`:
  abs-linear model and incremental abs-linearization forms at `xBar`, zero-step value, and
  global Lipschitz regularity.
- `PaperLib.Optimization.AbsSmoothForm.absLinearize_ofContDiff`,
  `PaperLib.Optimization.AbsSmoothForm.switchVec_absLinearizeForm_ofAbsLinear`,
  `PaperLib.Optimization.AbsSmoothForm.signature_absLinearizeForm_ofAbsLinear`:
  specialization of incremental abs-linearization to $C^d$ smooth functions (`fderiv ℝ f xBar dx`)
  and to abs-linear forms `AbsSmoothForm.ofAbsLinear d A`.
- `PaperLib.Optimization.AbsSmoothForm.absLinearize_smul_of_mem_closedBall`,
  `PaperLib.Optimization.AbsSmoothForm.tendsto_rightDirectionalDeriv_eval`,
  `PaperLib.Optimization.AbsSmoothForm.exists_hasRightDirectionalDeriv_eval`,
  `PaperLib.Optimization.AbsSmoothForm.exists_rightDirectionalDeriv_eval_eq_absLinearize`,
  `PaperLib.Optimization.AbsSmoothForm.rightDirectionalDeriv_smul_of_nonneg`,
  `PaperLib.Optimization.AbsSmoothForm.exists_local_eq_absLinearize`:
  local positive homogeneity on a neighborhood of the origin, existence and positive homogeneity
  of the right-hand Bouligand directional derivative
  `PaperLib.Optimization.rightDirectionalDeriv R.eval xBar`,
  and local equality with incremental abs-linearization.
- `PaperLib.Optimization.AbsSmoothForm.exists_quadratic_approx_on_compact`:
  uniform $O(\|x - \bar{x}\|^2)$ quadratic remainder bound on compact subsets for $C^d$ abs-smooth
  forms with `2 ≤ d`.

## References

* Timo Kreimeier, Sebastian Pokutta, Andrea Walther, Zev Woodstock, *On a Frank-Wolfe Approach
  for Abs-smooth Functions*, arXiv:2303.09881 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace PaperLib.Optimization

namespace AbsSmoothForm

/-! ### Abs-linear model and incremental abs-linearization -/

section Linearization

variable {d n s : ℕ}

private noncomputable def switchInputMat (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) : Matrix (Fin s) (Fin n) ℝ :=
  let zBar := R.switchVec xBar
  Matrix.of fun i j ↦
    (fderiv ℝ R.switchFun (xBar, zBar, euclidAbs zBar) (EuclideanSpace.single j 1, 0, 0)) i

private noncomputable def switchLinMat (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) : Matrix (Fin s) (Fin s) ℝ :=
  let zBar := R.switchVec xBar
  Matrix.of fun i j ↦
    (fderiv ℝ R.switchFun (xBar, zBar, euclidAbs zBar) (0, EuclideanSpace.single j 1, 0)) i

private noncomputable def switchAbsMat (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) : Matrix (Fin s) (Fin s) ℝ :=
  let zBar := R.switchVec xBar
  Matrix.of fun i j ↦
    (fderiv ℝ R.switchFun (xBar, zBar, euclidAbs zBar) (0, 0, EuclideanSpace.single j 1)) i

private noncomputable def outInputVec (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let zBar := R.switchVec xBar
  WithLp.toLp 2 fun j ↦ fderiv ℝ R.outFun (xBar, zBar) (EuclideanSpace.single j 1, 0)

private noncomputable def outSwitchVec (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin s) :=
  let zBar := R.switchVec xBar
  WithLp.toLp 2 fun j ↦ fderiv ℝ R.outFun (xBar, zBar) (0, EuclideanSpace.single j 1)

private lemma switchMat_strictLower_aux (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (i : Fin s)
    (c : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
      EuclideanSpace ℝ (Fin s))
    (dir : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
      EuclideanSpace ℝ (Fin s))
    (hc0 : c 0 = (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar)))
    (hc : HasDerivAt c dir 0)
    (hconst : ∀ t : ℝ, R.switchFun (c t) i = R.switchFun (c 0) i) :
    (fderiv ℝ R.switchFun (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar)) dir) i = 0 := by
  let p := (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar))
  by_cases hdiff : DifferentiableAt ℝ R.switchFun p
  · have hdiff' : HasFDerivAt R.switchFun (fderiv ℝ R.switchFun p) (c 0) := by
      simpa [hc0] using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ R.switchFun (c t) i)
        ((fderiv ℝ R.switchFun p dir) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
        (hdiff'.comp_hasDerivAt 0 hc)
    have hfun : (fun t : ℝ ↦ R.switchFun (c t) i) = fun _ : ℝ ↦ R.switchFun (c 0) i :=
      funext hconst
    rw [hfun] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) _)
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

private lemma switchLinMat_strictLower (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (i j : Fin s) (hij : i ≤ j) :
    switchLinMat R xBar i j = 0 := by
  let zBar := R.switchVec xBar
  let e : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single j 1
  let c : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
      EuclideanSpace ℝ (Fin s) := fun t ↦ (xBar, zBar + t • e, euclidAbs zBar)
  have hz : HasDerivAt (fun t : ℝ ↦ zBar + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add zBar
  have hc : HasDerivAt c (0, e, 0) 0 :=
    (hasDerivAt_const (0 : ℝ) xBar).prodMk
      (hz.prodMk (hasDerivAt_const (0 : ℝ) (euclidAbs zBar)))
  refine R.switchMat_strictLower_aux xBar i c (0, e, 0) (by simp [c, zBar]) hc fun t ↦ ?_
  change R.switchFun (xBar, zBar + t • e, euclidAbs zBar) i =
    R.switchFun (xBar, zBar + (0 : ℝ) • e, euclidAbs zBar) i
  refine R.strictLowerTriangular i xBar _ _ _ _ fun k hki ↦ ?_
  have hkj : k ≠ j := fun h ↦ by subst h; exact not_lt_of_ge hij hki
  simp [e, hkj]

private lemma switchAbsMat_strictLower (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (i j : Fin s) (hij : i ≤ j) :
    switchAbsMat R xBar i j = 0 := by
  let zBar := R.switchVec xBar
  let e : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single j 1
  let c : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
      EuclideanSpace ℝ (Fin s) := fun t ↦ (xBar, zBar, euclidAbs zBar + t • e)
  have hw : HasDerivAt (fun t : ℝ ↦ euclidAbs zBar + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (euclidAbs zBar)
  have hc : HasDerivAt c (0, 0, e) 0 :=
    (hasDerivAt_const (0 : ℝ) xBar).prodMk ((hasDerivAt_const (0 : ℝ) zBar).prodMk hw)
  refine R.switchMat_strictLower_aux xBar i c (0, 0, e) (by simp [c, zBar]) hc fun t ↦ ?_
  change R.switchFun (xBar, zBar, euclidAbs zBar + t • e) i =
    R.switchFun (xBar, zBar, euclidAbs zBar + (0 : ℝ) • e) i
  refine R.strictLowerTriangular i xBar zBar zBar _ _ fun k hki ↦ ?_
  have hkj : k ≠ j := fun h ↦ by subst h; exact not_lt_of_ge hij hki
  simp [e, hkj]

private noncomputable def absLinearModelFormAux (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) : AbsLinearForm n s :=
  let zBar := R.switchVec xBar
  let M := switchLinMat R xBar
  let L := switchAbsMat R xBar
  { constSwitch := zBar - euclidMulVec M zBar - euclidMulVec L (euclidAbs zBar)
    inputMat := switchInputMat R xBar
    linSwitch := M
    absSwitch := L
    constVal := c₀
    linInput := outInputVec R xBar
    linOut := outSwitchVec R xBar
    linSwitch_strictLower := switchLinMat_strictLower R xBar
    absSwitch_strictLower := switchAbsMat_strictLower R xBar }

@[simp] private lemma absLinearModelFormAux_constSwitch (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    (absLinearModelFormAux R xBar c₀).constSwitch =
      R.switchVec xBar - euclidMulVec (switchLinMat R xBar) (R.switchVec xBar) -
        euclidMulVec (switchAbsMat R xBar) (euclidAbs (R.switchVec xBar)) := rfl

@[simp] private lemma absLinearModelFormAux_inputMat (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    (absLinearModelFormAux R xBar c₀).inputMat = switchInputMat R xBar := rfl

@[simp] private lemma absLinearModelFormAux_linSwitch (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    (absLinearModelFormAux R xBar c₀).linSwitch = switchLinMat R xBar := rfl

@[simp] private lemma absLinearModelFormAux_absSwitch (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    (absLinearModelFormAux R xBar c₀).absSwitch = switchAbsMat R xBar := rfl

@[simp] private lemma absLinearModelFormAux_constVal (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    (absLinearModelFormAux R xBar c₀).constVal = c₀ := rfl

@[simp] private lemma absLinearModelFormAux_linInput (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    (absLinearModelFormAux R xBar c₀).linInput = outInputVec R xBar := rfl

@[simp] private lemma absLinearModelFormAux_linOut (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) :
    (absLinearModelFormAux R xBar c₀).linOut = outSwitchVec R xBar := rfl

/-- Abs-linear model form of `R` at `xBar`, obtained by linearizing `R.switchFun` and `R.outFun`
around `(xBar, R.switchVec xBar)` while retaining the exact coordinatewise absolute value. -/
noncomputable def absLinearModelForm (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) : AbsLinearForm n s :=
  absLinearModelFormAux R xBar (R.eval xBar - inner ℝ (outSwitchVec R xBar) (R.switchVec xBar))

/-- Definitional unfolding lemma for `AbsSmoothForm.absLinearModelForm`. -/
theorem absLinearModelForm_def (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n)) :
    R.absLinearModelForm xBar =
      let zBar := R.switchVec xBar
      let M := (R.absLinearModelForm xBar).linSwitch
      let L := (R.absLinearModelForm xBar).absSwitch
      { constSwitch := zBar - euclidMulVec M zBar - euclidMulVec L (euclidAbs zBar)
        inputMat := (R.absLinearModelForm xBar).inputMat
        linSwitch := M
        absSwitch := L
        constVal := R.eval xBar - inner ℝ (R.absLinearModelForm xBar).linOut zBar
        linInput := (R.absLinearModelForm xBar).linInput
        linOut := (R.absLinearModelForm xBar).linOut
        linSwitch_strictLower := (R.absLinearModelForm xBar).linSwitch_strictLower
        absSwitch_strictLower := (R.absLinearModelForm xBar).absSwitch_strictLower } := by
  rfl

/-- Incremental abs-linearization form of `R` at `xBar`, shifted so that evaluation at `dx`
approximates `R.eval (xBar + dx) - R.eval xBar`. -/
noncomputable def absLinearizeForm (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) : AbsLinearForm n s :=
  absLinearModelFormAux R xBar (-inner ℝ (outSwitchVec R xBar) (R.switchVec xBar))

/-- Definitional unfolding lemma for `AbsSmoothForm.absLinearizeForm`. -/
theorem absLinearizeForm_def (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n)) :
    R.absLinearizeForm xBar =
      let zBar := R.switchVec xBar
      let M := (R.absLinearizeForm xBar).linSwitch
      let L := (R.absLinearizeForm xBar).absSwitch
      { constSwitch := zBar - euclidMulVec M zBar - euclidMulVec L (euclidAbs zBar)
        inputMat := (R.absLinearizeForm xBar).inputMat
        linSwitch := M
        absSwitch := L
        constVal := -inner ℝ (R.absLinearizeForm xBar).linOut zBar
        linInput := (R.absLinearizeForm xBar).linInput
        linOut := (R.absLinearizeForm xBar).linOut
        linSwitch_strictLower := (R.absLinearizeForm xBar).linSwitch_strictLower
        absSwitch_strictLower := (R.absLinearizeForm xBar).absSwitch_strictLower } := by
  rfl

private lemma switchVec_absLinearizeForm_eq_model (R : AbsSmoothForm d n s)
    (xBar dx : EuclideanSpace ℝ (Fin n)) :
    (R.absLinearizeForm xBar).switchVec dx = (R.absLinearModelForm xBar).switchVec dx := by
  refine (R.absLinearModelForm xBar).eq_switchVec_of_fixedPoint dx ?_
  have h := (R.absLinearizeForm xBar).switchVec_eq dx
  change (R.absLinearizeForm xBar).switchVec dx =
    (R.absLinearModelForm xBar).constSwitch +
      euclidMulVec (R.absLinearModelForm xBar).inputMat dx +
      euclidMulVec (R.absLinearModelForm xBar).linSwitch
        ((R.absLinearizeForm xBar).switchVec dx) +
      euclidMulVec (R.absLinearModelForm xBar).absSwitch
        (euclidAbs ((R.absLinearizeForm xBar).switchVec dx))
  exact h

/-- At `dx = 0`, the switching vector of `R.absLinearizeForm xBar` equals `R.switchVec xBar`. -/
theorem switchVec_absLinearizeForm_zero (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (R.absLinearizeForm xBar).switchVec 0 = R.switchVec xBar := by
  symm
  refine (R.absLinearizeForm xBar).eq_switchVec_of_fixedPoint 0 ?_
  simp only [absLinearizeForm, absLinearModelFormAux_constSwitch, absLinearModelFormAux_inputMat,
    absLinearModelFormAux_linSwitch, absLinearModelFormAux_absSwitch, euclidMulVec_zero]
  abel

/-- Incremental abs-linearization `Δφ_R(x̄; dx)` of `R` at base point `xBar` and step `dx`. -/
noncomputable def absLinearize (R : AbsSmoothForm d n s)
    (xBar dx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (R.absLinearizeForm xBar).eval dx

/-- Definitional unfolding lemma for `AbsSmoothForm.absLinearize`. -/
theorem absLinearize_def (R : AbsSmoothForm d n s) (xBar dx : EuclideanSpace ℝ (Fin n)) :
    R.absLinearize xBar dx = (R.absLinearizeForm xBar).eval dx := by rfl

/-- Incremental abs-linearization equals the abs-linear model evaluation minus `R.eval xBar`. -/
theorem absLinearize_eq_model_sub (R : AbsSmoothForm d n s)
    (xBar dx : EuclideanSpace ℝ (Fin n)) :
    R.absLinearize xBar dx = (R.absLinearModelForm xBar).eval dx - R.eval xBar := by
  rw [absLinearize_def, AbsLinearForm.eval_def, AbsLinearForm.eval_def,
    R.switchVec_absLinearizeForm_eq_model xBar dx]
  simp only [absLinearizeForm, absLinearModelForm, absLinearModelFormAux_constVal,
    absLinearModelFormAux_linInput, absLinearModelFormAux_linOut]
  ring

/-- Incremental abs-linearization vanishes at the zero step `dx = 0`. -/
@[simp]
theorem absLinearize_zero (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n)) :
    R.absLinearize xBar 0 = 0 := by
  rw [absLinearize_def, AbsLinearForm.eval_def, R.switchVec_absLinearizeForm_zero xBar]
  simp [absLinearizeForm]

/-- Incremental abs-linearization `dx ↦ R.absLinearize xBar dx` is globally Lipschitz. -/
theorem exists_lipschitzWith_absLinearize (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ K : ℝ≥0, LipschitzWith K (R.absLinearize xBar) :=
  (R.absLinearizeForm xBar).exists_lipschitzWith_eval

/-- Continuity of `dx ↦ R.absLinearize xBar dx`. -/
theorem continuous_absLinearize (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n)) :
    Continuous (R.absLinearize xBar) :=
  (R.absLinearizeForm xBar).continuous_eval

end Linearization

/-! ### Specialization to smooth functions and abs-linear forms -/

section Specializations

private lemma euclid_eq_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ j : Fin m, v j • EuclideanSpace.single j 1 := by
  ext i
  simp [Pi.single_apply]

/-- For a $C^d$ smooth function (`1 ≤ d`), incremental abs-linearization of `ofContDiff hf`
coincides with the Fréchet derivative `fderiv ℝ f xBar dx`. -/
theorem absLinearize_ofContDiff {d n : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ d f) (xBar dx : EuclideanSpace ℝ (Fin n)) :
    (ofContDiff hf).absLinearize xBar dx = fderiv ℝ f xBar dx := by
  have hd0 : (d : WithTop ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : DifferentiableAt ℝ f xBar := (hf.differentiable hd0).differentiableAt
  rw [absLinearize_def, AbsLinearForm.eval_def]
  have hz0 : (ofContDiff hf).switchVec xBar = 0 := by ext i; exact Fin.elim0 i
  simp only [absLinearizeForm, absLinearModelFormAux_constVal, absLinearModelFormAux_linInput,
    absLinearModelFormAux_linOut, hz0, inner_zero_right, neg_zero, zero_add]
  have hout :
      ∀ j : Fin n,
        fderiv ℝ (ofContDiff hf).outFun (xBar, (0 : EuclideanSpace ℝ (Fin 0)))
          (EuclideanSpace.single j 1, 0) =
          fderiv ℝ f xBar (EuclideanSpace.single j 1) := by
    intro j
    have heq : (ofContDiff hf).outFun = fun p ↦ f p.1 := by rw [ofContDiff_def]
    have hcomp :
        HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0) ↦ f p.1)
          ((fderiv ℝ f xBar).comp (ContinuousLinearMap.fst ℝ _ _)) (xBar, 0) :=
      hdiff.hasFDerivAt.comp (xBar, (0 : EuclideanSpace ℝ (Fin 0))) hasFDerivAt_fst
    rw [heq, hcomp.fderiv]
    rfl
  rw [PiLp.inner_apply]
  simp only [outInputVec, RCLike.inner_apply, conj_trivial]
  have hmap : fderiv ℝ f xBar dx =
      ∑ j : Fin n, fderiv ℝ f xBar (dx j • EuclideanSpace.single j 1) := by
    conv_lhs => rw [euclid_eq_sum_single dx]
    exact map_sum (fderiv ℝ f xBar) _ Finset.univ
  rw [hz0, Subsingleton.elim ((ofContDiff hf).outSwitchVec xBar) 0, inner_zero_left, add_zero, hmap]
  apply Finset.sum_congr rfl
  intro j _
  have hj := congrArg (fun x ↦ dx j * x) (hout j)
  simpa [mul_comm] using hj

/-- For an abs-linear form `A : AbsLinearForm n s`, the switching vector of the incremental
abs-linearization form `((ofAbsLinear d A).absLinearizeForm xBar)` at `dx` equals
`A.switchVec (xBar + dx)`. -/
theorem switchVec_absLinearizeForm_ofAbsLinear {d n s : ℕ} (A : AbsLinearForm n s)
    (xBar dx : EuclideanSpace ℝ (Fin n)) :
    ((ofAbsLinear d A).absLinearizeForm xBar).switchVec dx = A.switchVec (xBar + dx) := by
  let R := ofAbsLinear d A
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s)) →L[ℝ]
      EuclideanSpace ℝ (Fin s) :=
    (A.inputMat.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)) +
      ((A.linSwitch.toEuclideanLin.toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
        (A.absSwitch.toEuclideanLin.toContinuousLinearMap.comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  have hsw : R.switchFun = fun p ↦ A.constSwitch + L p := by
    dsimp only [R]; rw [switchFun_ofAbsLinear]
    ext p i; simp [L, Matrix.mulVec, dotProduct, add_assoc]
  have hfderiv : ∀ p₀, fderiv ℝ R.switchFun p₀ = L := fun p₀ ↦ by
    rw [hsw]; exact (L.hasFDerivAt.const_add A.constSwitch).fderiv
  have hZ : switchInputMat R xBar = A.inputMat := by
    ext i j; simp [switchInputMat, hfderiv, L]
  have hM : switchLinMat R xBar = A.linSwitch := by
    ext i j; simp [switchLinMat, hfderiv, L]
  have hL : switchAbsMat R xBar = A.absSwitch := by
    ext i j; simp [switchAbsMat, hfderiv, L]
  have hz : R.switchVec xBar = A.switchVec xBar := congrFun (switchVec_ofAbsLinear d A) xBar
  symm
  refine (R.absLinearizeForm xBar).eq_switchVec_of_fixedPoint dx ?_
  simp only [absLinearizeForm, absLinearModelFormAux_constSwitch, absLinearModelFormAux_inputMat,
    absLinearModelFormAux_linSwitch, absLinearModelFormAux_absSwitch, hZ, hM, hL, hz]
  have h1 := A.switchVec_eq (xBar + dx)
  have h2 := A.switchVec_eq xBar
  nth_rw 1 [h1]
  nth_rw 1 [h2]
  rw [euclidMulVec_add]
  abel_nf

/-- For an abs-linear form `A : AbsLinearForm n s`, the signature of the incremental
abs-linearization form `((ofAbsLinear d A).absLinearizeForm xBar)` at `dx` equals
`A.signature (xBar + dx)`. -/
theorem signature_absLinearizeForm_ofAbsLinear {d n s : ℕ} (A : AbsLinearForm n s)
    (xBar dx : EuclideanSpace ℝ (Fin n)) :
    ((ofAbsLinear d A).absLinearizeForm xBar).signature dx = A.signature (xBar + dx) := by
  ext i
  rw [AbsLinearForm.signature_apply, AbsLinearForm.signature_apply,
    switchVec_absLinearizeForm_ofAbsLinear]

end Specializations

/-! ### Local positive homogeneity, Bouligand directional derivative, and quadratic remainder -/

section Calculus

variable {d n s : ℕ}

private def truncSwitchVec (z : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun j ↦ if j < i then z j else 0

@[simp]
private lemma truncSwitchVec_apply (z : EuclideanSpace ℝ (Fin s)) (i j : Fin s) :
    truncSwitchVec z i j = if j < i then z j else 0 := rfl

private lemma norm_truncSwitchVec_sub_le (u v : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    ‖truncSwitchVec u i - truncSwitchVec v i‖ ≤
      ∑ j ∈ Finset.univ.filter (· < i), |u j - v j| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  have hsum :
      ∑ j : Fin s, ((truncSwitchVec u i - truncSwitchVec v i) j) ^ 2 =
        ∑ j ∈ Finset.univ.filter (· < i), |u j - v j| ^ 2 := by
    rw [← Finset.sum_subset (Finset.filter_subset (· < i) Finset.univ)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j < i := (Finset.mem_filter.mp hj).2
      simp [truncSwitchVec_apply, hji, sq_abs]
    · intro j _ hj
      have hji : ¬ j < i := by simpa using hj
      simp [truncSwitchVec_apply, hji]
  rw [hsum]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)

private lemma norm_truncSwitchVec_sub_le_norm (u v : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    ‖truncSwitchVec u i - truncSwitchVec v i‖ ≤ ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.sub_apply, truncSwitchVec_apply]
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

private lemma sum_ofLp_apply {m k : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (∑ j : Fin m, f j).ofLp i = ∑ j : Fin m, (f j).ofLp i := by
  induction m with
  | zero => simp
  | succ m ih => simp [Fin.sum_univ_castSucc, ih]

private lemma fderiv_switchFun_eq_mulVec (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
    (v w : EuclideanSpace ℝ (Fin s)) :
    fderiv ℝ R.switchFun (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar)) (u, v, w) =
      euclidMulVec (switchInputMat R xBar) u +
        euclidMulVec (switchLinMat R xBar) v +
        euclidMulVec (switchAbsMat R xBar) w := by
  let L := fderiv ℝ R.switchFun (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar))
  have hdecomp : (u, v, w) =
      (∑ j : Fin n, u j • (EuclideanSpace.single j 1, (0 : EuclideanSpace ℝ (Fin s)),
        (0 : EuclideanSpace ℝ (Fin s)))) +
      (∑ j : Fin s, v j • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j 1,
        (0 : EuclideanSpace ℝ (Fin s)))) +
      (∑ j : Fin s, w j • ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin s)),
        EuclideanSpace.single j 1)) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, sum_ofLp_apply]
  have hL : L (u, v, w) = (∑ j : Fin n, u j • L (EuclideanSpace.single j 1, 0, 0)) +
      (∑ j : Fin s, v j • L (0, EuclideanSpace.single j 1, 0)) +
      (∑ j : Fin s, w j • L (0, 0, EuclideanSpace.single j 1)) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add, map_sum, map_sum, map_sum]
    congr 1
    · congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · exact L.map_smul (u j) (EuclideanSpace.single j 1, 0, 0)
      · exact L.map_smul (v j) (0, EuclideanSpace.single j 1, 0)
    · exact Finset.sum_congr rfl fun j _ ↦ L.map_smul (w j) (0, 0, EuclideanSpace.single j 1)
  ext i
  have hi := congrFun (congrArg WithLp.ofLp hL) i
  simp only [PiLp.add_apply, euclidMulVec_apply, switchInputMat,
    switchLinMat, switchAbsMat, Matrix.of_apply] at hi ⊢
  rw [sum_ofLp_apply, sum_ofLp_apply, sum_ofLp_apply] at hi
  simpa [mul_comm] using hi

private lemma fderiv_outFun_eq_inner (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin s)) :
    fderiv ℝ R.outFun (xBar, R.switchVec xBar) (u, v) =
      inner ℝ (outInputVec R xBar) u + inner ℝ (outSwitchVec R xBar) v := by
  let L := fderiv ℝ R.outFun (xBar, R.switchVec xBar)
  have hdecomp : (u, v) =
      (∑ j : Fin n, u j • (EuclideanSpace.single j 1, (0 : EuclideanSpace ℝ (Fin s)))) +
      (∑ j : Fin s, v j • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j 1)) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, sum_ofLp_apply]
  have hL : L (u, v) = (∑ j : Fin n, u j * L (EuclideanSpace.single j 1, 0)) +
      (∑ j : Fin s, v j * L (0, EuclideanSpace.single j 1)) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · simpa [smul_eq_mul] using L.map_smul (u j) (EuclideanSpace.single j 1, 0)
    · simpa [smul_eq_mul] using L.map_smul (v j) (0, EuclideanSpace.single j 1)
  change L (u, v) = _
  rw [hL, PiLp.inner_apply, PiLp.inner_apply]
  simp only [outInputVec, outSwitchVec, RCLike.inner_apply, conj_trivial]
  rfl

/-- Fixed-point Fréchet expansion of the linearized switching vector
`(R.absLinearizeForm xBar).switchVec dx`. -/
theorem absLinearizeForm_switchVec_sub_eq_fderiv (R : AbsSmoothForm d n s)
    (xBar dx : EuclideanSpace ℝ (Fin n)) :
    (R.absLinearizeForm xBar).switchVec dx =
      R.switchFun (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar)) +
        fderiv ℝ R.switchFun (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar))
          (dx, (R.absLinearizeForm xBar).switchVec dx - R.switchVec xBar,
            euclidAbs ((R.absLinearizeForm xBar).switchVec dx) -
              euclidAbs (R.switchVec xBar)) := by
  rw [fderiv_switchFun_eq_mulVec, ← R.switchVec_eq xBar]
  nth_rw 1 [(R.absLinearizeForm xBar).switchVec_eq dx]
  simp only [absLinearizeForm, absLinearModelFormAux_constSwitch, absLinearModelFormAux_inputMat,
    absLinearModelFormAux_linSwitch, absLinearModelFormAux_absSwitch, euclidMulVec_sub]
  abel

/-- Fréchet-derivative representation of `R.absLinearize xBar dx` in terms of `R.outFun`. -/
theorem absLinearize_eq_fderiv_outFun (R : AbsSmoothForm d n s)
    (xBar dx : EuclideanSpace ℝ (Fin n)) :
    R.absLinearize xBar dx =
      fderiv ℝ R.outFun (xBar, R.switchVec xBar)
        (dx, (R.absLinearizeForm xBar).switchVec dx - R.switchVec xBar) := by
  rw [absLinearize_def, AbsLinearForm.eval_def, fderiv_outFun_eq_inner]
  simp only [absLinearizeForm, absLinearModelFormAux_constVal, absLinearModelFormAux_linInput,
    absLinearModelFormAux_linOut, inner_sub_right]
  ring

private lemma exists_pos_inf_fin {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i : Fin k, r ≤ f i := by
  induction k with
  | zero => exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  | succ k _ =>
      let hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      exact ⟨Finset.univ.inf' hne f, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hf i,
        fun i ↦ Finset.inf'_le f (Finset.mem_univ i)⟩

private lemma absLinearizeForm_switchVec_smul_aux (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ > 0, ∀ dir : EuclideanSpace ℝ (Fin n), ‖dir‖ ≤ ρ →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        (R.absLinearizeForm xBar).switchVec (α • dir) - R.switchVec xBar =
          α • ((R.absLinearizeForm xBar).switchVec dir - R.switchVec xBar) := by
  let A := R.absLinearizeForm xBar
  let zBar := R.switchVec xBar
  have hcont : ∀ i : Fin s, Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ A.switchVec u i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp A.continuous_switchVec
  have h0 : ∀ i : Fin s, A.switchVec 0 i = zBar i := fun i ↦
    congrFun (congrArg WithLp.ofLp (R.switchVec_absLinearizeForm_zero xBar)) i
  have hball : ∀ i : Fin s, ∃ ρ > 0, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ ρ →
      (0 < zBar i → 0 < A.switchVec u i) ∧ (zBar i < 0 → A.switchVec u i < 0) := by
    intro i
    by_cases hpos : 0 < zBar i
    · have hnhds : {u | 0 < A.switchVec u i} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
        (hcont i).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by simpa [h0 i] using hpos))
      obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨r / 2, half_pos hr0, fun u hu ↦
        ⟨fun _ ↦ hr (by simpa [dist_zero_right] using lt_of_le_of_lt hu (half_lt_self hr0)),
          fun hneg ↦ absurd (hpos.trans hneg) (lt_irrefl 0)⟩⟩
    · by_cases hneg : zBar i < 0
      · have hnhds : {u | A.switchVec u i < 0} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
          (hcont i).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [h0 i] using hneg))
        obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hnhds
        refine ⟨r / 2, half_pos hr0, fun u hu ↦
          ⟨fun hpos' ↦ absurd hpos' hpos,
            fun _ ↦ hr (by simpa [dist_zero_right] using lt_of_le_of_lt hu (half_lt_self hr0))⟩⟩
      · exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨fun h1 ↦ absurd h1 hpos, fun h2 ↦ absurd h2 hneg⟩⟩
  choose ρi hρi_pos hρi using hball
  obtain ⟨ρ, hρ_pos, hρ_le⟩ := exists_pos_inf_fin ρi hρi_pos
  refine ⟨ρ, hρ_pos, fun dir hdir α hα ↦ ?_⟩
  have had_norm : ‖α • dir‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg hα.1]
    exact (mul_le_of_le_one_left (norm_nonneg dir) hα.2).trans hdir
  ext i
  refine WellFounded.induction
    (C := fun i : Fin s ↦ A.switchVec (α • dir) i - zBar i = α * (A.switchVec dir i - zBar i))
    wellFounded_lt i fun i ih ↦ ?_
  have hstep : ∀ u : EuclideanSpace ℝ (Fin n),
      A.switchVec u i - zBar i =
        euclidMulVec A.inputMat u i +
          ∑ j ∈ Finset.univ.filter (· < i), A.linSwitch i j * (A.switchVec u j - zBar j) +
          ∑ j ∈ Finset.univ.filter (· < i), A.absSwitch i j * (|A.switchVec u j| - |zBar j|) := by
    intro u
    have hu := A.switchVec_apply_lt u i
    have hzero := A.switchVec_apply_lt 0 i
    simp only [euclidMulVec_zero, PiLp.zero_apply, add_zero, h0] at hzero
    rw [hu, hzero]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hstep (α • dir), hstep dir, euclidMulVec_smul, PiLp.smul_apply, smul_eq_mul,
    mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_filter.mp hj).2]; ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j < i := (Finset.mem_filter.mp hj).2
    have habs_eq : |A.switchVec (α • dir) j| - |zBar j| = α * (|A.switchVec dir j| - |zBar j|) := by
      rcases lt_trichotomy (zBar j) 0 with hneg | hzero | hpos
      · have h1 := (hρi j (α • dir) (had_norm.trans (hρ_le j))).2 hneg
        have h2 := (hρi j dir (hdir.trans (hρ_le j))).2 hneg
        rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg hneg]; linarith [ih j hji]
      · have h1 : A.switchVec (α • dir) j = α * A.switchVec dir j := by simpa [hzero] using ih j hji
        rw [hzero, abs_zero, sub_zero, sub_zero, h1, abs_mul, abs_of_nonneg hα.1]
      · have h1 := (hρi j (α • dir) (had_norm.trans (hρ_le j))).1 hpos
        have h2 := (hρi j dir (hdir.trans (hρ_le j))).1 hpos
        rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos hpos]; exact ih j hji
    rw [habs_eq]; ring

/-- Local positive homogeneity of incremental abs-linearization: on a neighborhood of `0`,
`R.absLinearize xBar (α • dir) = α * R.absLinearize xBar dir` for all `α ∈ [0, 1]`. -/
theorem absLinearize_smul_of_mem_closedBall (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ > 0, ∀ dir : EuclideanSpace ℝ (Fin n), ‖dir‖ ≤ ρ →
      ∀ α ∈ Set.Icc (0 : ℝ) 1, R.absLinearize xBar (α • dir) = α * R.absLinearize xBar dir := by
  let _ := hd
  obtain ⟨ρ, hρ, hsw⟩ := R.absLinearizeForm_switchVec_smul_aux xBar
  refine ⟨ρ, hρ, fun dir hdir α hα ↦ ?_⟩
  rw [R.absLinearize_eq_fderiv_outFun xBar (α • dir),
    R.absLinearize_eq_fderiv_outFun xBar dir, hsw dir hdir α hα]
  have hp :
      (α • dir, α • ((R.absLinearizeForm xBar).switchVec dir - R.switchVec xBar)) =
        α • (dir, (R.absLinearizeForm xBar).switchVec dir - R.switchVec xBar) := rfl
  rw [hp, map_smul, smul_eq_mul]

private lemma norm_prod3_le {E₁ E₂ E₃ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [SeminormedAddCommGroup E₃] (x : E₁) (y : E₂) (z : E₃) :
    ‖(x, y, z)‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  have hx := norm_nonneg x; have hy := norm_nonneg y; have hz := norm_nonneg z
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

private lemma norm_prod2_le {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (x : E₁) (y : E₂) :
    ‖(x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  rw [Prod.norm_def]
  have hx := norm_nonneg x; have hy := norm_nonneg y
  exact max_le (by linarith) (by linarith)

private lemma abs_coord_le_norm (w : EuclideanSpace ℝ (Fin s)) (i : Fin s) : |w i| ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)

private lemma norm_le_sum_abs_coord (w : EuclideanSpace ℝ (Fin s)) :
    ‖w‖ ≤ ∑ i : Fin s, |w i| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ i : Fin s, (w i) ^ 2 = ∑ i : Fin s, |w i| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs (w i)).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)

private lemma switchVec_coord_eq_trunc (R : AbsSmoothForm d n s)
    (x : EuclideanSpace ℝ (Fin n)) (zRef : EuclideanSpace ℝ (Fin s)) (i : Fin s) :
    R.switchVec x i =
      R.switchFun (x, zRef + (truncSwitchVec (R.switchVec x) i - truncSwitchVec zRef i),
        euclidAbs (zRef + (truncSwitchVec (R.switchVec x) i - truncSwitchVec zRef i))) i := by
  rw [R.switchVec_apply_lt x i]
  refine R.strictLowerTriangular i x _ _ _ _ fun j hj ↦ ?_
  simp [truncSwitchVec_apply, hj]

private lemma absLinearizeForm_switchVec_sub_coord_eq_fderiv (R : AbsSmoothForm d n s)
    (xBar dx : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    (R.absLinearizeForm xBar).switchVec dx i - R.switchVec xBar i =
      (fderiv ℝ R.switchFun (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar))
        (dx, truncSwitchVec ((R.absLinearizeForm xBar).switchVec dx) i -
            truncSwitchVec (R.switchVec xBar) i,
          euclidAbs (R.switchVec xBar +
            (truncSwitchVec ((R.absLinearizeForm xBar).switchVec dx) i -
              truncSwitchVec (R.switchVec xBar) i)) -
            euclidAbs (R.switchVec xBar))) i := by
  let zBar := R.switchVec xBar
  let zLin := (R.absLinearizeForm xBar).switchVec dx
  let zLinTrunc := zBar + (truncSwitchVec zLin i - truncSwitchVec zBar i)
  have h1 :
      zLin i - zBar i =
        (fderiv ℝ R.switchFun (xBar, zBar, euclidAbs zBar)
          (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar)) i := by
    have heq := congrFun (congrArg WithLp.ofLp
      (R.absLinearizeForm_switchVec_sub_eq_fderiv xBar dx)) i
    have hsw : R.switchFun (xBar, zBar, euclidAbs zBar) i = zBar i :=
      congrFun (congrArg WithLp.ofLp (R.switchVec_eq xBar).symm) i
    simp only [PiLp.add_apply] at heq
    dsimp only [zBar, zLin] at heq hsw ⊢
    linarith
  have h2 :
      (fderiv ℝ R.switchFun (xBar, zBar, euclidAbs zBar)
        (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar)) i =
      (fderiv ℝ R.switchFun (xBar, zBar, euclidAbs zBar)
        (dx, truncSwitchVec zLin i - truncSwitchVec zBar i,
          euclidAbs zLinTrunc - euclidAbs zBar)) i := by
    rw [fderiv_switchFun_eq_mulVec, fderiv_switchFun_eq_mulVec]
    simp only [PiLp.add_apply, euclidMulVec_apply]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j < i
      · simp [zLin, zBar, truncSwitchVec_apply, hji]
      · rw [switchLinMat_strictLower R xBar i j (not_lt.mp hji), zero_mul, zero_mul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j < i
      · simp [zLinTrunc, zLin, zBar, truncSwitchVec_apply, hji]
      · rw [switchAbsMat_strictLower R xBar i j (not_lt.mp hji), zero_mul, zero_mul]
  exact h1.trans h2

private lemma switchCoord_error_split (R : AbsSmoothForm d n s)
    (x xBar : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    let z := R.switchVec x
    let zBar := R.switchVec xBar
    let zLin := (R.absLinearizeForm xBar).switchVec (x - xBar)
    let zTrunc := zBar + (truncSwitchVec z i - truncSwitchVec zBar i)
    let zLinTrunc := zBar + (truncSwitchVec zLin i - truncSwitchVec zBar i)
    let p₀ := (xBar, zBar, euclidAbs zBar)
    let q := (x, zTrunc, euclidAbs zTrunc)
    let qLin := (x, zLinTrunc, euclidAbs zLinTrunc)
    z i - zLin i =
      (R.switchFun q i - R.switchFun qLin i) +
        (R.switchFun qLin i - R.switchFun p₀ i - (fderiv ℝ R.switchFun p₀ (qLin - p₀)) i) := by
  intro z zBar zLin zTrunc zLinTrunc p₀ q qLin
  have hzi : z i = R.switchFun q i := R.switchVec_coord_eq_trunc x zBar i
  have hp0i : R.switchFun p₀ i = zBar i :=
    congrFun (congrArg WithLp.ofLp (R.switchVec_eq xBar).symm) i
  have hlin := R.absLinearizeForm_switchVec_sub_coord_eq_fderiv xBar (x - xBar) i
  have hqLin_sub :
      qLin - p₀ =
        (x - xBar, truncSwitchVec zLin i - truncSwitchVec zBar i,
          euclidAbs zLinTrunc - euclidAbs zBar) := by
    ext <;> simp [qLin, p₀, zLinTrunc]
  rw [hqLin_sub]
  dsimp only [z, zLin, zBar] at hzi hp0i hlin ⊢
  linarith

private lemma norm_truncPair_diff_le (z zLin zBar : EuclideanSpace ℝ (Fin s))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    let zTrunc := zBar + (truncSwitchVec z i - truncSwitchVec zBar i)
    let zLinTrunc := zBar + (truncSwitchVec zLin i - truncSwitchVec zBar i)
    ‖(x, zTrunc, euclidAbs zTrunc) - (x, zLinTrunc, euclidAbs zLinTrunc)‖ ≤
      2 * ∑ j ∈ Finset.univ.filter (· < i), |z j - zLin j| := by
  intro zTrunc zLinTrunc
  rw [show (x, zTrunc, euclidAbs zTrunc) - (x, zLinTrunc, euclidAbs zLinTrunc) =
    (0, truncSwitchVec z i - truncSwitchVec zLin i,
      euclidAbs zTrunc - euclidAbs zLinTrunc) by ext <;> simp [zTrunc, zLinTrunc]]
  have htr := norm_truncSwitchVec_sub_le z zLin i
  have habs : ‖euclidAbs zTrunc - euclidAbs zLinTrunc‖ ≤
      ∑ j ∈ Finset.univ.filter (· < i), |z j - zLin j| := by
    refine (norm_euclidAbs_sub_le zTrunc zLinTrunc).trans ?_
    have hdiff : zTrunc - zLinTrunc = truncSwitchVec z i - truncSwitchVec zLin i := by
      ext k; simp [zTrunc, zLinTrunc]
    rw [hdiff]
    exact htr
  refine (norm_prod3_le _ _ _).trans ?_
  simp only [norm_zero, zero_add]
  linarith

private lemma norm_qLin_sub_p0_le {zLin zBar : EuclideanSpace ℝ (Fin s)}
    {dx : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : ‖zLin - zBar‖ ≤ C * ‖dx‖) (i : Fin s) :
    let zLinTrunc := zBar + (truncSwitchVec zLin i - truncSwitchVec zBar i)
    ∀ xBar : EuclideanSpace ℝ (Fin n),
      ‖(xBar + dx, zLinTrunc, euclidAbs zLinTrunc) - (xBar, zBar, euclidAbs zBar)‖ ≤
        (1 + 2 * C) * ‖dx‖ := by
  intro zLinTrunc xBar
  rw [show (xBar + dx, zLinTrunc, euclidAbs zLinTrunc) - (xBar, zBar, euclidAbs zBar) =
    (dx, truncSwitchVec zLin i - truncSwitchVec zBar i,
      euclidAbs zLinTrunc - euclidAbs zBar) by ext <;> simp [zLinTrunc]]
  have htr : ‖truncSwitchVec zLin i - truncSwitchVec zBar i‖ ≤ C * ‖dx‖ :=
    (norm_truncSwitchVec_sub_le_norm zLin zBar i).trans hC
  have habs : ‖euclidAbs zLinTrunc - euclidAbs zBar‖ ≤ C * ‖dx‖ := by
    refine (norm_euclidAbs_sub_le zLinTrunc zBar).trans ?_
    simpa [zLinTrunc] using htr
  refine (norm_prod3_le _ _ _).trans ?_
  linarith

private lemma lt_of_mul_le_quarter_div {c x r : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) (hr : 0 < r)
    (h : x ≤ r / (8 * c)) : x < r / 4 := by
  have hc0 : 0 < c := by linarith
  have h1 : c * x ≤ r / 8 := by
    have := mul_le_mul_of_nonneg_left h hc0.le
    have hdiv : c * (r / (8 * c)) = r / 8 := by field_simp
    linarith
  have h2 : x ≤ c * x := by nlinarith
  linarith

private lemma switchVec_ball_bound (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r) :
    ∃ r_sw > 0, ∀ dx : EuclideanSpace ℝ (Fin n), ‖dx‖ ≤ r_sw →
      ‖R.switchVec (xBar + dx) - R.switchVec xBar‖ < r / 4 := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp
    ((R.continuous_switchVec hd).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (R.switchVec xBar) (by positivity : 0 < r / 4)))
  refine ⟨r₀ / 2, half_pos hr₀, fun dx hdx ↦ ?_⟩
  have hmem : xBar + dx ∈ Metric.ball xBar r₀ := by
    rw [Metric.mem_ball, dist_self_add_left]
    exact lt_of_le_of_lt hdx (half_lt_self hr₀)
  simpa [dist_eq_norm] using hball hmem

private lemma exists_fderiv_switchVec_bound (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∀ ε > 0, ∃ δ > 0, ∀ dx : EuclideanSpace ℝ (Fin n), ‖dx‖ ≤ δ →
      ‖R.switchVec (xBar + dx) - (R.absLinearizeForm xBar).switchVec dx‖ ≤ ε * ‖dx‖ := by
  let zBar := R.switchVec xBar
  let p₀ := (xBar, zBar, euclidAbs zBar)
  have hF_diff : DifferentiableAt ℝ R.switchFun p₀ :=
    (R.contDiff_switchFun.differentiable (Nat.cast_ne_zero.mpr (by omega))).differentiableAt
  obtain ⟨KF, U_F, hUF_nhds, hUF_lip⟩ :=
    (R.contDiff_switchFun.of_le (Nat.one_le_cast.mpr hd)).locallyLipschitz p₀
  obtain ⟨rF, hrF0, hrF⟩ := Metric.mem_nhds_iff.mp hUF_nhds
  obtain ⟨Kz_lin, hKz_lin⟩ := (R.absLinearizeForm xBar).exists_lipschitzWith_switchVec
  have hcoord_bound :
      ∀ i : Fin s, ∀ ε > 0, ∃ δ > 0, ∀ dx : EuclideanSpace ℝ (Fin n), ‖dx‖ ≤ δ →
        |R.switchVec (xBar + dx) i - (R.absLinearizeForm xBar).switchVec dx i| ≤ ε * ‖dx‖ := by
    intro i
    refine WellFounded.induction
      (C := fun i : Fin s ↦ ∀ ε > 0, ∃ δ > 0, ∀ dx : EuclideanSpace ℝ (Fin n), ‖dx‖ ≤ δ →
        |R.switchVec (xBar + dx) i - (R.absLinearizeForm xBar).switchVec dx i| ≤ ε * ‖dx‖)
      wellFounded_lt i fun i ih ε hε ↦ ?_
    let S := Finset.univ.filter (· < i)
    let C_lin : ℝ := 1 + 2 * (Kz_lin : ℝ)
    have hClin1 : 1 ≤ C_lin := by dsimp only [C_lin]; linarith [NNReal.coe_nonneg Kz_lin]
    let ηF : ℝ := ε / (2 * C_lin)
    obtain ⟨r_fd, hr_fd0, hr_fd⟩ := Metric.mem_nhds_iff.mp
      (hF_diff.hasFDerivAt.isLittleO.def (by positivity : 0 < ηF))
    let ε_sub : ℝ := ε / (2 * ((KF : ℝ) * 2 + 1) * (s + 1))
    have hprev : ∀ j : Fin s, ∃ δ > 0, j < i →
        ∀ dx : EuclideanSpace ℝ (Fin n), ‖dx‖ ≤ δ →
          |R.switchVec (xBar + dx) j - (R.absLinearizeForm xBar).switchVec dx j| ≤
            ε_sub * ‖dx‖ := fun j ↦ by
      by_cases hj : j < i
      · obtain ⟨δ, hδ0, hδ⟩ := ih j hj ε_sub (by positivity)
        exact ⟨δ, hδ0, fun _ ↦ hδ⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hj⟩
    choose δj hδj_pos hδj using hprev
    obtain ⟨r_lt, hr_lt0, hr_lt⟩ := exists_pos_inf_fin δj hδj_pos
    obtain ⟨r_sw, hr_sw0, hr_sw⟩ := R.switchVec_ball_bound hd xBar hrF0
    let r_b : ℝ := min (min (rF / (8 * C_lin)) (r_fd / (2 * C_lin))) (min r_sw r_lt)
    refine ⟨r_b, lt_min (lt_min (by positivity) (by positivity)) (lt_min hr_sw0 hr_lt0),
      fun dx hdx ↦ ?_⟩
    have hdx_rF : ‖dx‖ ≤ rF / (8 * C_lin) :=
      hdx.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hdx_rfd : ‖dx‖ ≤ r_fd / (2 * C_lin) :=
      hdx.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hdx_rsw : ‖dx‖ ≤ r_sw := hdx.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdx_rlt : ‖dx‖ ≤ r_lt := hdx.trans ((min_le_right _ _).trans (min_le_right _ _))
    let z := R.switchVec (xBar + dx)
    let zLin := (R.absLinearizeForm xBar).switchVec dx
    let zTrunc := zBar + (truncSwitchVec z i - truncSwitchVec zBar i)
    let zLinTrunc := zBar + (truncSwitchVec zLin i - truncSwitchVec zBar i)
    let q := (xBar + dx, zTrunc, euclidAbs zTrunc)
    let qLin := (xBar + dx, zLinTrunc, euclidAbs zLinTrunc)
    have hzLin_norm : ‖zLin - zBar‖ ≤ (Kz_lin : ℝ) * ‖dx‖ := by
      simpa [dist_eq_norm, zLin, R.switchVec_absLinearizeForm_zero xBar] using
        hKz_lin.dist_le_mul dx 0
    have hqLin_p0 : ‖qLin - p₀‖ ≤ C_lin * ‖dx‖ := norm_qLin_sub_p0_le hzLin_norm i xBar
    have hq_p0 : ‖q - p₀‖ < rF := by
      have hsub : q - p₀ = (dx, truncSwitchVec z i - truncSwitchVec zBar i,
          euclidAbs zTrunc - euclidAbs zBar) := by ext <;> simp [q, p₀, zTrunc]
      rw [hsub]
      have htr : ‖truncSwitchVec z i - truncSwitchVec zBar i‖ < rF / 4 :=
        (norm_truncSwitchVec_sub_le_norm z zBar i).trans_lt (hr_sw dx hdx_rsw)
      have habs : ‖euclidAbs zTrunc - euclidAbs zBar‖ < rF / 4 :=
        (norm_euclidAbs_sub_le zTrunc zBar).trans_lt (by simpa [zTrunc] using htr)
      have hdx_lt : ‖dx‖ < rF / 4 := lt_of_mul_le_quarter_div hClin1 (norm_nonneg dx) hrF0 hdx_rF
      exact (norm_prod3_le _ _ _).trans_lt (by linarith)
    have hqLin_p0_lt : ‖qLin - p₀‖ < rF := by
      have hdiv : C_lin * (rF / (8 * C_lin)) = rF / 8 := by field_simp
      linarith [mul_le_mul_of_nonneg_left hdx_rF (by linarith : 0 ≤ C_lin)]
    have hq_mem : q ∈ U_F := hrF (by rw [Metric.mem_ball, dist_eq_norm]; exact hq_p0)
    have hqLin_mem : qLin ∈ U_F := hrF (by rw [Metric.mem_ball, dist_eq_norm]; exact hqLin_p0_lt)
    have hterm1 : |R.switchFun q i - R.switchFun qLin i| ≤
        (KF : ℝ) * (2 * ∑ j ∈ S, |z j - zLin j|) := by
      have h1 := abs_coord_le_norm (R.switchFun q - R.switchFun qLin) i
      have h2 : ‖R.switchFun q - R.switchFun qLin‖ ≤ (KF : ℝ) * ‖q - qLin‖ := by
        simpa [dist_eq_norm] using hUF_lip.dist_le_mul q hq_mem qLin hqLin_mem
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
        (norm_truncPair_diff_le z zLin zBar (xBar + dx) i) (NNReal.coe_nonneg KF)))
    have hterm2 :
        |R.switchFun qLin i - R.switchFun p₀ i - (fderiv ℝ R.switchFun p₀ (qLin - p₀)) i| ≤
          (ε / 2) * ‖dx‖ := by
      have hqLin_rfd : ‖qLin - p₀‖ < r_fd := by
        have hdiv : C_lin * (r_fd / (2 * C_lin)) = r_fd / 2 := by field_simp
        linarith [mul_le_mul_of_nonneg_left hdx_rfd (by linarith : 0 ≤ C_lin)]
      have hlo := hr_fd (by rw [Metric.mem_ball, dist_eq_norm]; exact hqLin_rfd)
      have hcoord := abs_coord_le_norm
        (R.switchFun qLin - R.switchFun p₀ - fderiv ℝ R.switchFun p₀ (qLin - p₀)) i
      simp only [PiLp.sub_apply] at hcoord
      have hmul : ηF * (C_lin * ‖dx‖) = (ε / 2) * ‖dx‖ := by dsimp only [ηF]; field_simp
      have hfin := mul_le_mul_of_nonneg_left hqLin_p0 (by positivity : 0 ≤ ηF)
      exact hcoord.trans (hlo.trans (by linarith))
    have hsplit : z i - zLin i = (R.switchFun q i - R.switchFun qLin i) +
        (R.switchFun qLin i - R.switchFun p₀ i - (fderiv ℝ R.switchFun p₀ (qLin - p₀)) i) := by
      have hs := R.switchCoord_error_split (xBar + dx) xBar i
      have hxx : xBar + dx - xBar = dx := add_sub_cancel_left xBar dx
      simpa only [z, zLin, zTrunc, zLinTrunc, p₀, q, qLin, hxx] using hs
    have hsum_j : ∑ j ∈ S, |z j - zLin j| ≤ (s : ℝ) * (ε_sub * ‖dx‖) := by
      refine (Finset.sum_le_sum fun j hj ↦
        hδj j (Finset.mem_filter.mp hj).2 dx (hdx_rlt.trans (hr_lt j))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ s := Nat.cast_le.mpr (by simpa using Finset.card_le_univ S)
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hterm1_bound : (KF : ℝ) * (2 * ∑ j ∈ S, |z j - zLin j|) ≤ (ε / 2) * ‖dx‖ := by
      have h1 : (KF : ℝ) * (2 * ∑ j ∈ S, |z j - zLin j|) ≤
          (KF : ℝ) * (2 * ((s : ℝ) * (ε_sub * ‖dx‖))) := by gcongr
      have hpos1 : 0 < 2 * ((KF : ℝ) * 2 + 1) * (s + 1) := by positivity
      have h2 : (KF : ℝ) * 2 * (s : ℝ) ≤ ((KF : ℝ) * 2 + 1) * (s + 1) := by
        nlinarith [NNReal.coe_nonneg KF, (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
      have h3 : ((KF : ℝ) * 2 + 1) * (s + 1) * ε_sub = ε / 2 := by dsimp only [ε_sub]; field_simp
      have h4 : (KF : ℝ) * (2 * ((s : ℝ) * (ε_sub * ‖dx‖))) =
          ((KF : ℝ) * 2 * (s : ℝ) * ε_sub) * ‖dx‖ := by ring
      rw [h4] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg dx))
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  intro ε hε
  let εi : ℝ := ε / (s + 1)
  choose δi hδi_pos hδi using fun i : Fin s ↦ hcoord_bound i εi (by positivity)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_inf_fin δi hδi_pos
  refine ⟨δ, hδ_pos, fun dx hdx ↦ (norm_le_sum_abs_coord _).trans ?_⟩
  refine (Finset.sum_le_sum fun i _ ↦ hδi i dx (hdx.trans (hδ_le i))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hcard : (s : ℝ) * εi ≤ ε := by
    dsimp only [εi]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  exact mul_le_mul_of_nonneg_right hcard (norm_nonneg dx)

private lemma exists_fderiv_eval_bound (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∀ ε > 0, ∃ δ > 0, ∀ dx : EuclideanSpace ℝ (Fin n), ‖dx‖ ≤ δ →
      |R.eval (xBar + dx) - R.eval xBar - R.absLinearize xBar dx| ≤ ε * ‖dx‖ := by
  let zBar := R.switchVec xBar
  have hg_diff : DifferentiableAt ℝ R.outFun (xBar, zBar) :=
    (R.contDiff_outFun.differentiable (Nat.cast_ne_zero.mpr (by omega))).differentiableAt
  obtain ⟨Kg, U_g, hUg_nhds, hUg_lip⟩ :=
    (R.contDiff_outFun.of_le (Nat.one_le_cast.mpr hd)).locallyLipschitz (xBar, zBar)
  obtain ⟨rg, hrg0, hrg⟩ := Metric.mem_nhds_iff.mp hUg_nhds
  obtain ⟨Kz_lin, hKz_lin⟩ := (R.absLinearizeForm xBar).exists_lipschitzWith_switchVec
  intro ε hε
  let C_lin : ℝ := 1 + (Kz_lin : ℝ)
  have hClin1 : 1 ≤ C_lin := by dsimp only [C_lin]; linarith [NNReal.coe_nonneg Kz_lin]
  let ηg : ℝ := ε / (2 * C_lin)
  obtain ⟨r_fd, hr_fd0, hr_fd⟩ := Metric.mem_nhds_iff.mp
    (hg_diff.hasFDerivAt.isLittleO.def (by positivity : 0 < ηg))
  let ε_z : ℝ := ε / (2 * ((Kg : ℝ) + 1))
  obtain ⟨δ_z, hδz_pos, hδz⟩ := R.exists_fderiv_switchVec_bound hd xBar ε_z (by positivity)
  obtain ⟨r_sw, hr_sw0, hr_sw⟩ := R.switchVec_ball_bound hd xBar hrg0
  let δ : ℝ := min (min (rg / (8 * C_lin)) (r_fd / (2 * C_lin))) (min r_sw δ_z)
  refine ⟨δ, lt_min (lt_min (by positivity) (by positivity)) (lt_min hr_sw0 hδz_pos),
    fun dx hdx ↦ ?_⟩
  have hdx_rg : ‖dx‖ ≤ rg / (8 * C_lin) :=
    hdx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdx_rfd : ‖dx‖ ≤ r_fd / (2 * C_lin) :=
    hdx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdx_rsw : ‖dx‖ ≤ r_sw := hdx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdx_δz : ‖dx‖ ≤ δ_z := hdx.trans ((min_le_right _ _).trans (min_le_right _ _))
  let z := R.switchVec (xBar + dx)
  let zLin := (R.absLinearizeForm xBar).switchVec dx
  have hzLin_norm : ‖zLin - zBar‖ ≤ (Kz_lin : ℝ) * ‖dx‖ := by
    simpa [dist_eq_norm, zLin, R.switchVec_absLinearizeForm_zero xBar] using
      hKz_lin.dist_le_mul dx 0
  have hp_diff : ‖(xBar + dx, zLin) - (xBar, zBar)‖ ≤ C_lin * ‖dx‖ := by
    rw [show (xBar + dx, zLin) - (xBar, zBar) = (dx, zLin - zBar) by ext <;> simp]
    exact (norm_prod2_le _ _).trans (by dsimp only [C_lin]; linarith)
  have hp1_mem : (xBar + dx, z) ∈ U_g := by
    refine hrg ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show (xBar + dx, z) - (xBar, zBar) = (dx, z - zBar) by ext <;> simp]
    have hdx_lt : ‖dx‖ < rg / 4 := lt_of_mul_le_quarter_div hClin1 (norm_nonneg dx) hrg0 hdx_rg
    exact (norm_prod2_le _ _).trans_lt (by linarith [hr_sw dx hdx_rsw])
  have hp2_mem : (xBar + dx, zLin) ∈ U_g := by
    refine hrg ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiv : C_lin * (rg / (8 * C_lin)) = rg / 8 := by field_simp
    linarith [mul_le_mul_of_nonneg_left hdx_rg (by linarith : 0 ≤ C_lin)]
  have hterm1 : |R.outFun (xBar + dx, z) - R.outFun (xBar + dx, zLin)| ≤ (ε / 2) * ‖dx‖ := by
    have h1 : |R.outFun (xBar + dx, z) - R.outFun (xBar + dx, zLin)| ≤
        (Kg : ℝ) * ‖(xBar + dx, z) - (xBar + dx, zLin)‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hUg_lip.dist_le_mul _ hp1_mem _ hp2_mem
    rw [show (xBar + dx, z) - (xBar + dx, zLin) = (0, z - zLin) by ext <;> simp,
      Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h1
    have h2 : (Kg : ℝ) * ‖z - zLin‖ ≤ (Kg : ℝ) * (ε_z * ‖dx‖) :=
      mul_le_mul_of_nonneg_left (hδz dx hdx_δz) (NNReal.coe_nonneg Kg)
    have h3 : (Kg : ℝ) * ε_z ≤ ε / 2 := by
      dsimp only [ε_z]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [NNReal.coe_nonneg Kg]
    nlinarith [norm_nonneg dx]
  have hterm2 :
      |R.outFun (xBar + dx, zLin) - R.outFun (xBar, zBar) -
          fderiv ℝ R.outFun (xBar, zBar) (dx, zLin - zBar)| ≤ (ε / 2) * ‖dx‖ := by
    have hp_rfd : ‖(xBar + dx, zLin) - (xBar, zBar)‖ < r_fd := by
      have hdiv : C_lin * (r_fd / (2 * C_lin)) = r_fd / 2 := by field_simp
      linarith [mul_le_mul_of_nonneg_left hdx_rfd (by linarith : 0 ≤ C_lin)]
    have hsub : (xBar + dx, zLin) - (xBar, zBar) = (dx, zLin - zBar) := by ext <;> simp
    have hlo : ‖R.outFun (xBar + dx, zLin) - R.outFun (xBar, zBar) -
          fderiv ℝ R.outFun (xBar, zBar) ((xBar + dx, zLin) - (xBar, zBar))‖ ≤
        ηg * ‖(xBar + dx, zLin) - (xBar, zBar)‖ :=
      hr_fd (by rw [Metric.mem_ball, dist_eq_norm]; exact hp_rfd)
    rw [hsub, Real.norm_eq_abs] at hlo
    have hmul : ηg * (C_lin * ‖dx‖) = (ε / 2) * ‖dx‖ := by dsimp only [ηg]; field_simp
    have hfin := mul_le_mul_of_nonneg_left hp_diff (by positivity : 0 ≤ ηg)
    rw [hsub] at hfin
    linarith
  have hsplit :
      R.eval (xBar + dx) - R.eval xBar - R.absLinearize xBar dx =
        (R.outFun (xBar + dx, z) - R.outFun (xBar + dx, zLin)) +
          (R.outFun (xBar + dx, zLin) - R.outFun (xBar, zBar) -
            fderiv ℝ R.outFun (xBar, zBar) (dx, zLin - zBar)) := by
    rw [eval_def, eval_def, R.absLinearize_eq_fderiv_outFun xBar dx]
    dsimp only [z, zLin, zBar]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- On a neighborhood of the origin, the right-hand difference quotient of `R.eval` at `xBar`
along `dir` converges to `R.absLinearize xBar dir` as `τ → 0⁺`. -/
theorem exists_hasRightDirectionalDeriv_eval (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ > 0, ∀ dir : EuclideanSpace ℝ (Fin n), ‖dir‖ ≤ ρ →
      Filter.Tendsto (fun τ : ℝ ↦ (R.eval (xBar + τ • dir) - R.eval xBar) / τ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (R.absLinearize xBar dir)) := by
  obtain ⟨ρ, hρ, hhom⟩ := R.absLinearize_smul_of_mem_closedBall hd xBar
  refine ⟨ρ, hρ, fun dir hdir ↦ ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_cases hdir0 : dir = 0
  · exact ⟨1, zero_lt_one, fun τ _ _ ↦ by subst hdir0; simp [hε]⟩
  · have hdir_norm_pos : 0 < ‖dir‖ := norm_pos_iff.mpr hdir0
    obtain ⟨δ, hδ_pos, hδ⟩ := R.exists_fderiv_eval_bound hd xBar (ε / (2 * ‖dir‖)) (by positivity)
    refine ⟨min 1 (δ / ‖dir‖), lt_min zero_lt_one (by positivity), fun τ hτ hdist ↦ ?_⟩
    have hτ_pos : 0 < τ := hτ
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hdist
    have hτ_lt1 : τ < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hτ_lt_δ : τ < δ / ‖dir‖ := lt_of_lt_of_le hdist (min_le_right _ _)
    have hnorm_smul : ‖τ • dir‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
      exact (lt_div_iff₀ hdir_norm_pos).mp hτ_lt_δ |>.le
    have hrem := hδ (τ • dir) hnorm_smul
    rw [hhom dir hdir τ ⟨hτ_pos.le, hτ_lt1.le⟩, norm_smul, Real.norm_of_nonneg hτ_pos.le] at hrem
    rw [Real.dist_eq, show (R.eval (xBar + τ • dir) - R.eval xBar) / τ - R.absLinearize xBar dir =
      (R.eval (xBar + τ • dir) - R.eval xBar - τ * R.absLinearize xBar dir) / τ by
      field_simp [hτ_pos.ne'], abs_div, abs_of_pos hτ_pos, div_lt_iff₀ hτ_pos]
    have hmul : ε / (2 * ‖dir‖) * (τ * ‖dir‖) = (ε / 2) * τ := by field_simp [hdir_norm_pos.ne']
    rw [hmul] at hrem
    exact hrem.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hτ_pos)

/-- For every direction `dir`, the right-hand difference quotient of `R.eval` at `xBar` along
`dir` converges to `PaperLib.Optimization.rightDirectionalDeriv R.eval xBar dir` as `τ → 0⁺`. -/
theorem tendsto_rightDirectionalDeriv_eval (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar dir : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun τ : ℝ ↦ (R.eval (xBar + τ • dir) - R.eval xBar) / τ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (PaperLib.Optimization.rightDirectionalDeriv R.eval xBar dir)) := by
  obtain ⟨ρ, hρ, hloc⟩ := R.exists_hasRightDirectionalDeriv_eval hd xBar
  let c : ℝ := ρ / (‖dir‖ + 1)
  have hc_pos : 0 < c := by positivity
  have hc_norm : ‖c • dir‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg dir]
  have hmap : Filter.Tendsto (fun τ : ℝ ↦ τ / c) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hτ ↦ div_pos hτ hc_pos⟩
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.div_const c).continuousAt :
      Filter.Tendsto (fun τ : ℝ ↦ τ / c) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / c)))
  have hlim :
      Filter.Tendsto (fun τ : ℝ ↦ (R.eval (xBar + τ • dir) - R.eval xBar) / τ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (c⁻¹ * R.absLinearize xBar (c • dir))) := by
    refine ((hloc (c • dir) hc_norm).comp hmap).const_mul c⁻¹ |>.congr fun τ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [smul_smul, div_mul_cancel₀ _ hc_pos.ne']
    field_simp [hc_pos.ne']
  rw [PaperLib.Optimization.rightDirectionalDeriv_eq_of_tendsto hlim]
  exact hlim

/-- On a neighborhood of the origin, `PaperLib.Optimization.rightDirectionalDeriv R.eval xBar dir`
equals `R.absLinearize xBar dir`. -/
theorem exists_rightDirectionalDeriv_eval_eq_absLinearize (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ > 0, ∀ dir : EuclideanSpace ℝ (Fin n), ‖dir‖ ≤ ρ →
      PaperLib.Optimization.rightDirectionalDeriv R.eval xBar dir = R.absLinearize xBar dir := by
  obtain ⟨ρ, hρ, hloc⟩ := R.exists_hasRightDirectionalDeriv_eval hd xBar
  exact ⟨ρ, hρ,
    fun dir hdir ↦ PaperLib.Optimization.rightDirectionalDeriv_eq_of_tendsto (hloc dir hdir)⟩

/-- Positive homogeneity of the right-hand Bouligand directional derivative of `R.eval` for all
nonnegative scalars `α ≥ 0`. -/
theorem rightDirectionalDeriv_smul_of_nonneg (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar dir : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 ≤ α) :
    PaperLib.Optimization.rightDirectionalDeriv R.eval xBar (α • dir) =
      α * PaperLib.Optimization.rightDirectionalDeriv R.eval xBar dir := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp
  · have hmap : Filter.Tendsto (fun τ : ℝ ↦ α * τ) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hτ ↦ mul_pos hα_pos hτ⟩
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_const.mul continuous_id).continuousAt :
        Filter.Tendsto (fun τ : ℝ ↦ α * τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (α * 0)))
    have hlim :
        Filter.Tendsto (fun τ : ℝ ↦ (R.eval (xBar + τ • (α • dir)) - R.eval xBar) / τ)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (α * PaperLib.Optimization.rightDirectionalDeriv R.eval xBar dir)) := by
      refine ((R.tendsto_rightDirectionalDeriv_eval hd xBar dir).comp hmap).const_mul α |>.congr
        fun τ ↦ ?_
      change α * ((R.eval (xBar + (α * τ) • dir) - R.eval xBar) / (α * τ)) = _
      rw [mul_comm α τ, ← smul_smul]
      field_simp [hα_pos.ne']
    exact PaperLib.Optimization.rightDirectionalDeriv_eq_of_tendsto hlim

/-- Combined local tangent characterization: on a closed ball `‖dir‖ ≤ ρ`, `R.absLinearize xBar`
coincides with `PaperLib.Optimization.rightDirectionalDeriv R.eval xBar` and is positively
homogeneous on `[0, 1]`. -/
theorem exists_local_eq_absLinearize (hd : 1 ≤ d) (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ > 0, ∀ dir : EuclideanSpace ℝ (Fin n), ‖dir‖ ≤ ρ →
      R.absLinearize xBar dir = PaperLib.Optimization.rightDirectionalDeriv R.eval xBar dir ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1, R.absLinearize xBar (α • dir) = α * R.absLinearize xBar dir := by
  obtain ⟨ρ₁, hρ₁, hhom⟩ := R.absLinearize_smul_of_mem_closedBall hd xBar
  obtain ⟨ρ₂, hρ₂, hdir⟩ := R.exists_rightDirectionalDeriv_eval_eq_absLinearize hd xBar
  exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun dir hdir_norm ↦
    ⟨(hdir dir (hdir_norm.trans (min_le_right _ _))).symm,
      hhom dir (hdir_norm.trans (min_le_left _ _))⟩⟩

private lemma norm_bound_on_compact_closedBall {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) (r : ℝ) :
    ∃ C ≥ 1, ∀ x ∈ Metric.closedBall (0 : E) r, ‖f x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨max C₀ 1, le_max_right _ _, fun x hx ↦ (hC₀ x hx).trans (le_max_left _ _)⟩

private lemma fderiv_lip_and_taylor_on_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} (hd : 2 ≤ d) {f : E → F} (hf : ContDiff ℝ d f) (r : ℝ) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧
      (∀ p ∈ Metric.closedBall (0 : E) r, ∀ q ∈ Metric.closedBall (0 : E) r,
        ‖f q - f p‖ ≤ K * ‖q - p‖) ∧
      (∀ p ∈ Metric.closedBall (0 : E) r, ∀ q ∈ Metric.closedBall (0 : E) r,
        ‖f q - f p - fderiv ℝ f p (q - p)‖ ≤ L * ‖q - p‖ ^ 2) := by
  have hd2 : ((2 : ℕ) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := Nat.cast_le.mpr hd
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ (d : WithTop ℕ∞) := by norm_num at hd2 ⊢; exact hd2
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) h11
  obtain ⟨K, hK1, hK⟩ := norm_bound_on_compact_closedBall hf1.continuous r
  obtain ⟨L, hL1, hL⟩ :=
    norm_bound_on_compact_closedBall (hf1.fderiv_right (m := 0) le_rfl).continuous r
  have hconv : Convex ℝ (Metric.closedBall (0 : E) r) := convex_closedBall 0 r
  have hdiff : ∀ u : E, DifferentiableAt ℝ f u :=
    fun u ↦ (hf.differentiable (Nat.cast_ne_zero.mpr (by omega))).differentiableAt
  refine ⟨K, L, by linarith, by linarith,
    fun p hp q hq ↦ hconv.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hdiff u) hK hp hq,
    fun p hp q hq ↦ ?_⟩
  have hderiv_diff : ∀ u : E, DifferentiableAt ℝ (fderiv ℝ f) u :=
    fun u ↦ (hf1.differentiable (by simp)).differentiableAt
  have hbd : ∀ u ∈ segment ℝ p q, ‖fderiv ℝ f u - fderiv ℝ f p‖ ≤ L * ‖q - p‖ := by
    intro u hu
    have hu_le : ‖u - p‖ ≤ ‖q - p‖ := by
      rcases hu with ⟨a, b, _, hb, hab, rfl⟩
      have hsub : a • p + b • q - p = b • (q - p) := by
        calc
          a • p + b • q - p = a • p + b • q - (a + b) • p := by rw [hab, one_smul]
          _ = b • (q - p) := by rw [add_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact (hconv.norm_image_sub_le_of_norm_fderiv_le (fun v _ ↦ hderiv_diff v) hL hp
      (hconv.segment_subset hp hq hu)).trans (mul_le_mul_of_nonneg_left hu_le (by linarith))
  calc ‖f q - f p - fderiv ℝ f p (q - p)‖
    _ ≤ (L * ‖q - p‖) * ‖q - p‖ :=
      (convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun u _ ↦ (hdiff u).hasFDerivAt.hasFDerivWithinAt) hbd
        (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    _ = L * ‖q - p‖ ^ 2 := by ring

private lemma switchMat_entry_bounds (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {K : Set (EuclideanSpace ℝ (Fin n))} {RK Mz : ℝ}
    (hx_bound : ∀ x ∈ K, ‖x‖ ≤ RK) (hz_bound : ∀ x ∈ K, ‖R.switchVec x‖ ≤ Mz) :
    ∃ KF > 0, ∀ xBar ∈ K,
      (∀ (i : Fin s) (j : Fin n), |switchInputMat R xBar i j| ≤ KF) ∧
      (∀ (i j : Fin s), |switchLinMat R xBar i j| ≤ KF) ∧
      (∀ (i j : Fin s), |switchAbsMat R xBar i j| ≤ KF) := by
  have hd2 : ((2 : ℕ) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := Nat.cast_le.mpr hd
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ (d : WithTop ℕ∞) := by norm_num at hd2 ⊢; exact hd2
  have hF1 : ContDiff ℝ 1 (fderiv ℝ R.switchFun) := R.contDiff_switchFun.fderiv_right (m := 1) h11
  let Rp₀ : ℝ := max (RK + 2 * Mz + 1) 1
  obtain ⟨KF, hKF1, hKF⟩ := norm_bound_on_compact_closedBall hF1.continuous Rp₀
  refine ⟨KF, by linarith, fun xBar hxBar ↦ ?_⟩
  let p₀ := (xBar, R.switchVec xBar, euclidAbs (R.switchVec xBar))
  have hp₀_mem : p₀ ∈ Metric.closedBall 0 Rp₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_prod3_le _ _ _).trans ?_
    rw [norm_euclidAbs]
    exact le_trans (by linarith [hx_bound xBar hxBar, hz_bound xBar hxBar]) (le_max_left _ _)
  have hentry : ∀ (u : EuclideanSpace ℝ (Fin n)) (v w : EuclideanSpace ℝ (Fin s)),
      ‖u‖ + ‖v‖ + ‖w‖ ≤ 1 → ∀ i : Fin s, |fderiv ℝ R.switchFun p₀ (u, v, w) i| ≤ KF := by
    intro u v w huvw i
    exact (abs_coord_le_norm _ i).trans
      ((ContinuousLinearMap.le_opNorm (fderiv ℝ R.switchFun p₀) (u, v, w)).trans
        (by nlinarith [hKF p₀ hp₀_mem, norm_nonneg (fderiv ℝ R.switchFun p₀),
          (norm_prod3_le u v w).trans huvw]))
  refine ⟨fun i j ↦ hentry _ 0 0 (by simp [PiLp.norm_single]) i,
    fun i j ↦ hentry 0 _ 0 (by simp [PiLp.norm_single]) i,
    fun i j ↦ hentry 0 0 _ (by simp [PiLp.norm_single]) i⟩

private lemma exists_linear_switchVec_bound_on_compact (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {K : Set (EuclideanSpace ℝ (Fin n))} {RK Mz : ℝ}
    (hx_bound : ∀ x ∈ K, ‖x‖ ≤ RK) (hz_bound : ∀ x ∈ K, ‖R.switchVec x‖ ≤ Mz) :
    ∃ Clin ≥ 0, ∀ xBar ∈ K, ∀ dx : EuclideanSpace ℝ (Fin n),
      ‖(R.absLinearizeForm xBar).switchVec dx - R.switchVec xBar‖ ≤ Clin * ‖dx‖ := by
  obtain ⟨KF, hKF_pos, hmat_bound⟩ := R.switchMat_entry_bounds hd hx_bound hz_bound
  have hcoord : ∀ i : Fin s, ∃ Ci ≥ 0, ∀ xBar ∈ K, ∀ dx : EuclideanSpace ℝ (Fin n),
      |(R.absLinearizeForm xBar).switchVec dx i - R.switchVec xBar i| ≤ Ci * ‖dx‖ := by
    intro i
    refine WellFounded.induction
      (C := fun i : Fin s ↦ ∃ Ci ≥ 0, ∀ xBar ∈ K, ∀ dx : EuclideanSpace ℝ (Fin n),
        |(R.absLinearizeForm xBar).switchVec dx i - R.switchVec xBar i| ≤ Ci * ‖dx‖)
      wellFounded_lt i fun i ih ↦ ?_
    let S := Finset.univ.filter (· < i)
    have hprev : ∀ j : Fin s, ∃ Cj ≥ 0, j < i →
        ∀ xBar ∈ K, ∀ dx : EuclideanSpace ℝ (Fin n),
          |(R.absLinearizeForm xBar).switchVec dx j - R.switchVec xBar j| ≤ Cj * ‖dx‖ :=
      fun j ↦ by
        by_cases hj : j < i
        · obtain ⟨Cj, hCj0, hCj⟩ := ih j hj
          exact ⟨Cj, hCj0, fun _ ↦ hCj⟩
        · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
    choose Cj hCj0 hCj using hprev
    have hsum_nonneg : 0 ≤ ∑ j ∈ S, Cj j := Finset.sum_nonneg fun j _ ↦ hCj0 j
    refine ⟨(n : ℝ) * KF + 2 * KF * ∑ j ∈ S, Cj j, by positivity, fun xBar hxBar dx ↦ ?_⟩
    obtain ⟨hZ_b, hM_b, hL_b⟩ := hmat_bound xBar hxBar
    let A := R.absLinearizeForm xBar
    let zBar := R.switchVec xBar
    have h0 : ∀ j : Fin s, A.switchVec 0 j = zBar j := fun j ↦
      congrFun (congrArg WithLp.ofLp (R.switchVec_absLinearizeForm_zero xBar)) j
    have hstep : A.switchVec dx i - zBar i = euclidMulVec A.inputMat dx i +
        ∑ j ∈ S, A.linSwitch i j * (A.switchVec dx j - zBar j) +
        ∑ j ∈ S, A.absSwitch i j * (|A.switchVec dx j| - |zBar j|) := by
      have hu := A.switchVec_apply_lt dx i
      have hzero := A.switchVec_apply_lt 0 i
      simp only [euclidMulVec_zero, PiLp.zero_apply, add_zero, h0] at hzero
      rw [hu, hzero]
      simp only [mul_sub, Finset.sum_sub_distrib, S]
      ring
    rw [hstep]
    have h1 : |euclidMulVec A.inputMat dx i| ≤ (n : ℝ) * KF * ‖dx‖ := by
      rw [euclidMulVec_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ j ∈ Finset.univ, |A.inputMat i j * dx j| ≤ KF * ‖dx‖ := fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hZ_b i j) (abs_coord_le_norm dx j) (abs_nonneg _) hKF_pos.le
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf; exact le_rfl
    have h2 : |∑ j ∈ S, A.linSwitch i j * (A.switchVec dx j - zBar j)| ≤
        KF * (∑ j ∈ S, Cj j) * ‖dx‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul]
      have hM : |A.linSwitch i j| ≤ KF := hM_b i j
      have hdz := hCj j (Finset.mem_filter.mp hj).2 xBar hxBar dx
      nlinarith [abs_nonneg (A.linSwitch i j), abs_nonneg (A.switchVec dx j - zBar j),
        hCj0 j, norm_nonneg dx]
    have h3 : |∑ j ∈ S, A.absSwitch i j * (|A.switchVec dx j| - |zBar j|)| ≤
        KF * (∑ j ∈ S, Cj j) * ‖dx‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul]
      have hL : |A.absSwitch i j| ≤ KF := hL_b i j
      have hdz : |(|A.switchVec dx j| - |zBar j|)| ≤ Cj j * ‖dx‖ :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans (hCj j (Finset.mem_filter.mp hj).2 xBar hxBar dx)
      nlinarith [abs_nonneg (A.absSwitch i j),
        abs_nonneg (|A.switchVec dx j| - |zBar j|), hCj0 j, norm_nonneg dx]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h3).trans ?_)
    linarith
  choose Ci hCi0 hCi using hcoord
  refine ⟨∑ i : Fin s, Ci i, Finset.sum_nonneg fun i _ ↦ hCi0 i, fun xBar hxBar dx ↦ ?_⟩
  refine (norm_le_sum_abs_coord _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hCi i xBar hxBar dx

private lemma exists_quad_switchVec_bound_on_compact (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {K : Set (EuclideanSpace ℝ (Fin n))} {RK Mz Clin : ℝ}
    (hRK0 : 0 < RK) (hMz0 : 0 < Mz) (hClin0 : 0 ≤ Clin)
    (hx_bound : ∀ x ∈ K, ‖x‖ ≤ RK) (hz_bound : ∀ x ∈ K, ‖R.switchVec x‖ ≤ Mz)
    (hlin_bound : ∀ xBar ∈ K, ∀ dx : EuclideanSpace ℝ (Fin n),
      ‖(R.absLinearizeForm xBar).switchVec dx - R.switchVec xBar‖ ≤ Clin * ‖dx‖) :
    ∃ Cz ≥ 0, ∀ x ∈ K, ∀ xBar ∈ K,
      ‖R.switchVec x - (R.absLinearizeForm xBar).switchVec (x - xBar)‖ ≤ Cz * ‖x - xBar‖ ^ 2 := by
  let Rp : ℝ := 2 * RK + 6 * Mz + 2 * (1 + 2 * Clin) * (2 * RK + 1) + 2
  obtain ⟨KF', LF, hKF'_pos, hLF_pos, hF_lip, hF_taylor⟩ :=
    fderiv_lip_and_taylor_on_closedBall hd R.contDiff_switchFun Rp
  have hcoord : ∀ i : Fin s, ∃ Czi ≥ 0, ∀ x ∈ K, ∀ xBar ∈ K,
      |R.switchVec x i - (R.absLinearizeForm xBar).switchVec (x - xBar) i| ≤
        Czi * ‖x - xBar‖ ^ 2 := by
    intro i
    refine WellFounded.induction
      (C := fun i : Fin s ↦ ∃ Czi ≥ 0, ∀ x ∈ K, ∀ xBar ∈ K,
        |R.switchVec x i - (R.absLinearizeForm xBar).switchVec (x - xBar) i| ≤
          Czi * ‖x - xBar‖ ^ 2)
      wellFounded_lt i fun i ih ↦ ?_
    let S := Finset.univ.filter (· < i)
    have hprev : ∀ j : Fin s, ∃ Czj ≥ 0, j < i →
        ∀ x ∈ K, ∀ xBar ∈ K,
          |R.switchVec x j - (R.absLinearizeForm xBar).switchVec (x - xBar) j| ≤
            Czj * ‖x - xBar‖ ^ 2 :=
      fun j ↦ by
        by_cases hj : j < i
        · obtain ⟨Czj, hCzj0, hCzj⟩ := ih j hj
          exact ⟨Czj, hCzj0, fun _ ↦ hCzj⟩
        · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
    choose Czj hCzj0 hCzj using hprev
    have hsum_nonneg : 0 ≤ ∑ j ∈ S, Czj j := Finset.sum_nonneg fun j _ ↦ hCzj0 j
    refine ⟨2 * KF' * ∑ j ∈ S, Czj j + LF * (1 + 2 * Clin) ^ 2, by positivity,
      fun x hx xBar hxBar ↦ ?_⟩
    let dx := x - xBar
    have hdx_bound : ‖dx‖ ≤ 2 * RK :=
      (norm_sub_le x xBar).trans (by linarith [hx_bound x hx, hx_bound xBar hxBar])
    let z := R.switchVec x
    let zBar := R.switchVec xBar
    let zLin := (R.absLinearizeForm xBar).switchVec dx
    let zTrunc := zBar + (truncSwitchVec z i - truncSwitchVec zBar i)
    let zLinTrunc := zBar + (truncSwitchVec zLin i - truncSwitchVec zBar i)
    let p₀ := (xBar, zBar, euclidAbs zBar)
    let q := (x, zTrunc, euclidAbs zTrunc)
    let qLin := (x, zLinTrunc, euclidAbs zLinTrunc)
    have hp₀_mem : p₀ ∈ Metric.closedBall 0 Rp := by
      rw [Metric.mem_closedBall, dist_zero_right]; refine (norm_prod3_le _ _ _).trans ?_
      rw [norm_euclidAbs]; dsimp only [Rp]
      nlinarith [hx_bound xBar hxBar, hz_bound xBar hxBar, hClin0, hRK0, hMz0]
    have hq_mem : q ∈ Metric.closedBall 0 Rp := by
      rw [Metric.mem_closedBall, dist_zero_right]; refine (norm_prod3_le _ _ _).trans ?_
      rw [norm_euclidAbs]
      have hzTr : ‖zTrunc‖ ≤ 3 * Mz := by
        have h1 := norm_add_le zBar (truncSwitchVec z i - truncSwitchVec zBar i)
        have h2 := norm_truncSwitchVec_sub_le_norm z zBar i; have h3 := norm_sub_le z zBar
        linarith [hz_bound x hx, hz_bound xBar hxBar]
      dsimp only [Rp]; nlinarith [hx_bound x hx, hClin0, hRK0, hMz0]
    have hqLin_p0 : ‖qLin - p₀‖ ≤ (1 + 2 * Clin) * ‖dx‖ := by
      have hsub_eq : xBar + dx = x := add_sub_cancel xBar x
      simpa [qLin, p₀, zLinTrunc, hsub_eq] using
        norm_qLin_sub_p0_le (hlin_bound xBar hxBar dx) i xBar
    have hqLin_mem : qLin ∈ Metric.closedBall 0 Rp := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖qLin‖ ≤ ‖p₀‖ + ‖qLin - p₀‖ := by simpa using norm_add_le p₀ (qLin - p₀)
      have hp₀_le : ‖p₀‖ ≤ RK + Mz * 2 := by
        refine (norm_prod3_le _ _ _).trans ?_
        rw [norm_euclidAbs]; linarith [hx_bound xBar hxBar, hz_bound xBar hxBar]
      have h2 := mul_le_mul_of_nonneg_left (by linarith : ‖dx‖ ≤ 2 * RK + 1)
        (by linarith : 0 ≤ 1 + 2 * Clin)
      have hnonneg : 0 ≤ 2 * RK + 6 * Mz + 2 * (1 + 2 * Clin) * (2 * RK + 1) + 2 := by positivity
      dsimp only [Rp]; linarith
    have hsplit := R.switchCoord_error_split x xBar i
    have hterm1 : |R.switchFun q i - R.switchFun qLin i| ≤
        (2 * KF' * ∑ j ∈ S, Czj j) * ‖dx‖ ^ 2 := by
      have h1 : |R.switchFun q i - R.switchFun qLin i| ≤ KF' * ‖q - qLin‖ :=
        (abs_coord_le_norm _ i).trans (hF_lip qLin hqLin_mem q hq_mem)
      have h2 : ∑ j ∈ S, |z j - zLin j| ≤ (∑ j ∈ S, Czj j) * ‖dx‖ ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj ↦ hCzj j (Finset.mem_filter.mp hj).2 x hx xBar hxBar
      have h3 := norm_truncPair_diff_le z zLin zBar x i; nlinarith [norm_nonneg (q - qLin)]
    have hterm2 :
        |R.switchFun qLin i - R.switchFun p₀ i - (fderiv ℝ R.switchFun p₀ (qLin - p₀)) i| ≤
          LF * (1 + 2 * Clin) ^ 2 * ‖dx‖ ^ 2 := by
      have h1 : |R.switchFun qLin i - R.switchFun p₀ i - (fderiv ℝ R.switchFun p₀ (qLin - p₀)) i| ≤
          LF * ‖qLin - p₀‖ ^ 2 :=
        (abs_coord_le_norm _ i).trans (hF_taylor p₀ hp₀_mem qLin hqLin_mem)
      have h2 : ‖qLin - p₀‖ ^ 2 ≤ ((1 + 2 * Clin) * ‖dx‖) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hqLin_p0)
      nlinarith [sq_nonneg ‖dx‖]
    rw [show z i - zLin i = _ from hsplit]
    exact (abs_add_le _ _).trans (by dsimp only [dx]; linarith)
  choose Czi hCzi0 hCzi using hcoord
  refine ⟨∑ i : Fin s, Czi i, Finset.sum_nonneg fun i _ ↦ hCzi0 i, fun x hx xBar hxBar ↦ ?_⟩
  refine (norm_le_sum_abs_coord _).trans ?_
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ hCzi i x hx xBar hxBar

/-- Uniform second-order quadratic remainder bound on compact subsets (`2 ≤ d`, Griewank 2013,
Proposition 1): for any compact set `K ⊆ ℝ^n`, there exists `γ > 0` such that
`|R.eval x - R.eval xBar - R.absLinearize xBar (x - xBar)| ≤ γ * ‖x - xBar‖ ^ 2`
for all `x, xBar ∈ K`. -/
theorem exists_quadratic_approx_on_compact (hd : 2 ≤ d) (R : AbsSmoothForm d n s)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    ∃ γ > 0, ∀ x ∈ K, ∀ xBar ∈ K,
      |R.eval x - R.eval xBar - R.absLinearize xBar (x - xBar)| ≤ γ * ‖x - xBar‖ ^ 2 := by
  by_cases hKne : K.Nonempty
  · obtain ⟨RK, hRK0, hRK⟩ := hK.isBounded.subset_closedBall_lt 0 0
    have hx_bound : ∀ x ∈ K, ‖x‖ ≤ RK := fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRK hx
    obtain ⟨Mz, hMz0, hMz⟩ :=
      (hK.image (R.continuous_switchVec (by omega))).isBounded.subset_closedBall_lt 0 0
    have hzK_bound : ∀ x ∈ K, ‖R.switchVec x‖ ≤ Mz := fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMz (Set.mem_image_of_mem _ hx)
    obtain ⟨Clin, hClin0, hlin_bound⟩ :=
      R.exists_linear_switchVec_bound_on_compact hd hx_bound hzK_bound
    obtain ⟨Cz, hCz0, hz_quad⟩ :=
      R.exists_quad_switchVec_bound_on_compact hd hRK0 hMz0 hClin0 hx_bound hzK_bound hlin_bound
    let Rg : ℝ := 2 * RK + 2 * Mz + 2 * (1 + Clin) * (2 * RK + 1) + 2
    obtain ⟨Kg, Lg, hKg_pos, hLg_pos, hg_lip, hg_taylor⟩ :=
      fderiv_lip_and_taylor_on_closedBall hd R.contDiff_outFun Rg
    refine ⟨Kg * Cz + Lg * (1 + Clin) ^ 2 + 1, by positivity, fun x hx xBar hxBar ↦ ?_⟩
    let dx := x - xBar
    have hdx_bound : ‖dx‖ ≤ 2 * RK :=
      (norm_sub_le x xBar).trans (by linarith [hx_bound x hx, hx_bound xBar hxBar])
    let z := R.switchVec x
    let zBar := R.switchVec xBar
    let zLin := (R.absLinearizeForm xBar).switchVec dx
    have hnonneg : 0 ≤ 2 * RK + 2 * Mz + 2 * (1 + Clin) * (2 * RK + 1) + 2 := by positivity
    have hp₀_g : (xBar, zBar) ∈ Metric.closedBall 0 Rg := by
      rw [Metric.mem_closedBall, dist_zero_right]; refine (norm_prod2_le _ _).trans ?_
      dsimp only [Rg]; nlinarith [hx_bound xBar hxBar, hzK_bound xBar hxBar, hClin0, hRK0, hMz0]
    have hp1_g : (x, z) ∈ Metric.closedBall 0 Rg := by
      rw [Metric.mem_closedBall, dist_zero_right]; refine (norm_prod2_le _ _).trans ?_
      dsimp only [Rg]; nlinarith [hx_bound x hx, hzK_bound x hx, hClin0, hRK0, hMz0]
    have hp_diff : ‖(x, zLin) - (xBar, zBar)‖ ≤ (1 + Clin) * ‖dx‖ := by
      rw [show (x, zLin) - (xBar, zBar) = (dx, zLin - zBar) by ext <;> simp [dx]]
      exact (norm_prod2_le _ _).trans (by linarith [hlin_bound xBar hxBar dx])
    have hp2_g : (x, zLin) ∈ Metric.closedBall 0 Rg := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖(x, zLin)‖ ≤ ‖(xBar, zBar)‖ + ‖(x, zLin) - (xBar, zBar)‖ := by
        simpa using norm_add_le (xBar, zBar) ((x, zLin) - (xBar, zBar))
      have hp₀_le : ‖(xBar, zBar)‖ ≤ RK + Mz :=
        (norm_prod2_le _ _).trans (by linarith [hx_bound xBar hxBar, hzK_bound xBar hxBar])
      have h2 := mul_le_mul_of_nonneg_left (by linarith : ‖dx‖ ≤ 2 * RK + 1)
        (by linarith : 0 ≤ 1 + Clin)
      dsimp only [Rg]; linarith
    have hsplit : R.eval x - R.eval xBar - R.absLinearize xBar dx =
        (R.outFun (x, z) - R.outFun (x, zLin)) + (R.outFun (x, zLin) - R.outFun (xBar, zBar) -
          fderiv ℝ R.outFun (xBar, zBar) ((x, zLin) - (xBar, zBar))) := by
      rw [show (x, zLin) - (xBar, zBar) = (dx, zLin - zBar) by ext <;> simp [dx],
        eval_def, eval_def, R.absLinearize_eq_fderiv_outFun xBar dx]
      dsimp only [z, zLin, zBar]; ring
    have hterm1 : |R.outFun (x, z) - R.outFun (x, zLin)| ≤ Kg * Cz * ‖dx‖ ^ 2 := by
      have h1 : |R.outFun (x, z) - R.outFun (x, zLin)| ≤ Kg * ‖(x, z) - (x, zLin)‖ := by
        simpa [Real.norm_eq_abs] using hg_lip (x, zLin) hp2_g (x, z) hp1_g
      rw [show (x, z) - (x, zLin) = (0, z - zLin) by ext <;> simp,
        Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h1
      have h2 := hz_quad x hx xBar hxBar; nlinarith [norm_nonneg (z - zLin)]
    have hterm2 : |R.outFun (x, zLin) - R.outFun (xBar, zBar) -
        fderiv ℝ R.outFun (xBar, zBar) ((x, zLin) - (xBar, zBar))| ≤
        Lg * (1 + Clin) ^ 2 * ‖dx‖ ^ 2 := by
      have h1 : |R.outFun (x, zLin) - R.outFun (xBar, zBar) -
          fderiv ℝ R.outFun (xBar, zBar) ((x, zLin) - (xBar, zBar))| ≤
          Lg * ‖(x, zLin) - (xBar, zBar)‖ ^ 2 := by
        simpa [Real.norm_eq_abs] using hg_taylor (xBar, zBar) hp₀_g (x, zLin) hp2_g
      have h2 : ‖(x, zLin) - (xBar, zBar)‖ ^ 2 ≤ ((1 + Clin) * ‖dx‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hp_diff)
      nlinarith [sq_nonneg ‖dx‖]
    rw [hsplit]
    have hfin := mul_le_mul_of_nonneg_right
      (by linarith : Kg * Cz + Lg * (1 + Clin) ^ 2 ≤ Kg * Cz + Lg * (1 + Clin) ^ 2 + 1)
      (sq_nonneg ‖dx‖)
    exact (abs_add_le _ _).trans (by dsimp only [dx] at hterm1 hterm2 hfin ⊢; linarith)
  · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (hKne ⟨x, hx⟩)⟩

end Calculus

end AbsSmoothForm

end PaperLib.Optimization
