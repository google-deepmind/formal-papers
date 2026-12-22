module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Real-Analyticity of Feedforward Artificial Neural Network Realizations

This module proves that standard smooth activation functions (`Real.tanh` and Mathlib's
`Real.sigmoid`), affine layers (`AffineLayer.eval`), coordinatewise multidimensional activations
(`multidimAct`), and feedforward artificial neural network realizations (`ANNChain.realize`,
`ANNChain.realizeWith`, `ANN.realize`, `ANN.realizeAt`, and their coordinate projections) are
real-analytic everywhere on Euclidean coordinate spaces (`Set.univ`).

## Main declarations

- `NeuralNetwork.analyticOnNhd_tanh`: `Real.tanh` is real-analytic on `Set.univ`.
- `NeuralNetwork.analyticOnNhd_sigmoid`: `Real.sigmoid` is real-analytic on `Set.univ`.
- `NeuralNetwork.AffineLayer.analyticOnNhd_eval`: real-analyticity of an `AffineLayer` evaluation.
- `NeuralNetwork.analyticOnNhd_multidimAct`: real-analyticity of coordinatewise `multidimAct a`.
- `NeuralNetwork.ANNChain.analyticOnNhd_realize`, `NeuralNetwork.ANNChain.realizeWith`,
  `NeuralNetwork.ANNChain.analyticOnNhd_realizeWith`: real-analyticity of `ANNChain` realizations
  with uniform or per-layer real-analytic activations.
- `NeuralNetwork.ANN.analyticOnNhd_realize`, `NeuralNetwork.ANN.analyticOnNhd_realize_coord`,
  `NeuralNetwork.ANN.analyticOnNhd_realizeAt`, `NeuralNetwork.ANN.analyticOnNhd_realizeAt_coord`,
  `NeuralNetwork.ANN.analyticOnNhd_realize_tanh`,
  `NeuralNetwork.ANN.analyticOnNhd_realize_sigmoid`,
  `NeuralNetwork.ANN.analyticOnNhd_realizeAt_tanh`,
  `NeuralNetwork.ANN.analyticOnNhd_realizeAt_sigmoid`: real-analyticity of bundled `ANN`
  realizations and their specializations to `Real.tanh` and `Real.sigmoid`.

## References

* Linara Adilova, Henning Petzka, Asja Fischer, Bernhard C. Geiger, *Geometric and Information
  Compression of Representations in Deep Learning*, arXiv:2606.21593 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace NeuralNetwork

/-! ### 1. Real-Analyticity of Hyperbolic Tangent and Logistic Sigmoid -/

section Activations

/-- The hyperbolic tangent `Real.tanh` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_tanh : AnalyticOnNhd ℝ Real.tanh Set.univ := by
  have hfn : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  refine Real.analyticOnNhd_sinh.div Real.analyticOnNhd_cosh fun x _ ↦ ?_
  exact (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh x)).ne'

/-- Mathlib's logistic sigmoid `Real.sigmoid` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_sigmoid : AnalyticOnNhd ℝ Real.sigmoid Set.univ :=
  _root_.analyticOnNhd_sigmoid

end Activations

/-! ### 2. Real-Analyticity of Affine Layers and Coordinatewise Activations -/

section LayersAndMultidimAct

private noncomputable def affineLinearMap {m n : ℕ} (L : AffineLayer m n) :
    (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) where
  toFun := L.weight.mulVec
  map_add' := L.weight.mulVec_add
  map_smul' := L.weight.mulVec_smul
  cont := continuous_pi fun i ↦ by
    change Continuous fun x : Fin m → ℝ ↦ ∑ j : Fin m, L.weight i j * x j
    fun_prop

private lemma affineLayer_eval_eq {m n : ℕ} (L : AffineLayer m n) :
    L.eval = fun x ↦ affineLinearMap L x + L.bias := by
  ext x i
  rfl

/-- Every affine layer `L : AffineLayer m n` induces a real-analytic map `L.eval` on
`Fin m → ℝ`. -/
theorem AffineLayer.analyticOnNhd_eval {m n : ℕ} (L : AffineLayer m n) :
    AnalyticOnNhd ℝ L.eval Set.univ := by
  rw [affineLayer_eval_eq L]
  exact (affineLinearMap L).analyticOnNhd Set.univ |>.add analyticOnNhd_const

/-- If `a : ℝ → ℝ` is real-analytic on `Set.univ`, then its `d`-dimensional coordinatewise
application `multidimAct a` is real-analytic on `Fin d → ℝ`. -/
theorem analyticOnNhd_multidimAct {d : ℕ} {a : ℝ → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ) :
    AnalyticOnNhd ℝ (multidimAct a : (Fin d → ℝ) → (Fin d → ℝ)) Set.univ := by
  rw [analyticOnNhd_pi_iff]
  intro i
  have hproj : AnalyticOnNhd ℝ (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d)
      (φ := fun _ ↦ ℝ) i) Set.univ :=
    ContinuousLinearMap.analyticOnNhd _ Set.univ
  have hcomp : AnalyticOnNhd ℝ
      (a ∘ ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i) Set.univ :=
    ha.comp hproj (Set.mapsTo_univ _ _)
  simpa [Function.comp_def, multidimAct_apply] using hcomp

private lemma analyticOnNhd_castVec {m n : ℕ} (h : m = n) :
    AnalyticOnNhd ℝ (castVec h) Set.univ := by
  subst h
  have hfun : castVec (rfl : m = m) = fun x : Fin m → ℝ ↦ x := by
    ext x i
    rfl
  rw [hfun]
  exact analyticOnNhd_id

end LayersAndMultidimAct

/-! ### 3. Real-Analyticity of Network Chains and Bundled ANNs -/

section ChainAndANN

namespace ANNChain

/-- Realization `ℝ^m → ℝ^n` of an `ANNChain` with per-layer activation family
`a : ℕ → ℝ → ℝ`, applying `a l` after hidden layer `l` (`0 ≤ l < c.length - 1`) and no activation
after the final output layer. -/
@[expose] def realizeWith : {m n : ℕ} → ANNChain m n → (ℕ → ℝ → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, single L, _, x => L.eval x
  | _, _, cons head tail, a, x =>
      tail.realizeWith (fun k ↦ a (k + 1)) (multidimAct (a 0) (head.eval x))

/-- Unapplied definitional equality for `ANNChain.realizeWith` on a single layer. -/
theorem realizeWith_single_def {m n : ℕ} (L : AffineLayer m n) (a : ℕ → ℝ → ℝ) :
    (single L).realizeWith a = L.eval :=
  rfl

/-- Applied definitional equality for `ANNChain.realizeWith` on a single layer. -/
@[simp, grind =]
theorem realizeWith_single {m n : ℕ} (L : AffineLayer m n) (a : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (single L).realizeWith a x = L.eval x :=
  rfl

/-- Applied definitional equality for `ANNChain.realizeWith` on `cons`. -/
@[simp, grind =]
theorem realizeWith_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (cons head tail).realizeWith a x =
      tail.realizeWith (fun j ↦ a (j + 1)) (multidimAct (a 0) (head.eval x)) :=
  rfl

/-- A constant per-layer activation schedule recovers `ANNChain.realize`. -/
theorem realizeWith_const {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) :
    c.realizeWith (fun _ ↦ a) = c.realize a := by
  induction c with
  | single _ => rfl
  | cons head tail ih =>
    ext x i
    simp [realizeWith_cons, realize_cons, ih]

/-- If every hidden-layer activation `a k` (`k < c.length - 1`) is real-analytic on `Set.univ`,
then `c.realizeWith a` is real-analytic on `Fin m → ℝ`. -/
theorem analyticOnNhd_realizeWith {m n : ℕ} (c : ANNChain m n) {a : ℕ → ℝ → ℝ}
    (ha : ∀ k < c.length - 1, AnalyticOnNhd ℝ (a k) Set.univ) :
    AnalyticOnNhd ℝ (c.realizeWith a) Set.univ := by
  induction c generalizing a with
  | single L =>
    simpa [realizeWith_single_def] using L.analyticOnNhd_eval
  | cons head tail ih =>
    have h0 : AnalyticOnNhd ℝ (a 0) Set.univ :=
      ha 0 (by simpa [length_cons] using tail.length_pos)
    have htail : ∀ k < tail.length - 1, AnalyticOnNhd ℝ (a (k + 1)) Set.univ := by
      intro k hk
      apply ha (k + 1)
      rw [length_cons]
      omega
    have hfun : (cons head tail).realizeWith a =
        (tail.realizeWith (fun k ↦ a (k + 1))) ∘ (multidimAct (a 0)) ∘ head.eval := by
      ext x i
      rfl
    rw [hfun]
    refine (ih htail).comp ?_ (Set.mapsTo_univ _ _)
    exact (analyticOnNhd_multidimAct h0).comp head.analyticOnNhd_eval (Set.mapsTo_univ _ _)

/-- If `a : ℝ → ℝ` is real-analytic on `Set.univ`, then the chain realization `c.realize a` is
real-analytic on `Fin m → ℝ`. -/
theorem analyticOnNhd_realize {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ}
    (ha : AnalyticOnNhd ℝ a Set.univ) :
    AnalyticOnNhd ℝ (c.realize a) Set.univ := by
  rw [← c.realizeWith_const a]
  exact c.analyticOnNhd_realizeWith fun _ _ ↦ ha

end ANNChain

namespace ANN

/-- If `a : ℝ → ℝ` is real-analytic on `Set.univ`, then `Φ.realize a` is real-analytic on
`Fin Φ.inDim → ℝ`. -/
theorem analyticOnNhd_realize (Φ : ANN) {a : ℝ → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ) :
    AnalyticOnNhd ℝ (Φ.realize a) Set.univ :=
  Φ.chain.analyticOnNhd_realize ha

/-- Every output coordinate `x ↦ Φ.realize a x i` of an `ANN` with real-analytic activation
`a` is real-analytic on `Fin Φ.inDim → ℝ`. -/
theorem analyticOnNhd_realize_coord (Φ : ANN) {a : ℝ → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ)
    (i : Fin Φ.outDim) :
    AnalyticOnNhd ℝ (fun x ↦ Φ.realize a x i) Set.univ :=
  (analyticOnNhd_pi_iff.mp (Φ.analyticOnNhd_realize ha)) i

/-- If `a : ℝ → ℝ` is real-analytic on `Set.univ`, then the dimension-transported realization
`Φ.realizeAt a hin hout` is real-analytic on `Fin m → ℝ`. -/
theorem analyticOnNhd_realizeAt (Φ : ANN) {a : ℝ → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    AnalyticOnNhd ℝ (Φ.realizeAt a hin hout) Set.univ := by
  have hfun : Φ.realizeAt a hin hout =
      (castVec hout.symm) ∘ (Φ.realize a) ∘ (castVec hin) := by
    ext x i
    rfl
  rw [hfun]
  refine (analyticOnNhd_castVec hout.symm).comp ?_ (Set.mapsTo_univ _ _)
  exact (Φ.analyticOnNhd_realize ha).comp (analyticOnNhd_castVec hin) (Set.mapsTo_univ _ _)

/-- Every output coordinate `x ↦ Φ.realizeAt a hin hout x i` of a dimension-transported `ANN`
with real-analytic activation `a` is real-analytic on `Fin m → ℝ`. -/
theorem analyticOnNhd_realizeAt_coord (Φ : ANN) {a : ℝ → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) (i : Fin n) :
    AnalyticOnNhd ℝ (fun x ↦ Φ.realizeAt a hin hout x i) Set.univ :=
  (analyticOnNhd_pi_iff.mp (Φ.analyticOnNhd_realizeAt ha hin hout)) i

/-- Every `Real.tanh`-activated neural network realization `Φ.realize Real.tanh` is
real-analytic on `Fin Φ.inDim → ℝ`. -/
theorem analyticOnNhd_realize_tanh (Φ : ANN) :
    AnalyticOnNhd ℝ (Φ.realize Real.tanh) Set.univ :=
  Φ.analyticOnNhd_realize analyticOnNhd_tanh

/-- Every `Real.sigmoid`-activated neural network realization `Φ.realize Real.sigmoid` is
real-analytic on `Fin Φ.inDim → ℝ`. -/
theorem analyticOnNhd_realize_sigmoid (Φ : ANN) :
    AnalyticOnNhd ℝ (Φ.realize Real.sigmoid) Set.univ :=
  Φ.analyticOnNhd_realize _root_.analyticOnNhd_sigmoid

/-- Every dimension-transported `Real.tanh`-activated neural network realization
`Φ.realizeAt Real.tanh hin hout` is real-analytic on `Fin m → ℝ`. -/
theorem analyticOnNhd_realizeAt_tanh (Φ : ANN) {m n : ℕ} (hin : Φ.inDim = m)
    (hout : Φ.outDim = n) :
    AnalyticOnNhd ℝ (Φ.realizeAt Real.tanh hin hout) Set.univ :=
  Φ.analyticOnNhd_realizeAt analyticOnNhd_tanh hin hout

/-- Every dimension-transported `Real.sigmoid`-activated neural network realization
`Φ.realizeAt Real.sigmoid hin hout` is real-analytic on `Fin m → ℝ`. -/
theorem analyticOnNhd_realizeAt_sigmoid (Φ : ANN) {m n : ℕ} (hin : Φ.inDim = m)
    (hout : Φ.outDim = n) :
    AnalyticOnNhd ℝ (Φ.realizeAt Real.sigmoid hin hout) Set.univ :=
  Φ.analyticOnNhd_realizeAt _root_.analyticOnNhd_sigmoid hin hout

end ANN

end ChainAndANN

end NeuralNetwork
