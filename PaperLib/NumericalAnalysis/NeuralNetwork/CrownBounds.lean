module

public import PaperLib.NumericalAnalysis.NeuralNetwork.LayerStates

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Interval and CROWN Backward Linear Bound Propagation for Neural Networks

Reusable mathematical infrastructure under standard Lean axioms for forward interval bound
propagation (IBP) and 0th-order CROWN backward linear bound propagation on feedforward neural
networks (`ANNChain` and `ANN`):

1. **Forward interval bound propagation**: `affineBox`, `boxMap`, `monotoneBox`, `tanhBox`,
   `ibpPreAct`, `ibpPreAct_sound`, `ibpTanh`, and `ibpTanh_sound`.
2. **Backward CROWN propagation**: indexed backward propagation (`crownBackprop`,
   `crownBackpropFin`), recursive CROWN pre-activation boxes (`crownPreActBox`,
   `crownPreActBox_sound`), output affine and box bounds (`crownChain`, `crownANN`,
   `crownANNAuto`), and `Real.tanh` specializations (`convexOn_tanh_Iic`, `concaveOn_tanh_Ici`,
   `crownTanhRelaxation`, `crownPreActTanh`, `crownTanhANN`).
3. **Non-vacuity and sharpness witness**: `exists_crown_tanh_ann_witness` on a concrete 2-layer
   `Real.tanh` network (`2 → 2 → 1`) over `[-1, 1] × [-1, 1]`.

## Main declarations

- `NumericalAnalysis.affineBox`, `NumericalAnalysis.boxMap`, `NumericalAnalysis.monotoneBox`,
  `NumericalAnalysis.tanhBox`, `NumericalAnalysis.ibpPreAct`, `NumericalAnalysis.ibpPreAct_sound`,
  `NumericalAnalysis.ibpTanh`, `NumericalAnalysis.ibpTanh_sound`.
- `NumericalAnalysis.crownBackprop`, `NumericalAnalysis.crownBackprop_sound`,
  `NumericalAnalysis.crownPreActBox`, `NumericalAnalysis.crownPreActBox_sound`,
  `NumericalAnalysis.crownChain`, `NumericalAnalysis.crownChain_sound`,
  `NumericalAnalysis.crownANN`, `NumericalAnalysis.crownANN_sound`,
  `NumericalAnalysis.crownANN_box_sound`, `NumericalAnalysis.crownANNAuto`,
  `NumericalAnalysis.crownTanhRelaxation`, `NumericalAnalysis.crownPreActTanh`,
  `NumericalAnalysis.crownTanhANN`, `NumericalAnalysis.crownTanhANN_sound`,
  `NumericalAnalysis.crownTanhANN_box_sound`, `NumericalAnalysis.exists_crown_tanh_ann_witness`.

## References

* Francisco Eiras, Adel Bibi, Rudy Bunel, Krishnamurthy Dj Dvijotham, Philip H.S. Torr, et al.,
  *Efficient Error Certification for Physics-Informed Neural Networks*, arXiv:2305.10157 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open NeuralNetwork
open scoped Matrix

noncomputable section


section CrownANN

/-- Direct interval-arithmetic image of `B : IntervalBox m` through `L : AffineLayer m k`. -/
def affineBox {m k : ℕ} (L : AffineLayer m k) (B : IntervalBox m) : IntervalBox k where
  lo := fun j ↦ B.affineBoxMin (L.weight j) (L.bias j)
  hi := fun j ↦ B.affineBoxMax (L.weight j) (L.bias j)
  le := fun j ↦ le_trans (B.affineBoxMin_le (L.weight j) (L.bias j) B.mem_lo)
    (B.le_affineBoxMax (L.weight j) (L.bias j) B.mem_lo)

@[simp, grind =]
lemma affineBox_lo {m k : ℕ} (L : AffineLayer m k) (B : IntervalBox m) (j : Fin k) :
    (affineBox L B).lo j = B.affineBoxMin (L.weight j) (L.bias j) := by rfl

@[simp, grind =]
lemma affineBox_hi {m k : ℕ} (L : AffineLayer m k) (B : IntervalBox m) (j : Fin k) :
    (affineBox L B).hi j = B.affineBoxMax (L.weight j) (L.bias j) := by rfl

/-- Soundness of `affineBox L B` for `L.eval` over `B`. -/
theorem affineBox_sound {m k : ℕ} (L : AffineLayer m k) (B : IntervalBox m)
    {x : Fin m → ℝ} (hx : B.mem x) : (affineBox L B).mem (L.eval x) := by
  intro j
  rw [affineBox_lo, affineBox_hi, AffineLayer.eval_apply]
  exact ⟨B.affineBoxMin_le (L.weight j) (L.bias j) hx,
    B.le_affineBoxMax (L.weight j) (L.bias j) hx⟩

/-- Coordinatewise interval map `boxMap σBox B` applying a scalar interval map `σBox` to every
coordinate interval of `B`. -/
def boxMap {d : ℕ} (σBox : RealInterval → RealInterval) (B : IntervalBox d) :
    IntervalBox d where
  lo := fun i ↦ (σBox (B.toInterval i)).lo
  hi := fun i ↦ (σBox (B.toInterval i)).hi
  le := fun i ↦ (σBox (B.toInterval i)).le

@[simp, grind =]
lemma boxMap_lo {d : ℕ} (σBox : RealInterval → RealInterval) (B : IntervalBox d) (i : Fin d) :
    (boxMap σBox B).lo i = (σBox (B.toInterval i)).lo := by rfl

@[simp, grind =]
lemma boxMap_hi {d : ℕ} (σBox : RealInterval → RealInterval) (B : IntervalBox d) (i : Fin d) :
    (boxMap σBox B).hi i = (σBox (B.toInterval i)).hi := by rfl

/-- Soundness of `boxMap σBox` for `multidimAct σ` whenever `σBox` is sound for `σ`. -/
theorem boxMap_sound {σ : ℝ → ℝ} {σBox : RealInterval → RealInterval}
    (hσ : ∀ (I : RealInterval) (y : ℝ), I.mem y → (σBox I).mem (σ y))
    {d : ℕ} (B : IntervalBox d) {y : Fin d → ℝ} (hy : B.mem y) :
    (boxMap σBox B).mem (multidimAct σ y) := by
  intro i
  exact hσ (B.toInterval i) (y i) ((B.mem_toInterval_iff y i).mpr (hy i))

/-- Exact interval image of a monotone scalar activation `σ : ℝ → ℝ`. -/
def monotoneBox (σ : ℝ → ℝ) (hσ : Monotone σ) (I : RealInterval) : RealInterval where
  lo := σ I.lo
  hi := σ I.hi
  le := hσ I.le

/-- Soundness of `monotoneBox σ hσ` for `σ`. -/
theorem monotoneBox_sound (σ : ℝ → ℝ) (hσ : Monotone σ) (I : RealInterval) (y : ℝ)
    (hy : I.mem y) : (monotoneBox σ hσ I).mem (σ y) :=
  ⟨hσ hy.1, hσ hy.2⟩

/-- Exact computable interval enclosure for `Real.tanh` via `Real.tanh_strictMono`. -/
def tanhBox : RealInterval → RealInterval :=
  monotoneBox Real.tanh (StrictMono.monotone Real.tanh_strictMono)

/-- Soundness of `tanhBox` for `Real.tanh`. -/
theorem tanhBox_sound (I : RealInterval) (y : ℝ) (hy : I.mem y) :
    (tanhBox I).mem (Real.tanh y) :=
  monotoneBox_sound Real.tanh (StrictMono.monotone Real.tanh_strictMono) I y hy

/-- Forward interval bound propagation (IBP) for pre-activation states `c.preAct σ k` of an
`ANNChain`, returning the zero singleton box for `k ≥ c.length`. -/
def ibpPreActChain : {m n : ℕ} → (c : ANNChain m n) → (σBox : RealInterval → RealInterval) →
    IntervalBox m → (k : ℕ) → IntervalBox (c.dimAt (k + 1))
  | _, _, ANNChain.single L, _, B, 0 => affineBox L B
  | _, _, ANNChain.single _, _, _, _ + 1 => ⟨0, 0, fun _ ↦ le_rfl⟩
  | _, _, ANNChain.cons head _, _, B, 0 => affineBox head B
  | _, _, ANNChain.cons head tail, σBox, B, k + 1 =>
    ibpPreActChain tail σBox (boxMap σBox (affineBox head B)) k

/-- Forward IBP pre-activation bound `ANN.ibpPreAct Φ σBox B k` for an `ANN`. -/
def ibpPreAct (Φ : ANN) (σBox : RealInterval → RealInterval)
    (B : IntervalBox Φ.inDim) (k : ℕ) : IntervalBox (Φ.dimAt (k + 1)) :=
  ibpPreActChain Φ.chain σBox B k

/-- Definitional formula for `ibpPreAct`. -/
theorem ibpPreAct_def (Φ : ANN) (σBox : RealInterval → RealInterval)
    (B : IntervalBox Φ.inDim) (k : ℕ) :
    ibpPreAct Φ σBox B k = ibpPreActChain Φ.chain σBox B k := by rfl

/-- Forward IBP pre-activation bound specialized to `Real.tanh`. -/
def ibpTanh (Φ : ANN) (B : IntervalBox Φ.inDim) (k : ℕ) : IntervalBox (Φ.dimAt (k + 1)) :=
  ibpPreAct Φ tanhBox B k

/-- Definitional formula for `ibpTanh`. -/
theorem ibpTanh_def (Φ : ANN) (B : IntervalBox Φ.inDim) (k : ℕ) :
    ibpTanh Φ B k = ibpPreAct Φ tanhBox B k := by rfl

/-- Soundness of `ibpPreActChain` for `c.preAct σ k`. -/
theorem ibpPreActChain_sound {m n : ℕ} (c : ANNChain m n) {σ : ℝ → ℝ}
    {σBox : RealInterval → RealInterval}
    (hσ : ∀ (I : RealInterval) (y : ℝ), I.mem y → (σBox I).mem (σ y))
    (B : IntervalBox m) {x : Fin m → ℝ} (hx : B.mem x) (k : ℕ) :
    (ibpPreActChain c σBox B k).mem (c.preAct σ k x) := by
  induction c generalizing k with
  | single L =>
    cases k with
    | zero =>
      rw [ibpPreActChain, ANNChain.preAct_single_zero]
      exact affineBox_sound L B hx
    | succ k' =>
      intro i
      simp [ibpPreActChain, ANNChain.preAct_single_succ]
  | cons head tail ih =>
    cases k with
    | zero =>
      rw [ibpPreActChain, ANNChain.preAct_cons_zero]
      exact affineBox_sound head B hx
    | succ k' =>
      rw [ibpPreActChain, ANNChain.preAct_cons_succ]
      exact ih (boxMap σBox (affineBox head B))
        (boxMap_sound hσ (affineBox head B) (affineBox_sound head B hx)) k'

/-- Soundness of `ibpPreAct` for `Φ.preAct σ k`. -/
theorem ibpPreAct_sound (Φ : ANN) {σ : ℝ → ℝ} {σBox : RealInterval → RealInterval}
    (hσ : ∀ (I : RealInterval) (y : ℝ), I.mem y → (σBox I).mem (σ y))
    (B : IntervalBox Φ.inDim) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) (k : ℕ) :
    (ibpPreAct Φ σBox B k).mem (Φ.preAct σ k x) := by
  rw [ibpPreAct_def, ANN.preAct_def]
  exact ibpPreActChain_sound Φ.chain hσ B hx k

/-- Soundness of `ibpTanh` for `Φ.preAct Real.tanh k`. -/
theorem ibpTanh_sound (Φ : ANN) (B : IntervalBox Φ.inDim) {x : Fin Φ.inDim → ℝ}
    (hx : B.mem x) (k : ℕ) :
    (ibpTanh Φ B k).mem (Φ.preAct Real.tanh k x) :=
  ibpPreAct_sound Φ tanhBox_sound B hx k

/-- Backward CROWN linear bound propagation on `c : ANNChain m n` from stage `k` down to `0`,
given pre-activation box bounds `boxes` and a scalar `LinearRelaxation` selector `rel`. -/
def crownBackprop {m n dOut : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) :
    (k : ℕ) → AffineVecBound dOut (c.dimAt (k + 1)) → AffineVecBound dOut m
  | 0, Ab => Ab.affineStep (c.layerAt 0)
  | k + 1, Ab =>
    let AbAffine := Ab.affineStep (c.layerAt (k + 1))
    let boxK := boxes k
    let AbAct := AbAffine.actStep boxK (fun i ↦ rel (boxK.lo i) (boxK.hi i) (boxK.le i))
    crownBackprop c σ boxes rel k AbAct

@[simp, grind =]
lemma crownBackprop_zero {m n dOut : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (Ab : AffineVecBound dOut (c.dimAt 1)) :
    crownBackprop c σ boxes rel 0 Ab = Ab.affineStep (c.layerAt 0) := by rfl

@[simp, grind =]
lemma crownBackprop_succ {m n dOut : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (k : ℕ) (Ab : AffineVecBound dOut (c.dimAt (k + 2))) :
    crownBackprop c σ boxes rel (k + 1) Ab =
      crownBackprop c σ boxes rel k
        ((Ab.affineStep (c.layerAt (k + 1))).actStep (boxes k)
          (fun i ↦ rel ((boxes k).lo i) ((boxes k).hi i) ((boxes k).le i))) := by rfl

/-- Soundness of `crownBackprop`: if `Ab` bounds `val` linearly in `c.preAct σ k x` and
`boxes j` encloses `c.preAct σ j x` for every `j < k` (`k < c.length`), then `crownBackprop`
bounds `val` linearly in `x`. -/
theorem crownBackprop_sound {m n dOut : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) :
    ∀ (k : ℕ) (_hk : k < c.length) (Ab : AffineVecBound dOut (c.dimAt (k + 1)))
      (x : Fin m → ℝ) (val : Fin dOut → ℝ),
      (∀ j < k, (boxes j).mem (c.preAct σ j x)) →
      (∀ i, Ab.lowerEval (c.preAct σ k x) i ≤ val i ∧
        val i ≤ Ab.upperEval (c.preAct σ k x) i) →
      ∀ i, (crownBackprop c σ boxes rel k Ab).lowerEval x i ≤ val i ∧
        val i ≤ (crownBackprop c σ boxes rel k Ab).upperEval x i
  | 0, _, Ab, x, val, _, hval => by
    rw [crownBackprop]
    exact Ab.affineStep_sound (c.layerAt 0) (by simpa [ANNChain.preAct_zero] using hval)
  | k + 1, hk, Ab, x, val, hbox, hval => by
    rw [crownBackprop]
    have hprev : k < c.length := Nat.lt_of_succ_lt hk
    have hbox_prev : ∀ j < k, (boxes j).mem (c.preAct σ j x) :=
      fun j hj ↦ hbox j (Nat.lt_succ_of_lt hj)
    have hpre_eq : c.preAct σ (k + 1) x =
        (c.layerAt (k + 1)).eval (multidimAct σ (c.preAct σ k x)) := by
      rw [c.preAct_succ σ hk x, c.postAct_succ σ hk x]
    rw [hpre_eq] at hval
    have haff := Ab.affineStep_sound (c.layerAt (k + 1)) hval
    have hact := (Ab.affineStep (c.layerAt (k + 1))).actStep_sound (boxes k)
      (fun i ↦ rel ((boxes k).lo i) ((boxes k).hi i) ((boxes k).le i))
      (hbox k (Nat.lt_succ_self k)) haff
    exact crownBackprop_sound c σ boxes rel k hprev _ x val hbox_prev hact

/-- Bounded-domain variant of `crownBackprop` taking pre-activation boxes only for `j < k`. -/
def crownBackpropFin {m n dOut : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) :
    (k : ℕ) → ((j : ℕ) → j < k → IntervalBox (c.dimAt (j + 1))) →
      AffineVecBound dOut (c.dimAt (k + 1)) → AffineVecBound dOut m
  | 0, _, Ab => Ab.affineStep (c.layerAt 0)
  | k + 1, boxes, Ab =>
    let AbAffine := Ab.affineStep (c.layerAt (k + 1))
    let boxK := boxes k (Nat.lt_succ_self k)
    let AbAct := AbAffine.actStep boxK (fun i ↦ rel (boxK.lo i) (boxK.hi i) (boxK.le i))
    crownBackpropFin c σ rel k (fun j hj ↦ boxes j (Nat.lt_succ_of_lt hj)) AbAct

@[simp, grind =]
lemma crownBackpropFin_zero {m n dOut : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (boxes : (j : ℕ) → j < 0 → IntervalBox (c.dimAt (j + 1)))
    (Ab : AffineVecBound dOut (c.dimAt 1)) :
    crownBackpropFin c σ rel 0 boxes Ab = Ab.affineStep (c.layerAt 0) := by rfl

@[simp, grind =]
lemma crownBackpropFin_succ {m n dOut : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (k : ℕ) (boxes : (j : ℕ) → j < k + 1 → IntervalBox (c.dimAt (j + 1)))
    (Ab : AffineVecBound dOut (c.dimAt (k + 2))) :
    crownBackpropFin c σ rel (k + 1) boxes Ab =
      let boxK := boxes k (Nat.lt_succ_self k)
      crownBackpropFin c σ rel k (fun j hj ↦ boxes j (Nat.lt_succ_of_lt hj))
        ((Ab.affineStep (c.layerAt (k + 1))).actStep boxK
          (fun i ↦ rel (boxK.lo i) (boxK.hi i) (boxK.le i))) := by rfl

private lemma actStep_rel_congr {dOut dMid : ℕ} {σ : ℝ → ℝ}
    (Ab : AffineVecBound dOut dMid) (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    {B₁ B₂ : IntervalBox dMid} (hB : B₁ = B₂) :
    Ab.actStep B₁ (fun i ↦ rel (B₁.lo i) (B₁.hi i) (B₁.le i)) =
      Ab.actStep B₂ (fun i ↦ rel (B₂.lo i) (B₂.hi i) (B₂.le i)) := by
  subst hB; rfl

/-- Agreement between `crownBackpropFin` and `crownBackprop` whenever their box families match
on `j < k`. -/
theorem crownBackpropFin_eq_crownBackprop {m n dOut : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) :
    ∀ (k : ℕ) (boxesFin : (j : ℕ) → j < k → IntervalBox (c.dimAt (j + 1)))
      (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
      (_heq : ∀ j (hj : j < k), boxesFin j hj = boxes j)
      (Ab : AffineVecBound dOut (c.dimAt (k + 1))),
      crownBackpropFin c σ rel k boxesFin Ab = crownBackprop c σ boxes rel k Ab
  | 0, _, _, _, Ab => rfl
  | k + 1, boxesFin, boxes, heq, Ab => by
    rw [crownBackpropFin_succ, crownBackprop_succ]
    dsimp only
    rw [actStep_rel_congr (Ab.affineStep (c.layerAt (k + 1))) rel (heq k (Nat.lt_succ_self k))]
    exact crownBackpropFin_eq_crownBackprop c σ rel k
      (fun j hj ↦ boxesFin j (Nat.lt_succ_of_lt hj)) boxes
      (fun j hj ↦ heq j (Nat.lt_succ_of_lt hj)) _

/-- Recursive CROWN pre-activation box bounds `crownPreActBox c σ rel B k` computed stage by
stage via backward CROWN propagation from layer `k` back to the input box `B`. -/
def crownPreActBox {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox m) (k : ℕ) : IntervalBox (c.dimAt (k + 1)) :=
  (crownBackpropFin c σ rel k
    (fun j _ ↦ crownPreActBox c σ rel B j)
    (AffineVecBound.id (c.dimAt (k + 1)))).concretize B
termination_by k

/-- Unfolding equation for `crownPreActBox`. -/
theorem crownPreActBox_def {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox m) (k : ℕ) :
    crownPreActBox c σ rel B k =
      (crownBackpropFin c σ rel k
        (fun j _ ↦ crownPreActBox c σ rel B j)
        (AffineVecBound.id (c.dimAt (k + 1)))).concretize B := by
  rw [crownPreActBox]

/-- Stage-`0` CROWN pre-activation box equals concretization of the first affine layer. -/
@[simp, grind =]
theorem crownPreActBox_zero {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) (B : IntervalBox m) :
    crownPreActBox c σ rel B 0 =
      ((AffineVecBound.id (c.dimAt 1)).affineStep (c.layerAt 0)).concretize B := by
  rw [crownPreActBox_def, crownBackpropFin_zero]

/-- CROWN linear bound on the `k`-th pre-activation state `c.preAct σ k`. -/
def crownPreActBound {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) (k : ℕ) :
    AffineVecBound (c.dimAt (k + 1)) m :=
  crownBackprop c σ boxes rel k (AffineVecBound.id (c.dimAt (k + 1)))

/-- Definitional formula for `crownPreActBound`. -/
theorem crownPreActBound_def {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) (k : ℕ) :
    crownPreActBound c σ boxes rel k =
      crownBackprop c σ boxes rel k (AffineVecBound.id (c.dimAt (k + 1))) := by rfl

/-- Soundness of `crownPreActBound` when `k < c.length`. -/
theorem crownPreActBound_sound {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) {k : ℕ} (hk : k < c.length)
    {x : Fin m → ℝ} (hbox : ∀ j < k, (boxes j).mem (c.preAct σ j x)) :
    ∀ i, (crownPreActBound c σ boxes rel k).lowerEval x i ≤ c.preAct σ k x i ∧
      c.preAct σ k x i ≤ (crownPreActBound c σ boxes rel k).upperEval x i :=
  crownBackprop_sound c σ boxes rel k hk (AffineVecBound.id _) x (c.preAct σ k x) hbox
    (fun i ↦ by
      rw [AffineVecBound.id_lowerEval, AffineVecBound.id_upperEval]
      exact ⟨le_rfl, le_rfl⟩)

private lemma crownPreActFin_soundOn {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) (B : IntervalBox m)
    {k : ℕ} (hk : k < c.length)
    (ih : ∀ j < k, ∀ {x : Fin m → ℝ}, B.mem x →
      (crownPreActBox c σ rel B j).mem (c.preAct σ j x)) :
    (crownBackpropFin c σ rel k (fun j _ ↦ crownPreActBox c σ rel B j)
      (AffineVecBound.id (c.dimAt (k + 1)))).IsSoundOn (c.preAct σ k) {y | B.mem y} := by
  rw [crownBackpropFin_eq_crownBackprop c σ rel k _ (crownPreActBox c σ rel B) (fun _ _ ↦ rfl)]
  exact fun _ hy ↦ crownPreActBound_sound c σ (crownPreActBox c σ rel B) rel hk
    (fun j hj ↦ ih j hj hy)

/-- Soundness of the recursive CROWN pre-activation boxes `crownPreActBox` for all `k : ℕ` and
all `x ∈ B`. -/
theorem crownPreActBox_sound {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) (B : IntervalBox m) :
    ∀ (k : ℕ) {x : Fin m → ℝ}, B.mem x →
      (crownPreActBox c σ rel B k).mem (c.preAct σ k x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx
    by_cases hk : k < c.length
    · rw [crownPreActBox]
      exact AffineVecBound.mem_concretize B _ x hx (crownPreActFin_soundOn c σ rel B hk ih)
    · have hle : c.length ≤ k := Nat.not_lt.mp hk
      have hdim : c.dimAt (k + 1) = 0 := c.dimAt_eq_zero_of_gt (by omega)
      intro i
      exact absurd (hdim ▸ i).isLt (Nat.not_lt_zero _)

/-- 0th-order CROWN backward linear bound on `c.realize σ` given pre-activation box bounds
`boxes` and scalar relaxation rule `rel`. -/
def crownChain {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) : AffineVecBound n m :=
  crownBackprop c σ boxes rel (c.length - 1)
    ((AffineVecBound.id (c.dimAt (c.length - 1 + 1))).castOut
      c.dimAt_length_sub_one_add_one.symm)

/-- Definitional formula for `crownChain`. -/
theorem crownChain_def {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) :
    crownChain c σ boxes rel =
      crownBackprop c σ boxes rel (c.length - 1)
        ((AffineVecBound.id (c.dimAt (c.length - 1 + 1))).castOut
          c.dimAt_length_sub_one_add_one.symm) := by rfl

/-- Soundness of `crownChain` whenever `boxes j` encloses `c.preAct σ j x` for all hidden
stages `j < c.length - 1`. -/
theorem crownChain_sound {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (c.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    {x : Fin m → ℝ} (hbox : ∀ j < c.length - 1, (boxes j).mem (c.preAct σ j x)) :
    ∀ i : Fin n, (crownChain c σ boxes rel).lowerEval x i ≤ c.realize σ x i ∧
      c.realize σ x i ≤ (crownChain c σ boxes rel).upperEval x i := by
  have hlt : c.length - 1 < c.length := by
    have := c.one_le_length
    omega
  refine crownBackprop_sound c σ boxes rel (c.length - 1) hlt _ x (c.realize σ x) hbox ?_
  intro i
  rw [AffineVecBound.castOut_lowerEval, AffineVecBound.castOut_upperEval,
    AffineVecBound.id_lowerEval, AffineVecBound.id_upperEval,
    ← c.realize_eq_preAct_last σ x]
  exact ⟨le_rfl, le_rfl⟩

/-- 0th-order CROWN linear bound on `Φ.realize σ` using external pre-activation box bounds. -/
def crownANN (Φ : ANN) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (Φ.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) :
    AffineVecBound Φ.outDim Φ.inDim :=
  crownChain Φ.chain σ boxes rel

/-- Definitional formula for `crownANN`. -/
theorem crownANN_def (Φ : ANN) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (Φ.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u) :
    crownANN Φ σ boxes rel = crownChain Φ.chain σ boxes rel := by rfl

/-- Soundness of `crownANN` on `B : IntervalBox Φ.inDim` whenever `boxes` encloses the hidden
pre-activation states over `B`. -/
theorem crownANN_sound (Φ : ANN) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (Φ.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim)
    (hbox : ∀ j < Φ.length - 1, ∀ x : Fin Φ.inDim → ℝ, B.mem x →
      (boxes j).mem (Φ.preAct σ j x)) :
    (crownANN Φ σ boxes rel).IsSoundOn (Φ.realize σ) {x | B.mem x} :=
  fun _ hx ↦ crownChain_sound Φ.chain σ boxes rel
    (fun j hj ↦ by rw [← Φ.preAct_def]; exact hbox j hj _ hx)

/-- Box concretization soundness of `crownANN`. -/
theorem crownANN_box_sound (Φ : ANN) (σ : ℝ → ℝ)
    (boxes : (j : ℕ) → IntervalBox (Φ.dimAt (j + 1)))
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim)
    (hbox : ∀ j < Φ.length - 1, ∀ x : Fin Φ.inDim → ℝ, B.mem x →
      (boxes j).mem (Φ.preAct σ j x))
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    ((crownANN Φ σ boxes rel).concretize B).mem (Φ.realize σ x) :=
  AffineVecBound.mem_concretize B _ x hx (crownANN_sound Φ σ boxes rel B hbox)

/-- Self-contained CROWN backward linear bound on `Φ.realize σ` using `crownPreActBox` for all
intermediate hidden pre-activation layers. -/
def crownANNAuto (Φ : ANN) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim) : AffineVecBound Φ.outDim Φ.inDim :=
  crownANN Φ σ (crownPreActBox Φ.chain σ rel B) rel

/-- Definitional formula for `crownANNAuto`. -/
theorem crownANNAuto_def (Φ : ANN) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim) :
    crownANNAuto Φ σ rel B = crownANN Φ σ (crownPreActBox Φ.chain σ rel B) rel := by rfl

/-- Soundness of `crownANNAuto` over `B`. -/
theorem crownANNAuto_sound (Φ : ANN) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim) :
    (crownANNAuto Φ σ rel B).IsSoundOn (Φ.realize σ) {x | B.mem x} :=
  crownANN_sound Φ σ (crownPreActBox Φ.chain σ rel B) rel B
    (fun j _ _ hx ↦ by rw [Φ.preAct_def]; exact crownPreActBox_sound Φ.chain σ rel B j hx)

/-- Box concretization soundness of `crownANNAuto` over `B`. -/
theorem crownANNAuto_box_sound (Φ : ANN) (σ : ℝ → ℝ)
    (rel : ∀ l u : ℝ, l ≤ u → LinearRelaxation σ l u)
    (B : IntervalBox Φ.inDim) {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    ((crownANNAuto Φ σ rel B).concretize B).mem (Φ.realize σ x) :=
  AffineVecBound.mem_concretize B _ x hx (crownANNAuto_sound Φ σ rel B)

/-! #### Specialization to `Real.tanh` Networks -/

private lemma deriv_tanh_eq_one_sub_sq (t : ℝ) : deriv Real.tanh t = 1 - Real.tanh t ^ 2 := by
  rw [Real.deriv_tanh, Real.one_sub_tanh_sq]

private lemma hasDerivWithinAt_tanh_one_sub_sq (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt Real.tanh (1 - Real.tanh t ^ 2) s t := by
  have h := Real.hasDerivAt_tanh t
  rw [← Real.one_sub_tanh_sq] at h
  exact h.hasDerivWithinAt

/-- `Real.tanh` is convex on `(-∞, 0]`. -/
theorem convexOn_tanh_Iic : ConvexOn ℝ (Set.Iic 0) Real.tanh := by
  refine MonotoneOn.convexOn_of_deriv (convex_Iic 0) Real.continuous_tanh.continuousOn
    (Real.contDiff_tanh.differentiable one_ne_zero).differentiableOn ?_
  intro x hx y hy hxy
  rw [deriv_tanh_eq_one_sub_sq, deriv_tanh_eq_one_sub_sq]
  have hmono := StrictMono.monotone Real.tanh_strictMono
  have hx0 : Real.tanh x ≤ 0 := by simpa [Real.tanh_zero] using hmono (interior_subset hx)
  have hy0 : Real.tanh y ≤ 0 := by simpa [Real.tanh_zero] using hmono (interior_subset hy)
  have htxy : Real.tanh x ≤ Real.tanh y := hmono hxy
  nlinarith

/-- `Real.tanh` is concave on `[0, ∞)`. -/
theorem concaveOn_tanh_Ici : ConcaveOn ℝ (Set.Ici 0) Real.tanh := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_tanh.continuousOn
    (Real.contDiff_tanh.differentiable one_ne_zero).differentiableOn ?_
  intro x hx y hy hxy
  rw [deriv_tanh_eq_one_sub_sq, deriv_tanh_eq_one_sub_sq]
  have hmono := StrictMono.monotone Real.tanh_strictMono
  have hx0 : 0 ≤ Real.tanh x := Real.tanh_nonneg_iff.mpr (interior_subset hx)
  have hy0 : 0 ≤ Real.tanh y := Real.tanh_nonneg_iff.mpr (interior_subset hy)
  have htxy : Real.tanh x ≤ Real.tanh y := hmono hxy
  nlinarith

/-- Canonical CROWN linear relaxation of `Real.tanh` on any closed interval `[l, u]` (`l ≤ u`):
uses midpoint tangent + endpoint secant on pure convex (`u ≤ 0`) or concave (`0 ≤ l`) regions,
and the S-shaped tangent-or-secant relaxation from `linearRelaxation_of_convex_concave` when
`l < 0 < u`. -/
def crownTanhRelaxation (l u : ℝ) (hle : l ≤ u) : LinearRelaxation Real.tanh l u :=
  if hu : u ≤ 0 then
    LinearRelaxation.ofConvexOn (d := (l + u) / 2)
      (f' := fun t ↦ 1 - Real.tanh t ^ 2)
      (convexOn_tanh_Iic.subset (fun _ hy ↦ le_trans hy.2 hu) (convex_Icc l u))
      ⟨by linarith, by linarith⟩ (hasDerivWithinAt_tanh_one_sub_sq (Set.Icc l u) ((l + u) / 2))
  else if hl : 0 ≤ l then
    LinearRelaxation.ofConcaveOn (d := (l + u) / 2)
      (f' := fun t ↦ 1 - Real.tanh t ^ 2)
      (concaveOn_tanh_Ici.subset (fun _ hy ↦ le_trans hl hy.1) (convex_Icc l u))
      ⟨by linarith, by linarith⟩ (hasDerivWithinAt_tanh_one_sub_sq (Set.Icc l u) ((l + u) / 2))
  else
    Classical.choose (linearRelaxation_of_convex_concave
      (f := Real.tanh) (f' := fun t ↦ 1 - Real.tanh t ^ 2) (l := l) (m := 0) (u := u)
      (lt_of_not_ge hl).le (lt_of_not_ge hu).le
      (convexOn_tanh_Iic.subset (fun _ hy ↦ hy.2) (convex_Icc l 0))
      (concaveOn_tanh_Ici.subset (fun _ hy ↦ hy.1) (convex_Icc 0 u))
      (continuous_const.sub (Real.continuous_tanh.pow 2)).continuousOn
      (fun t _ ↦ hasDerivWithinAt_tanh_one_sub_sq (Set.Icc l u) t))

/-- Lower linear bound of `crownTanhRelaxation` when `u ≤ 0`: midpoint tangent line. -/
theorem crownTanhRelaxation_lower_of_nonpos {l u : ℝ} (hu : u ≤ 0) (hle : l ≤ u) :
    (crownTanhRelaxation l u hle).lower =
      tangentLine Real.tanh (fun t ↦ 1 - Real.tanh t ^ 2) ((l + u) / 2) := by
  simp only [crownTanhRelaxation, hu, ↓reduceDIte]
  exact LinearRelaxation.ofConvexOn_lower _ _ _

/-- Upper linear bound of `crownTanhRelaxation` when `u ≤ 0`: endpoint secant line. -/
theorem crownTanhRelaxation_upper_of_nonpos {l u : ℝ} (hu : u ≤ 0) (hle : l ≤ u) :
    (crownTanhRelaxation l u hle).upper = secantLine Real.tanh l u := by
  simp only [crownTanhRelaxation, hu, ↓reduceDIte]
  exact LinearRelaxation.ofConvexOn_upper _ _ _

/-- Lower linear bound of `crownTanhRelaxation` when `0 < l`: endpoint secant line. -/
theorem crownTanhRelaxation_lower_of_pos {l u : ℝ} (hl : 0 < l) (hle : l ≤ u) :
    (crownTanhRelaxation l u hle).lower = secantLine Real.tanh l u := by
  have hu : ¬ u ≤ 0 := by linarith
  simp only [crownTanhRelaxation, hu, ↓reduceDIte, hl.le]
  exact LinearRelaxation.ofConcaveOn_lower _ _ _

/-- Upper linear bound of `crownTanhRelaxation` when `0 < l`: midpoint tangent line. -/
theorem crownTanhRelaxation_upper_of_pos {l u : ℝ} (hl : 0 < l) (hle : l ≤ u) :
    (crownTanhRelaxation l u hle).upper =
      tangentLine Real.tanh (fun t ↦ 1 - Real.tanh t ^ 2) ((l + u) / 2) := by
  have hu : ¬ u ≤ 0 := by linarith
  simp only [crownTanhRelaxation, hu, ↓reduceDIte, hl.le]
  exact LinearRelaxation.ofConcaveOn_upper _ _ _

/-- Recursive CROWN pre-activation boxes specialized to `Real.tanh`. -/
def crownPreActTanh (Φ : ANN) (B : IntervalBox Φ.inDim) (k : ℕ) :
    IntervalBox (Φ.dimAt (k + 1)) :=
  crownPreActBox Φ.chain Real.tanh crownTanhRelaxation B k

/-- Definitional formula for `crownPreActTanh`. -/
theorem crownPreActTanh_def (Φ : ANN) (B : IntervalBox Φ.inDim) (k : ℕ) :
    crownPreActTanh Φ B k = crownPreActBox Φ.chain Real.tanh crownTanhRelaxation B k := by rfl

/-- Soundness of `crownPreActTanh` for every stage `k` and input `x ∈ B`. -/
theorem crownPreActTanh_sound (Φ : ANN) (B : IntervalBox Φ.inDim) {x : Fin Φ.inDim → ℝ}
    (hx : B.mem x) (k : ℕ) :
    (crownPreActTanh Φ B k).mem (Φ.preAct Real.tanh k x) := by
  rw [crownPreActTanh, Φ.preAct_def]
  exact crownPreActBox_sound Φ.chain Real.tanh crownTanhRelaxation B k hx

/-- 0th-order CROWN linear bound on `Φ.realize Real.tanh` over `B`. -/
def crownTanhANN (Φ : ANN) (B : IntervalBox Φ.inDim) :
    AffineVecBound Φ.outDim Φ.inDim :=
  crownANNAuto Φ Real.tanh crownTanhRelaxation B

/-- Definitional formula for `crownTanhANN`. -/
theorem crownTanhANN_def (Φ : ANN) (B : IntervalBox Φ.inDim) :
    crownTanhANN Φ B = crownANNAuto Φ Real.tanh crownTanhRelaxation B := by rfl

/-- Soundness of `crownTanhANN` over `B`. -/
theorem crownTanhANN_sound (Φ : ANN) (B : IntervalBox Φ.inDim) :
    (crownTanhANN Φ B).IsSoundOn (Φ.realize Real.tanh) {x | B.mem x} :=
  crownANNAuto_sound Φ Real.tanh crownTanhRelaxation B

/-- Concrete box enclosure soundness of `crownTanhANN` over `B`. -/
theorem crownTanhANN_box_sound (Φ : ANN) (B : IntervalBox Φ.inDim)
    {x : Fin Φ.inDim → ℝ} (hx : B.mem x) :
    ((crownTanhANN Φ B).concretize B).mem (Φ.realize Real.tanh x) :=
  crownANNAuto_box_sound Φ Real.tanh crownTanhRelaxation B hx

end CrownANN


/-! ### Non-Vacuity and Sharpness Witness -/

section CrownWitnesses

private def crownWitnessL1 : AffineLayer 2 2 where
  weight := Matrix.of ![![1, 1], ![-1, 1]]
  bias := ![2, -2]

private def crownWitnessL2 : AffineLayer 2 1 where
  weight := Matrix.of ![![1, -2]]
  bias := ![1]

private def crownWitnessBox : IntervalBox 2 where
  lo := ![-1, -1]
  hi := ![1, 1]
  le := fun i ↦ by fin_cases i <;> norm_num

/-- Non-vacuity and sharpness witness for `crownTanhANN` and `ibpTanh`: a concrete 2-layer
`Real.tanh` network (`2 → 2 → 1`) over `[-1, 1] × [-1, 1]` with strictly positive pre-activation
width, linear output bounds enclosing `Φ.realize Real.tanh`, and strict output box gap around
`Φ.realize Real.tanh 0`. -/
theorem exists_crown_tanh_ann_witness :
    ∃ (Φ : ANN) (B : IntervalBox Φ.inDim),
      Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.length = 2 ∧ Φ.HasPosDims ∧
      (∀ i : Fin (Φ.dimAt 1), (ibpTanh Φ B 0).lo i < (ibpTanh Φ B 0).hi i) ∧
      (∀ i : Fin (Φ.dimAt 1), (crownPreActTanh Φ B 0).lo i < (crownPreActTanh Φ B 0).hi i) ∧
      (crownTanhANN Φ B).IsSoundOn (Φ.realize Real.tanh) {x | B.mem x} ∧
      (∀ x : Fin Φ.inDim → ℝ, B.mem x →
        ((crownTanhANN Φ B).concretize B).mem (Φ.realize Real.tanh x)) ∧
      (∀ j : Fin Φ.outDim,
        ((crownTanhANN Φ B).concretize B).lo j < Φ.realize Real.tanh 0 j ∧
        Φ.realize Real.tanh 0 j < ((crownTanhANN Φ B).concretize B).hi j) := by
  let c : ANNChain 2 1 := ANNChain.cons crownWitnessL1 (ANNChain.single crownWitnessL2)
  let Φ : ANN := ⟨2, 1, c⟩
  let B₀ := crownPreActBox c Real.tanh crownTanhRelaxation crownWitnessBox 0
  let i₀ : Fin (c.dimAt (0 + 1)) := ⟨0, by decide⟩
  let i₁ : Fin (c.dimAt (0 + 1)) := ⟨1, by decide⟩
  let Ab : AffineVecBound 1 2 := crownTanhANN Φ crownWitnessBox
  have hB0 : crownWitnessBox.mem 0 := fun i ↦ by fin_cases i <;> norm_num [crownWitnessBox]
  have hsound := crownTanhANN_sound Φ crownWitnessBox
  have h0lt : 0 < c.length := by simp [c]
  have hvac : ∀ j < 0, ∀ {x : Fin 2 → ℝ}, crownWitnessBox.mem x →
      (crownPreActBox c Real.tanh crownTanhRelaxation crownWitnessBox j).mem
        (c.preAct Real.tanh j x) := fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
  have hbox0_lo0 : B₀.lo i₀ = 0 := by
    dsimp [B₀]; rw [crownPreActBox, AffineVecBound.concretize_lo]
    simp [c, i₀, crownBackpropFin, IntervalBox.affineBoxMin_def, dotProduct, Fin.sum_univ_two,
      crownWitnessL1, crownWitnessBox]
    norm_num
  have hbox0_hi0 : B₀.hi i₀ = 4 := by
    dsimp [B₀]
    rw [crownPreActBox,
      AffineVecBound.concretize_hi_eq _ _
        (crownPreActFin_soundOn c Real.tanh crownTanhRelaxation crownWitnessBox h0lt hvac)]
    simp [c, i₀, crownBackpropFin, IntervalBox.affineBoxMax_def, dotProduct, Fin.sum_univ_two,
      crownWitnessL1, crownWitnessBox]
    norm_num
  have hbox0_lo1 : B₀.lo i₁ = -4 := by
    dsimp [B₀]; rw [crownPreActBox, AffineVecBound.concretize_lo]
    simp [c, i₁, crownBackpropFin, IntervalBox.affineBoxMin_def, dotProduct, Fin.sum_univ_two,
      crownWitnessL1, crownWitnessBox]
    norm_num
  have hbox0_hi1 : B₀.hi i₁ = 0 := by
    dsimp [B₀]
    rw [crownPreActBox,
      AffineVecBound.concretize_hi_eq _ _
        (crownPreActFin_soundOn c Real.tanh crownTanhRelaxation crownWitnessBox h0lt hvac)]
    simp [c, i₁, crownBackpropFin, IntervalBox.affineBoxMax_def, dotProduct, Fin.sum_univ_two,
      crownWitnessL1, crownWitnessBox]
    norm_num
  let B_exp : IntervalBox 2 := ⟨![0, -4], ![4, 0], fun i ↦ by fin_cases i <;> norm_num⟩
  have hB₀ : (B₀ : IntervalBox 2) = B_exp := by
    ext i
    · fin_cases i
      · exact hbox0_lo0
      · exact hbox0_lo1
    · fin_cases i
      · exact hbox0_hi0
      · exact hbox0_hi1
  let R_exp : ∀ i : Fin 2, LinearRelaxation Real.tanh (B_exp.lo i) (B_exp.hi i) :=
    fun i ↦ crownTanhRelaxation (B_exp.lo i) (B_exp.hi i) (B_exp.le i)
  have hR0_lo : (R_exp 0).lower.slope = Real.tanh 4 / 4 := by
    dsimp [R_exp, B_exp]; unfold crownTanhRelaxation
    split_ifs with h₁ h₂
    · norm_num at h₁
    · simp [secantLine_slope_of_ne _ (by norm_num : (4 : ℝ) ≠ 0)]
    · norm_num at h₂
  have hR0_hi : (R_exp 0).upper.slope = 1 - Real.tanh 2 ^ 2 := by
    dsimp [R_exp, B_exp]; unfold crownTanhRelaxation
    split_ifs with h₁ h₂
    · norm_num at h₁
    · simp; norm_num
    · norm_num at h₂
  have hR1_lo : (R_exp 1).lower.slope = 1 - Real.tanh 2 ^ 2 := by
    dsimp [R_exp, B_exp]; unfold crownTanhRelaxation
    split_ifs with h₁ h₂
    · simp; norm_num
    · norm_num at h₁
    · norm_num at h₁
  have hR1_hi : (R_exp 1).upper.slope = Real.tanh 4 / 4 := by
    dsimp [R_exp, B_exp]; unfold crownTanhRelaxation
    split_ifs with h₁ h₂
    · simp [secantLine_slope_of_ne _ (by norm_num : (0 : ℝ) ≠ -4)]
    · norm_num at h₁
    · norm_num at h₁
  let Ab₂ : AffineVecBound 1 2 :=
    ((AffineVecBound.id 1).castOut (rfl : 1 = 1)).affineStep crownWitnessL2
  let Ab₂_exp : AffineVecBound 1 2 :=
    ⟨crownWitnessL2.weight, crownWitnessL2.weight, crownWitnessL2.bias, crownWitnessL2.bias⟩
  have hAb₂ : Ab₂ = Ab₂_exp := by
    ext r col
    · fin_cases r; fin_cases col <;> simp [Ab₂, Ab₂_exp, Matrix.mul_apply]
    · fin_cases r; fin_cases col <;> simp [Ab₂, Ab₂_exp, Matrix.mul_apply]
    · fin_cases r; simp [Ab₂, Ab₂_exp, Matrix.mulVec, dotProduct]
    · fin_cases r; simp [Ab₂, Ab₂_exp, Matrix.mulVec, dotProduct]
  have hAb_eq : Ab = (Ab₂_exp.actStep B_exp R_exp).affineStep crownWitnessL1 := by
    change (Ab₂.actStep (B₀ : IntervalBox 2)
      (fun i : Fin 2 ↦ crownTanhRelaxation ((B₀ : IntervalBox 2).lo i)
        ((B₀ : IntervalBox 2).hi i) ((B₀ : IntervalBox 2).le i))).affineStep crownWitnessL1 = _
    rw [actStep_rel_congr Ab₂ crownTanhRelaxation hB₀, hAb₂]
  refine ⟨Φ, crownWitnessBox, rfl, rfl, rfl, by simp [Φ, c], ?_, ?_,
    hsound, fun _ hx ↦ crownTanhANN_box_sound Φ crownWitnessBox hx, ?_⟩
  · intro i
    change (ibpPreActChain c tanhBox crownWitnessBox 0).lo i <
      (ibpPreActChain c tanhBox crownWitnessBox 0).hi i
    change Fin 2 at i
    fin_cases i <;>
    · simp [c, ibpPreActChain, IntervalBox.affineBoxMin_def, IntervalBox.affineBoxMax_def,
        dotProduct, Fin.sum_univ_two, crownWitnessL1, crownWitnessBox]
      norm_num
  · intro i
    change (B₀ : IntervalBox 2).lo i < (B₀ : IntervalBox 2).hi i
    change Fin 2 at i
    rw [hB₀]
    fin_cases i <;> simp [B_exp]
  · intro j
    change Fin 1 at j
    fin_cases j
    constructor
    · have h0_le : Ab.lowerEval 0 0 ≤ Φ.realize Real.tanh 0 0 := (hsound 0 hB0 0).1
      have hxmin_mem : crownWitnessBox.mem ![-1, 1] :=
        fun i ↦ by fin_cases i <;> norm_num [crownWitnessBox]
      have hmin_le : (Ab.concretize crownWitnessBox).lo 0 ≤ Ab.lowerEval ![-1, 1] 0 := by
        rw [AffineVecBound.concretize_lo, Ab.lowerEval_apply]
        exact crownWitnessBox.affineBoxMin_le (Ab.matL 0) (Ab.biasL 0) hxmin_mem
      have htanh4_pos : 0 < Real.tanh 4 := by
        simpa [Real.tanh_zero] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 4)
      have hdiff : Ab.lowerEval ![-1, 1] 0 < Ab.lowerEval 0 0 := by
        rw [hAb_eq]
        simp [Ab₂_exp, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
          crownWitnessL1, crownWitnessL2, posPart_def, negPart_def, hR0_lo, hR1_hi]
        linarith
      exact lt_of_le_of_lt hmin_le (lt_of_lt_of_le hdiff h0_le)
    · have hle_0 : Φ.realize Real.tanh 0 0 ≤ Ab.upperEval 0 0 := (hsound 0 hB0 0).2
      have hxmax_mem : crownWitnessBox.mem ![1, -1] :=
        fun i ↦ by fin_cases i <;> norm_num [crownWitnessBox]
      have hle_max : Ab.upperEval ![1, -1] 0 ≤ (Ab.concretize crownWitnessBox).hi 0 := by
        rw [AffineVecBound.concretize_hi_eq crownWitnessBox Ab hsound 0, Ab.upperEval_apply]
        exact crownWitnessBox.le_affineBoxMax (Ab.matU 0) (Ab.biasU 0) hxmax_mem
      have hsech2_pos : 0 < 1 - Real.tanh 2 ^ 2 := by
        rw [Real.one_sub_tanh_sq]; positivity
      have hdiff : Ab.upperEval 0 0 < Ab.upperEval ![1, -1] 0 := by
        rw [hAb_eq]
        simp [Ab₂_exp, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
          crownWitnessL1, crownWitnessL2, posPart_def, negPart_def, hR0_hi, hR1_lo]
        linarith
      exact lt_of_le_of_lt hle_0 (lt_of_lt_of_le hdiff hle_max)

end CrownWitnesses

end

end NumericalAnalysis
