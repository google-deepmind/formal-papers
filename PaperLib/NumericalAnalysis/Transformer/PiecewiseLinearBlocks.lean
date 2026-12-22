module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.Transformer.Architecture

/-!
# Piecewise-Linear Residual ReLU Blocks and One-Dimensional Gadgets

This module develops reusable pure-feed-forward residual ReLU blocks (`FeedForwardSublayer d 4`)
together with exact one-dimensional piecewise-linear realizations and coordinate-locality lemmas:

1. **Residual feed-forward stack evaluation (`residualFFNStep`, `evalFFNResidualVec`,
   `evalFFNResidualStack`)**: sequential left-to-right composition of residual blocks
   `x ↦ x + F.eval relu x`, tokenwise reduction `evalFFNResidualStack_apply`, and concatenation
   laws.
2. **Coordinate-targeted 4-unit `relu` templates (`twoCoordFFN`, `singleCoordFFN`,
   `shiftCoordFFN`, `upperClampFFN`, `zeroNonnegCoordFFN`, `oobLiftCoordZeroFFN`,
   `packCoordStepFFN`)**: minimal single-coordinate and two-coordinate residual FFN blocks,
   together with coordinate-preservation and `flatMap` locality lemmas.
3. **One-dimensional piecewise-linear 4-ReLU gadgets**: exact realizations on `ℝ` and
   `FeedForwardSublayer d 4` wrappers for symmetric out-of-bounds clamping (`clampSymmetric`),
   monotone threshold separation (`separatorRamp`), monotone interval flattening
   (`flattenInterval`), localized point transport (`pointMover`), symmetric tent spikes
   (`spikeTent`), and compact-support kill-switching (`killSwitch`).

## Main declarations

- `NeuralNetwork.residualFFNStep`, `NeuralNetwork.evalFFNResidualVec`,
  `NeuralNetwork.evalFFNResidualStack`, `NeuralNetwork.evalFFNResidualStack_apply`,
  `NeuralNetwork.evalFFNResidualStack_append`, `NeuralNetwork.evalFFNResidualVec_append`.
- `NeuralNetwork.singleCoordFFN`, `NeuralNetwork.twoCoordFFN`, `NeuralNetwork.shiftCoordFFN`,
  `NeuralNetwork.upperClampFFN`, `NeuralNetwork.zeroNonnegCoordFFN`,
  `NeuralNetwork.oobLiftCoordZeroFFN`, `NeuralNetwork.packCoordStepFFN`,
  `NeuralNetwork.evalFFNResidualVec_eq_of_forall_eval_eq_zero`,
  `NeuralNetwork.evalFFNResidualVec_eq_of_coord_congr`,
  `NeuralNetwork.evalFFNResidualVec_flatMap_coord`.
- `NeuralNetwork.clampSymmetric`, `NeuralNetwork.clampSymmetricFFN`,
  `NeuralNetwork.separatorRamp`, `NeuralNetwork.separatorFFN`,
  `NeuralNetwork.flattenInterval`, `NeuralNetwork.flattenIntervalFFN`,
  `NeuralNetwork.pointMover`, `NeuralNetwork.pointMoverFFN`,
  `NeuralNetwork.spikeTent`, `NeuralNetwork.spikeTentFFN`,
  `NeuralNetwork.killSwitch`, `NeuralNetwork.killSwitchFFN`.

## References

* Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc Thang, *A Hyper-Transformer model for Controllable
  Pareto Front Learning with Split Feasibility Constraints*, arXiv:2402.05955 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

/-! ### 1. Residual Feed-Forward Stack Evaluation -/

section ResidualStack

variable {d l : ℕ}

/-- Single residual `relu` feed-forward step `X ↦ X + F.evalSeq relu X` on token sequences. -/
noncomputable def residualFFNStep (F : FeedForwardSublayer d l) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  X + F.evalSeq relu X

lemma residualFFNStep_def (F : FeedForwardSublayer d l) {m : ℕ} (X : Fin m → Fin d → ℝ) :
    residualFFNStep F X = X + F.evalSeq relu X := by rfl

@[simp, grind =]
lemma residualFFNStep_apply (F : FeedForwardSublayer d l) {m : ℕ}
    (X : Fin m → Fin d → ℝ) (i : Fin m) (r : Fin d) :
    residualFFNStep F X i r = X i r + F.eval relu (X i) r := by rfl

/-- Single-token residual `relu` feed-forward stack evaluation
`fs.foldl (fun z F ↦ z + F.eval relu z) x`. -/
noncomputable def evalFFNResidualVec (fs : List (FeedForwardSublayer d l))
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fs.foldl (fun z F ↦ z + F.eval relu z) x

lemma evalFFNResidualVec_def (fs : List (FeedForwardSublayer d l)) (x : Fin d → ℝ) :
    evalFFNResidualVec fs x = fs.foldl (fun z F ↦ z + F.eval relu z) x := by rfl

@[simp, grind =]
lemma evalFFNResidualVec_nil (x : Fin d → ℝ) :
    evalFFNResidualVec ([] : List (FeedForwardSublayer d l)) x = x := by rfl

@[simp, grind =]
lemma evalFFNResidualVec_cons (F : FeedForwardSublayer d l)
    (fs : List (FeedForwardSublayer d l)) (x : Fin d → ℝ) :
    evalFFNResidualVec (F :: fs) x = evalFFNResidualVec fs (x + F.eval relu x) := by rfl

/-- Concatenating two residual feed-forward stacks composes `evalFFNResidualVec`. -/
theorem evalFFNResidualVec_append (fs₁ fs₂ : List (FeedForwardSublayer d l)) (x : Fin d → ℝ) :
    evalFFNResidualVec (fs₁ ++ fs₂) x = evalFFNResidualVec fs₂ (evalFFNResidualVec fs₁ x) := by
  simp [evalFFNResidualVec_def]

/-- Sequence-level residual `relu` feed-forward stack evaluation on `Fin m → Fin d → ℝ`. -/
noncomputable def evalFFNResidualStack (fs : List (FeedForwardSublayer d l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  fs.foldl (fun Z F ↦ residualFFNStep F Z) X

lemma evalFFNResidualStack_def (fs : List (FeedForwardSublayer d l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) :
    evalFFNResidualStack fs X = fs.foldl (fun Z F ↦ residualFFNStep F Z) X := by rfl

@[simp, grind =]
lemma evalFFNResidualStack_nil {m : ℕ} (X : Fin m → Fin d → ℝ) :
    evalFFNResidualStack ([] : List (FeedForwardSublayer d l)) X = X := by rfl

@[simp, grind =]
lemma evalFFNResidualStack_cons (F : FeedForwardSublayer d l)
    (fs : List (FeedForwardSublayer d l)) {m : ℕ} (X : Fin m → Fin d → ℝ) :
    evalFFNResidualStack (F :: fs) X = evalFFNResidualStack fs (residualFFNStep F X) := by rfl

/-- Concatenating two residual feed-forward stacks composes `evalFFNResidualStack`. -/
theorem evalFFNResidualStack_append (fs₁ fs₂ : List (FeedForwardSublayer d l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) :
    evalFFNResidualStack (fs₁ ++ fs₂) X =
      evalFFNResidualStack fs₂ (evalFFNResidualStack fs₁ X) := by
  simp [evalFFNResidualStack_def]

/-- Sequence-level residual FFN stack evaluation reduces tokenwise to `evalFFNResidualVec`. -/
@[simp, grind =]
theorem evalFFNResidualStack_apply (fs : List (FeedForwardSublayer d l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) (i : Fin m) :
    evalFFNResidualStack fs X i = evalFFNResidualVec fs (X i) := by
  induction fs generalizing X with
  | nil => rfl
  | cons F fs ih =>
    rw [evalFFNResidualStack_cons, evalFFNResidualVec_cons, ih]
    rfl

end ResidualStack

/-! ### 2. Coordinate-Targeted Four-Unit ReLU Feed-Forward Templates -/

section CoordTemplates

variable {d : ℕ}

/-- Two-coordinate 4-unit `FeedForwardSublayer d 4` that reads coordinate `r₁` and adds
`∑ u : Fin 4, w2 u * relu (w1 u * x r₁ + b1 u) + bias2` solely into coordinate `r₂`. -/
def twoCoordFFN (r₁ r₂ : Fin d) (w1 b1 w2 : Fin 4 → ℝ) (bias2 : ℝ) :
    FeedForwardSublayer d 4 where
  fc1 :=
    { weight := Matrix.of fun u v ↦ if v = r₁ then w1 u else 0
      bias := b1 }
  fc2 :=
    { weight := Matrix.of fun r' u ↦ if r' = r₂ then w2 u else 0
      bias := fun r' ↦ if r' = r₂ then bias2 else 0 }

lemma twoCoordFFN_def (r₁ r₂ : Fin d) (w1 b1 w2 : Fin 4 → ℝ) (bias2 : ℝ) :
    twoCoordFFN r₁ r₂ w1 b1 w2 bias2 =
      { fc1 := { weight := Matrix.of fun u v ↦ if v = r₁ then w1 u else 0, bias := b1 }
        fc2 := { weight := Matrix.of fun r' u ↦ if r' = r₂ then w2 u else 0
                 bias := fun r' ↦ if r' = r₂ then bias2 else 0 } } := by rfl

@[grind =]
lemma twoCoordFFN_eval_eq (r₁ r₂ : Fin d) (w1 b1 w2 : Fin 4 → ℝ) (bias2 : ℝ)
    (x : Fin d → ℝ) :
    (twoCoordFFN r₁ r₂ w1 b1 w2 bias2).eval relu x r₂ =
      (∑ u : Fin 4, w2 u * relu (w1 u * x r₁ + b1 u)) + bias2 := by
  simp only [twoCoordFFN, FeedForwardSublayer.eval_apply, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, multidimAct_apply, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single r₁ (fun v _ hv ↦ by simp [hv]) (fun h ↦ (h (Finset.mem_univ r₁)).elim)]
  simp

@[grind =]
lemma twoCoordFFN_eval_ne {r₁ r₂ r' : Fin d} (hr : r' ≠ r₂) (w1 b1 w2 : Fin 4 → ℝ)
    (bias2 : ℝ) (x : Fin d → ℝ) :
    (twoCoordFFN r₁ r₂ w1 b1 w2 bias2).eval relu x r' = 0 := by
  simp [twoCoordFFN, Matrix.mulVec, dotProduct, hr]

/-- Single-coordinate 4-unit `FeedForwardSublayer d 4` reading and writing solely coordinate `r`. -/
def singleCoordFFN (r : Fin d) (w1 b1 w2 : Fin 4 → ℝ) (bias2 : ℝ) :
    FeedForwardSublayer d 4 :=
  twoCoordFFN r r w1 b1 w2 bias2

lemma singleCoordFFN_def (r : Fin d) (w1 b1 w2 : Fin 4 → ℝ) (bias2 : ℝ) :
    singleCoordFFN r w1 b1 w2 bias2 = twoCoordFFN r r w1 b1 w2 bias2 := by rfl

@[grind =]
lemma singleCoordFFN_eval_eq (r : Fin d) (w1 b1 w2 : Fin 4 → ℝ) (bias2 : ℝ)
    (x : Fin d → ℝ) :
    (singleCoordFFN r w1 b1 w2 bias2).eval relu x r =
      (∑ u : Fin 4, w2 u * relu (w1 u * x r + b1 u)) + bias2 :=
  twoCoordFFN_eval_eq r r w1 b1 w2 bias2 x

@[grind =]
lemma singleCoordFFN_eval_ne {r r' : Fin d} (hr : r' ≠ r) (w1 b1 w2 : Fin 4 → ℝ)
    (bias2 : ℝ) (x : Fin d → ℝ) :
    (singleCoordFFN r w1 b1 w2 bias2).eval relu x r' = 0 :=
  twoCoordFFN_eval_ne hr w1 b1 w2 bias2 x

/-- Constant coordinate-shift `FeedForwardSublayer d 4` adding `c` solely to coordinate `r`. -/
def shiftCoordFFN (r : Fin d) (c : ℝ) : FeedForwardSublayer d 4 :=
  singleCoordFFN r 0 0 0 c

lemma shiftCoordFFN_def (r : Fin d) (c : ℝ) :
    shiftCoordFFN r c = singleCoordFFN r 0 0 0 c := by rfl

@[grind =]
lemma shiftCoordFFN_eval_eq (r : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    (shiftCoordFFN r c).eval relu x r = c := by
  rw [shiftCoordFFN_def, singleCoordFFN_eval_eq]
  simp

@[grind =]
lemma shiftCoordFFN_eval_ne {r r' : Fin d} (hr : r' ≠ r) (c : ℝ) (x : Fin d → ℝ) :
    (shiftCoordFFN r c).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr 0 0 0 c x

/-- Upper-clamping `FeedForwardSublayer d 4` computing `t ↦ t - relu (t - C)` on coordinate `r`. -/
def upperClampFFN (r : Fin d) (C : ℝ) : FeedForwardSublayer d 4 :=
  singleCoordFFN r ![1, 0, 0, 0] ![-C, 0, 0, 0] ![-1, 0, 0, 0] 0

lemma upperClampFFN_def (r : Fin d) (C : ℝ) :
    upperClampFFN r C = singleCoordFFN r ![1, 0, 0, 0] ![-C, 0, 0, 0] ![-1, 0, 0, 0] 0 := by rfl

@[grind =]
lemma upperClampFFN_eval_eq (r : Fin d) (C : ℝ) (x : Fin d → ℝ) :
    x r + (upperClampFFN r C).eval relu x r = min (x r) C := by
  rw [upperClampFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, one_mul, neg_mul, Matrix.cons_val_one, zero_mul,
    add_zero, relu_zero, mul_zero, Matrix.cons_val]
  rw [relu_def]
  rcases le_total (x r) C with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

@[grind =]
lemma upperClampFFN_eval_ne {r r' : Fin d} (hr : r' ≠ r) (C : ℝ) (x : Fin d → ℝ) :
    (upperClampFFN r C).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

/-- Nonnegative zeroing `FeedForwardSublayer d 4` computing `t ↦ t - relu t` on coordinate `r`. -/
def zeroNonnegCoordFFN (r : Fin d) : FeedForwardSublayer d 4 :=
  singleCoordFFN r ![1, 0, 0, 0] 0 ![-1, 0, 0, 0] 0

lemma zeroNonnegCoordFFN_def (r : Fin d) :
    zeroNonnegCoordFFN r = singleCoordFFN r ![1, 0, 0, 0] 0 ![-1, 0, 0, 0] 0 := by rfl

@[grind =]
lemma zeroNonnegCoordFFN_eval_eq (r : Fin d) {x : Fin d → ℝ} (hx : 0 ≤ x r) :
    x r + (zeroNonnegCoordFFN r).eval relu x r = 0 := by
  rw [zeroNonnegCoordFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four]
  simp [relu_eq_self_of_nonneg hx]

@[grind =]
lemma zeroNonnegCoordFFN_eval_ne {r r' : Fin d} (hr : r' ≠ r) (x : Fin d → ℝ) :
    (zeroNonnegCoordFFN r).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

/-- Out-of-bounds lifting block on coordinate `0` (`⟨0, hd⟩`), adding `C * relu (x 0 - K)`. -/
def oobLiftCoordZeroFFN (hd : 0 < d) (K : ℕ) (C : ℝ) : FeedForwardSublayer d 4 :=
  singleCoordFFN ⟨0, hd⟩ ![1, 0, 0, 0] ![-(K : ℝ), 0, 0, 0] ![C, 0, 0, 0] 0

lemma oobLiftCoordZeroFFN_def (hd : 0 < d) (K : ℕ) (C : ℝ) :
    oobLiftCoordZeroFFN hd K C =
      singleCoordFFN ⟨0, hd⟩ ![1, 0, 0, 0] ![-(K : ℝ), 0, 0, 0] ![C, 0, 0, 0] 0 := by rfl

@[grind =]
lemma oobLiftCoordZeroFFN_eval_eq (hd : 0 < d) (K : ℕ) (C : ℝ) (x : Fin d → ℝ) :
    x ⟨0, hd⟩ + (oobLiftCoordZeroFFN hd K C).eval relu x ⟨0, hd⟩ =
      x ⟨0, hd⟩ + C * relu (x ⟨0, hd⟩ - K) := by
  rw [oobLiftCoordZeroFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four]
  simp [sub_eq_add_neg]

@[grind =]
lemma oobLiftCoordZeroFFN_eval_ne (hd : 0 < d) (K : ℕ) (C : ℝ) {r' : Fin d}
    (hr : r' ≠ ⟨0, hd⟩) (x : Fin d → ℝ) :
    (oobLiftCoordZeroFFN hd K C).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

/-- Cross-coordinate base-`K` packing block reading coordinate `r` and adding
`(K ^ r.val) * relu (x r) + C * relu (x r - (K - 1))` to coordinate `0` (`⟨0, hd⟩`). -/
def packCoordStepFFN (hd : 0 < d) (r : Fin d) (K : ℕ) (C : ℝ) : FeedForwardSublayer d 4 :=
  twoCoordFFN r ⟨0, hd⟩ ![1, 1, 0, 0] ![0, -((K - 1 : ℕ) : ℝ), 0, 0]
    ![((K ^ r.val : ℕ) : ℝ), C, 0, 0] 0

lemma packCoordStepFFN_def (hd : 0 < d) (r : Fin d) (K : ℕ) (C : ℝ) :
    packCoordStepFFN hd r K C =
      twoCoordFFN r ⟨0, hd⟩ ![1, 1, 0, 0] ![0, -((K - 1 : ℕ) : ℝ), 0, 0]
        ![((K ^ r.val : ℕ) : ℝ), C, 0, 0] 0 := by rfl

@[grind =]
lemma packCoordStepFFN_eval_eq (hd : 0 < d) (r : Fin d) (K : ℕ) (C : ℝ) (x : Fin d → ℝ) :
    x ⟨0, hd⟩ + (packCoordStepFFN hd r K C).eval relu x ⟨0, hd⟩ =
      x ⟨0, hd⟩ + ((K ^ r.val : ℕ) : ℝ) * relu (x r) +
        C * relu (x r - ((K - 1 : ℕ) : ℝ)) := by
  rw [packCoordStepFFN_def, twoCoordFFN_eval_eq, Fin.sum_univ_four]
  simp [sub_eq_add_neg, add_assoc]

@[grind =]
lemma packCoordStepFFN_eval_ne (hd : 0 < d) (r : Fin d) (K : ℕ) (C : ℝ) {r' : Fin d}
    (hr : r' ≠ ⟨0, hd⟩) (x : Fin d → ℝ) :
    (packCoordStepFFN hd r K C).eval relu x r' = 0 :=
  twoCoordFFN_eval_ne hr _ _ _ _ x

/-- If every block in `fs` preserves coordinate `r'`, so does `evalFFNResidualVec fs`. -/
lemma evalFFNResidualVec_eq_of_forall_eval_eq_zero {l : ℕ} {fs : List (FeedForwardSublayer d l)}
    {r' : Fin d} (hfs : ∀ F ∈ fs, ∀ x : Fin d → ℝ, F.eval relu x r' = 0)
    (x : Fin d → ℝ) :
    evalFFNResidualVec fs x r' = x r' := by
  induction fs generalizing x with
  | nil => rfl
  | cons F fs ih =>
    rw [evalFFNResidualVec_cons, ih (fun G hG ↦ hfs G (List.mem_cons_of_mem F hG)),
      Pi.add_apply, hfs F List.mem_cons_self x, add_zero]

/-- A `singleCoordFFN r` block reads coordinate `r` solely through `x r`. -/
lemma singleCoordFFN_eval_eq_of_coord_eq (r : Fin d) (w1 b1 w2 : Fin 4 → ℝ) (bias2 : ℝ)
    {x y : Fin d → ℝ} (hxy : x r = y r) :
    (singleCoordFFN r w1 b1 w2 bias2).eval relu x r =
      (singleCoordFFN r w1 b1 w2 bias2).eval relu y r := by
  rw [singleCoordFFN_eval_eq, singleCoordFFN_eval_eq, hxy]

/-- If every block in `fs` evaluates coordinate `r` solely from `x r`, then `evalFFNResidualVec fs`
preserves equality at coordinate `r`. -/
theorem evalFFNResidualVec_eq_of_coord_congr {l : ℕ} {fs : List (FeedForwardSublayer d l)}
    {r : Fin d}
    (hfs : ∀ F ∈ fs, ∀ x y : Fin d → ℝ, x r = y r → F.eval relu x r = F.eval relu y r)
    {x y : Fin d → ℝ} (hxy : x r = y r) :
    evalFFNResidualVec fs x r = evalFFNResidualVec fs y r := by
  induction fs generalizing x y with
  | nil => exact hxy
  | cons F fs ih =>
    rw [evalFFNResidualVec_cons, evalFFNResidualVec_cons]
    refine ih (fun G hG ↦ hfs G (List.mem_cons_of_mem F hG)) ?_
    simp only [Pi.add_apply]
    rw [hxy, hfs F List.mem_cons_self x y hxy]

/-- For a nodup coordinate list `l` and coordinate-local blocks `fs`, evaluating `l.flatMap fs`
at coordinate `r` reduces to `fs r` when `r ∈ l` and leaves `x r` unchanged otherwise. -/
theorem evalFFNResidualVec_flatMap_coord {l : ℕ} {fs : Fin d → List (FeedForwardSublayer d l)}
    (hwrite : ∀ r r', r' ≠ r → ∀ F ∈ fs r, ∀ x : Fin d → ℝ, F.eval relu x r' = 0)
    (hread : ∀ r, ∀ F ∈ fs r, ∀ x y : Fin d → ℝ, x r = y r → F.eval relu x r = F.eval relu y r)
    {cs : List (Fin d)} (hcs : cs.Nodup) (x : Fin d → ℝ) (r : Fin d) :
    evalFFNResidualVec (cs.flatMap fs) x r =
      if r ∈ cs then evalFFNResidualVec (fs r) x r else x r := by
  induction cs generalizing x with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hcs
    rw [List.flatMap_cons, evalFFNResidualVec_append, ih hcs.2]
    by_cases hra : r = a
    · subst hra
      simp [hcs.1]
    · have hhead : evalFFNResidualVec (fs a) x r = x r :=
        evalFFNResidualVec_eq_of_forall_eval_eq_zero (hwrite a r hra) x
      by_cases hrt : r ∈ t
      · simp only [hrt, List.mem_cons, hra, false_or, ↓reduceIte]
        exact evalFFNResidualVec_eq_of_coord_congr (hread r) hhead
      · simp [hra, hrt, hhead]

end CoordTemplates

/-! ### 3. One-Dimensional Piecewise-Linear 4-ReLU Gadgets -/

section OneDGadgets

/-- Symmetric out-of-bounds clamp fixing `[-B, B]` and mapping `{t | B + η ≤ |t|}` to `S₁`. -/
noncomputable def clampSymmetric (B η S₁ t : ℝ) : ℝ :=
  t + (1 + (S₁ + B) / η) * relu (-B - t) - ((S₁ + B) / η) * relu (-B - η - t) +
    ((S₁ - B) / η - 1) * relu (t - B) - ((S₁ - B) / η) * relu (t - (B + η))

lemma clampSymmetric_def (B η S₁ t : ℝ) :
    clampSymmetric B η S₁ t =
      t + (1 + (S₁ + B) / η) * relu (-B - t) - ((S₁ + B) / η) * relu (-B - η - t) +
        ((S₁ - B) / η - 1) * relu (t - B) - ((S₁ - B) / η) * relu (t - (B + η)) := by rfl

lemma clampSymmetric_eq_self {B η S₁ t : ℝ} (hη : 0 < η) (ht : t ∈ Set.Icc (-B) B) :
    clampSymmetric B η S₁ t = t := by
  rcases ht with ⟨ht1, ht2⟩
  rw [clampSymmetric_def,
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  ring

lemma clampSymmetric_eq_of_abs_ge {B η S₁ t : ℝ} (hη : 0 < η) (hB : 0 ≤ B)
    (ht : B + η ≤ |t|) : clampSymmetric B η S₁ t = S₁ := by
  have hη0 : η ≠ 0 := hη.ne'
  rcases le_abs.mp ht with htR | htL
  · rw [clampSymmetric_def,
      relu_eq_zero_of_nonpos (by linarith),
      relu_eq_zero_of_nonpos (by linarith),
      relu_eq_self_of_nonneg (by linarith),
      relu_eq_self_of_nonneg (by linarith)]
    field_simp
    ring
  · rw [clampSymmetric_def,
      relu_eq_self_of_nonneg (by linarith),
      relu_eq_self_of_nonneg (by linarith),
      relu_eq_zero_of_nonpos (by linarith),
      relu_eq_zero_of_nonpos (by linarith)]
    field_simp
    ring

lemma clampSymmetric_mem_Icc {B η S₁ t : ℝ} (hη : 0 < η) (hB : 0 ≤ B) (hS : B ≤ S₁) :
    clampSymmetric B η S₁ t ∈ Set.Icc (-B) S₁ := by
  have hη0 : η ≠ 0 := hη.ne'
  rcases le_or_gt t (-B - η) with h1 | h1
  · have hEq : clampSymmetric B η S₁ t = S₁ :=
      clampSymmetric_eq_of_abs_ge hη hB (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [hEq]
    exact ⟨by linarith, le_rfl⟩
  · rcases le_or_gt t (-B) with h2 | h2
    · have hval : clampSymmetric B η S₁ t = -B + ((S₁ + B) / η) * (-B - t) := by
        rw [clampSymmetric_def,
          relu_eq_self_of_nonneg (by linarith),
          relu_eq_zero_of_nonpos (by linarith),
          relu_eq_zero_of_nonpos (by linarith),
          relu_eq_zero_of_nonpos (by linarith)]
        ring
      rw [hval]
      have hrate : 0 ≤ (S₁ + B) / η := div_nonneg (by linarith) hη.le
      have hlo : 0 ≤ ((S₁ + B) / η) * (-B - t) := mul_nonneg hrate (by linarith)
      have hhi : ((S₁ + B) / η) * (-B - t) ≤ S₁ + B := by
        calc ((S₁ + B) / η) * (-B - t)
            ≤ ((S₁ + B) / η) * η := mul_le_mul_of_nonneg_left (by linarith) hrate
          _ = S₁ + B := div_mul_cancel₀ _ hη0
      exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt t B with h3 | h3
      · rw [clampSymmetric_eq_self hη ⟨h2.le, h3⟩]
        exact ⟨h2.le, h3.trans hS⟩
      · rcases le_or_gt t (B + η) with h4 | h4
        · have hval : clampSymmetric B η S₁ t = B + ((S₁ - B) / η) * (t - B) := by
            rw [clampSymmetric_def,
              relu_eq_zero_of_nonpos (by linarith),
              relu_eq_zero_of_nonpos (by linarith),
              relu_eq_self_of_nonneg (by linarith),
              relu_eq_zero_of_nonpos (by linarith)]
            ring
          rw [hval]
          have hrate : 0 ≤ (S₁ - B) / η := div_nonneg (by linarith) hη.le
          have hlo : 0 ≤ ((S₁ - B) / η) * (t - B) := mul_nonneg hrate (by linarith)
          have hhi : ((S₁ - B) / η) * (t - B) ≤ S₁ - B := by
            calc ((S₁ - B) / η) * (t - B)
                ≤ ((S₁ - B) / η) * η := mul_le_mul_of_nonneg_left (by linarith) hrate
              _ = S₁ - B := div_mul_cancel₀ _ hη0
          exact ⟨by linarith, by linarith⟩
        · have hEq : clampSymmetric B η S₁ t = S₁ :=
            clampSymmetric_eq_of_abs_ge hη hB (by rw [abs_of_nonneg (by linarith)]; linarith)
          rw [hEq]
          exact ⟨by linarith, le_rfl⟩

/-- `FeedForwardSublayer d 4` realizing `clampSymmetric B η S₁` on coordinate `r`. -/
noncomputable def clampSymmetricFFN {d : ℕ} (r : Fin d) (B η S₁ : ℝ) :
    FeedForwardSublayer d 4 :=
  singleCoordFFN r ![-1, -1, 1, 1] ![-B, -(B + η), -B, -(B + η)]
    ![1 + (S₁ + B) / η, -((S₁ + B) / η), (S₁ - B) / η - 1, -((S₁ - B) / η)] 0

lemma clampSymmetricFFN_def {d : ℕ} (r : Fin d) (B η S₁ : ℝ) :
    clampSymmetricFFN r B η S₁ =
      singleCoordFFN r ![-1, -1, 1, 1] ![-B, -(B + η), -B, -(B + η)]
        ![1 + (S₁ + B) / η, -((S₁ + B) / η), (S₁ - B) / η - 1, -((S₁ - B) / η)] 0 := by rfl

@[grind =]
lemma clampSymmetricFFN_eval_eq {d : ℕ} (r : Fin d) (B η S₁ : ℝ) (x : Fin d → ℝ) :
    x r + (clampSymmetricFFN r B η S₁).eval relu x r = clampSymmetric B η S₁ (x r) := by
  rw [clampSymmetricFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four, clampSymmetric_def]
  simp only [sub_eq_add_neg, Fin.isValue, Matrix.cons_val_zero, neg_mul, one_mul, neg_add_rev,
    Matrix.cons_val_one, Matrix.cons_val, add_zero]
  have h0 : -(x r) + -B = -B + -(x r) := by ring
  have h1 : -(x r) + (-η + -B) = -B + -η + -(x r) := by ring
  rw [h0, h1]
  ring

@[grind =]
lemma clampSymmetricFFN_eval_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r) (B η S₁ : ℝ)
    (x : Fin d → ℝ) :
    (clampSymmetricFFN r B η S₁).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

/-- Monotone threshold-shift function fixing `t ≤ τ - η` and adding `L` for `τ ≤ t`. -/
noncomputable def separatorRamp (τ η L t : ℝ) : ℝ :=
  t + (L / η) * relu (t - (τ - η)) - (L / η) * relu (t - τ)

lemma separatorRamp_def (τ η L t : ℝ) :
    separatorRamp τ η L t =
      t + (L / η) * relu (t - (τ - η)) - (L / η) * relu (t - τ) := by rfl

lemma separatorRamp_eq_self {τ η L t : ℝ} (hη : 0 < η) (ht : t ≤ τ - η) :
    separatorRamp τ η L t = t := by
  rw [separatorRamp_def,
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  ring

lemma separatorRamp_eq_add {τ η L t : ℝ} (hη : 0 < η) (ht : τ ≤ t) :
    separatorRamp τ η L t = t + L := by
  have hη0 : η ≠ 0 := hη.ne'
  rw [separatorRamp_def,
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith)]
  field_simp
  ring

private lemma relu_sub_relu_eq_min {a b t : ℝ} (hab : a ≤ b) :
    relu (t - a) - relu (t - b) = min (max (t - a) 0) (b - a) := by
  rcases le_or_gt t a with h1 | h1
  · rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith), sub_zero,
      max_eq_right (by linarith), min_eq_left (by linarith)]
  · rcases le_or_gt t b with h2 | h2
    · rw [relu_eq_self_of_nonneg (by linarith), relu_eq_zero_of_nonpos (by linarith), sub_zero,
        max_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith),
        max_eq_left (by linarith), min_eq_right (by linarith)]
      ring

lemma separatorRamp_mono {τ η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) :
    Monotone (separatorRamp τ η L) := by
  intro t₁ t₂ ht
  have heq : ∀ t, separatorRamp τ η L t =
      t + (L / η) * min (max (t - (τ - η)) 0) η := fun t ↦ by
    rw [separatorRamp_def, add_sub_assoc, ← mul_sub,
      relu_sub_relu_eq_min (a := τ - η) (b := τ) (by linarith)]
    ring_nf
  rw [heq t₁, heq t₂]
  have hrate : 0 ≤ L / η := div_nonneg hL hη.le
  refine add_le_add ht (mul_le_mul_of_nonneg_left ?_ hrate)
  exact min_le_min_right η (max_le_max_right 0 (sub_le_sub_right ht _))

/-- `FeedForwardSublayer d 4` realizing `separatorRamp τ η L` on coordinate `r`. -/
noncomputable def separatorFFN {d : ℕ} (r : Fin d) (τ η L : ℝ) : FeedForwardSublayer d 4 :=
  singleCoordFFN r ![1, 1, 0, 0] ![-(τ - η), -τ, 0, 0] ![L / η, -(L / η), 0, 0] 0

lemma separatorFFN_def {d : ℕ} (r : Fin d) (τ η L : ℝ) :
    separatorFFN r τ η L =
      singleCoordFFN r ![1, 1, 0, 0] ![-(τ - η), -τ, 0, 0] ![L / η, -(L / η), 0, 0] 0 := by rfl

@[grind =]
lemma separatorFFN_eval_eq {d : ℕ} (r : Fin d) (τ η L : ℝ) (x : Fin d → ℝ) :
    x r + (separatorFFN r τ η L).eval relu x r = separatorRamp τ η L (x r) := by
  rw [separatorFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four, separatorRamp_def]
  simp [sub_eq_add_neg, neg_mul]
  ring

@[grind =]
lemma separatorFFN_eval_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r) (τ η L : ℝ) (x : Fin d → ℝ) :
    (separatorFFN r τ η L).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

/-- Monotone interval flattening sending `[a, b]` to `a` and fixing `t ≤ a` and `b + w ≤ t`. -/
noncomputable def flattenInterval (a b w t : ℝ) : ℝ :=
  t - relu (t - a) + (1 + (b - a) / w) * relu (t - b) - ((b - a) / w) * relu (t - (b + w))

lemma flattenInterval_def (a b w t : ℝ) :
    flattenInterval a b w t =
      t - relu (t - a) + (1 + (b - a) / w) * relu (t - b) -
        ((b - a) / w) * relu (t - (b + w)) := by rfl

lemma flattenInterval_eq_self_of_le {a b w t : ℝ} (ht : t ≤ a) (hab : a ≤ b) (hw : 0 < w) :
    flattenInterval a b w t = t := by
  rw [flattenInterval_def,
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  ring

lemma flattenInterval_eq_left_of_mem {a b w t : ℝ} (ht : t ∈ Set.Icc a b) (hw : 0 < w) :
    flattenInterval a b w t = a := by
  rcases ht with ⟨ht1, ht2⟩
  rw [flattenInterval_def,
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  ring

lemma flattenInterval_eq_self_of_ge {a b w t : ℝ} (hab : a ≤ b) (hw : 0 < w)
    (ht : b + w ≤ t) : flattenInterval a b w t = t := by
  have hw0 : w ≠ 0 := hw.ne'
  rw [flattenInterval_def,
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith)]
  field_simp
  ring

lemma flattenInterval_mono {a b w : ℝ} (hab : a ≤ b) (hw : 0 < w) :
    Monotone (flattenInterval a b w) := by
  intro t₁ t₂ ht
  have heq : ∀ t, flattenInterval a b w t =
      (min t a + relu (t - b)) + ((b - a) / w) * min (max (t - b) 0) w := fun t ↦ by
    have hsplit : flattenInterval a b w t =
        (t - (relu (t - a) - relu (t - b))) +
          ((b - a) / w) * (relu (t - b) - relu (t - (b + w))) := by
      rw [flattenInterval_def]
      ring
    have hpart1 : t - (relu (t - a) - relu (t - b)) = min t a + relu (t - b) := by
      rcases le_or_gt t a with h1 | h1
      · rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith),
          min_eq_left h1]
        ring
      · rcases le_or_gt t b with h2 | h2
        · rw [relu_eq_self_of_nonneg (by linarith), relu_eq_zero_of_nonpos (by linarith),
            min_eq_right h1.le]
          ring
        · rw [relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith),
            min_eq_right (by linarith)]
          ring
    have hpart2 : relu (t - b) - relu (t - (b + w)) = min (max (t - b) 0) w := by
      rw [relu_sub_relu_eq_min (a := b) (b := b + w) (by linarith)]
      ring_nf
    rw [hsplit, hpart1, hpart2]
  rw [heq t₁, heq t₂]
  have hrate : 0 ≤ (b - a) / w := div_nonneg (sub_nonneg.mpr hab) hw.le
  refine add_le_add (add_le_add (min_le_min_right a ht) ?_)
    (mul_le_mul_of_nonneg_left (min_le_min_right w (max_le_max_right 0 (sub_le_sub_right ht b)))
      hrate)
  exact max_le_max_right 0 (sub_le_sub_right ht b)

/-- `FeedForwardSublayer d 4` realizing `flattenInterval a b w` on coordinate `r`. -/
noncomputable def flattenIntervalFFN {d : ℕ} (r : Fin d) (a b w : ℝ) :
    FeedForwardSublayer d 4 :=
  singleCoordFFN r ![1, 1, 1, 0] ![-a, -b, -(b + w), 0]
    ![-1, 1 + (b - a) / w, -((b - a) / w), 0] 0

lemma flattenIntervalFFN_def {d : ℕ} (r : Fin d) (a b w : ℝ) :
    flattenIntervalFFN r a b w =
      singleCoordFFN r ![1, 1, 1, 0] ![-a, -b, -(b + w), 0]
        ![-1, 1 + (b - a) / w, -((b - a) / w), 0] 0 := by rfl

@[grind =]
lemma flattenIntervalFFN_eval_eq {d : ℕ} (r : Fin d) (a b w : ℝ) (x : Fin d → ℝ) :
    x r + (flattenIntervalFFN r a b w).eval relu x r = flattenInterval a b w (x r) := by
  rw [flattenIntervalFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four, flattenInterval_def]
  simp [sub_eq_add_neg, neg_mul]
  ring

@[grind =]
lemma flattenIntervalFFN_eval_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r) (a b w : ℝ)
    (x : Fin d → ℝ) :
    (flattenIntervalFFN r a b w).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

/-- Localized point-mover sending `c ↦ y` and fixing `t ≤ c - ρ` and `c + ρ ≤ t`. -/
noncomputable def pointMover (c y ρ t : ℝ) : ℝ :=
  t - ((c - y) / ρ) * relu (t - (c - ρ)) + (2 * (c - y) / ρ) * relu (t - c) -
    ((c - y) / ρ) * relu (t - (c + ρ))

lemma pointMover_def (c y ρ t : ℝ) :
    pointMover c y ρ t =
      t - ((c - y) / ρ) * relu (t - (c - ρ)) + (2 * (c - y) / ρ) * relu (t - c) -
        ((c - y) / ρ) * relu (t - (c + ρ)) := by rfl

lemma pointMover_eq_self_of_le {c y ρ t : ℝ} (hρ : 0 < ρ) (ht : t ≤ c - ρ) :
    pointMover c y ρ t = t := by
  rw [pointMover_def,
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  ring

lemma pointMover_eq_self_of_ge {c y ρ t : ℝ} (hρ : 0 < ρ) (ht : c + ρ ≤ t) :
    pointMover c y ρ t = t := by
  rw [pointMover_def,
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith)]
  ring

lemma pointMover_at_center (c y : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    pointMover c y ρ c = y := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  rw [pointMover_def,
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  field_simp
  ring

lemma pointMover_mem_Icc {c y ρ lo hi t : ℝ} (hρ : 0 < ρ) (hlo : lo ≤ c - ρ)
    (hhi : c + ρ ≤ hi) (hy : y ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) :
    pointMover c y ρ t ∈ Set.Icc lo hi := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  rcases le_or_gt t (c - ρ) with h1 | h1
  · rwa [pointMover_eq_self_of_le hρ h1]
  · rcases le_or_gt t c with h2 | h2
    · set θ : ℝ := (t - (c - ρ)) / ρ
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hρ.le
      have hθ1 : θ ≤ 1 := (div_le_one hρ).mpr (by linarith)
      have hval : pointMover c y ρ t = (1 - θ) * (c - ρ) + θ * y := by
        rw [pointMover_def,
          relu_eq_self_of_nonneg (by linarith),
          relu_eq_zero_of_nonpos (by linarith),
          relu_eq_zero_of_nonpos (by linarith)]
        dsimp [θ]
        field_simp
        ring
      rw [hval]
      have hlo1 : (1 - θ) * lo + θ * lo ≤ (1 - θ) * (c - ρ) + θ * y :=
        add_le_add (mul_le_mul_of_nonneg_left hlo (by linarith))
          (mul_le_mul_of_nonneg_left hy.1 hθ0)
      have hhi1 : (1 - θ) * (c - ρ) + θ * y ≤ (1 - θ) * hi + θ * hi :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_left hy.2 hθ0)
      exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt t (c + ρ) with h3 | h3
      · set θ : ℝ := (t - c) / ρ
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hρ.le
        have hθ1 : θ ≤ 1 := (div_le_one hρ).mpr (by linarith)
        have hval : pointMover c y ρ t = (1 - θ) * y + θ * (c + ρ) := by
          rw [pointMover_def,
            relu_eq_self_of_nonneg (by linarith),
            relu_eq_self_of_nonneg (by linarith),
            relu_eq_zero_of_nonpos (by linarith)]
          dsimp [θ]
          field_simp
          ring
        rw [hval]
        have hlo1 : (1 - θ) * lo + θ * lo ≤ (1 - θ) * y + θ * (c + ρ) :=
          add_le_add (mul_le_mul_of_nonneg_left hy.1 (by linarith))
            (mul_le_mul_of_nonneg_left (by linarith) hθ0)
        have hhi1 : (1 - θ) * y + θ * (c + ρ) ≤ (1 - θ) * hi + θ * hi :=
          add_le_add (mul_le_mul_of_nonneg_left hy.2 (by linarith))
            (mul_le_mul_of_nonneg_left hhi hθ0)
        exact ⟨by linarith, by linarith⟩
      · rwa [pointMover_eq_self_of_ge hρ h3.le]

/-- `FeedForwardSublayer d 4` realizing `pointMover c y ρ` on coordinate `r`. -/
noncomputable def pointMoverFFN {d : ℕ} (r : Fin d) (c y ρ : ℝ) : FeedForwardSublayer d 4 :=
  singleCoordFFN r ![1, 1, 1, 0] ![-(c - ρ), -c, -(c + ρ), 0]
    ![-((c - y) / ρ), 2 * (c - y) / ρ, -((c - y) / ρ), 0] 0

lemma pointMoverFFN_def {d : ℕ} (r : Fin d) (c y ρ : ℝ) :
    pointMoverFFN r c y ρ =
      singleCoordFFN r ![1, 1, 1, 0] ![-(c - ρ), -c, -(c + ρ), 0]
        ![-((c - y) / ρ), 2 * (c - y) / ρ, -((c - y) / ρ), 0] 0 := by rfl

@[grind =]
lemma pointMoverFFN_eval_eq {d : ℕ} (r : Fin d) (c y ρ : ℝ) (x : Fin d → ℝ) :
    x r + (pointMoverFFN r c y ρ).eval relu x r = pointMover c y ρ (x r) := by
  rw [pointMoverFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four, pointMover_def]
  simp [sub_eq_add_neg, neg_mul]
  ring

@[grind =]
lemma pointMoverFFN_eval_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r) (c y ρ : ℝ) (x : Fin d → ℝ) :
    (pointMoverFFN r c y ρ).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

/-- Symmetric tent spike of height `h` supported on `(c - ρ, c + ρ)`. -/
noncomputable def spikeTent (c ρ h t : ℝ) : ℝ :=
  (h / ρ) * relu (t - (c - ρ)) - (2 * h / ρ) * relu (t - c) + (h / ρ) * relu (t - (c + ρ))

lemma spikeTent_def (c ρ h t : ℝ) :
    spikeTent c ρ h t =
      (h / ρ) * relu (t - (c - ρ)) - (2 * h / ρ) * relu (t - c) +
        (h / ρ) * relu (t - (c + ρ)) := by rfl

lemma spikeTent_eq_zero_of_le {c ρ h t : ℝ} (ht : t ≤ c - ρ) (hρ : 0 < ρ) :
    spikeTent c ρ h t = 0 := by
  rw [spikeTent_def,
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  ring

lemma spikeTent_eq_zero_of_ge {c ρ h t : ℝ} (hρ : 0 < ρ) (ht : c + ρ ≤ t) :
    spikeTent c ρ h t = 0 := by
  rw [spikeTent_def,
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith)]
  ring

lemma spikeTent_at_center (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h : ℝ) :
    spikeTent c ρ h c = h := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  rw [spikeTent_def,
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  field_simp
  ring

lemma spikeTent_eq_scaled_unit {c ρ h t : ℝ} :
    spikeTent c ρ h t = h * spikeTent c ρ 1 t := by
  rw [spikeTent_def, spikeTent_def]
  ring

lemma spikeTent_unit_mem_Icc {c ρ t : ℝ} (hρ : 0 < ρ) :
    spikeTent c ρ 1 t ∈ Set.Icc 0 1 := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  rcases le_or_gt t (c - ρ) with h1 | h1
  · rw [spikeTent_eq_zero_of_le h1 hρ]; exact ⟨le_rfl, zero_le_one⟩
  · rcases le_or_gt t c with h2 | h2
    · have hval : spikeTent c ρ 1 t = (t - (c - ρ)) / ρ := by
        rw [spikeTent_def,
          relu_eq_self_of_nonneg (by linarith),
          relu_eq_zero_of_nonpos (by linarith),
          relu_eq_zero_of_nonpos (by linarith)]
        ring
      rw [hval]
      exact ⟨div_nonneg (by linarith) hρ.le, (div_le_one hρ).mpr (by linarith)⟩
    · rcases le_or_gt t (c + ρ) with h3 | h3
      · have hval : spikeTent c ρ 1 t = (c + ρ - t) / ρ := by
          rw [spikeTent_def,
            relu_eq_self_of_nonneg (by linarith),
            relu_eq_self_of_nonneg (by linarith),
            relu_eq_zero_of_nonpos (by linarith)]
          field_simp
          ring
        rw [hval]
        exact ⟨div_nonneg (by linarith) hρ.le, (div_le_one hρ).mpr (by linarith)⟩
      · rw [spikeTent_eq_zero_of_ge hρ h3.le]; exact ⟨le_rfl, zero_le_one⟩

lemma spikeTent_nonneg {c ρ h t : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) : 0 ≤ spikeTent c ρ h t := by
  rw [spikeTent_eq_scaled_unit]
  exact mul_nonneg hh (spikeTent_unit_mem_Icc hρ).1

lemma spikeTent_le {c ρ h t : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) : spikeTent c ρ h t ≤ h := by
  rw [spikeTent_eq_scaled_unit]
  calc h * spikeTent c ρ 1 t ≤ h * 1 := mul_le_mul_of_nonneg_left (spikeTent_unit_mem_Icc hρ).2 hh
    _ = h := mul_one h

/-- `FeedForwardSublayer d 4` reading coordinate `r₁` and adding `spikeTent c ρ h (x r₁)` to
coordinate `r₂`. -/
noncomputable def spikeTentFFN {d : ℕ} (r₁ r₂ : Fin d) (c ρ h : ℝ) : FeedForwardSublayer d 4 :=
  twoCoordFFN r₁ r₂ ![1, 1, 1, 0] ![-(c - ρ), -c, -(c + ρ), 0]
    ![h / ρ, -(2 * h / ρ), h / ρ, 0] 0

lemma spikeTentFFN_def {d : ℕ} (r₁ r₂ : Fin d) (c ρ h : ℝ) :
    spikeTentFFN r₁ r₂ c ρ h =
      twoCoordFFN r₁ r₂ ![1, 1, 1, 0] ![-(c - ρ), -c, -(c + ρ), 0]
        ![h / ρ, -(2 * h / ρ), h / ρ, 0] 0 := by rfl

@[grind =]
lemma spikeTentFFN_eval_eq {d : ℕ} (r₁ r₂ : Fin d) (c ρ h : ℝ) (x : Fin d → ℝ) :
    (spikeTentFFN r₁ r₂ c ρ h).eval relu x r₂ = spikeTent c ρ h (x r₁) := by
  rw [spikeTentFFN_def, twoCoordFFN_eval_eq, Fin.sum_univ_four, spikeTent_def]
  simp [sub_eq_add_neg, neg_mul]

@[grind =]
lemma spikeTentFFN_eval_ne {d : ℕ} {r₁ r₂ r' : Fin d} (hr : r' ≠ r₂) (c ρ h : ℝ)
    (x : Fin d → ℝ) :
    (spikeTentFFN r₁ r₂ c ρ h).eval relu x r' = 0 :=
  twoCoordFFN_eval_ne hr _ _ _ _ x

/-- Compact-support kill-switch fixing `t ≤ M` and collapsing `[Q, ∞)` identically to `0`. -/
noncomputable def killSwitch (M Q t : ℝ) : ℝ :=
  t - (Q / (Q - M)) * relu (t - M) + (M / (Q - M)) * relu (t - Q)

lemma killSwitch_def (M Q t : ℝ) :
    killSwitch M Q t = t - (Q / (Q - M)) * relu (t - M) + (M / (Q - M)) * relu (t - Q) := by rfl

lemma killSwitch_eq_self {M Q t : ℝ} (ht : t ≤ M) (hMQ : M < Q) :
    killSwitch M Q t = t := by
  rw [killSwitch_def,
    relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith)]
  ring

lemma killSwitch_eq_zero {M Q t : ℝ} (hMQ : M < Q) (ht : Q ≤ t) :
    killSwitch M Q t = 0 := by
  have hne : Q - M ≠ 0 := sub_ne_zero.mpr hMQ.ne'
  rw [killSwitch_def,
    relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith)]
  field_simp
  ring

lemma killSwitch_mem_Icc {M Q lo t : ℝ} (hM : 0 ≤ M) (hMQ : M < Q) (ht : t ∈ Set.Icc lo Q) :
    killSwitch M Q t ∈ Set.Icc (min lo 0) M := by
  rcases le_or_gt t M with h1 | h1
  · rw [killSwitch_eq_self h1 hMQ]
    exact ⟨(min_le_left lo 0).trans ht.1, h1⟩
  · have hne : Q - M ≠ 0 := sub_ne_zero.mpr hMQ.ne'
    set θ : ℝ := (t - M) / (Q - M)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (sub_pos.mpr hMQ).le
    have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hMQ)).mpr (by linarith [ht.2])
    have hval : killSwitch M Q t = (1 - θ) * M := by
      rw [killSwitch_def,
        relu_eq_self_of_nonneg (by linarith),
        relu_eq_zero_of_nonpos (by linarith [ht.2])]
      dsimp [θ]
      field_simp
      ring
    rw [hval]
    have h0 : 0 ≤ (1 - θ) * M := mul_nonneg (by linarith) hM
    have h1' : (1 - θ) * M ≤ M := by nlinarith
    exact ⟨(min_le_right lo 0).trans h0, h1'⟩

/-- `FeedForwardSublayer d 4` realizing `killSwitch M Q` on coordinate `r`. -/
noncomputable def killSwitchFFN {d : ℕ} (r : Fin d) (M Q : ℝ) : FeedForwardSublayer d 4 :=
  singleCoordFFN r ![1, 1, 0, 0] ![-M, -Q, 0, 0] ![-(Q / (Q - M)), M / (Q - M), 0, 0] 0

lemma killSwitchFFN_def {d : ℕ} (r : Fin d) (M Q : ℝ) :
    killSwitchFFN r M Q =
      singleCoordFFN r ![1, 1, 0, 0] ![-M, -Q, 0, 0]
        ![-(Q / (Q - M)), M / (Q - M), 0, 0] 0 := by rfl

@[grind =]
lemma killSwitchFFN_eval_eq {d : ℕ} (r : Fin d) (M Q : ℝ) (x : Fin d → ℝ) :
    x r + (killSwitchFFN r M Q).eval relu x r = killSwitch M Q (x r) := by
  rw [killSwitchFFN_def, singleCoordFFN_eval_eq, Fin.sum_univ_four, killSwitch_def]
  simp [sub_eq_add_neg, neg_mul]
  ring

@[grind =]
lemma killSwitchFFN_eval_ne {d : ℕ} {r r' : Fin d} (hr : r' ≠ r) (M Q : ℝ) (x : Fin d → ℝ) :
    (killSwitchFFN r M Q).eval relu x r' = 0 :=
  singleCoordFFN_eval_ne hr _ _ _ _ x

end OneDGadgets

end NeuralNetwork
