module

public import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.SpecialFunctions.Sigmoid

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.TietzeExtension

/-!
# Cybenko Sigmoid Universal Approximation and Multi-Output Shallow Networks

Theory of continuous compact Cybenko universal approximation and multi-output shallow
neural networks on `EuclideanSpace ℝ (Fin d)`:

1. Canonical `Real.sigmoid` activation APIs: strict uniform bound `|Real.sigmoid t| < 1`, $C^\infty$
   smoothness, non-constancy, ridge-atom and network regularity, and $\ell^1$ output-weight bounds.
2. Scalar continuous compact universal approximation ($k = 0$) via Tietze extension
   (`ContinuousMap.exists_restrict_eq`) and Hornik's polynomial-synthesis theorem
   (`exists_eval_iteratedFDeriv_sub_lt`), specialized to `Real.sigmoid` on compact sets and
   bounded sets with continuous closure extension.
3. Multi-output single-hidden-layer parameter spaces `MultiParams d r N`, evaluation `evalMulti` in
   `EuclideanSpace ℝ (Fin r)`, `C^n` regularity, and coordinate-wise parameter packing
   `MultiParams.ofTuple` combining per-coordinate scalar networks via `finSigmaFinEquiv`.
4. Vector-valued Cybenko universal approximation (`EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ
   (Fin r)`) on compact sets, bounded sets with continuous closure extension, and inner-regular
   compact exhaustion of finite Borel measures supported on measurable sets.
5. Positive approximation witness on `EuclideanSpace ℝ (Fin 2)` and sharpness counterexample showing
   `x ↦ (x.ofLp 0)⁻¹` on `(0, 1)` cannot be uniformly approximated by continuous functions or
   shallow sigmoid networks.

## Main declarations

* `ShallowNetwork.abs_sigmoid_lt_one`, `ShallowNetwork.abs_sigmoid_le_one`,
  `ShallowNetwork.contDiff_sigmoid`, `ShallowNetwork.sigmoid_nonconstant`,
  `ShallowNetwork.abs_ridgeAtom_sigmoid_lt_one`, `ShallowNetwork.contDiff_ridgeAtom_sigmoid`,
  `ShallowNetwork.contDiff_eval_sigmoid`, `ShallowNetwork.abs_eval_sigmoid_le`,
  `ShallowNetwork.abs_eval_sigmoid_lt`: canonical `Real.sigmoid` activation properties and bounds.
* `ShallowNetwork.exists_eval_sub_lt_of_isCompact`,
  `ShallowNetwork.exists_eval_sigmoid_sub_lt_of_isCompact`,
  `ShallowNetwork.exists_eval_sub_lt_of_isBounded`,
  `ShallowNetwork.exists_eval_sigmoid_sub_lt_of_isBounded`: scalar continuous compact and
  bounded-closure universal approximation.
* `ShallowNetwork.MultiParams`, `ShallowNetwork.MultiParams.zero`,
  `ShallowNetwork.MultiParams.ofTuple`, `ShallowNetwork.evalMulti`,
  `ShallowNetwork.continuous_evalMulti`, `ShallowNetwork.contDiff_evalMulti`: multi-output
  shallow network parameters, coordinate packing, evaluation, and regularity.
* `ShallowNetwork.exists_evalMulti_norm_sub_lt_of_isCompact`,
  `ShallowNetwork.exists_evalMulti_sigmoid_norm_sub_lt_of_isCompact`,
  `ShallowNetwork.exists_evalMulti_norm_sub_lt_of_isBounded`,
  `ShallowNetwork.exists_evalMulti_sigmoid_norm_sub_lt_of_isBounded`,
  `ShallowNetwork.exists_evalMulti_sigmoid_subset_compact_norm_sub_lt`: vector-valued Cybenko
  universal approximation and inner-regular compact measure approximation.
* `ShallowNetwork.witness_sigmoid_approx_fin2`,
  `ShallowNetwork.witness_noncompact_not_uniform_approx_fin1`,
  `ShallowNetwork.witness_noncompact_not_sigmoid_approx_fin1`: positive and sharpness witnesses.

## References

* Yves Rychener, Daniel Kuhn, Tobias Sutter, *End-to-End Learning for Stochastic Optimization: A
  Bayesian Perspective*, arXiv:2306.04174 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace ShallowNetwork

/-! ### Canonical `Real.sigmoid` activation properties -/

section SigmoidProperties

/-- Strict uniform bound `|Real.sigmoid t| < 1` for every `t : ℝ`. -/
theorem abs_sigmoid_lt_one (t : ℝ) : |Real.sigmoid t| < 1 := by
  rw [abs_of_pos (Real.sigmoid_pos t)]
  exact Real.sigmoid_lt_one t

/-- Non-strict uniform bound `|Real.sigmoid t| ≤ 1` for every `t : ℝ`. -/
theorem abs_sigmoid_le_one (t : ℝ) : |Real.sigmoid t| ≤ 1 := (abs_sigmoid_lt_one t).le

/-- Smoothness (`C^∞`) of the canonical logistic sigmoid activation `Real.sigmoid`. -/
theorem contDiff_sigmoid : ContDiff ℝ ∞ Real.sigmoid := _root_.contDiff_sigmoid.of_le le_top

/-- Non-constancy of `Real.sigmoid`: `Real.sigmoid 0 ≠ Real.sigmoid 1`. -/
theorem sigmoid_nonconstant : Real.sigmoid 0 ≠ Real.sigmoid 1 :=
  (Real.sigmoid_strictMono (zero_lt_one' ℝ)).ne

variable {d N : ℕ}

/-- Every `Real.sigmoid` ridge atom is strictly bounded in magnitude by `1`. -/
theorem abs_ridgeAtom_sigmoid_lt_one (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : |ridgeAtom Real.sigmoid w b x| < 1 := by
  rw [ridgeAtom_def]; exact abs_sigmoid_lt_one _

/-- Every `Real.sigmoid` ridge atom is `C^n` for arbitrary `n : WithTop ℕ∞`. -/
theorem contDiff_ridgeAtom_sigmoid {n : WithTop ℕ∞} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ContDiff ℝ n (ridgeAtom Real.sigmoid w b) :=
  contDiff_ridgeAtom (_root_.contDiff_sigmoid.of_le le_top) w b

/-- Every shallow `Real.sigmoid` network is `C^n` for arbitrary `n : WithTop ℕ∞`. -/
theorem contDiff_eval_sigmoid {n : WithTop ℕ∞} (P : Params d N) :
    ContDiff ℝ n (eval Real.sigmoid P) :=
  contDiff_eval (_root_.contDiff_sigmoid.of_le le_top) P

/-- Pointwise evaluation of a `Real.sigmoid` network is bounded by the `ℓ¹` norm of its weights.
-/
theorem abs_eval_sigmoid_le (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) :
    |eval Real.sigmoid P x| ≤ ∑ i : Fin N, |P.weights i| := by
  simpa using abs_eval_le_of_bound abs_sigmoid_le_one P x

/-- Whenever at least one output weight is nonzero, a `Real.sigmoid` network's magnitude is
strictly less than the `ℓ¹` norm of its output weights. -/
theorem abs_eval_sigmoid_lt (P : Params d N) (x : EuclideanSpace ℝ (Fin d))
    (hP : ∃ i : Fin N, P.weights i ≠ 0) :
    |eval Real.sigmoid P x| < ∑ i : Fin N, |P.weights i| := by
  obtain ⟨i₀, hi₀⟩ := hP
  calc |eval Real.sigmoid P x|
      ≤ ∑ i : Fin N, |P.weights i| * |ridgeAtom Real.sigmoid (P.dirs i) (P.biases i) x| :=
        abs_eval_le_sum Real.sigmoid P x
    _ < ∑ i : Fin N, |P.weights i| :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_of_le_one_right (abs_nonneg _)
            (by rw [ridgeAtom_def]; exact abs_sigmoid_le_one _))
          ⟨i₀, Finset.mem_univ i₀,
            mul_lt_of_lt_one_right (abs_pos.mpr hi₀) (abs_ridgeAtom_sigmoid_lt_one _ _ _)⟩

end SigmoidProperties

/-! ### Scalar continuous compact and bounded-closure universal approximation -/

section ScalarContinuousUAT

variable {d : ℕ}

/-- **Cybenko compact continuous universal approximation (scalar).** Every continuous function on
a compact set `K ⊆ ℝ^d` can be uniformly approximated by a shallow network with any bounded
non-constant continuous activation `σ`. -/
theorem exists_eval_sub_lt_of_isCompact {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval σ P x - f x| < ε := by
  let fK : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed fK
  have hσ₀ : ContDiff ℝ ((0 : ℕ) : ℕ∞) σ := by
    simpa using (contDiff_zero (𝕜 := ℝ)).mpr hσ
  have hg₀ : ContDiff ℝ ((0 : ℕ) : ℕ∞) (fun y ↦ g y) := by
    simpa using (contDiff_zero (𝕜 := ℝ)).mpr g.continuous
  obtain ⟨N, P, hP⟩ := exists_eval_iteratedFDeriv_sub_lt (k := 0) hσ₀ hbdd hnc hK hg₀ hε
  refine ⟨N, P, fun x hx ↦ ?_⟩
  have hgx : g x = f x := congrArg (fun φ : C(K, ℝ) ↦ φ ⟨x, hx⟩) hg
  have h0 := hP 0 le_rfl x hx
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hgx] at h0
  exact h0

/-- **Cybenko compact continuous universal approximation for `Real.sigmoid` (scalar).** -/
theorem exists_eval_sigmoid_sub_lt_of_isCompact {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval Real.sigmoid P x - f x| < ε :=
  exists_eval_sub_lt_of_isCompact _root_.continuous_sigmoid ⟨1, abs_sigmoid_le_one⟩
    ⟨0, 1, sigmoid_nonconstant⟩ hK hf hε

/-- **Bounded-closure continuous universal approximation (scalar).** -/
theorem exists_eval_sub_lt_of_isBounded {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (closure X))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ X, |eval σ P x - f x| < ε := by
  obtain ⟨N, P, hP⟩ := exists_eval_sub_lt_of_isCompact hσ hbdd hnc hX.isCompact_closure hf hε
  exact ⟨N, P, fun x hx ↦ hP x (subset_closure hx)⟩

/-- **Bounded-closure `Real.sigmoid` universal approximation (scalar).** -/
theorem exists_eval_sigmoid_sub_lt_of_isBounded {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ X, |eval Real.sigmoid P x - f x| < ε :=
  exists_eval_sub_lt_of_isBounded _root_.continuous_sigmoid ⟨1, abs_sigmoid_le_one⟩
    ⟨0, 1, sigmoid_nonconstant⟩ hX hf hε

end ScalarContinuousUAT

/-! ### Multi-output shallow networks and coordinate packing -/

section MultiOutput

/-- Parameters of a multi-output single-hidden-layer neural network with input dimension `d`,
output dimension `r`, and hidden width `N`: output weight matrix `outputWeights`, shared hidden
directions `dirs`, and shared hidden biases `biases`. -/
@[ext]
structure MultiParams (d r N : ℕ) where
  /-- Output-layer weight matrix `(c_{ij})`. -/
  outputWeights : Fin r → Fin N → ℝ
  /-- Shared hidden-layer direction vectors `w_j ∈ ℝ^d`. -/
  dirs : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Shared hidden-layer scalar biases `b_j`. -/
  biases : Fin N → ℝ

namespace MultiParams

/-- All-zero parameters for a width-`N` multi-output shallow network `ℝ^d → ℝ^r`. -/
def zero (d r N : ℕ) : MultiParams d r N where
  outputWeights := 0; dirs := 0; biases := 0

@[simp, grind =] theorem zero_outputWeights (d r N : ℕ) :
    (MultiParams.zero d r N).outputWeights = 0 := by rfl

@[simp, grind =] theorem zero_dirs (d r N : ℕ) : (MultiParams.zero d r N).dirs = 0 := by rfl

@[simp, grind =] theorem zero_biases (d r N : ℕ) : (MultiParams.zero d r N).biases = 0 := by rfl

/-- Canonical `Inhabited` instance for `MultiParams d r N`, witnessed by `MultiParams.zero d r N`.
-/
instance instInhabitedMultiParams (d r N : ℕ) : Inhabited (MultiParams d r N) :=
  ⟨MultiParams.zero d r N⟩

/-- Pack an `r`-tuple of scalar shallow networks `(P i : Params d (widths i))` into a single
shared-hidden-layer multi-output network of width `∑ i : Fin r, widths i`. -/
def ofTuple {d r : ℕ} {widths : Fin r → ℕ} (P : ∀ i : Fin r, Params d (widths i)) :
    MultiParams d r (∑ i : Fin r, widths i) where
  outputWeights i k :=
    let p := finSigmaFinEquiv.symm k
    if p.1 = i then (P p.1).weights p.2 else 0
  dirs k :=
    let p := finSigmaFinEquiv.symm k
    (P p.1).dirs p.2
  biases k :=
    let p := finSigmaFinEquiv.symm k
    (P p.1).biases p.2

/-- Definitional equation for `MultiParams.ofTuple` output weights. -/
theorem ofTuple_outputWeights {d r : ℕ} {widths : Fin r → ℕ}
    (P : ∀ i : Fin r, Params d (widths i)) (i : Fin r) (k : Fin (∑ a : Fin r, widths a)) :
    (ofTuple P).outputWeights i k =
      if (finSigmaFinEquiv.symm k).1 = i then
        (P (finSigmaFinEquiv.symm k).1).weights (finSigmaFinEquiv.symm k).2
      else 0 := by rfl

/-- Definitional equation for `MultiParams.ofTuple` hidden directions. -/
theorem ofTuple_dirs {d r : ℕ} {widths : Fin r → ℕ} (P : ∀ i : Fin r, Params d (widths i))
    (k : Fin (∑ a : Fin r, widths a)) :
    (ofTuple P).dirs k = (P (finSigmaFinEquiv.symm k).1).dirs (finSigmaFinEquiv.symm k).2 := by
  rfl

/-- Definitional equation for `MultiParams.ofTuple` hidden biases. -/
theorem ofTuple_biases {d r : ℕ} {widths : Fin r → ℕ} (P : ∀ i : Fin r, Params d (widths i))
    (k : Fin (∑ a : Fin r, widths a)) :
    (ofTuple P).biases k = (P (finSigmaFinEquiv.symm k).1).biases (finSigmaFinEquiv.symm k).2 := by
  rfl

end MultiParams

variable {d r N : ℕ}

/-- Evaluation of a multi-output shallow network with activation `σ` and parameters `P` at
`x ∈ ℝ^d`, returning a vector in `EuclideanSpace ℝ (Fin r)`. -/
def evalMulti (σ : ℝ → ℝ) (P : MultiParams d r N) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin N, P.outputWeights i j * ridgeAtom σ (P.dirs j) (P.biases j) x)

/-- Definitional equation for `ShallowNetwork.evalMulti`. -/
theorem evalMulti_def (σ : ℝ → ℝ) (P : MultiParams d r N) (x : EuclideanSpace ℝ (Fin d)) :
    evalMulti σ P x = WithLp.toLp 2
      (fun i ↦ ∑ j : Fin N, P.outputWeights i j * ridgeAtom σ (P.dirs j) (P.biases j) x) := by
  rfl

@[simp, grind =] theorem evalMulti_apply (σ : ℝ → ℝ) (P : MultiParams d r N)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin r) :
    (evalMulti σ P x).ofLp i =
      ∑ j : Fin N, P.outputWeights i j * ridgeAtom σ (P.dirs j) (P.biases j) x := by rfl

@[simp, grind =] theorem evalMulti_zero_width (σ : ℝ → ℝ) (P : MultiParams d r 0)
    (x : EuclideanSpace ℝ (Fin d)) : evalMulti σ P x = 0 := by
  ext i; simp

@[simp, grind =] theorem evalMulti_zero (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalMulti σ (MultiParams.zero d r N) x = 0 := by
  ext i; simp

/-- Evaluating a coordinate-packed multi-output network `MultiParams.ofTuple P` recovers the
scalar evaluations `eval σ (P i) x` coordinatewise in `EuclideanSpace ℝ (Fin r)`. -/
@[simp, grind =] theorem evalMulti_ofTuple (σ : ℝ → ℝ) {widths : Fin r → ℕ}
    (P : ∀ i : Fin r, Params d (widths i)) (x : EuclideanSpace ℝ (Fin d)) :
    evalMulti σ (MultiParams.ofTuple P) x = WithLp.toLp 2 (fun i ↦ eval σ (P i) x) := by
  ext i
  rw [evalMulti_apply, WithLp.ofLp_toLp]
  let term (p : (a : Fin r) × Fin (widths a)) : ℝ :=
    (if p.1 = i then (P p.1).weights p.2 else 0) *
      ridgeAtom σ ((P p.1).dirs p.2) ((P p.1).biases p.2) x
  rw [Fintype.sum_equiv finSigmaFinEquiv.symm
    (fun k ↦ (MultiParams.ofTuple P).outputWeights i k *
      ridgeAtom σ ((MultiParams.ofTuple P).dirs k) ((MultiParams.ofTuple P).biases k) x)
    term (fun _ ↦ rfl), Fintype.sum_sigma]
  have hcoord : ∀ a : Fin r,
      (∑ j : Fin (widths a), term ⟨a, j⟩) = if a = i then eval σ (P i) x else 0 := by
    intro a
    by_cases hai : a = i
    · subst hai
      simp [term, eval_def]
    · simp [term, hai]
  simp [hcoord]

/-- Smoothness (`C^n` for arbitrary `n : WithTop ℕ∞`) of multi-output shallow-network evaluation
for `C^n` activation `σ`. -/
theorem contDiff_evalMulti {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ)
    (P : MultiParams d r N) : ContDiff ℝ n (evalMulti σ P) := by
  let L := (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearEquiv
  have heq : evalMulti σ P = L ∘ fun x i ↦
      ∑ j : Fin N, P.outputWeights i j * ridgeAtom σ (P.dirs j) (P.biases j) x := by
    funext x; rfl
  rw [heq]
  exact L.contDiff.comp (contDiff_pi.mpr fun i ↦
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_ridgeAtom hσ ..))

/-- Continuity of multi-output shallow-network evaluation for continuous activation `σ`. -/
theorem continuous_evalMulti {σ : ℝ → ℝ} (hσ : Continuous σ) (P : MultiParams d r N) :
    Continuous (evalMulti σ P) :=
  (contDiff_evalMulti (contDiff_zero.mpr hσ) P).continuous

end MultiOutput

/-! ### Vector-valued Cybenko universal approximation and measure exhaustion -/

section VectorCybenkoUAT

/-- **Vector-valued Cybenko compact continuous universal approximation.** Every continuous map
`f : ℝ^d → ℝ^r` on a compact set `K ⊆ ℝ^d` can be uniformly approximated in Euclidean norm by a
multi-output shallow network with any bounded non-constant continuous activation `σ`. -/
theorem exists_evalMulti_norm_sub_lt_of_isCompact {d r : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : MultiParams d r N), ∀ x ∈ K, ‖evalMulti σ P x - f x‖ < ε := by
  let δ : ℝ := ε / ((r : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (Nat.cast_add_one_pos r)
  have hcoord : ∀ i : Fin r, ∃ (Ni : ℕ) (Pi : Params d Ni),
      ∀ x ∈ K, |eval σ Pi x - (f x).ofLp i| < δ := fun i ↦
    exists_eval_sub_lt_of_isCompact hσ hbdd hnc hK
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn.comp hf (fun _ _ ↦ Set.mem_univ _))
      hδ
  choose widths P hP using hcoord
  refine ⟨∑ i : Fin r, widths i, MultiParams.ofTuple P, fun x hx ↦ ?_⟩
  have hsq : ‖evalMulti σ (MultiParams.ofTuple P) x - f x‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin r, ((evalMulti σ (MultiParams.ofTuple P) x - f x).ofLp i) ^ 2
        = ∑ i : Fin r, (eval σ (P i) x - (f x).ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
      _ ≤ ∑ _i : Fin r, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlt := hP i x hx
          rw [← sq_abs (eval σ (P i) x - (f x).ofLp i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      _ = (r : ℝ) * δ ^ 2 := by simp
      _ < ((r : ℝ) + 1) ^ 2 * δ ^ 2 := by
          refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hδ)
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
      _ = ε ^ 2 := by
          simp only [δ]
          field_simp [(Nat.cast_add_one_pos r).ne']
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- **Vector-valued Cybenko compact continuous universal approximation for `Real.sigmoid`.** -/
theorem exists_evalMulti_sigmoid_norm_sub_lt_of_isCompact {d r : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : MultiParams d r N), ∀ x ∈ K, ‖evalMulti Real.sigmoid P x - f x‖ < ε :=
  exists_evalMulti_norm_sub_lt_of_isCompact _root_.continuous_sigmoid ⟨1, abs_sigmoid_le_one⟩
    ⟨0, 1, sigmoid_nonconstant⟩ hK hf hε

/-- **Bounded-closure vector-valued universal approximation.** -/
theorem exists_evalMulti_norm_sub_lt_of_isBounded {d r : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hf : ContinuousOn f (closure X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : MultiParams d r N), ∀ x ∈ X, ‖evalMulti σ P x - f x‖ < ε := by
  obtain ⟨N, P, hP⟩ :=
    exists_evalMulti_norm_sub_lt_of_isCompact hσ hbdd hnc hX.isCompact_closure hf hε
  exact ⟨N, P, fun x hx ↦ hP x (subset_closure hx)⟩

/-- **Bounded-closure vector-valued `Real.sigmoid` universal approximation.** -/
theorem exists_evalMulti_sigmoid_norm_sub_lt_of_isBounded {d r : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hf : ContinuousOn f (closure X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : MultiParams d r N), ∀ x ∈ X, ‖evalMulti Real.sigmoid P x - f x‖ < ε :=
  exists_evalMulti_norm_sub_lt_of_isBounded _root_.continuous_sigmoid ⟨1, abs_sigmoid_le_one⟩
    ⟨0, 1, sigmoid_nonconstant⟩ hX hf hε

/-- **Inner-regular compact `Real.sigmoid` approximation for finite Borel measures.** Given a
finite Borel measure `μ` supported on a measurable set `X ⊆ ℝ^d` (`μ Xᶜ = 0`) and a continuous map
`f` on `X`, for any `ε > 0` and `η > 0` there exists a compact subset `K ⊆ X` with
`μ (X \ K) < η` and `μ Kᶜ < η`, and a shallow `Real.sigmoid` network approximating `f` uniformly
within `ε` on `K`. -/
theorem exists_evalMulti_sigmoid_subset_compact_norm_sub_lt {d r : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXm : MeasurableSet X) (hμX : μ Xᶜ = 0)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)} (hf : ContinuousOn f X)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K ⊆ X, IsCompact K ∧ μ (X \ K) < η ∧ μ Kᶜ < η ∧
      ∃ (N : ℕ) (P : MultiParams d r N), ∀ x ∈ K, ‖evalMulti Real.sigmoid P x - f x‖ < ε := by
  obtain ⟨K, hKX, hK, hμsdiff⟩ := hXm.exists_isCompact_sdiff_lt (measure_ne_top μ X) hη.ne'
  have hμKc : μ Kᶜ < η := by
    have hsub : Kᶜ ⊆ (X \ K) ∪ Xᶜ := fun x hx ↦ by
      by_cases hxX : x ∈ X
      · exact Or.inl ⟨hxX, hx⟩
      · exact Or.inr hxX
    calc μ Kᶜ
        ≤ μ ((X \ K) ∪ Xᶜ) := measure_mono hsub
      _ ≤ μ (X \ K) + μ Xᶜ := measure_union_le _ _
      _ = μ (X \ K) := by rw [hμX, add_zero]
      _ < η := hμsdiff
  obtain ⟨N, P, hP⟩ := exists_evalMulti_sigmoid_norm_sub_lt_of_isCompact hK (hf.mono hKX) hε
  exact ⟨K, hKX, hK, hμsdiff, hμKc, N, P, hP⟩

end VectorCybenkoUAT

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: multi-output shallow `Real.sigmoid` networks
approximate the identity map within `1 / 10` on the closed unit ball `closedBall 0 1`. -/
theorem witness_sigmoid_approx_fin2 :
    ∃ (N : ℕ) (P : MultiParams 2 2 N),
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖evalMulti Real.sigmoid P x - x‖ < 1 / 10 :=
  exists_evalMulti_sigmoid_norm_sub_lt_of_isCompact (isCompact_closedBall 0 1)
    continuous_id.continuousOn (by norm_num)

/-- Sharpness witness for compactness / continuous-closure hypotheses: `x ↦ (x.ofLp 0)⁻¹` is
continuous on the bounded open interval `(0, 1) ⊂ ℝ¹`, yet cannot be uniformly approximated within
`1` on `(0, 1)` by any globally continuous function. -/
theorem witness_noncompact_not_uniform_approx_fin1 :
    ¬ ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ, Continuous g ∧
      ∀ x : EuclideanSpace ℝ (Fin 1), 0 < x.ofLp 0 → x.ofLp 0 < 1 →
        |g x - (x.ofLp 0)⁻¹| < 1 := by
  rintro ⟨g, hg, happrox⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) 1 one_pos
  let t : ℝ := min (1 / 2) (min (δ / 2) (1 / (|g 0| + 3)))
  have htpos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδpos) (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htδ : t < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδpos)
  have htinv : |g 0| + 3 ≤ t⁻¹ := by
    have hle : t ≤ 1 / (|g 0| + 3) := (min_le_right _ _).trans (min_le_right _ _)
    rw [one_div] at hle
    exact (le_inv_comm₀ htpos (by positivity)).mp hle
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  have hx0 : x.ofLp 0 = t := rfl
  have hnormx : dist x 0 < δ := by
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simpa [x, Real.sqrt_sq htpos.le] using htδ
  have hgx : |g x| < |g 0| + 1 := by
    have hd : |g x - g 0| < 1 := by simpa [Real.dist_eq] using hδ hnormx
    linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
  have hlt := happrox x (hx0 ▸ htpos) (hx0 ▸ ht1)
  rw [hx0] at hlt
  have hlow : t⁻¹ - |g x| ≤ |g x - t⁻¹| := by
    rw [abs_sub_comm]
    have htri := abs_sub_abs_le_abs_sub t⁻¹ (g x)
    rwa [abs_of_pos (inv_pos.mpr htpos)] at htri
  linarith

/-- Sharpness witness specialized to shallow `Real.sigmoid` networks: no `Params 1 N` network with
`Real.sigmoid` activation uniformly approximates `x ↦ (x.ofLp 0)⁻¹` within `1` on `(0, 1)`. -/
theorem witness_noncompact_not_sigmoid_approx_fin1 :
    ¬ ∃ (N : ℕ) (P : Params 1 N),
      ∀ x : EuclideanSpace ℝ (Fin 1), 0 < x.ofLp 0 → x.ofLp 0 < 1 →
        |eval Real.sigmoid P x - (x.ofLp 0)⁻¹| < 1 := by
  rintro ⟨N, P, hP⟩
  exact witness_noncompact_not_uniform_approx_fin1
    ⟨eval Real.sigmoid P, continuous_eval _root_.continuous_sigmoid P, hP⟩

end Witnesses

end ShallowNetwork
