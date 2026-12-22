module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Jump-ReLU Feedforward Neural Networks

This module extends `PaperLib.NumericalAnalysis.NeuralNetwork` with right-continuous
Heaviside and jump-ReLU (`ReLU_J`) activations, jump-ReLU chains and bundled networks
(`JumpANNChain`, `JumpANN`), canonical embeddings of ReLU `ANN`s, exact Heaviside
representation, closure operations (composition, depth extension, parallel concatenation,
shared-input pairing, addition, finite linear combinations), ReLU `ANN` parallel/sum
operations, and positive and sharpness separation witnesses.

## Main declarations

- Activations: `NeuralNetwork.heaviside`, `NeuralNetwork.heaviside_def`,
  `NeuralNetwork.heaviside_of_nonneg`, `NeuralNetwork.heaviside_of_neg`,
  `NeuralNetwork.heaviside_nonneg`, `NeuralNetwork.heaviside_le_one`,
  `NeuralNetwork.heaviside_eq_zero_or_one`, `NeuralNetwork.measurable_heaviside`,
  `NeuralNetwork.eventuallyEq_const_heaviside_of_ne_zero`,
  `NeuralNetwork.isLocallyConstant_heaviside_compl_zero`,
  `NeuralNetwork.not_continuousAt_heaviside_zero`, `NeuralNetwork.reluJump`,
  `NeuralNetwork.reluJump_def`, `NeuralNetwork.reluJump_zero`,
  `NeuralNetwork.reluJump_of_nonneg`, `NeuralNetwork.reluJump_of_neg`,
  `NeuralNetwork.reluJump_one_sub_relu_zero`, `NeuralNetwork.measurable_reluJump`,
  `NeuralNetwork.multidimReluJump`, `NeuralNetwork.multidimReluJump_def`,
  `NeuralNetwork.multidimReluJump_apply`, `NeuralNetwork.multidimReluJump_zero`.
- Networks & embeddings: `NeuralNetwork.JumpANNChain`, `NeuralNetwork.JumpANN`,
  `NeuralNetwork.JumpANN.ofANN`, `NeuralNetwork.JumpANN.affineANN`,
  `NeuralNetwork.JumpANN.vectorANN`, `NeuralNetwork.JumpANN.matrixANN`,
  `NeuralNetwork.JumpANN.scalarMul`.
- Constructions & closures: `NeuralNetwork.JumpANN.idRelu`, `NeuralNetwork.JumpANN.idReluIter`,
  `NeuralNetwork.JumpANN.heavisideANN`, `NeuralNetwork.JumpANN.comp`,
  `NeuralNetwork.JumpANN.extendDepth`, `NeuralNetwork.JumpANN.parallel₂SameLength`,
  `NeuralNetwork.JumpANN.parallel₂`, `NeuralNetwork.JumpANN.parallelPair`,
  `NeuralNetwork.JumpANN.add`, `NeuralNetwork.JumpANN.linearComb`,
  `NeuralNetwork.ANN.parallel₂Relu`, `NeuralNetwork.ANN.parallelPairRelu`,
  `NeuralNetwork.ANN.addRelu`.
- Witnesses: `NeuralNetwork.JumpANN.heaviside_realizable_jumpANN`,
  `NeuralNetwork.ANN.not_exists_ann_realize_heaviside`.

## References

* Davide Murari, Erik Jansson, Chris Budd OBE, Carola-Bibiane Schönlieb, *Learning
  piecewise-smooth dynamical systems*, arXiv:2608.19785 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Right-Continuous Heaviside and Jump-ReLU Activations -/

section JumpActivations

/-- Right-continuous Heaviside step function `x ↦ 1` for `0 ≤ x` and `0` for `x < 0`. -/
noncomputable def heaviside (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
lemma heaviside_def (x : ℝ) : heaviside x = if 0 ≤ x then 1 else 0 := rfl

@[simp, grind =] lemma heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 := by
  simp [heaviside_def, hx]

@[simp, grind =] lemma heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  simp [heaviside_def, not_le.mpr hx]

/-- `heaviside x` takes values in `{0, 1}`. -/
lemma heaviside_eq_zero_or_one (x : ℝ) : heaviside x = 0 ∨ heaviside x = 1 := by
  by_cases hx : 0 ≤ x
  · exact Or.inr (heaviside_of_nonneg hx)
  · exact Or.inl (heaviside_of_neg (lt_of_not_ge hx))

/-- `heaviside x` is always nonnegative. -/
lemma heaviside_nonneg (x : ℝ) : 0 ≤ heaviside x := by
  rcases heaviside_eq_zero_or_one x with h | h <;> simp [h]

/-- `heaviside x` is bounded above by `1`. -/
lemma heaviside_le_one (x : ℝ) : heaviside x ≤ 1 := by
  rcases heaviside_eq_zero_or_one x with h | h <;> simp [h]

/-- `heaviside` is Borel measurable on `ℝ`. -/
theorem measurable_heaviside : Measurable heaviside :=
  Measurable.ite isClosed_Ici.measurableSet measurable_const measurable_const

/-- Away from `0`, `heaviside` is locally constant near `x`. -/
theorem eventuallyEq_const_heaviside_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    heaviside =ᶠ[nhds x] fun _ ↦ heaviside x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · filter_upwards [Iio_mem_nhds hneg] with y hy; rw [heaviside_of_neg hy, heaviside_of_neg hneg]
  · filter_upwards [Ioi_mem_nhds hpos] with y hy
    rw [heaviside_of_nonneg hy.le, heaviside_of_nonneg hpos.le]

/-- `heaviside` restricts to a locally constant function on `{x : ℝ | x ≠ 0}`. -/
theorem isLocallyConstant_heaviside_compl_zero :
    IsLocallyConstant (fun x : {x : ℝ | x ≠ 0} ↦ heaviside x.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  rw [nhds_subtype]
  exact (eventuallyEq_const_heaviside_of_ne_zero x.property).comap Subtype.val

/-- `heaviside` is discontinuous at `0`. -/
theorem not_continuousAt_heaviside_zero : ¬ ContinuousAt heaviside 0 := by
  intro hc
  have hmem : heaviside ⁻¹' Set.Ioi (1 / 2 : ℝ) ∈ nhds (0 : ℝ) :=
    hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [heaviside_of_nonneg le_rfl]; norm_num))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  have hball : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
    simp only [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (half_pos hδ).le]
    linarith
  have hgt : (1 / 2 : ℝ) < heaviside (-(δ / 2)) := hsub hball
  rw [heaviside_of_neg (by linarith)] at hgt
  norm_num at hgt

/-- Jump-ReLU scalar activation `reluJump j x = relu x + j * heaviside x`. -/
noncomputable def reluJump (j x : ℝ) : ℝ := relu x + j * heaviside x

/-- Definitional unfolding of `reluJump`. -/
lemma reluJump_def (j x : ℝ) : reluJump j x = relu x + j * heaviside x := rfl

@[simp, grind =] lemma reluJump_zero (x : ℝ) : reluJump 0 x = relu x := by
  rw [reluJump_def, zero_mul, add_zero]

/-- On `0 ≤ x`, `reluJump j x` evaluates to `x + j`. -/
lemma reluJump_of_nonneg (j : ℝ) {x : ℝ} (hx : 0 ≤ x) : reluJump j x = x + j := by
  rw [reluJump_def, relu_eq_self_of_nonneg hx, heaviside_of_nonneg hx, mul_one]

/-- On `x < 0`, `reluJump j x` vanishes. -/
lemma reluJump_of_neg (j : ℝ) {x : ℝ} (hx : x < 0) : reluJump j x = 0 := by
  rw [reluJump_def, relu_eq_zero_of_nonpos hx.le, heaviside_of_neg hx, mul_zero, add_zero]

/-- Difference of jump-ReLU with jump `1` and standard ReLU recovers `heaviside`. -/
theorem reluJump_one_sub_relu_zero (x : ℝ) : reluJump 1 x - relu x = heaviside x := by
  rw [reluJump_def, one_mul, add_sub_cancel_left]

/-- For every jump height `j`, `reluJump j` is Borel measurable on `ℝ`. -/
theorem measurable_reluJump (j : ℝ) : Measurable (reluJump j) :=
  measurable_relu.add (measurable_const.mul measurable_heaviside)

/-- Coordinatewise `d`-dimensional jump-ReLU activation `x ↦ (reluJump (j i) (x i))_i`. -/
noncomputable def multidimReluJump {d : ℕ} (j x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ reluJump (j i) (x i)

/-- Definitional unfolding of `multidimReluJump`. -/
lemma multidimReluJump_def {d : ℕ} (j x : Fin d → ℝ) :
    multidimReluJump j x = fun i ↦ reluJump (j i) (x i) := rfl

@[simp, grind =] lemma multidimReluJump_apply {d : ℕ} (j x : Fin d → ℝ) (i : Fin d) :
    multidimReluJump j x i = reluJump (j i) (x i) := rfl

@[simp, grind =] lemma multidimReluJump_zero {d : ℕ} (x : Fin d → ℝ) :
    multidimReluJump (0 : Fin d → ℝ) x = multidimAct relu x := by ext i; simp

@[simp, grind =] lemma castVec_multidimReluJump {m n : ℕ} (h : m = n) (j x : Fin n → ℝ) :
    castVec h (multidimReluJump j x) = multidimReluJump (castVec h j) (castVec h x) := rfl

@[simp, grind =] lemma multidimReluJump_append {m₁ m₂ : ℕ} (j₁ : Fin m₁ → ℝ) (j₂ : Fin m₂ → ℝ)
    (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    multidimReluJump (Fin.append j₁ j₂) (Fin.append x₁ x₂) =
      Fin.append (multidimReluJump j₁ x₁) (multidimReluJump j₂ x₂) := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp

end JumpActivations

/-! ### Nonempty Chains of Jump-ReLU Layers -/

section JumpANNChain

/-- A nonempty chain of dimension-compatible affine layers with hidden jump vectors `jump`
mapping `ℝ^m` to `ℝ^n`. -/
inductive JumpANNChain : ℕ → ℕ → Type
  /-- A depth-1 network consisting of a single affine readout layer. -/
  | single {m n : ℕ} (layer : AffineLayer m n) : JumpANNChain m n
  /-- Prepending an affine layer `head : ℝ^m → ℝ^k` and jump vector `jump : Fin k → ℝ`
  before a tail chain `tail : JumpANNChain k n`. -/
  | cons {m k n : ℕ} (head : AffineLayer m k) (jump : Fin k → ℝ)
      (tail : JumpANNChain k n) : JumpANNChain m n

namespace JumpANNChain

/-- Number of affine transformations (depth / length `L ≥ 1`) in a `JumpANNChain`. -/
def length : {m n : ℕ} → JumpANNChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ _ tail => tail.length + 1

@[simp, grind =] lemma length_single {m n : ℕ} (L : AffineLayer m n) : (single L).length = 1 := rfl
@[simp, grind =] lemma length_cons {m k n : ℕ} (head : AffineLayer m k) (jump : Fin k → ℝ)
    (tail : JumpANNChain k n) : (cons head jump tail).length = tail.length + 1 := rfl

/-- Every `JumpANNChain` has length at least `1`. -/
lemma one_le_length {m n : ℕ} (c : JumpANNChain m n) : 1 ≤ c.length := by
  cases c with | single _ => exact le_rfl | cons _ _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Number of hidden layers `L - 1` of a `JumpANNChain`. -/
def hiddenLength {m n : ℕ} (c : JumpANNChain m n) : ℕ := c.length - 1
/-- Definitional unfolding of `JumpANNChain.hiddenLength`. -/
lemma hiddenLength_def {m n : ℕ} (c : JumpANNChain m n) : c.hiddenLength = c.length - 1 := rfl
@[simp, grind =] lemma hiddenLength_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).hiddenLength = 0 := rfl
@[simp, grind =] lemma hiddenLength_cons {m k n : ℕ} (head : AffineLayer m k) (jump : Fin k → ℝ)
    (tail : JumpANNChain k n) : (cons head jump tail).hiddenLength = tail.length := rfl

/-- Layer dimension tuple `[l₀, l₁, ..., l_L]` of a `JumpANNChain`. -/
def dims : {m n : ℕ} → JumpANNChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ _ tail => m :: tail.dims

@[simp, grind =] lemma dims_single {m n : ℕ} (L : AffineLayer m n) : (single L).dims = [m, n] := rfl
@[simp, grind =] lemma dims_cons {m k n : ℕ} (head : AffineLayer m k) (jump : Fin k → ℝ)
    (tail : JumpANNChain k n) : (cons head jump tail).dims = m :: tail.dims := rfl
@[simp, grind =] lemma length_dims {m n : ℕ} (c : JumpANNChain m n) :
    c.dims.length = c.length + 1 := by
  induction c with | single _ => rfl | cons _ _ _ ih => simp [ih]

/-- The dimension list `c.dims` is nonempty. -/
lemma dims_ne_nil {m n : ℕ} (c : JumpANNChain m n) : c.dims ≠ [] := by cases c <;> simp

/-- The final entry of `c.dims` is the output dimension `n`. -/
lemma getLast_dims {m n : ℕ} (c : JumpANNChain m n) : c.dims.getLast c.dims_ne_nil = n := by
  induction c with
  | single _ => rfl
  | cons _ _ tail ih => simp [dims_cons, List.getLast_cons tail.dims_ne_nil, ih]

/-- Dimension `l_k` at level `k` of a `JumpANNChain`, returning `0` when `k > c.length`. -/
def dimAt {m n : ℕ} (c : JumpANNChain m n) (k : ℕ) : ℕ := go k c
where
  /-- Recursive helper computing the dimension at level `k` of a jump-ReLU chain. -/
  go : ℕ → {m n : ℕ} → JumpANNChain m n → ℕ
    | 0, m, _, _ => m
    | k + 1, _, n, single _ => if k = 0 then n else 0
    | k + 1, _, _, cons _ _ tail => go k tail

/-- `c.dimAt k` agrees with `c.dims.getD k 0`. -/
lemma dimAt_eq_getD {m n : ℕ} (c : JumpANNChain m n) (k : ℕ) : c.dimAt k = c.dims.getD k 0 := by
  induction c generalizing k with
  | single _ => match k with | 0 => rfl | 1 => rfl | _ + 2 => rfl
  | cons _ _ tail ih => cases k with | zero => rfl | succ k' => exact ih k'

@[simp, grind =] lemma dimAt_zero {m n : ℕ} (c : JumpANNChain m n) : c.dimAt 0 = m := rfl
@[simp, grind =] lemma dimAt_single_one {m n : ℕ} (L : AffineLayer m n) :
    (single L).dimAt 1 = n := rfl
@[simp, grind =] lemma dimAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (jump : Fin k → ℝ)
    (tail : JumpANNChain k n) (i : ℕ) : (cons head jump tail).dimAt (i + 1) = tail.dimAt i := rfl
@[simp, grind =] lemma dimAt_length {m n : ℕ} (c : JumpANNChain m n) : c.dimAt c.length = n := by
  induction c with | single _ => rfl | cons _ _ _ ih => simpa using ih

/-- The dimension tuple `c.dims` is given by `List.ofFn` of `c.dimAt` on `Fin (c.length + 1)`. -/
theorem dims_eq_ofFn_dimAt {m n : ℕ} (c : JumpANNChain m n) :
    c.dims = List.ofFn (fun k : Fin (c.length + 1) ↦ c.dimAt k) := by
  induction c with
  | single _ => simp [List.ofFn_succ]
  | cons _ _ tail ih => rw [dims_cons, length_cons, List.ofFn_succ]; simp [ih]

/-- Total scalar parameter count (weights, biases, and hidden jump heights) of a `JumpANNChain`. -/
def paramCount : {m n : ℕ} → JumpANNChain m n → ℕ
  | _, _, single L => L.paramCount
  | _, _, @cons _ k _ head _ tail => head.paramCount + k + tail.paramCount

@[simp, grind =] lemma paramCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).paramCount = n * (m + 1) := rfl
@[simp, grind =] lemma paramCount_cons {m k n : ℕ} (head : AffineLayer m k) (jump : Fin k → ℝ)
    (tail : JumpANNChain k n) :
    (cons head jump tail).paramCount = k * (m + 1) + k + tail.paramCount := by
  dsimp only [paramCount]
  rw [AffineLayer.paramCount_eq]

/-- Parameter count expressed in terms of `c.dimAt`. -/
theorem paramCount_eq_sum_dimAt {m n : ℕ} (c : JumpANNChain m n) :
    c.paramCount =
      (∑ k ∈ Finset.range c.length, c.dimAt (k + 1) * (c.dimAt k + 1)) +
        ∑ k ∈ Finset.range c.hiddenLength, c.dimAt (k + 1) := by
  induction c with
  | single _ => simp
  | cons head jump tail ih =>
    have hpos : 1 ≤ tail.length := tail.one_le_length
    have hlen : (cons head jump tail).hiddenLength = tail.hiddenLength + 1 := by
      simp [hiddenLength_def]; omega
    rw [paramCount_cons, ih, length_cons, hlen, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [dimAt_cons_succ, dimAt_zero]; ring

/-- Predicate asserting that every layer dimension `l_k` in `c.dims` is strictly positive. -/
def HasPosDims {m n : ℕ} (c : JumpANNChain m n) : Prop := ∀ d ∈ c.dims, 0 < d
/-- Definitional unfolding of `JumpANNChain.HasPosDims`. -/
lemma hasPosDims_def {m n : ℕ} (c : JumpANNChain m n) : c.HasPosDims ↔ ∀ d ∈ c.dims, 0 < d :=
  Iff.rfl
@[simp, grind =] lemma hasPosDims_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := by simp [HasPosDims]
@[simp, grind =] lemma hasPosDims_cons {m k n : ℕ} (head : AffineLayer m k) (jump : Fin k → ℝ)
    (tail : JumpANNChain k n) : (cons head jump tail).HasPosDims ↔ 0 < m ∧ tail.HasPosDims := by
  simp [HasPosDims]

/-- A chain has positive dimensions iff `0 < c.dimAt k` for all `k ≤ c.length`. -/
theorem hasPosDims_iff {m n : ℕ} (c : JumpANNChain m n) :
    c.HasPosDims ↔ ∀ k ≤ c.length, 0 < c.dimAt k := by
  induction c with
  | single _ =>
    rw [hasPosDims_single]
    refine ⟨fun ⟨hm, hn⟩ k hk ↦ ?_, fun h ↦ ⟨h 0 (Nat.zero_le _), h 1 le_rfl⟩⟩
    simp only [length_single] at hk
    match k with | 0 => exact hm | 1 => exact hn | _ + 2 => omega
  | cons head jump tail ih =>
    rw [hasPosDims_cons, ih]
    refine ⟨fun ⟨hm, htail⟩ k hk ↦ ?_, fun h ↦ ⟨h 0 (Nat.zero_le _), fun k hk ↦ ?_⟩⟩
    · cases k with | zero => exact hm | succ k' => exact htail k' (by simp at hk; omega)
    · exact h (k + 1) (by simp; omega)

/-- Input dimension is strictly positive whenever `c.HasPosDims`. -/
lemma inDim_pos_of_hasPosDims {m n : ℕ} {c : JumpANNChain m n} (h : c.HasPosDims) : 0 < m :=
  (c.hasPosDims_iff.mp h) 0 (Nat.zero_le _)

/-- Output dimension is strictly positive whenever `c.HasPosDims`. -/
lemma outDim_pos_of_hasPosDims {m n : ℕ} {c : JumpANNChain m n} (h : c.HasPosDims) : 0 < n := by
  simpa using (c.hasPosDims_iff.mp h) c.length le_rfl

/-- Transport a `JumpANNChain` along endpoint dimension equalities. -/
def cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : JumpANNChain m n) :
    JumpANNChain m' n' := hm ▸ hn ▸ c

@[simp, grind =] lemma cast_rfl {m n : ℕ} (c : JumpANNChain m n) : c.cast rfl rfl = c := rfl
@[simp, grind =] lemma length_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : JumpANNChain m n) : (c.cast hm hn).length = c.length := by subst hm; subst hn; rfl
@[simp, grind =] lemma hasPosDims_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : JumpANNChain m n) : (c.cast hm hn).HasPosDims ↔ c.HasPosDims := by
  subst hm; subst hn; rfl

/-- Realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `JumpANNChain`. -/
noncomputable def realize {m n : ℕ} : JumpANNChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | single L, x => L.eval x
  | cons head jump tail, x => tail.realize (multidimReluJump jump (head.eval x))

@[simp, grind =] lemma realize_single {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    (single L).realize x = L.eval x := rfl
@[simp, grind =] lemma realize_cons {m k n : ℕ} (head : AffineLayer m k) (jump : Fin k → ℝ)
    (tail : JumpANNChain k n) (x : Fin m → ℝ) :
    (cons head jump tail).realize x = tail.realize (multidimReluJump jump (head.eval x)) := rfl
@[simp, grind =] lemma realize_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : JumpANNChain m n) (x : Fin m' → ℝ) :
    (c.cast hm hn).realize x = castVec hn.symm (c.realize (castVec hm x)) := by
  subst hm; subst hn; rfl

/-- Embed an `ANNChain` into `JumpANNChain` by setting all hidden jump vectors to `0`. -/
def ofANNChain : {m n : ℕ} → ANNChain m n → JumpANNChain m n
  | _, _, ANNChain.single L => single L
  | _, _, ANNChain.cons head tail => cons head 0 (ofANNChain tail)

@[simp, grind =] lemma ofANNChain_single {m n : ℕ} (L : AffineLayer m n) :
    ofANNChain (ANNChain.single L) = single L := rfl
@[simp, grind =] lemma ofANNChain_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    ofANNChain (ANNChain.cons head tail) = cons head 0 (ofANNChain tail) := rfl
@[simp, grind =] lemma length_ofANNChain {m n : ℕ} (c : ANNChain m n) :
    (ofANNChain c).length = c.length := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ih]
@[simp, grind =] lemma dims_ofANNChain {m n : ℕ} (c : ANNChain m n) :
    (ofANNChain c).dims = c.dims := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ih]
@[simp, grind =] lemma dimAt_ofANNChain {m n : ℕ} (c : ANNChain m n) (k : ℕ) :
    (ofANNChain c).dimAt k = c.dimAt k := by
  rw [dimAt_eq_getD, ANNChain.dimAt_eq_getD, dims_ofANNChain]
@[simp, grind =] lemma hasPosDims_ofANNChain {m n : ℕ} (c : ANNChain m n) :
    (ofANNChain c).HasPosDims ↔ c.HasPosDims := by
  rw [hasPosDims_def, ANNChain.hasPosDims_def, dims_ofANNChain]
@[simp, grind =] lemma realize_ofANNChain {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ) :
    (ofANNChain c).realize x = c.realize relu x := by
  induction c with | single _ => simp | cons _ _ ih => simp [ih]

/-- Merge a preceding affine layer `L₂` into the first layer of `c₁`. -/
def prependComp : {m k n : ℕ} → JumpANNChain k n → AffineLayer m k → JumpANNChain m n
  | _, _, _, single L₁, L₂ => single (L₁.comp L₂)
  | _, _, _, cons head₁ jump₁ tail₁, L₂ => cons (head₁.comp L₂) jump₁ tail₁

@[simp, grind =] lemma prependComp_single {m k n : ℕ} (L₁ : AffineLayer k n)
    (L₂ : AffineLayer m k) : (single L₁).prependComp L₂ = single (L₁.comp L₂) := rfl
@[simp, grind =] lemma prependComp_cons {m k r n : ℕ} (head₁ : AffineLayer k r)
    (jump₁ : Fin r → ℝ) (tail₁ : JumpANNChain r n) (L₂ : AffineLayer m k) :
    (cons head₁ jump₁ tail₁).prependComp L₂ = cons (head₁.comp L₂) jump₁ tail₁ := rfl
@[simp, grind =] lemma length_prependComp {m k n : ℕ} (c₁ : JumpANNChain k n)
    (L₂ : AffineLayer m k) : (c₁.prependComp L₂).length = c₁.length := by cases c₁ <;> rfl
@[simp, grind =] lemma dims_prependComp {m k n : ℕ} (c₁ : JumpANNChain k n)
    (L₂ : AffineLayer m k) : (c₁.prependComp L₂).dims = m :: c₁.dims.tail := by cases c₁ <;> rfl
@[simp, grind =] lemma dimAt_prependComp_succ {m k n : ℕ} (c₁ : JumpANNChain k n)
    (L₂ : AffineLayer m k) (i : ℕ) :
    (c₁.prependComp L₂).dimAt (i + 1) = c₁.dimAt (i + 1) := by cases c₁ <;> rfl
@[simp, grind =] theorem realize_prependComp {m k n : ℕ} (c₁ : JumpANNChain k n)
    (L₂ : AffineLayer m k) (x : Fin m → ℝ) :
    (c₁.prependComp L₂).realize x = c₁.realize (L₂.eval x) := by cases c₁ <;> simp

private lemma hasPosDims_prependComp {m k n : ℕ} {c₁ : JumpANNChain k n} {L₂ : AffineLayer m k}
    (hm : 0 < m) (hc₁ : c₁.HasPosDims) : (c₁.prependComp L₂).HasPosDims := by
  cases c₁ with
  | single _ => rw [hasPosDims_single] at hc₁; simp [hm, hc₁.2]
  | cons _ _ _ => rw [hasPosDims_cons] at hc₁; simp [hm, hc₁.2]

/-- Serial composition `c₁.comp c₂` merging the last affine layer of `c₂` with the first of
`c₁` without altering any jump vector. -/
def comp {m k n : ℕ} (c₁ : JumpANNChain k n) : JumpANNChain m k → JumpANNChain m n
  | single L₂ => c₁.prependComp L₂
  | cons head₂ jump₂ tail₂ => cons head₂ jump₂ (c₁.comp tail₂)

@[simp, grind =] lemma comp_single {m k n : ℕ} (c₁ : JumpANNChain k n) (L₂ : AffineLayer m k) :
    c₁.comp (single L₂) = c₁.prependComp L₂ := rfl
@[simp, grind =] lemma comp_cons {m r k n : ℕ} (c₁ : JumpANNChain k n) (head₂ : AffineLayer m r)
    (jump₂ : Fin r → ℝ) (tail₂ : JumpANNChain r k) :
    c₁.comp (cons head₂ jump₂ tail₂) = cons head₂ jump₂ (c₁.comp tail₂) := rfl
@[simp, grind =] theorem length_comp {m k n : ℕ} (c₁ : JumpANNChain k n)
    (c₂ : JumpANNChain m k) : (c₁.comp c₂).length = c₁.length + c₂.length - 1 := by
  induction c₂ with
  | single _ => simp
  | cons _ _ tail₂ ih =>
    have h₁ := c₁.one_le_length; have h₂ := tail₂.one_le_length
    simp only [comp_cons, length_cons, ih]; omega
@[simp, grind =] theorem dims_comp {m k n : ℕ} (c₁ : JumpANNChain k n) (c₂ : JumpANNChain m k) :
    (c₁.comp c₂).dims = c₂.dims.dropLast ++ c₁.dims.tail := by
  induction c₂ with
  | single _ => simp
  | cons _ _ tail₂ ih => simp [dims_cons, List.dropLast_cons_of_ne_nil tail₂.dims_ne_nil, ih]

/-- Level-`i` dimension of a serial composition `c₁.comp c₂`. -/
theorem dimAt_comp {m k n : ℕ} (c₁ : JumpANNChain k n) (c₂ : JumpANNChain m k) (i : ℕ) :
    (c₁.comp c₂).dimAt i =
      if i < c₂.length then c₂.dimAt i else c₁.dimAt (i + 1 - c₂.length) := by
  induction c₂ generalizing i with
  | single _ => cases i <;> simp
  | cons _ _ tail₂ ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [comp_cons, dimAt_cons_succ, length_cons, ih]
      by_cases h : i' < tail₂.length
      · simp [h]
      · simp only [h, ↓reduceIte, Nat.add_lt_add_iff_right]; congr 1; omega

/-- Serial composition preserves strictly positive layer dimensions. -/
theorem hasPosDims_comp {m k n : ℕ} {c₁ : JumpANNChain k n} {c₂ : JumpANNChain m k}
    (h₁ : c₁.HasPosDims) (h₂ : c₂.HasPosDims) : (c₁.comp c₂).HasPosDims := by
  induction c₂ with
  | single _ => rw [hasPosDims_single] at h₂; exact hasPosDims_prependComp h₂.1 h₁
  | cons _ _ _ ih => rw [hasPosDims_cons] at h₂; simp [h₂.1, ih h₁ h₂.2]

@[simp, grind =] theorem realize_comp {m k n : ℕ} (c₁ : JumpANNChain k n) (c₂ : JumpANNChain m k)
    (x : Fin m → ℝ) : (c₁.comp c₂).realize x = c₁.realize (c₂.realize x) := by
  induction c₂ with | single _ => simp | cons _ _ _ ih => simp [ih]

/-- Serial composition of `JumpANNChain`s is associative. -/
theorem comp_assoc {l m k n : ℕ} (c₁ : JumpANNChain k n) (c₂ : JumpANNChain m k)
    (c₃ : JumpANNChain l m) : (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₃ with
  | single _ => cases c₂ with
    | single _ => cases c₁ <;> simp [AffineLayer.comp_assoc]
    | cons _ _ _ => rfl
  | cons _ _ _ ih => simp [ih]

/-- Binary synchronous parallelization of equal-length `JumpANNChain`s. -/
def parallel₂ : {m₁ n₁ m₂ n₂ : ℕ} → (c₁ : JumpANNChain m₁ n₁) → (c₂ : JumpANNChain m₂ n₂) →
    c₁.length = c₂.length → JumpANNChain (m₁ + m₂) (n₁ + n₂)
  | _, _, _, _, single L₁, single L₂, _ => single (L₁.parallel₂ L₂)
  | _, _, _, _, cons h₁ j₁ t₁, cons h₂ j₂ t₂, hlen =>
    cons (h₁.parallel₂ h₂) (Fin.append j₁ j₂) (t₁.parallel₂ t₂ (Nat.succ.inj hlen))
  | _, _, _, _, single _, cons _ _ t₂, hlen =>
    False.elim (by have := t₂.one_le_length; simp at hlen; omega)
  | _, _, _, _, cons _ _ t₁, single _, hlen =>
    False.elim (by have := t₁.one_le_length; simp at hlen; omega)

@[simp, grind =] lemma length_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : JumpANNChain m₁ n₁)
    (c₂ : JumpANNChain m₂ n₂) (h : c₁.length = c₂.length) :
    (c₁.parallel₂ c₂ h).length = c₁.length := by
  induction c₁ generalizing m₂ n₂ with
  | single _ =>
    cases c₂ with
    | single _ => rfl
    | cons _ _ t₂ => have := t₂.one_le_length; simp at h; omega
  | cons _ _ _ ih =>
    cases c₂ with
    | single _ => rename_i t₁ _; have := t₁.one_le_length; simp at h; omega
    | cons _ _ t₂ => simp [parallel₂, ih t₂ (Nat.succ.inj h)]

@[simp, grind =] lemma dimAt_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : JumpANNChain m₁ n₁)
    (c₂ : JumpANNChain m₂ n₂) (h : c₁.length = c₂.length) (k : ℕ) :
    (c₁.parallel₂ c₂ h).dimAt k = c₁.dimAt k + c₂.dimAt k := by
  induction c₁ generalizing m₂ n₂ k with
  | single _ =>
    cases c₂ with
    | single _ => match k with | 0 => rfl | 1 => rfl | _ + 2 => rfl
    | cons _ _ t₂ => have := t₂.one_le_length; simp at h; omega
  | cons _ _ _ ih =>
    cases c₂ with
    | single _ => rename_i t₁ _; have := t₁.one_le_length; simp at h; omega
    | cons _ _ t₂ => cases k with | zero => rfl | succ k' => exact ih t₂ (Nat.succ.inj h) k'

@[simp, grind =] theorem realize_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : JumpANNChain m₁ n₁)
    (c₂ : JumpANNChain m₂ n₂) (h : c₁.length = c₂.length) (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (c₁.parallel₂ c₂ h).realize (Fin.append x₁ x₂) =
      Fin.append (c₁.realize x₁) (c₂.realize x₂) := by
  induction c₁ generalizing m₂ n₂ with
  | single _ =>
    cases c₂ with
    | single _ => simp [parallel₂]
    | cons _ _ t₂ => have := t₂.one_le_length; simp at h; omega
  | cons _ _ _ ih =>
    cases c₂ with
    | single _ => rename_i t₁ _; have := t₁.one_le_length; simp at h; omega
    | cons _ _ t₂ => simp [parallel₂, ih t₂ (Nat.succ.inj h)]

end JumpANNChain

end JumpANNChain

/-! ### Matrix Building Blocks for Replication, Sum, and Difference -/

section MatrixHelpers

/-- Vertical block matrix `[A; B]` stacking `A` over `B`. -/
def stackTwoMatrix {m n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin m) ℝ)
    (B : Matrix (Fin n₂) (Fin m) ℝ) : Matrix (Fin (n₁ + n₂)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i

private lemma mulVec_stackTwoMatrix {m n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin m) ℝ)
    (B : Matrix (Fin n₂) (Fin m) ℝ) (x : Fin m → ℝ) :
    (stackTwoMatrix A B).mulVec x = Fin.append (A.mulVec x) (B.mulVec x) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, stackTwoMatrix]

/-- Horizontal block matrix `[A, B]` concatenating `A` and `B`. -/
def concatTwoMatrix {n m₁ m₂ : ℕ} (A : Matrix (Fin n) (Fin m₁) ℝ)
    (B : Matrix (Fin n) (Fin m₂) ℝ) : Matrix (Fin n) (Fin (m₁ + m₂)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) j

private lemma mulVec_concatTwoMatrix {n m₁ m₂ : ℕ} (A : Matrix (Fin n) (Fin m₁) ℝ)
    (B : Matrix (Fin n) (Fin m₂) ℝ) (u : Fin m₁ → ℝ) (v : Fin m₂ → ℝ) :
    (concatTwoMatrix A B).mulVec (Fin.append u v) = A.mulVec u + B.mulVec v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, concatTwoMatrix]

/-- Vertical replication matrix `[I_d; I_d]` mapping `x ↦ Fin.append x x`. -/
def dupMatrix (d : ℕ) : Matrix (Fin (d + d)) (Fin d) ℝ :=
  stackTwoMatrix (1 : Matrix (Fin d) (Fin d) ℝ) 1

private lemma mulVec_dupMatrix (d : ℕ) (x : Fin d → ℝ) :
    (dupMatrix d).mulVec x = Fin.append x x := by
  simp [dupMatrix, mulVec_stackTwoMatrix]

/-- Horizontal difference matrix `[I_d, -I_d]` mapping `Fin.append u v ↦ u - v`. -/
def subTwoMatrix (d : ℕ) : Matrix (Fin d) (Fin (d + d)) ℝ :=
  concatTwoMatrix (1 : Matrix (Fin d) (Fin d) ℝ) (-1)

private lemma mulVec_subTwoMatrix (d : ℕ) (u v : Fin d → ℝ) :
    (subTwoMatrix d).mulVec (Fin.append u v) = u - v := by
  simp [subTwoMatrix, mulVec_concatTwoMatrix, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Horizontal summation matrix `[I_d, I_d]` mapping `Fin.append u v ↦ u + v`. -/
def sumTwoMatrix (d : ℕ) : Matrix (Fin d) (Fin (d + d)) ℝ :=
  concatTwoMatrix (1 : Matrix (Fin d) (Fin d) ℝ) 1

private lemma mulVec_sumTwoMatrix (d : ℕ) (u v : Fin d → ℝ) :
    (sumTwoMatrix d).mulVec (Fin.append u v) = u + v := by
  simp [sumTwoMatrix, mulVec_concatTwoMatrix]

private lemma castVec_append_dup {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n + n) (hm : m₁ = n)
    (hn : m₂ = n) (x : Fin n → ℝ) :
    castVec h (Fin.append x x) = Fin.append (castVec hm x) (castVec hn x) := by
  subst hm; subst hn; rfl

private lemma castVec_append_sum {m₁ m₂ n : ℕ} (h : n + n = m₁ + m₂) (hm : n = m₁)
    (hn : n = m₂) (u : Fin m₁ → ℝ) (v : Fin m₂ → ℝ) :
    castVec h (Fin.append u v) = Fin.append (castVec hm u) (castVec hn v) := by
  subst hm; subst hn; rfl

end MatrixHelpers

/-! ### Bundled Jump-ReLU Neural Networks -/

section JumpANN

/-- A feedforward jump-ReLU (`ReLU_J`) artificial neural network bundling its input dimension
`inDim`, output dimension `outDim`, and nonempty jump-ReLU chain `chain`. -/
@[ext]
structure JumpANN where
  /-- Input dimension `l₀`. -/
  inDim : ℕ
  /-- Output dimension `l_L`. -/
  outDim : ℕ
  /-- Sequence of affine layers and hidden jump vectors mapping `ℝ^inDim` to `ℝ^outDim`. -/
  chain : JumpANNChain inDim outDim

namespace JumpANN

/-- Construct a single-layer `JumpANN` from an `AffineLayer m n`. -/
def single {m n : ℕ} (L : AffineLayer m n) : JumpANN := ⟨m, n, JumpANNChain.single L⟩
@[simp, grind =] lemma inDim_single {m n : ℕ} (L : AffineLayer m n) : (single L).inDim = m := rfl
@[simp, grind =] lemma outDim_single {m n : ℕ} (L : AffineLayer m n) : (single L).outDim = n := rfl
@[simp, grind =] lemma chain_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).chain = JumpANNChain.single L := rfl

/-- Number of affine transformations (depth / length `L ≥ 1`) of a `JumpANN`. -/
def length (Φ : JumpANN) : ℕ := Φ.chain.length
@[simp, grind =] lemma length_mk (m n : ℕ) (c : JumpANNChain m n) :
    (JumpANN.mk m n c).length = c.length := rfl
@[simp, grind =] lemma length_single {m n : ℕ} (L : AffineLayer m n) : (single L).length = 1 := rfl
/-- Every `JumpANN` has at least one affine layer (`1 ≤ Φ.length`). -/
theorem one_le_length (Φ : JumpANN) : 1 ≤ Φ.length := Φ.chain.one_le_length

/-- Number of hidden layers `Φ.length - 1` of a `JumpANN`. -/
def hiddenLength (Φ : JumpANN) : ℕ := Φ.chain.hiddenLength
/-- Definitional unfolding of `JumpANN.hiddenLength`. -/
lemma hiddenLength_def (Φ : JumpANN) : Φ.hiddenLength = Φ.length - 1 := rfl
@[simp, grind =] lemma hiddenLength_mk (m n : ℕ) (c : JumpANNChain m n) :
    (JumpANN.mk m n c).hiddenLength = c.hiddenLength := rfl
@[simp, grind =] lemma hiddenLength_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).hiddenLength = 0 := rfl

/-- Dimension tuple `[l₀, l₁, ..., l_L]` of a `JumpANN`. -/
def dims (Φ : JumpANN) : List ℕ := Φ.chain.dims
@[simp, grind =] lemma dims_mk (m n : ℕ) (c : JumpANNChain m n) :
    (JumpANN.mk m n c).dims = c.dims := rfl
@[simp, grind =] lemma dims_single {m n : ℕ} (L : AffineLayer m n) : (single L).dims = [m, n] := rfl
@[simp, grind =] lemma length_dims (Φ : JumpANN) : Φ.dims.length = Φ.length + 1 :=
  Φ.chain.length_dims
/-- The dimension list `Φ.dims` is nonempty. -/
lemma dims_ne_nil (Φ : JumpANN) : Φ.dims ≠ [] := Φ.chain.dims_ne_nil

/-- Dimension `l_k` at level `k` of a `JumpANN`, returning `0` when `k > Φ.length`. -/
def dimAt (Φ : JumpANN) (k : ℕ) : ℕ := Φ.chain.dimAt k
/-- `Φ.dimAt k` equals `Φ.dims.getD k 0`. -/
lemma dimAt_def (Φ : JumpANN) (k : ℕ) : Φ.dimAt k = Φ.dims.getD k 0 := Φ.chain.dimAt_eq_getD k
@[simp, grind =] lemma dimAt_mk (m n : ℕ) (c : JumpANNChain m n) (k : ℕ) :
    (JumpANN.mk m n c).dimAt k = c.dimAt k := rfl
@[simp, grind =] lemma dimAt_zero (Φ : JumpANN) : Φ.dimAt 0 = Φ.inDim := Φ.chain.dimAt_zero
@[simp, grind =] lemma dimAt_length (Φ : JumpANN) : Φ.dimAt Φ.length = Φ.outDim :=
  Φ.chain.dimAt_length
/-- The dimension tuple `Φ.dims` equals `List.ofFn (fun k : Fin (Φ.length + 1) ↦ Φ.dimAt k)`. -/
theorem dims_eq_ofFn_dimAt (Φ : JumpANN) :
    Φ.dims = List.ofFn (fun k : Fin (Φ.length + 1) ↦ Φ.dimAt k) :=
  Φ.chain.dims_eq_ofFn_dimAt

/-- Total scalar parameter count (weights, biases, and hidden jump heights) of a `JumpANN`. -/
def paramCount (Φ : JumpANN) : ℕ := Φ.chain.paramCount
@[simp, grind =] lemma paramCount_mk (m n : ℕ) (c : JumpANNChain m n) :
    (JumpANN.mk m n c).paramCount = c.paramCount := rfl
@[simp, grind =] lemma paramCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).paramCount = n * (m + 1) := rfl
/-- Parameter count expressed in terms of `Φ.dimAt`. -/
theorem paramCount_eq_sum_dimAt (Φ : JumpANN) :
    Φ.paramCount =
      (∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1)) +
        ∑ k ∈ Finset.range Φ.hiddenLength, Φ.dimAt (k + 1) :=
  Φ.chain.paramCount_eq_sum_dimAt

/-- Predicate asserting that every layer dimension in `Φ.dims` is strictly positive. -/
def HasPosDims (Φ : JumpANN) : Prop := Φ.chain.HasPosDims
/-- Definitional unfolding of `JumpANN.HasPosDims`. -/
lemma hasPosDims_def (Φ : JumpANN) : Φ.HasPosDims ↔ ∀ d ∈ Φ.dims, 0 < d := Iff.rfl
@[simp, grind =] lemma hasPosDims_mk (m n : ℕ) (c : JumpANNChain m n) :
    (JumpANN.mk m n c).HasPosDims ↔ c.HasPosDims := Iff.rfl
@[simp, grind =] lemma hasPosDims_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := JumpANNChain.hasPosDims_single L
/-- A `JumpANN` has positive dimensions iff `0 < Φ.dimAt k` for all `k ≤ Φ.length`. -/
theorem hasPosDims_iff (Φ : JumpANN) : Φ.HasPosDims ↔ ∀ k ≤ Φ.length, 0 < Φ.dimAt k :=
  Φ.chain.hasPosDims_iff
/-- Input dimension is strictly positive whenever `Φ.HasPosDims`. -/
lemma inDim_pos_of_hasPosDims {Φ : JumpANN} (h : Φ.HasPosDims) : 0 < Φ.inDim :=
  Φ.chain.inDim_pos_of_hasPosDims h
/-- Output dimension is strictly positive whenever `Φ.HasPosDims`. -/
lemma outDim_pos_of_hasPosDims {Φ : JumpANN} (h : Φ.HasPosDims) : 0 < Φ.outDim :=
  Φ.chain.outDim_pos_of_hasPosDims h

/-- Equal dimension tuples imply equal layer counts. -/
theorem length_eq_of_dims_eq {Φ₁ Φ₂ : JumpANN} (h : Φ₁.dims = Φ₂.dims) :
    Φ₁.length = Φ₂.length := by
  have hlen := congrArg List.length h
  rw [length_dims, length_dims] at hlen; exact Nat.succ.inj hlen

/-- Equal dimension tuples imply equal level-`k` dimensions for all `k`. -/
theorem dimAt_eq_of_dims_eq {Φ₁ Φ₂ : JumpANN} (h : Φ₁.dims = Φ₂.dims) (k : ℕ) :
    Φ₁.dimAt k = Φ₂.dimAt k := by rw [dimAt_def, dimAt_def, h]

/-- Equal dimension tuples imply equal parameter counts. -/
theorem paramCount_eq_of_dims_eq {Φ₁ Φ₂ : JumpANN} (h : Φ₁.dims = Φ₂.dims) :
    Φ₁.paramCount = Φ₂.paramCount := by
  have hlen := length_eq_of_dims_eq h
  have hhid : Φ₁.hiddenLength = Φ₂.hiddenLength := by rw [hiddenLength_def, hiddenLength_def, hlen]
  rw [paramCount_eq_sum_dimAt, paramCount_eq_sum_dimAt, hlen, hhid]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dimAt_eq_of_dims_eq h (k + 1), dimAt_eq_of_dims_eq h k]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [dimAt_eq_of_dims_eq h (k + 1)]

/-- Realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` of a `JumpANN`. -/
noncomputable def realize (Φ : JumpANN) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  Φ.chain.realize x
@[simp, grind =] lemma realize_mk (m n : ℕ) (c : JumpANNChain m n) (x : Fin m → ℝ) :
    (JumpANN.mk m n c).realize x = c.realize x := rfl
@[simp, grind =] lemma realize_single {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    (single L).realize x = L.eval x := rfl

/-- Dimension-transported realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `JumpANN`. -/
noncomputable def realizeAt (Φ : JumpANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) : Fin n → ℝ :=
  castVec hout.symm (Φ.realize (castVec hin x))
/-- Definitional unfolding of `JumpANN.realizeAt`. -/
lemma realizeAt_def (Φ : JumpANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    Φ.realizeAt hin hout x = castVec hout.symm (Φ.realize (castVec hin x)) := rfl
@[simp, grind =] lemma realizeAt_rfl (Φ : JumpANN) (x : Fin Φ.inDim → ℝ) :
    Φ.realizeAt rfl rfl x = Φ.realize x := rfl
@[simp, grind =] lemma realizeAt_apply (Φ : JumpANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) (i : Fin n) :
    Φ.realizeAt hin hout x i = Φ.realize (castVec hin x) (i.cast hout.symm) := rfl

/-- Vector realization on `EuclideanSpace ℝ (Fin d)` of a `JumpANN`. -/
noncomputable def realizeEuclidVec (Φ : JumpANN) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Φ.realizeAt hin hout x.ofLp)
/-- Definitional unfolding of `JumpANN.realizeEuclidVec`. -/
lemma realizeEuclidVec_def (Φ : JumpANN) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidVec hin hout x = WithLp.toLp 2 (Φ.realizeAt hin hout x.ofLp) := rfl
@[simp, grind =] lemma ofLp_realizeEuclidVec (Φ : JumpANN) {d : ℕ} (hin : Φ.inDim = d)
    (hout : Φ.outDim = d) (x : EuclideanSpace ℝ (Fin d)) :
    (Φ.realizeEuclidVec hin hout x).ofLp = Φ.realizeAt hin hout x.ofLp := rfl

/-- Scalar realization `EuclideanSpace ℝ (Fin d) → ℝ` of a `JumpANN`. -/
noncomputable def realizeEuclidScalar (Φ : JumpANN) {d : ℕ} (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Φ.realizeAt hin hout x.ofLp 0
/-- Definitional unfolding of `JumpANN.realizeEuclidScalar`. -/
lemma realizeEuclidScalar_def (Φ : JumpANN) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidScalar hin hout x = Φ.realizeAt hin hout x.ofLp 0 := rfl
@[simp, grind =] lemma realizeEuclidScalar_apply (Φ : JumpANN) {d : ℕ} (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidScalar hin hout x = Φ.realizeAt hin hout x.ofLp 0 := rfl

/-! ### Canonical Embedding of Standard ANNs -/

/-- Canonical embedding of an `ANN` into `JumpANN` setting all hidden jump vectors to `0`. -/
def ofANN (Φ : ANN) : JumpANN := ⟨Φ.inDim, Φ.outDim, JumpANNChain.ofANNChain Φ.chain⟩
/-- Definitional unfolding of `JumpANN.ofANN`. -/
lemma ofANN_def (Φ : ANN) :
    ofANN Φ = ⟨Φ.inDim, Φ.outDim, JumpANNChain.ofANNChain Φ.chain⟩ := rfl
@[simp, grind =] lemma inDim_ofANN (Φ : ANN) : (ofANN Φ).inDim = Φ.inDim := rfl
@[simp, grind =] lemma outDim_ofANN (Φ : ANN) : (ofANN Φ).outDim = Φ.outDim := rfl
@[simp, grind =] lemma length_ofANN (Φ : ANN) : (ofANN Φ).length = Φ.length := by
  rcases Φ with ⟨m, n, c⟩; exact JumpANNChain.length_ofANNChain c
@[simp, grind =] lemma hiddenLength_ofANN (Φ : ANN) : (ofANN Φ).hiddenLength = Φ.hiddenLength := by
  simp only [hiddenLength_def, ANN.hiddenLength_def, length_ofANN]
@[simp, grind =] lemma dims_ofANN (Φ : ANN) : (ofANN Φ).dims = Φ.dims := by
  rcases Φ with ⟨m, n, c⟩; exact JumpANNChain.dims_ofANNChain c
@[simp, grind =] lemma dimAt_ofANN (Φ : ANN) (k : ℕ) : (ofANN Φ).dimAt k = Φ.dimAt k := by
  rcases Φ with ⟨m, n, c⟩; exact JumpANNChain.dimAt_ofANNChain c k
@[simp, grind =] lemma hasPosDims_ofANN (Φ : ANN) : (ofANN Φ).HasPosDims ↔ Φ.HasPosDims := by
  rcases Φ with ⟨m, n, c⟩; exact JumpANNChain.hasPosDims_ofANNChain c
@[simp, grind =] theorem realize_ofANN (Φ : ANN) (x : Fin Φ.inDim → ℝ) :
    (ofANN Φ).realize x = Φ.realize relu x := by
  rcases Φ with ⟨m, n, c⟩; exact JumpANNChain.realize_ofANNChain c x
@[simp, grind =] theorem realizeAt_ofANN (Φ : ANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    (ofANN Φ).realizeAt hin hout x = Φ.realizeAt relu hin hout x :=
  (congrArg (castVec hout.symm) (realize_ofANN Φ (castVec hin x))).trans
    (ANN.realizeAt_def Φ relu hin hout x).symm
@[simp, grind =] theorem realizeEuclidVec_ofANN (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (x : EuclideanSpace ℝ (Fin d)) :
    (ofANN Φ).realizeEuclidVec hin hout x = Φ.realizeEuclidVec relu hin hout x :=
  (congrArg (WithLp.toLp 2) (realizeAt_ofANN Φ hin hout x.ofLp)).trans
    (ANN.realizeEuclidVec_def Φ relu hin hout x).symm
@[simp, grind =] theorem realizeEuclidScalar_ofANN (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    (ofANN Φ).realizeEuclidScalar hin hout x = Φ.realizeEuclidScalar relu hin hout x :=
  (congrFun (realizeAt_ofANN Φ hin hout x.ofLp) 0).trans
    (ANN.realizeEuclidScalar_def Φ relu hin hout x).symm

/-! ### Serial Composition and Single-Layer Constructors -/

/-- Serial composition `Φ₁.comp Φ₂ h` of compatible jump-ReLU networks (`Φ₁.inDim = Φ₂.outDim`). -/
def comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim) : JumpANN :=
  ⟨Φ₂.inDim, Φ₁.outDim, (Φ₁.chain.cast h rfl).comp Φ₂.chain⟩

@[simp, grind =] lemma inDim_comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).inDim = Φ₂.inDim := rfl
@[simp, grind =] lemma outDim_comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).outDim = Φ₁.outDim := rfl
@[simp, grind =] theorem length_comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).length = Φ₁.length + Φ₂.length - 1 := by
  rcases Φ₁ with ⟨_, _, c₁⟩; rcases Φ₂ with ⟨_, _, c₂⟩; cases h
  exact JumpANNChain.length_comp c₁ c₂
@[simp, grind =] theorem hiddenLength_comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).hiddenLength = Φ₁.hiddenLength + Φ₂.hiddenLength := by
  have h₁ := Φ₁.one_le_length; have h₂ := Φ₂.one_le_length
  simp only [hiddenLength_def, length_comp]; omega
@[simp, grind =] theorem dims_comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).dims = Φ₂.dims.dropLast ++ Φ₁.dims.tail := by
  rcases Φ₁ with ⟨_, _, c₁⟩; rcases Φ₂ with ⟨_, _, c₂⟩; cases h
  exact JumpANNChain.dims_comp c₁ c₂
/-- Level-`k` dimension of a serial composition `Φ₁.comp Φ₂ h`. -/
theorem dimAt_comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim) (k : ℕ) :
    (Φ₁.comp Φ₂ h).dimAt k =
      if k < Φ₂.length then Φ₂.dimAt k else Φ₁.dimAt (k + 1 - Φ₂.length) := by
  rcases Φ₁ with ⟨_, _, c₁⟩; rcases Φ₂ with ⟨_, _, c₂⟩; cases h
  exact JumpANNChain.dimAt_comp c₁ c₂ k
/-- Serial composition preserves strictly positive layer dimensions. -/
theorem hasPosDims_comp {Φ₁ Φ₂ : JumpANN} (h : Φ₁.inDim = Φ₂.outDim)
    (h₁ : Φ₁.HasPosDims) (h₂ : Φ₂.HasPosDims) : (Φ₁.comp Φ₂ h).HasPosDims := by
  rcases Φ₁ with ⟨_, _, c₁⟩; rcases Φ₂ with ⟨_, _, c₂⟩; cases h
  exact JumpANNChain.hasPosDims_comp h₁ h₂
@[simp, grind =] theorem realize_comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim)
    (x : Fin Φ₂.inDim → ℝ) :
    (Φ₁.comp Φ₂ h).realize x = Φ₁.realize (castVec h (Φ₂.realize x)) := by
  rcases Φ₁ with ⟨_, _, c₁⟩; rcases Φ₂ with ⟨_, _, c₂⟩; cases h
  exact JumpANNChain.realize_comp c₁ c₂ x
/-- Dimension-transported realization functoriality for serial composition of `JumpANN`s. -/
theorem realizeAt_comp (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.outDim)
    {d₀ d₁ d₂ : ℕ} (hin₂ : Φ₂.inDim = d₀) (hout₂ : Φ₂.outDim = d₁)
    (hin₁ : Φ₁.inDim = d₁) (hout₁ : Φ₁.outDim = d₂) (x : Fin d₀ → ℝ) :
    (Φ₁.comp Φ₂ h).realizeAt hin₂ hout₁ x =
      Φ₁.realizeAt hin₁ hout₁ (Φ₂.realizeAt hin₂ hout₂ x) :=
  congrArg (castVec hout₁.symm) (realize_comp Φ₁ Φ₂ h (castVec hin₂ x))
/-- Serial composition of `JumpANN`s is associative. -/
theorem comp_assoc (Φ₁ Φ₂ Φ₃ : JumpANN)
    (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) :
    (Φ₁.comp Φ₂ h₁₂).comp Φ₃ h₂₃ = Φ₁.comp (Φ₂.comp Φ₃ h₂₃) h₁₂ := by
  rcases Φ₁ with ⟨_, n₁, c₁⟩; rcases Φ₂ with ⟨_, _, c₂⟩; rcases Φ₃ with ⟨m₃, _, c₃⟩
  cases h₁₂; cases h₂₃
  exact congrArg (JumpANN.mk m₃ n₁) (JumpANNChain.comp_assoc c₁ c₂ c₃)

/-- Single-layer affine `JumpANN` `x ↦ W *ᵥ x + B` from `ℝ^n` to `ℝ^m`. -/
def affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) : JumpANN := single ⟨W, B⟩
/-- Definitional unfolding of `JumpANN.affineANN`. -/
lemma affineANN_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    affineANN W B = single ⟨W, B⟩ := rfl
@[simp, grind =] lemma inDim_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).inDim = n := rfl
@[simp, grind =] lemma outDim_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).outDim = m := rfl
@[simp, grind =] lemma length_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).length = 1 := rfl
@[simp, grind =] lemma dims_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).dims = [n, m] := rfl
@[simp, grind =] lemma paramCount_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).paramCount = m * (n + 1) := rfl
@[simp, grind =] lemma hasPosDims_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).HasPosDims ↔ 0 < n ∧ 0 < m := hasPosDims_single ⟨W, B⟩
@[simp, grind =] lemma realize_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) (x : Fin n → ℝ) : (affineANN W B).realize x = W.mulVec x + B := rfl

/-- Single-layer vector-shift `JumpANN` `x ↦ x + B` on `ℝ^n`. -/
def vectorANN {n : ℕ} (B : Fin n → ℝ) : JumpANN := affineANN (1 : Matrix (Fin n) (Fin n) ℝ) B
/-- Definitional unfolding of `JumpANN.vectorANN`. -/
lemma vectorANN_def {n : ℕ} (B : Fin n → ℝ) :
    vectorANN B = affineANN (1 : Matrix (Fin n) (Fin n) ℝ) B := rfl
@[simp, grind =] lemma inDim_vectorANN {n : ℕ} (B : Fin n → ℝ) : (vectorANN B).inDim = n := rfl
@[simp, grind =] lemma outDim_vectorANN {n : ℕ} (B : Fin n → ℝ) : (vectorANN B).outDim = n := rfl
@[simp, grind =] lemma length_vectorANN {n : ℕ} (B : Fin n → ℝ) : (vectorANN B).length = 1 := rfl
@[simp, grind =] lemma dims_vectorANN {n : ℕ} (B : Fin n → ℝ) :
    (vectorANN B).dims = [n, n] := rfl
@[simp, grind =] lemma paramCount_vectorANN {n : ℕ} (B : Fin n → ℝ) :
    (vectorANN B).paramCount = n * (n + 1) := rfl
@[simp, grind =] lemma hasPosDims_vectorANN {n : ℕ} (B : Fin n → ℝ) :
    (vectorANN B).HasPosDims ↔ 0 < n := by simp [vectorANN]
@[simp, grind =] lemma realize_vectorANN {n : ℕ} (B : Fin n → ℝ) (x : Fin n → ℝ) :
    (vectorANN B).realize x = x + B := by simp [vectorANN]

/-- Single-layer linear (matrix) `JumpANN` `x ↦ W *ᵥ x` from `ℝ^n` to `ℝ^m`. -/
def matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : JumpANN := affineANN W 0
/-- Definitional unfolding of `JumpANN.matrixANN`. -/
lemma matrixANN_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixANN W = affineANN W 0 := rfl
@[simp, grind =] lemma inDim_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).inDim = n := rfl
@[simp, grind =] lemma outDim_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).outDim = m := rfl
@[simp, grind =] lemma length_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).length = 1 := rfl
@[simp, grind =] lemma dims_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).dims = [n, m] := rfl
@[simp, grind =] lemma paramCount_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).paramCount = m * (n + 1) := rfl
@[simp, grind =] lemma hasPosDims_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).HasPosDims ↔ 0 < n ∧ 0 < m := hasPosDims_affineANN W 0
@[simp, grind =] lemma realize_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : (matrixANN W).realize x = W.mulVec x := by simp [matrixANN]

/-- Scalar multiplication `r • Φ` scaling the final affine layer of a `JumpANN`. -/
def scalarMul (r : ℝ) (Φ : JumpANN) : JumpANN :=
  (matrixANN (r • (1 : Matrix (Fin Φ.outDim) (Fin Φ.outDim) ℝ))).comp Φ (inDim_matrixANN _)
/-- Definitional unfolding of `JumpANN.scalarMul`. -/
lemma scalarMul_def (r : ℝ) (Φ : JumpANN) :
    scalarMul r Φ =
      (matrixANN (r • (1 : Matrix (Fin Φ.outDim) (Fin Φ.outDim) ℝ))).comp Φ (inDim_matrixANN _) :=
  rfl
@[simp, grind =] lemma inDim_scalarMul (r : ℝ) (Φ : JumpANN) :
    (scalarMul r Φ).inDim = Φ.inDim := rfl
@[simp, grind =] lemma outDim_scalarMul (r : ℝ) (Φ : JumpANN) :
    (scalarMul r Φ).outDim = Φ.outDim := rfl
@[simp, grind =] lemma length_scalarMul (r : ℝ) (Φ : JumpANN) :
    (scalarMul r Φ).length = Φ.length := by
  rw [scalarMul_def, length_comp, length_matrixANN]; omega
@[simp, grind =] theorem dims_scalarMul (r : ℝ) (Φ : JumpANN) : (scalarMul r Φ).dims = Φ.dims := by
  rw [scalarMul_def, dims_comp, dims_matrixANN]
  have hlast : Φ.dims.getLast Φ.dims_ne_nil = Φ.outDim := Φ.chain.getLast_dims
  simpa [hlast] using List.dropLast_append_getLast Φ.dims_ne_nil
@[simp, grind =] lemma dimAt_scalarMul (r : ℝ) (Φ : JumpANN) (k : ℕ) :
    (scalarMul r Φ).dimAt k = Φ.dimAt k := dimAt_eq_of_dims_eq (dims_scalarMul r Φ) k
@[simp, grind =] lemma paramCount_scalarMul (r : ℝ) (Φ : JumpANN) :
    (scalarMul r Φ).paramCount = Φ.paramCount := paramCount_eq_of_dims_eq (dims_scalarMul r Φ)
@[simp, grind =] lemma hasPosDims_scalarMul (r : ℝ) (Φ : JumpANN) :
    (scalarMul r Φ).HasPosDims ↔ Φ.HasPosDims := by
  rw [hasPosDims_def, dims_scalarMul, ← hasPosDims_def]
@[simp, grind =] theorem realize_scalarMul (r : ℝ) (Φ : JumpANN) (x : Fin Φ.inDim → ℝ) :
    (scalarMul r Φ).realize x = r • Φ.realize x :=
  (realize_comp (matrixANN (r • (1 : Matrix (Fin Φ.outDim) (Fin Φ.outDim) ℝ))) Φ
    (inDim_matrixANN _) x).trans
    ((realize_matrixANN (r • (1 : Matrix (Fin Φ.outDim) (Fin Φ.outDim) ℝ))
      (castVec (inDim_matrixANN (r • (1 : Matrix (Fin Φ.outDim) (Fin Φ.outDim) ℝ)))
        (Φ.realize x))).trans (by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]; rfl))
@[simp, grind =] theorem realizeAt_scalarMul (r : ℝ) (Φ : JumpANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    (scalarMul r Φ).realizeAt hin hout x = r • Φ.realizeAt hin hout x :=
  (congrArg (castVec hout.symm) (realize_scalarMul r Φ (castVec hin x))).trans
    (castVec_smul hout.symm r (Φ.realize (castVec hin x)))

/-! ### Identity Networks, Depth Extension, and Exact Heaviside Representation -/

/-- `d`-dimensional depth-2 ReLU identity network embedded as a `JumpANN`. -/
def idRelu (d : ℕ) : JumpANN := ofANN (ANN.idRelu d)
/-- Definitional unfolding of `JumpANN.idRelu`. -/
lemma idRelu_def (d : ℕ) : idRelu d = ofANN (ANN.idRelu d) := rfl
@[simp, grind =] lemma inDim_idRelu (d : ℕ) : (idRelu d).inDim = d := ANN.inDim_idRelu d
@[simp, grind =] lemma outDim_idRelu (d : ℕ) : (idRelu d).outDim = d := ANN.outDim_idRelu d
@[simp, grind =] lemma length_idRelu (d : ℕ) : (idRelu d).length = 2 := by
  rw [idRelu_def, length_ofANN, ANN.length_idRelu]
@[simp, grind =] lemma dims_idRelu (d : ℕ) : (idRelu d).dims = [d, 2 * d, d] := by
  rw [idRelu_def, dims_ofANN, ANN.dims_idRelu]
/-- For `0 < d`, `JumpANN.idRelu d` has strictly positive dimensions. -/
theorem hasPosDims_idRelu {d : ℕ} (hd : 0 < d) : (idRelu d).HasPosDims := by
  rw [idRelu_def, hasPosDims_ofANN]; exact ANN.hasPosDims_idRelu hd
@[simp, grind =] theorem realizeAt_idRelu (d : ℕ) (x : Fin d → ℝ) :
    (idRelu d).realizeAt (inDim_idRelu d) (outDim_idRelu d) x = x :=
  (realizeAt_ofANN (ANN.idRelu d) (ANN.inDim_idRelu d) (ANN.outDim_idRelu d) x).trans
    (ANN.realize_idRelu d x)

/-- `k`-fold iterated ReLU identity network of depth `k + 1` on `ℝ^d` embedded as a `JumpANN`. -/
def idReluIter (d k : ℕ) : JumpANN := ofANN (ANN.idReluIter d k)
/-- Definitional unfolding of `JumpANN.idReluIter`. -/
lemma idReluIter_def (d k : ℕ) : idReluIter d k = ofANN (ANN.idReluIter d k) := rfl
@[simp, grind =] lemma inDim_idReluIter (d k : ℕ) : (idReluIter d k).inDim = d := rfl
@[simp, grind =] lemma outDim_idReluIter (d k : ℕ) : (idReluIter d k).outDim = d := rfl
@[simp, grind =] lemma length_idReluIter (d k : ℕ) : (idReluIter d k).length = k + 1 := by
  rw [idReluIter_def, length_ofANN, ANN.length_idReluIter]
/-- For `0 < d`, `JumpANN.idReluIter d k` has strictly positive dimensions. -/
theorem hasPosDims_idReluIter {d : ℕ} (hd : 0 < d) (k : ℕ) : (idReluIter d k).HasPosDims := by
  rw [idReluIter_def, hasPosDims_ofANN]; exact ANN.hasPosDims_idReluIter hd k
@[simp, grind =] theorem realize_idReluIter (d k : ℕ) (x : Fin d → ℝ) :
    (idReluIter d k).realize x = x :=
  (realize_ofANN (ANN.idReluIter d k) x).trans (ANN.realize_idReluIter d k x)

/-- Extend a jump-ReLU network `Φ` to target depth `L' ≥ Φ.length` via `idReluIter`. -/
def extendDepth (Φ : JumpANN) (L' : ℕ) : JumpANN :=
  (idReluIter Φ.outDim (L' - Φ.length)).comp Φ (inDim_idReluIter Φ.outDim (L' - Φ.length))
/-- Definitional unfolding of `JumpANN.extendDepth`. -/
lemma extendDepth_def (Φ : JumpANN) (L' : ℕ) :
    extendDepth Φ L' =
      (idReluIter Φ.outDim (L' - Φ.length)).comp Φ (inDim_idReluIter Φ.outDim (L' - Φ.length)) :=
  rfl
@[simp, grind =] lemma inDim_extendDepth (Φ : JumpANN) (L' : ℕ) :
    (extendDepth Φ L').inDim = Φ.inDim := rfl
@[simp, grind =] lemma outDim_extendDepth (Φ : JumpANN) (L' : ℕ) :
    (extendDepth Φ L').outDim = Φ.outDim := rfl
/-- Depth of `JumpANN.extendDepth Φ L'` equals `L'` whenever `Φ.length ≤ L'`. -/
theorem length_extendDepth (Φ : JumpANN) {L' : ℕ} (hL : Φ.length ≤ L') :
    (extendDepth Φ L').length = L' := by
  rw [extendDepth_def, length_comp, length_idReluIter]; omega
/-- `JumpANN.extendDepth Φ L'` preserves strictly positive dimensions. -/
theorem hasPosDims_extendDepth {Φ : JumpANN} (hΦ : Φ.HasPosDims) (L' : ℕ) :
    (extendDepth Φ L').HasPosDims :=
  hasPosDims_comp _ (hasPosDims_idReluIter (outDim_pos_of_hasPosDims hΦ) _) hΦ
@[simp, grind =] theorem realize_extendDepth (Φ : JumpANN) (L' : ℕ) (x : Fin Φ.inDim → ℝ) :
    (extendDepth Φ L').realize x = Φ.realize x :=
  (realize_comp (idReluIter Φ.outDim (L' - Φ.length)) Φ
    (inDim_idReluIter Φ.outDim (L' - Φ.length)) x).trans
    (realize_idReluIter Φ.outDim (L' - Φ.length) _)

/-- Exact depth-2 `JumpANN` realization of the `d`-dimensional coordinatewise Heaviside map,
with dimension tuple `[d, 2 * d, d]`, weights `[I_d; I_d]` and `[I_d, -I_d]`, and hidden
jump vector `Fin.append (fun _ : Fin d ↦ 1) (fun _ : Fin d ↦ 0)`. -/
def heavisideANN (d : ℕ) : JumpANN :=
  ⟨d, d, JumpANNChain.cons ⟨dupMatrix d, 0⟩
    (Fin.append (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (0 : ℝ)))
    (JumpANNChain.single ⟨subTwoMatrix d, 0⟩)⟩

@[simp, grind =] lemma inDim_heavisideANN (d : ℕ) : (heavisideANN d).inDim = d := rfl
@[simp, grind =] lemma outDim_heavisideANN (d : ℕ) : (heavisideANN d).outDim = d := rfl
@[simp, grind =] lemma length_heavisideANN (d : ℕ) : (heavisideANN d).length = 2 := rfl
@[simp, grind =] theorem dims_heavisideANN (d : ℕ) : (heavisideANN d).dims = [d, 2 * d, d] := by
  change [d, d + d, d] = [d, 2 * d, d]; rw [two_mul]
/-- For `0 < d`, `JumpANN.heavisideANN d` has strictly positive layer dimensions. -/
theorem hasPosDims_heavisideANN {d : ℕ} (hd : 0 < d) : (heavisideANN d).HasPosDims := by
  rw [hasPosDims_def, dims_heavisideANN]
  intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> omega
@[simp, grind =] theorem realize_heavisideANN (d : ℕ) (x : Fin d → ℝ) :
    (heavisideANN d).realize x = multidimAct heaviside x := by
  simp only [heavisideANN, realize_mk, JumpANNChain.realize_cons, JumpANNChain.realize_single,
    AffineLayer.eval_def, add_zero, mulVec_dupMatrix, multidimReluJump_append, mulVec_subTwoMatrix]
  ext i; simp [reluJump_one_sub_relu_zero]

/-! ### Parallel Concatenation, Pairing, Addition, and Linear Combinations -/

/-- Equal-depth binary block-diagonal parallelization of two `JumpANN`s. -/
def parallel₂SameLength (Φ₁ Φ₂ : JumpANN) (h : Φ₁.length = Φ₂.length) : JumpANN :=
  ⟨Φ₁.inDim + Φ₂.inDim, Φ₁.outDim + Φ₂.outDim, Φ₁.chain.parallel₂ Φ₂.chain h⟩

@[simp, grind =] lemma inDim_parallel₂SameLength (Φ₁ Φ₂ : JumpANN)
    (h : Φ₁.length = Φ₂.length) : (Φ₁.parallel₂SameLength Φ₂ h).inDim = Φ₁.inDim + Φ₂.inDim := rfl
@[simp, grind =] lemma outDim_parallel₂SameLength (Φ₁ Φ₂ : JumpANN)
    (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂SameLength Φ₂ h).outDim = Φ₁.outDim + Φ₂.outDim := rfl
@[simp, grind =] lemma length_parallel₂SameLength (Φ₁ Φ₂ : JumpANN)
    (h : Φ₁.length = Φ₂.length) : (Φ₁.parallel₂SameLength Φ₂ h).length = Φ₁.length :=
  Φ₁.chain.length_parallel₂ Φ₂.chain h
@[simp, grind =] lemma dimAt_parallel₂SameLength (Φ₁ Φ₂ : JumpANN)
    (h : Φ₁.length = Φ₂.length) (k : ℕ) :
    (Φ₁.parallel₂SameLength Φ₂ h).dimAt k = Φ₁.dimAt k + Φ₂.dimAt k :=
  Φ₁.chain.dimAt_parallel₂ Φ₂.chain h k
/-- Equal-depth binary parallelization preserves strictly positive dimensions whenever `Φ₁` does. -/
theorem hasPosDims_parallel₂SameLength {Φ₁ Φ₂ : JumpANN} (h : Φ₁.length = Φ₂.length)
    (h₁ : Φ₁.HasPosDims) : (Φ₁.parallel₂SameLength Φ₂ h).HasPosDims := by
  rw [hasPosDims_iff]; intro k hk; rw [length_parallel₂SameLength] at hk
  rw [dimAt_parallel₂SameLength]; exact Nat.add_pos_left ((Φ₁.hasPosDims_iff.mp h₁) k hk) _
@[simp, grind =] theorem realize_parallel₂SameLength (Φ₁ Φ₂ : JumpANN)
    (h : Φ₁.length = Φ₂.length) (x₁ : Fin Φ₁.inDim → ℝ) (x₂ : Fin Φ₂.inDim → ℝ) :
    (Φ₁.parallel₂SameLength Φ₂ h).realize (Fin.append x₁ x₂) =
      Fin.append (Φ₁.realize x₁) (Φ₂.realize x₂) :=
  Φ₁.chain.realize_parallel₂ Φ₂.chain h x₁ x₂

/-- Arbitrary-depth binary block-diagonal parallelization of two `JumpANN`s. -/
def parallel₂ (Φ₁ Φ₂ : JumpANN) : JumpANN :=
  let L := max Φ₁.length Φ₂.length
  (Φ₁.extendDepth L).parallel₂SameLength (Φ₂.extendDepth L)
    (by rw [length_extendDepth _ (le_max_left _ _), length_extendDepth _ (le_max_right _ _)])

@[simp, grind =] lemma inDim_parallel₂ (Φ₁ Φ₂ : JumpANN) :
    (Φ₁.parallel₂ Φ₂).inDim = Φ₁.inDim + Φ₂.inDim := rfl
@[simp, grind =] lemma outDim_parallel₂ (Φ₁ Φ₂ : JumpANN) :
    (Φ₁.parallel₂ Φ₂).outDim = Φ₁.outDim + Φ₂.outDim := rfl
@[simp, grind =] theorem length_parallel₂ (Φ₁ Φ₂ : JumpANN) :
    (Φ₁.parallel₂ Φ₂).length = max Φ₁.length Φ₂.length := by
  change ((Φ₁.extendDepth (max Φ₁.length Φ₂.length)).parallel₂SameLength
    (Φ₂.extendDepth (max Φ₁.length Φ₂.length)) _).length = _
  rw [length_parallel₂SameLength, length_extendDepth _ (le_max_left _ _)]
/-- Arbitrary-depth binary parallelization preserves positive dimensions whenever `Φ₁` does. -/
theorem hasPosDims_parallel₂ {Φ₁ Φ₂ : JumpANN} (h₁ : Φ₁.HasPosDims) :
    (Φ₁.parallel₂ Φ₂).HasPosDims :=
  hasPosDims_parallel₂SameLength _ (hasPosDims_extendDepth h₁ _)
@[simp, grind =] theorem realize_parallel₂ (Φ₁ Φ₂ : JumpANN)
    (x₁ : Fin Φ₁.inDim → ℝ) (x₂ : Fin Φ₂.inDim → ℝ) :
    (Φ₁.parallel₂ Φ₂).realize (Fin.append x₁ x₂) = Fin.append (Φ₁.realize x₁) (Φ₂.realize x₂) :=
  (realize_parallel₂SameLength (Φ₁.extendDepth _) (Φ₂.extendDepth _) _ x₁ x₂).trans
    (by rw [realize_extendDepth, realize_extendDepth]; rfl)

/-- Shared-input parallel pairing of two `JumpANN`s with `h : Φ₁.inDim = Φ₂.inDim`, realizing
`x ↦ Fin.append (Φ₁.realize x) (Φ₂.realize (castVec h.symm x))`. -/
def parallelPair (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.inDim) : JumpANN :=
  (Φ₁.parallel₂ Φ₂).comp (matrixANN (dupMatrix Φ₁.inDim))
    (by rw [inDim_parallel₂, outDim_matrixANN, h])

@[simp, grind =] lemma inDim_parallelPair (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.inDim) :
    (Φ₁.parallelPair Φ₂ h).inDim = Φ₁.inDim := rfl
@[simp, grind =] lemma outDim_parallelPair (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.inDim) :
    (Φ₁.parallelPair Φ₂ h).outDim = Φ₁.outDim + Φ₂.outDim := rfl
@[simp, grind =] theorem length_parallelPair (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.inDim) :
    (Φ₁.parallelPair Φ₂ h).length = max Φ₁.length Φ₂.length := by
  have h1 := Φ₁.one_le_length
  exact (length_comp (Φ₁.parallel₂ Φ₂) (matrixANN (dupMatrix Φ₁.inDim)) _).trans (by
    rw [length_parallel₂, length_matrixANN]; omega)
/-- Shared-input parallel pairing preserves positive dimensions whenever `Φ₁` does. -/
theorem hasPosDims_parallelPair {Φ₁ Φ₂ : JumpANN} (h : Φ₁.inDim = Φ₂.inDim)
    (h₁ : Φ₁.HasPosDims) : (Φ₁.parallelPair Φ₂ h).HasPosDims :=
  hasPosDims_comp _ (hasPosDims_parallel₂ h₁)
    ((hasPosDims_matrixANN _).mpr ⟨inDim_pos_of_hasPosDims h₁,
      Nat.add_pos_left (inDim_pos_of_hasPosDims h₁) _⟩)
@[simp, grind =] theorem realize_parallelPair (Φ₁ Φ₂ : JumpANN) (h : Φ₁.inDim = Φ₂.inDim)
    (x : Fin Φ₁.inDim → ℝ) :
    (Φ₁.parallelPair Φ₂ h).realize x =
      Fin.append (Φ₁.realize x) (Φ₂.realize (castVec h.symm x)) :=
  (realize_comp (Φ₁.parallel₂ Φ₂) (matrixANN (dupMatrix Φ₁.inDim)) _ x).trans
    ((congrArg (Φ₁.parallel₂ Φ₂).realize
      ((congrArg (castVec _)
        ((realize_matrixANN (dupMatrix Φ₁.inDim) x).trans (mulVec_dupMatrix Φ₁.inDim x))).trans
        (castVec_append_dup _ rfl h.symm x))).trans
      (realize_parallel₂ Φ₁ Φ₂ x (castVec h.symm x)))
/-- Dimension-transported realization of `JumpANN.parallelPair` on shared input dimension `d`. -/
theorem realizeAt_parallelPair (Φ₁ Φ₂ : JumpANN) {d : ℕ}
    (hin₁ : Φ₁.inDim = d) (hin₂ : Φ₂.inDim = d) (x : Fin d → ℝ) :
    (Φ₁.parallelPair Φ₂ (hin₁.trans hin₂.symm)).realizeAt hin₁ rfl x =
      Fin.append (Φ₁.realizeAt hin₁ rfl x) (Φ₂.realizeAt hin₂ rfl x) :=
  (congrArg (castVec rfl)
    (realize_parallelPair Φ₁ Φ₂ (hin₁.trans hin₂.symm) (castVec hin₁ x))).trans (by
    simp only [realizeAt_def, castVec_rfl, castVec_castVec]; rfl)

/-- Pointwise sum `Φ₁.add Φ₂ hin hout` of two arbitrary-depth `JumpANN`s. -/
def add (Φ₁ Φ₂ : JumpANN) (hin : Φ₁.inDim = Φ₂.inDim) (hout : Φ₁.outDim = Φ₂.outDim) :
    JumpANN :=
  (matrixANN (sumTwoMatrix Φ₁.outDim)).comp (Φ₁.parallelPair Φ₂ hin)
    (by rw [inDim_matrixANN, outDim_parallelPair, hout])

@[simp, grind =] lemma inDim_add (Φ₁ Φ₂ : JumpANN) (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) : (Φ₁.add Φ₂ hin hout).inDim = Φ₁.inDim := rfl
@[simp, grind =] lemma outDim_add (Φ₁ Φ₂ : JumpANN) (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) : (Φ₁.add Φ₂ hin hout).outDim = Φ₁.outDim := rfl
@[simp, grind =] theorem length_add (Φ₁ Φ₂ : JumpANN) (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) :
    (Φ₁.add Φ₂ hin hout).length = max Φ₁.length Φ₂.length := by
  have h1 := Φ₁.one_le_length
  exact (length_comp (matrixANN (sumTwoMatrix Φ₁.outDim)) (Φ₁.parallelPair Φ₂ hin) _).trans (by
    rw [length_matrixANN, length_parallelPair]; omega)
/-- Pointwise sum preserves positive dimensions whenever `Φ₁` has strictly positive dimensions. -/
theorem hasPosDims_add {Φ₁ Φ₂ : JumpANN} (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) (h₁ : Φ₁.HasPosDims) : (Φ₁.add Φ₂ hin hout).HasPosDims :=
  hasPosDims_comp _
    ((hasPosDims_matrixANN _).mpr ⟨Nat.add_pos_left (outDim_pos_of_hasPosDims h₁) _,
      outDim_pos_of_hasPosDims h₁⟩)
    (hasPosDims_parallelPair hin h₁)
@[simp, grind =] theorem realize_add (Φ₁ Φ₂ : JumpANN) (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) (x : Fin Φ₁.inDim → ℝ) :
    (Φ₁.add Φ₂ hin hout).realize x =
      Φ₁.realize x + castVec hout (Φ₂.realize (castVec hin.symm x)) :=
  (realize_comp (matrixANN (sumTwoMatrix Φ₁.outDim)) (Φ₁.parallelPair Φ₂ hin) _ x).trans
    ((realize_matrixANN (sumTwoMatrix Φ₁.outDim) _).trans
      ((congrArg (sumTwoMatrix Φ₁.outDim).mulVec
        ((congrArg (castVec _) (realize_parallelPair Φ₁ Φ₂ hin x)).trans
          (castVec_append_sum _ rfl hout (Φ₁.realize x) (Φ₂.realize (castVec hin.symm x))))).trans
        (mulVec_sumTwoMatrix Φ₁.outDim _ _)))
/-- Dimension-transported realization of `JumpANN.add` when both networks map `ℝ^d` to `ℝ^m`. -/
theorem realizeAt_add (Φ₁ Φ₂ : JumpANN) {d m : ℕ} (hin₁ : Φ₁.inDim = d) (hin₂ : Φ₂.inDim = d)
    (hout₁ : Φ₁.outDim = m) (hout₂ : Φ₂.outDim = m) (x : Fin d → ℝ) :
    (Φ₁.add Φ₂ (hin₁.trans hin₂.symm) (hout₁.trans hout₂.symm)).realizeAt hin₁ hout₁ x =
      Φ₁.realizeAt hin₁ hout₁ x + Φ₂.realizeAt hin₂ hout₂ x :=
  (congrArg (castVec hout₁.symm)
    (realize_add Φ₁ Φ₂ (hin₁.trans hin₂.symm) (hout₁.trans hout₂.symm) (castVec hin₁ x))).trans (by
    simp only [realizeAt_def, castVec_add, castVec_castVec])

/-- Recursive chain builder for finite linear combinations of arbitrary-depth `JumpANN`s. -/
def linearCombChain : {n : ℕ} → (m d : ℕ) → (Fin n → ℝ) → (Φ : Fin n → JumpANN) →
    (∀ k, (Φ k).inDim = d) → (∀ k, (Φ k).outDim = m) → JumpANNChain d m
  | 0, _, _, _, _, _, _ => JumpANNChain.single ⟨0, 0⟩
  | _ + 1, m, d, c, Φ, hin, hout =>
    let tailNet : JumpANN := ⟨d, m, linearCombChain m d (fun k ↦ c k.succ) (fun k ↦ Φ k.succ)
      (fun k ↦ hin k.succ) (fun k ↦ hout k.succ)⟩
    (add (scalarMul (c 0) (Φ 0)) tailNet (hin 0) (hout 0)).chain.cast (hin 0) (hout 0)

private lemma linearCombChain_zero (m d : ℕ) (c : Fin 0 → ℝ) (Φ : Fin 0 → JumpANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    linearCombChain m d c Φ hin hout = JumpANNChain.single ⟨0, 0⟩ := rfl

private lemma linearCombChain_succ {n : ℕ} (m d : ℕ) (c : Fin (n + 1) → ℝ)
    (Φ : Fin (n + 1) → JumpANN) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    linearCombChain m d c Φ hin hout =
      (add (scalarMul (c 0) (Φ 0))
        ⟨d, m, linearCombChain m d (fun k ↦ c k.succ) (fun k ↦ Φ k.succ)
          (fun k ↦ hin k.succ) (fun k ↦ hout k.succ)⟩
        (hin 0) (hout 0)).chain.cast (hin 0) (hout 0) := rfl

/-- Finite linear combination `∑ k, c k • Φ k` of arbitrary-depth `JumpANN`s sharing input
dimension `d` and output dimension `m`. -/
def linearComb {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → JumpANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) : JumpANN :=
  ⟨d, m, linearCombChain m d c Φ hin hout⟩

@[simp, grind =] lemma inDim_linearComb {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → JumpANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    (linearComb m d c Φ hin hout).inDim = d := rfl
@[simp, grind =] lemma outDim_linearComb {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → JumpANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    (linearComb m d c Φ hin hout).outDim = m := rfl

/-- Depth of `JumpANN.linearComb m d c Φ` equals `max 1 (sup_k (Φ k).length)`. -/
theorem length_linearComb : ∀ {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → JumpANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m),
    (linearComb m d c Φ hin hout).length =
      max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length))
  | 0, m, d, c, Φ, hin, hout => by rw [linearComb, length_mk, linearCombChain_zero]; simp
  | n + 1, m, d, c, Φ, hin, hout => by
    have ih := length_linearComb m d (fun k ↦ c k.succ) (fun k ↦ Φ k.succ)
      (fun k ↦ hin k.succ) (fun k ↦ hout k.succ)
    have h1 : 1 ≤ (Φ 0).length := (Φ 0).one_le_length
    have hsup : Finset.univ.sup (fun k : Fin (n + 1) ↦ (Φ k).length) =
        max (Φ 0).length (Finset.univ.sup (fun k : Fin n ↦ (Φ k.succ).length)) := by
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]; rfl
    let tailNet : JumpANN := ⟨d, m, linearCombChain m d (fun k ↦ c k.succ) (fun k ↦ Φ k.succ)
      (fun k ↦ hin k.succ) (fun k ↦ hout k.succ)⟩
    have hcast := JumpANNChain.length_cast (hin 0) (hout 0)
      (add (scalarMul (c 0) (Φ 0)) tailNet (hin 0) (hout 0)).chain
    have hadd := length_add (scalarMul (c 0) (Φ 0)) tailNet (hin 0) (hout 0)
    change (linearCombChain m d c Φ hin hout).length = _
    rw [linearCombChain_succ]
    refine hcast.trans (hadd.trans ?_)
    rw [length_scalarMul]
    change max (Φ 0).length (linearComb m d _ _ _ _).length = _; rw [ih, hsup]; omega

/-- Finite linear combination of positive-dimension `JumpANN`s has positive dimensions for
`0 < n`. -/
theorem hasPosDims_linearComb : ∀ {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → JumpANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m),
    0 < n → (∀ k, (Φ k).HasPosDims) → (linearComb m d c Φ hin hout).HasPosDims
  | 0, _, _, _, _, _, _, hn, _ => (Nat.not_lt_zero 0 hn).elim
  | _ + 1, m, d, c, Φ, hin, hout, _, hpos => by
    have hcast := (JumpANNChain.hasPosDims_cast (hin 0) (hout 0)
      (add (scalarMul (c 0) (Φ 0))
        ⟨d, m, linearCombChain m d (fun k ↦ c k.succ) (fun k ↦ Φ k.succ)
          (fun k ↦ hin k.succ) (fun k ↦ hout k.succ)⟩ (hin 0) (hout 0)).chain).mpr
    exact hcast (hasPosDims_add (hin 0) (hout 0) ((hasPosDims_scalarMul (c 0) (Φ 0)).mpr (hpos 0)))

@[simp, grind =] theorem realize_linearComb : ∀ {n : ℕ} (m d : ℕ) (c : Fin n → ℝ)
    (Φ : Fin n → JumpANN) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)
    (x : Fin d → ℝ),
    (linearComb m d c Φ hin hout).realize x =
      ∑ k : Fin n, c k • (Φ k).realizeAt (hin k) (hout k) x
  | 0, m, d, c, Φ, hin, hout, x => by
    change (linearCombChain m d c Φ hin hout).realize x = _
    rw [linearCombChain_zero]
    simp [JumpANNChain.realize_single, AffineLayer.eval_def]
  | n + 1, m, d, c, Φ, hin, hout, x => by
    have ih := realize_linearComb m d (fun k ↦ c k.succ) (fun k ↦ Φ k.succ)
      (fun k ↦ hin k.succ) (fun k ↦ hout k.succ) x
    let tailNet : JumpANN := ⟨d, m, linearCombChain m d (fun k ↦ c k.succ) (fun k ↦ Φ k.succ)
      (fun k ↦ hin k.succ) (fun k ↦ hout k.succ)⟩
    have hcast := JumpANNChain.realize_cast (hin 0) (hout 0)
      (add (scalarMul (c 0) (Φ 0)) tailNet (hin 0) (hout 0)).chain x
    have hadd := realize_add (scalarMul (c 0) (Φ 0)) tailNet (hin 0) (hout 0) (castVec (hin 0) x)
    have h0 : castVec (hout 0).symm ((scalarMul (c 0) (Φ 0)).realize (castVec (hin 0) x)) =
        c 0 • (Φ 0).realizeAt (hin 0) (hout 0) x :=
      (congrArg (castVec (hout 0).symm)
        (realize_scalarMul (c 0) (Φ 0) (castVec (hin 0) x))).trans
        (castVec_smul (hout 0).symm (c 0) ((Φ 0).realize (castVec (hin 0) x)))
    have htail : castVec (hout 0).symm (castVec (hout 0)
        (tailNet.realize (castVec (hin 0).symm (castVec (hin 0) x)))) =
        ∑ k : Fin n, c k.succ • (Φ k.succ).realizeAt (hin k.succ) (hout k.succ) x := by
      simp only [castVec_castVec, castVec_rfl]
      exact ih
    change (linearCombChain m d c Φ hin hout).realize x = _
    rw [linearCombChain_succ]
    exact hcast.trans ((congrArg (castVec (hout 0).symm) hadd).trans
      ((castVec_add (hout 0).symm _ _).trans
        ((congrArg₂ (· + ·) h0 htail).trans
          (Fin.sum_univ_succ
            (fun k : Fin (n + 1) ↦ c k • (Φ k).realizeAt (hin k) (hout k) x)).symm)))

end JumpANN

end JumpANN

/-! ### Parallelization and Addition for Standard ReLU ANNs -/

namespace ANN

/-- Arbitrary-depth binary block-diagonal parallelization of two ReLU `ANN`s. -/
def parallel₂Relu (Φ₁ Φ₂ : ANN) : ANN :=
  let L := max Φ₁.length Φ₂.length
  (Φ₁.extendDepth L).parallel₂ (Φ₂.extendDepth L)
    (by rw [length_extendDepth _ (le_max_left _ _), length_extendDepth _ (le_max_right _ _)])

@[simp, grind =] lemma inDim_parallel₂Relu (Φ₁ Φ₂ : ANN) :
    (Φ₁.parallel₂Relu Φ₂).inDim = Φ₁.inDim + Φ₂.inDim := rfl
@[simp, grind =] lemma outDim_parallel₂Relu (Φ₁ Φ₂ : ANN) :
    (Φ₁.parallel₂Relu Φ₂).outDim = Φ₁.outDim + Φ₂.outDim := rfl
@[simp, grind =] theorem length_parallel₂Relu (Φ₁ Φ₂ : ANN) :
    (Φ₁.parallel₂Relu Φ₂).length = max Φ₁.length Φ₂.length := by
  change ((Φ₁.extendDepth (max Φ₁.length Φ₂.length)).parallel₂
    (Φ₂.extendDepth (max Φ₁.length Φ₂.length)) _).length = _
  rw [length_parallel₂, length_extendDepth _ (le_max_left _ _)]
/-- `ANN.parallel₂Relu` preserves strictly positive dimensions whenever `Φ₁.HasPosDims`. -/
theorem hasPosDims_parallel₂Relu {Φ₁ Φ₂ : ANN} (h₁ : Φ₁.HasPosDims) :
    (Φ₁.parallel₂Relu Φ₂).HasPosDims :=
  hasPosDims_parallel₂ _ (hasPosDims_extendDepth h₁ _)
@[simp, grind =] theorem realize_parallel₂Relu (Φ₁ Φ₂ : ANN)
    (x₁ : Fin Φ₁.inDim → ℝ) (x₂ : Fin Φ₂.inDim → ℝ) :
    (Φ₁.parallel₂Relu Φ₂).realize relu (Fin.append x₁ x₂) =
      Fin.append (Φ₁.realize relu x₁) (Φ₂.realize relu x₂) :=
  (ANN.realize_parallel₂ (Φ₁.extendDepth _) (Φ₂.extendDepth _) _ relu x₁ x₂).trans
    (by rw [realize_extendDepth, realize_extendDepth]; rfl)

/-- Shared-input parallel pairing of two ReLU `ANN`s with `h : Φ₁.inDim = Φ₂.inDim`. -/
def parallelPairRelu (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.inDim) : ANN :=
  (Φ₁.parallel₂Relu Φ₂).comp (matrixANN (dupMatrix Φ₁.inDim))
    (by rw [inDim_parallel₂Relu, outDim_matrixANN, h])

@[simp, grind =] lemma inDim_parallelPairRelu (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.inDim) :
    (Φ₁.parallelPairRelu Φ₂ h).inDim = Φ₁.inDim := rfl
@[simp, grind =] lemma outDim_parallelPairRelu (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.inDim) :
    (Φ₁.parallelPairRelu Φ₂ h).outDim = Φ₁.outDim + Φ₂.outDim := rfl
@[simp, grind =] theorem length_parallelPairRelu (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.inDim) :
    (Φ₁.parallelPairRelu Φ₂ h).length = max Φ₁.length Φ₂.length := by
  have h1 := Φ₁.one_le_length
  exact (length_comp (Φ₁.parallel₂Relu Φ₂) (matrixANN (dupMatrix Φ₁.inDim)) _).trans (by
    rw [length_parallel₂Relu, length_matrixANN]; omega)
/-- `ANN.parallelPairRelu` preserves strictly positive dimensions whenever `Φ₁.HasPosDims`. -/
theorem hasPosDims_parallelPairRelu {Φ₁ Φ₂ : ANN} (h : Φ₁.inDim = Φ₂.inDim)
    (h₁ : Φ₁.HasPosDims) : (Φ₁.parallelPairRelu Φ₂ h).HasPosDims :=
  hasPosDims_comp _ (hasPosDims_parallel₂Relu h₁)
    ((hasPosDims_matrixANN _).mpr ⟨inDim_pos_of_hasPosDims h₁,
      Nat.add_pos_left (inDim_pos_of_hasPosDims h₁) _⟩)
@[simp, grind =] theorem realize_parallelPairRelu (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.inDim)
    (x : Fin Φ₁.inDim → ℝ) :
    (Φ₁.parallelPairRelu Φ₂ h).realize relu x =
      Fin.append (Φ₁.realize relu x) (Φ₂.realize relu (castVec h.symm x)) :=
  (realize_comp (Φ₁.parallel₂Relu Φ₂) (matrixANN (dupMatrix Φ₁.inDim)) _ relu x).trans
    ((congrArg (fun v ↦ (Φ₁.parallel₂Relu Φ₂).realize relu v)
      ((congrArg (castVec _)
        ((realize_matrixANN (dupMatrix Φ₁.inDim) relu x).trans (mulVec_dupMatrix Φ₁.inDim x))).trans
        (castVec_append_dup _ rfl h.symm x))).trans
      (realize_parallel₂Relu Φ₁ Φ₂ x (castVec h.symm x)))

/-- Pointwise sum `Φ₁.addRelu Φ₂ hin hout` of two arbitrary-depth ReLU `ANN`s. -/
def addRelu (Φ₁ Φ₂ : ANN) (hin : Φ₁.inDim = Φ₂.inDim) (hout : Φ₁.outDim = Φ₂.outDim) : ANN :=
  (matrixANN (sumTwoMatrix Φ₁.outDim)).comp (Φ₁.parallelPairRelu Φ₂ hin)
    (by rw [inDim_matrixANN, outDim_parallelPairRelu, hout])

@[simp, grind =] lemma inDim_addRelu (Φ₁ Φ₂ : ANN) (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) : (Φ₁.addRelu Φ₂ hin hout).inDim = Φ₁.inDim := rfl
@[simp, grind =] lemma outDim_addRelu (Φ₁ Φ₂ : ANN) (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) : (Φ₁.addRelu Φ₂ hin hout).outDim = Φ₁.outDim := rfl
@[simp, grind =] theorem length_addRelu (Φ₁ Φ₂ : ANN) (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) :
    (Φ₁.addRelu Φ₂ hin hout).length = max Φ₁.length Φ₂.length := by
  have h1 := Φ₁.one_le_length
  exact (length_comp (matrixANN (sumTwoMatrix Φ₁.outDim)) (Φ₁.parallelPairRelu Φ₂ hin) _).trans (by
    rw [length_matrixANN, length_parallelPairRelu]; omega)
/-- `ANN.addRelu` preserves strictly positive dimensions whenever `Φ₁.HasPosDims`. -/
theorem hasPosDims_addRelu {Φ₁ Φ₂ : ANN} (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) (h₁ : Φ₁.HasPosDims) : (Φ₁.addRelu Φ₂ hin hout).HasPosDims :=
  hasPosDims_comp _
    ((hasPosDims_matrixANN _).mpr ⟨Nat.add_pos_left (outDim_pos_of_hasPosDims h₁) _,
      outDim_pos_of_hasPosDims h₁⟩)
    (hasPosDims_parallelPairRelu hin h₁)
@[simp, grind =] theorem realize_addRelu (Φ₁ Φ₂ : ANN) (hin : Φ₁.inDim = Φ₂.inDim)
    (hout : Φ₁.outDim = Φ₂.outDim) (x : Fin Φ₁.inDim → ℝ) :
    (Φ₁.addRelu Φ₂ hin hout).realize relu x =
      Φ₁.realize relu x + castVec hout (Φ₂.realize relu (castVec hin.symm x)) :=
  (realize_comp (matrixANN (sumTwoMatrix Φ₁.outDim)) (Φ₁.parallelPairRelu Φ₂ hin) _ relu x).trans
    ((realize_matrixANN (sumTwoMatrix Φ₁.outDim) relu _).trans
      ((congrArg (sumTwoMatrix Φ₁.outDim).mulVec
        ((congrArg (castVec _) (realize_parallelPairRelu Φ₁ Φ₂ hin x)).trans
          (castVec_append_sum _ rfl hout
            (Φ₁.realize relu x) (Φ₂.realize relu (castVec hin.symm x))))).trans
        (mulVec_sumTwoMatrix Φ₁.outDim _ _)))

end ANN

/-! ### Positive and Sharpness Separation Witnesses -/

/-- Positive realizability witness: for every `d : ℕ`, the `d`-dimensional coordinatewise
Heaviside map is realized by a depth-2 `JumpANN` (with strictly positive layer dimensions
whenever `0 < d`). -/
theorem JumpANN.heaviside_realizable_jumpANN (d : ℕ) :
    ∃ Φ : JumpANN, ∃ hin : Φ.inDim = d, ∃ hout : Φ.outDim = d,
      Φ.length = 2 ∧ (0 < d → Φ.HasPosDims) ∧
      ∀ x : Fin d → ℝ, Φ.realizeAt hin hout x = multidimAct heaviside x :=
  ⟨JumpANN.heavisideANN d, rfl, rfl, rfl, fun hd ↦ JumpANN.hasPosDims_heavisideANN hd,
    fun x ↦ JumpANN.realize_heavisideANN d x⟩

/-- Sharpness separation witness: no standard ReLU `ANN` can realize `heaviside` on
`Fin 1 → ℝ`, since `ANN.realize relu` is continuous whereas `heaviside` is discontinuous at `0`. -/
theorem ANN.not_exists_ann_realize_heaviside :
    ¬ ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      ∀ x : Fin 1 → ℝ, Φ.realizeAt relu hin hout x 0 = heaviside (x 0) := by
  rintro ⟨Φ, hin, hout, hreal⟩
  have hcont : Continuous (fun t : ℝ ↦ Φ.realizeAt relu hin hout (fun _ ↦ t) 0) :=
    (continuous_apply (0 : Fin 1)).comp
      ((Φ.continuous_realizeAt continuous_relu hin hout).comp (continuous_pi fun _ ↦ continuous_id))
  have heq : (fun t : ℝ ↦ Φ.realizeAt relu hin hout (fun _ ↦ t) 0) = heaviside :=
    funext fun t ↦ hreal (fun _ ↦ t)
  rw [heq] at hcont
  exact not_continuousAt_heaviside_zero hcont.continuousAt

end NeuralNetwork
