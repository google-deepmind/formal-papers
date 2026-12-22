module

public import PaperLib.NumericalAnalysis.NeuralNetwork.TableLookup
public import PaperLib.Analysis.Approximation.BarronRidge

/-!
# Shifted-Grid Partition of Unity and Table-Lookup Subnetworks

This module constructs the geometric domains, univariate depth-2 piecewise-linear ReLU
interpolation network, binary tensor-product trapezoidal partition of unity, trifling-set
avoidance, and ReLU subnetworks (approximate product-weight and clipped shifted table-lookup
networks) needed for everywhere-uniform deep ReLU approximation of multivariate Lipschitz
functions, under standard Lean axioms.

## Main declarations

* `NeuralNetwork.unitCoordCube`, `NeuralNetwork.closedCoordBox`, `NeuralNetwork.closedEuclidBox`:
  coordinate unit cube `[0, 1]^d` and symmetric closed boxes `[-M, M]^d` in `Fin d → ℝ` and
  `EuclideanSpace ℝ (Fin d)`.
* `NeuralNetwork.ANN.interp1DRelu`, `NeuralNetwork.ANN.hasPosDims_interp1DRelu`,
  `NeuralNetwork.ANN.realizeAt_interp1DRelu_eq_reluInterp1D`:
  depth-2 univariate ReLU interpolation network of width `K` and parameter count `3 * K + 1`.
* `NeuralNetwork.trapBump`, `NeuralNetwork.gridWeight`, `NeuralNetwork.prodGridWeight`,
  `NeuralNetwork.shiftCoord`, `NeuralNetwork.shiftVec`, `NeuralNetwork.clampedGridCenter`,
  `NeuralNetwork.shiftCoord_not_mem_triflingSet1D`: shifted-grid partition-of-unity weights,
  trifling-set avoidance, and clamped decoded grid centers.
* `NeuralNetwork.ANN.gridWeight1DRelu`, `NeuralNetwork.ANN.gridWeightVecRelu`,
  `NeuralNetwork.ANN.prodGridWeightRelu`, `NeuralNetwork.ANN.shiftedDiscretizeRelu`,
  `NeuralNetwork.ANN.clippedTableStage`, `NeuralNetwork.ANN.shiftedLookupRelu`: ReLU subnetworks
  realizing coordinate weights, approximate tensor-product weights, and clipped shifted table
  lookup, with positive-dimension, range, and exact-lookup guarantees.

## References

* Dixi Wang, Cheng Yu, *Learning operators for identifying weak solutions to the Navier-Stokes
  equations*, arXiv:2306.10685 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace NeuralNetwork

/-! ### Coordinate Boxes -/

/-- Unit cube `[0, 1]^d` in the coordinate space `Fin d → ℝ`. -/
def unitCoordCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCoordCube_def (d : ℕ) :
    unitCoordCube d = {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
lemma mem_unitCoordCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCoordCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCoordCube_def]; rfl

lemma zero_mem_unitCoordCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCoordCube d := by
  rw [mem_unitCoordCube_iff]; intro _; exact ⟨le_rfl, zero_le_one⟩

lemma norm_le_one_of_mem_unitCoordCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCoordCube d) :
    ‖x‖ ≤ 1 := by
  rw [mem_unitCoordCube_iff] at hx
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hx i).1], (hx i).2⟩

/-- Symmetric closed box `[-M, M]^d` in the coordinate space `Fin d → ℝ`. -/
def closedCoordBox (d : ℕ) (M : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-M) M}

lemma closedCoordBox_def (d : ℕ) (M : ℝ) :
    closedCoordBox d M = {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (-M) M} := by rfl

@[simp, grind =]
lemma mem_closedCoordBox_iff {d : ℕ} {M : ℝ} {x : Fin d → ℝ} :
    x ∈ closedCoordBox d M ↔ ∀ i : Fin d, x i ∈ Set.Icc (-M) M := by
  rw [closedCoordBox_def]; rfl

/-- Symmetric closed box `[-M, M]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedEuclidBox (d : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-M) M}

lemma closedEuclidBox_def (d : ℕ) (M : ℝ) :
    closedEuclidBox d M =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (-M) M} := by rfl

@[simp, grind =]
lemma mem_closedEuclidBox_iff {d : ℕ} {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedEuclidBox d M ↔ ∀ i : Fin d, x i ∈ Set.Icc (-M) M := by
  rw [closedEuclidBox_def]; rfl

/-! ### Univariate Depth-2 ReLU Interpolation Network (`d = 1`) -/

namespace ANN

/-- Depth-2 chain realizing `Real.reluInterp1D 0 1 K φ`. -/
noncomputable def interp1DReluChain (K : ℕ) (φ : ℝ → ℝ) : ANNChain 1 1 :=
  ANNChain.cons
    ⟨Matrix.of fun (_ : Fin K) (_ : Fin 1) ↦ (1 : ℝ),
      fun (k : Fin K) ↦ -Real.gridKnot 0 1 K k.val⟩
    (ANNChain.single
      ⟨Matrix.of fun (_ : Fin 1) (k : Fin K) ↦ Real.gridSlopeDiff 0 1 K φ k.val,
        fun _ ↦ φ 0⟩)

/-- Depth-2 ReLU network realizing `Real.reluInterp1D 0 1 K φ` with hidden width `K` and
parameter count `3 * K + 1`. -/
noncomputable def interp1DRelu (K : ℕ) (φ : ℝ → ℝ) : ANN :=
  ANN.mk 1 1 (interp1DReluChain K φ)

lemma interp1DRelu_def (K : ℕ) (φ : ℝ → ℝ) :
    interp1DRelu K φ = ANN.mk 1 1 (interp1DReluChain K φ) := by rfl

@[simp, grind =] lemma inDim_interp1DRelu (K : ℕ) (φ : ℝ → ℝ) :
    (interp1DRelu K φ).inDim = 1 := by rfl

@[simp, grind =] lemma outDim_interp1DRelu (K : ℕ) (φ : ℝ → ℝ) :
    (interp1DRelu K φ).outDim = 1 := by rfl

@[simp, grind =] lemma length_interp1DRelu (K : ℕ) (φ : ℝ → ℝ) :
    (interp1DRelu K φ).length = 2 := by rfl

@[simp, grind =] lemma dimAt_interp1DRelu_one (K : ℕ) (φ : ℝ → ℝ) :
    (interp1DRelu K φ).dimAt 1 = K := by rfl

/-- Parameter count `3 * K + 1` of `ANN.interp1DRelu K φ`. -/
lemma paramCount_interp1DRelu (K : ℕ) (φ : ℝ → ℝ) :
    (interp1DRelu K φ).paramCount = 3 * K + 1 := by
  rw [interp1DRelu_def, paramCount_mk]
  simp only [interp1DReluChain, ANNChain.paramCount_cons, ANNChain.paramCount_single]
  ring

/-- Strictly positive layer dimensions of `ANN.interp1DRelu K φ` when `1 ≤ K`. -/
lemma hasPosDims_interp1DRelu {K : ℕ} (hK : 1 ≤ K) (φ : ℝ → ℝ) :
    (interp1DRelu K φ).HasPosDims := by
  rw [hasPosDims_iff, length_interp1DRelu]
  intro k hk
  match k with
  | 0 => rw [dimAt_zero, inDim_interp1DRelu]; exact Nat.one_pos
  | 1 => rw [dimAt_interp1DRelu_one]; exact hK
  | 2 => rw [← length_interp1DRelu K φ, dimAt_length, outDim_interp1DRelu]; exact Nat.one_pos
  | _ + 3 => omega

/-- Exact agreement between `ANN.interp1DRelu K φ` under `relu` and
`Real.reluInterp1D 0 1 K φ`. -/
theorem realizeAt_interp1DRelu_eq_reluInterp1D (K : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    (interp1DRelu K φ).realizeAt relu (inDim_interp1DRelu K φ) (outDim_interp1DRelu K φ)
        ![t] 0 =
      Real.reluInterp1D 0 1 K φ t := by
  rw [realizeAt_apply]
  change (ANN.mk 1 1 (interp1DReluChain K φ)).realize relu ![t] 0 = _
  rw [realize_mk]
  simp only [interp1DReluChain, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    multidimAct_apply, Fin.sum_univ_one, Real.reluInterp1D_def]
  have ht0 : (![t] : Fin 1 → ℝ) 0 = t := rfl
  simp only [ht0, one_mul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [relu_def, Real.relu_def, max_comm, ← sub_eq_add_neg]

end ANN

/-! ### Partition of Unity and Shifted-Grid Trifling-Set Avoidance -/

/-- Piecewise-linear 1D trapezoid bump
`relu(8u - 1) - relu(8u - 2) - relu(8u - 6) + relu(8u - 7)`, supported on `(1/8, 7/8)` and
identically `1` on `[1/4, 3/4]`. -/
noncomputable def trapBump (u : ℝ) : ℝ :=
  relu (8 * u - 1) - relu (8 * u - 2) - relu (8 * u - 6) + relu (8 * u - 7)

lemma trapBump_def (u : ℝ) :
    trapBump u = relu (8 * u - 1) - relu (8 * u - 2) - relu (8 * u - 6) + relu (8 * u - 7) := by
  rfl

private lemma trapBump_mem_Icc (u : ℝ) : trapBump u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [trapBump_def, relu_def, relu_def, relu_def, relu_def]
  rcases le_total u (1 / 8 : ℝ) with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]; norm_num
  · rcases le_total u (1 / 4 : ℝ) with h2 | h2
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rcases le_total u (3 / 4 : ℝ) with h3 | h3
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rcases le_total u (7 / 8 : ℝ) with h4 | h4
        · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_right (by linarith)]; exact ⟨by linarith, by linarith⟩
        · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩

lemma trapBump_nonneg (u : ℝ) : 0 ≤ trapBump u := (trapBump_mem_Icc u).1

lemma trapBump_le_one (u : ℝ) : trapBump u ≤ 1 := (trapBump_mem_Icc u).2

lemma trapBump_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 8) : trapBump u = 0 := by
  rw [trapBump_def, relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith),
    relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]; ring

lemma trapBump_eq_zero_of_ge {u : ℝ} (hu : 7 / 8 ≤ u) : trapBump u = 0 := by
  rw [trapBump_def, relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith),
    relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith)]; ring

lemma trapBump_eq_one_of_mem {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) : trapBump u = 1 := by
  rw [trapBump_def, relu_eq_self_of_nonneg (by linarith [hu.1]),
    relu_eq_self_of_nonneg (by linarith [hu.1]), relu_eq_zero_of_nonpos (by linarith [hu.2]),
    relu_eq_zero_of_nonpos (by linarith [hu.2])]; ring

lemma mem_Ioo_of_trapBump_pos {u : ℝ} (hu : 0 < trapBump u) : 1 / 8 < u ∧ u < 7 / 8 := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle; linarith [trapBump_eq_zero_of_le hle]
  · by_contra hge; push Not at hge; linarith [trapBump_eq_zero_of_ge hge]

/-- Binary 1D partition-of-unity weight: `w₀(K, t) = ∑_{r < K} trapBump(K t - r)` when
`b = false`, and `w₁(K, t) = 1 - w₀(K, t)` when `b = true`. -/
noncomputable def gridWeight (K : ℕ) (b : Bool) (t : ℝ) : ℝ :=
  if b then 1 - ∑ r ∈ Finset.range K, trapBump ((K : ℝ) * t - (r : ℝ))
  else ∑ r ∈ Finset.range K, trapBump ((K : ℝ) * t - (r : ℝ))

lemma gridWeight_def (K : ℕ) (b : Bool) (t : ℝ) :
    gridWeight K b t =
      if b then 1 - ∑ r ∈ Finset.range K, trapBump ((K : ℝ) * t - (r : ℝ))
      else ∑ r ∈ Finset.range K, trapBump ((K : ℝ) * t - (r : ℝ)) := by rfl

@[simp, grind =] lemma gridWeight_false (K : ℕ) (t : ℝ) :
    gridWeight K false t = ∑ r ∈ Finset.range K, trapBump ((K : ℝ) * t - (r : ℝ)) := by rfl

@[simp, grind =] lemma gridWeight_true (K : ℕ) (t : ℝ) :
    gridWeight K true t = 1 - ∑ r ∈ Finset.range K, trapBump ((K : ℝ) * t - (r : ℝ)) := by rfl

lemma gridWeight_false_add_true (K : ℕ) (t : ℝ) :
    gridWeight K false t + gridWeight K true t = 1 := by
  simp only [gridWeight_false, gridWeight_true]; ring

private lemma sum_trapBump_le_one (K : ℕ) (t : ℝ) :
    ∑ r ∈ Finset.range K, trapBump ((K : ℝ) * t - (r : ℝ)) ≤ 1 := by
  by_cases hpos : ∃ r ∈ Finset.range K, 0 < trapBump ((K : ℝ) * t - (r : ℝ))
  · rcases hpos with ⟨r₀, hr₀, hgt⟩
    have hr₀_mem := mem_Ioo_of_trapBump_pos hgt
    have hzero : ∀ r ∈ Finset.range K, r ≠ r₀ → trapBump ((K : ℝ) * t - (r : ℝ)) = 0 := by
      intro r _ hne; by_contra hnz
      have hr_mem := mem_Ioo_of_trapBump_pos (lt_of_le_of_ne (trapBump_nonneg _) (Ne.symm hnz))
      have hlt1 : (r : ℝ) < (r₀ : ℝ) + 1 := by linarith [hr₀_mem.2, hr_mem.1]
      have hlt2 : (r₀ : ℝ) < (r : ℝ) + 1 := by linarith [hr₀_mem.1, hr_mem.2]
      have hn1 : r < r₀ + 1 := by exact_mod_cast hlt1
      have hn2 : r₀ < r + 1 := by exact_mod_cast hlt2
      omega
    rw [Finset.sum_eq_single r₀ (fun r hr hne ↦ hzero r hr hne) (fun hnot ↦ (hnot hr₀).elim)]
    exact trapBump_le_one _
  · push Not at hpos
    exact le_trans (Finset.sum_nonpos fun r hr ↦ hpos r hr) zero_le_one

lemma gridWeight_nonneg (K : ℕ) (b : Bool) (t : ℝ) : 0 ≤ gridWeight K b t := by
  cases b
  · rw [gridWeight_false]; exact Finset.sum_nonneg fun _ _ ↦ trapBump_nonneg _
  · rw [gridWeight_true]; linarith [sum_trapBump_le_one K t]

lemma gridWeight_le_one (K : ℕ) (b : Bool) (t : ℝ) : gridWeight K b t ≤ 1 := by
  cases b
  · rw [gridWeight_false]; exact sum_trapBump_le_one K t
  · rw [gridWeight_true]
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.range K) ↦
      trapBump_nonneg ((K : ℝ) * t - r)]

lemma abs_gridWeight_le_one (K : ℕ) (b : Bool) (t : ℝ) : |gridWeight K b t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [gridWeight_nonneg K b t], gridWeight_le_one K b t⟩

/-- Tensor-product partition-of-unity weight `∏ i, gridWeight K (b i) (x i)` for
`b : Fin d → Bool`. -/
noncomputable def prodGridWeight {d : ℕ} (K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, gridWeight K (b i) (x i)

lemma prodGridWeight_def {d : ℕ} (K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) :
    prodGridWeight K b x = ∏ i : Fin d, gridWeight K (b i) (x i) := by rfl

lemma prodGridWeight_nonneg {d : ℕ} (K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) :
    0 ≤ prodGridWeight K b x := by
  rw [prodGridWeight_def]; exact Finset.prod_nonneg fun i _ ↦ gridWeight_nonneg K (b i) (x i)

lemma prodGridWeight_le_one {d : ℕ} (K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) :
    prodGridWeight K b x ≤ 1 := by
  rw [prodGridWeight_def]
  exact Finset.prod_le_one₀ (fun i _ ↦ gridWeight_nonneg K (b i) (x i))
    (fun i _ ↦ gridWeight_le_one K (b i) (x i))

/-- Partition-of-unity identity `∑ b, prodGridWeight K b x = 1` on `ℝ^d`. -/
theorem sum_prodGridWeight (d K : ℕ) (x : Fin d → ℝ) :
    ∑ b : Fin d → Bool, prodGridWeight K b x = 1 := by
  simp_rw [prodGridWeight_def]
  rw [← Fintype.prod_sum (fun i c ↦ gridWeight K c (x i))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  exact gridWeight_false_add_true K (x i)

/-- Shifted coordinate map `t ↦ (K * t + (if b then 1/2 else 0)) / (K + 1)`. -/
noncomputable def shiftCoord (K : ℕ) (b : Bool) (t : ℝ) : ℝ :=
  ((K : ℝ) * t + if b then 1 / 2 else 0) / ((K + 1 : ℕ) : ℝ)

lemma shiftCoord_def (K : ℕ) (b : Bool) (t : ℝ) :
    shiftCoord K b t = ((K : ℝ) * t + if b then 1 / 2 else 0) / ((K + 1 : ℕ) : ℝ) := by rfl

lemma shiftCoord_mem_Icc (K : ℕ) (b : Bool) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shiftCoord K b t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [shiftCoord_def]
  have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hshift : (if b then (1 / 2 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    cases b <;> norm_num
  refine ⟨div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg K) ht.1) hshift.1) hK1.le,
    (div_le_one hK1).mpr ?_⟩
  push_cast; nlinarith [ht.2, hshift.2]

/-- Core trifling-set avoidance lemma: whenever `gridWeight K b t > 0`, the shifted coordinate
`shiftCoord K b t` avoids `triflingSet1D (K + 1) (1 / (8 * (K + 1)))`. -/
theorem shiftCoord_not_mem_triflingSet1D {K : ℕ} (hK : 1 ≤ K) (b : Bool) {t : ℝ}
    (hw : 0 < gridWeight K b t) :
    shiftCoord K b t ∉ triflingSet1D (K + 1) (1 / (8 * ((K + 1 : ℕ) : ℝ))) := by
  intro hmem
  rw [triflingSet1D_def] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨m, hm, hm_ioo⟩
  rw [Finset.mem_Ico] at hm
  have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hprod : ((K + 1 : ℕ) : ℝ) * shiftCoord K b t =
      (K : ℝ) * t + if b then 1 / 2 else 0 := by
    rw [shiftCoord_def]; field_simp [hK1.ne']
  have hm_lo : (m : ℝ) - 1 / 8 < (K : ℝ) * t + if b then 1 / 2 else 0 := by
    rw [← hprod]
    have hmul := mul_lt_mul_of_pos_left hm_ioo.1 hK1
    have hrhs : ((K + 1 : ℕ) : ℝ) * ((m : ℝ) / ((K + 1 : ℕ) : ℝ) -
        1 / (8 * ((K + 1 : ℕ) : ℝ))) = (m : ℝ) - 1 / 8 := by field_simp [hK1.ne']
    linarith
  have hm_hi : (K : ℝ) * t + (if b then 1 / 2 else 0) < (m : ℝ) := by
    rw [← hprod]
    have hmul := mul_lt_mul_of_pos_left hm_ioo.2 hK1
    have hrhs : ((K + 1 : ℕ) : ℝ) * ((m : ℝ) / ((K + 1 : ℕ) : ℝ)) = (m : ℝ) := by
      field_simp [hK1.ne']
    linarith
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hm_lo hm_hi
    rw [gridWeight_false] at hw
    obtain ⟨r, _, hrpos⟩ : ∃ r ∈ Finset.range K, 0 < trapBump ((K : ℝ) * t - (r : ℝ)) := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_nonpos fun r hr ↦ hnone r hr]
    have hIoo := mem_Ioo_of_trapBump_pos hrpos
    have hn1 : r < m := by exact_mod_cast (by linarith [hIoo.1, hm_hi] : (r : ℝ) < m)
    have hn2 : m < r + 1 := by exact_mod_cast (by linarith [hIoo.2, hm_lo] : (m : ℝ) < r + 1)
    omega
  · simp only [↓reduceIte] at hm_lo hm_hi
    rw [gridWeight_true] at hw
    have hr_mem : m - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hr_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm.1]; simp
    have htrap : trapBump ((K : ℝ) * t - ((m - 1 : ℕ) : ℝ)) = 1 :=
      trapBump_eq_one_of_mem ⟨by rw [hr_cast]; linarith, by rw [hr_cast]; linarith⟩
    have hsingle := Finset.single_le_sum
      (fun r (_ : r ∈ Finset.range K) ↦ trapBump_nonneg ((K : ℝ) * t - (r : ℝ))) hr_mem
    linarith

/-- Vector shift map `x ↦ (shiftCoord K (b i) (x i))_i` on `Fin d → ℝ`. -/
noncomputable def shiftVec {d : ℕ} (K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ shiftCoord K (b i) (x i)

lemma shiftVec_def {d : ℕ} (K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) :
    shiftVec K b x = fun i ↦ shiftCoord K (b i) (x i) := by rfl

@[simp, grind =]
lemma shiftVec_apply {d : ℕ} (K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) (i : Fin d) :
    shiftVec K b x i = shiftCoord K (b i) (x i) := by rfl

lemma shiftVec_mem_unitCube {d : ℕ} (K : ℕ) (b : Fin d → Bool) {x : Fin d → ℝ}
    (hx : x ∈ unitCoordCube d) :
    WithLp.toLp 2 (shiftVec K b x) ∈ unitCube d := by
  rw [mem_unitCoordCube_iff] at hx; intro i; exact shiftCoord_mem_Icc K (b i) (hx i)

/-- Vector trifling-set avoidance whenever every coordinate weight `gridWeight K (b i) (x i)` is
strictly positive. -/
lemma shiftVec_not_mem_triflingSet {d K : ℕ} (hK : 1 ≤ K) (b : Fin d → Bool) {x : Fin d → ℝ}
    (hw : ∀ i : Fin d, 0 < gridWeight K (b i) (x i)) :
    WithLp.toLp 2 (shiftVec K b x) ∉
      triflingSet d (K + 1) (1 / (8 * ((K + 1 : ℕ) : ℝ))) := by
  intro hmem
  rw [triflingSet_def] at hmem
  rcases Set.mem_iUnion.mp hmem.2 with ⟨i, hi⟩
  exact shiftCoord_not_mem_triflingSet1D hK (b i) (hw i) hi

/-- Clamped coordinate center decoded from flat index `idx` on the shifted grid of resolution
`K + 1`. Always lies inside `unitCoordCube d`. -/
noncomputable def clampedGridCenter {d : ℕ} (K : ℕ) (b : Fin d → Bool) (idx : ℕ) :
    Fin d → ℝ :=
  fun i ↦ max 0 (min 1
    ((((decodeGridIndex d (K + 1) idx i : ℕ) : ℝ) - if b i then 1 / 2 else 0) / (K : ℝ)))

lemma clampedGridCenter_def {d : ℕ} (K : ℕ) (b : Fin d → Bool) (idx : ℕ) :
    clampedGridCenter K b idx =
      fun i ↦ max 0 (min 1
        ((((decodeGridIndex d (K + 1) idx i : ℕ) : ℝ) -
          if b i then 1 / 2 else 0) / (K : ℝ))) := by
  rfl

lemma clampedGridCenter_mem_unitCoordCube {d : ℕ} (K : ℕ) (b : Fin d → Bool) (idx : ℕ) :
    clampedGridCenter K b idx ∈ unitCoordCube d := by
  rw [mem_unitCoordCube_iff, clampedGridCenter_def]
  intro _; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma abs_clampUnit_sub_clampUnit_le (a b : ℝ) :
    |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |a - b| := by
  have h : ∀ x y : ℝ, max (0 : ℝ) (min 1 x) - max (0 : ℝ) (min 1 y) ≤ |x - y| := fun x y ↦ by
    have hmin : min (1 : ℝ) x ≤ min (1 : ℝ) y + |x - y| := by
      rcases le_total 1 y with hy | hy
      · rw [min_eq_left hy]; linarith [min_le_left (1 : ℝ) x, abs_nonneg (x - y)]
      · rw [min_eq_right hy]; linarith [min_le_right (1 : ℝ) x, le_abs_self (x - y)]
    have hmax : max (0 : ℝ) (min 1 x) ≤ max (0 : ℝ) (min 1 y) + |x - y| :=
      max_le (by linarith [le_max_left (0 : ℝ) (min 1 y), abs_nonneg (x - y)])
        (by linarith [le_max_right (0 : ℝ) (min 1 y)])
    linarith
  exact abs_le.mpr ⟨by linarith [h b a, abs_sub_comm a b], h a b⟩

/-- Coordinate distance bound `|x i - clampedGridCenter K b idx i| ≤ 1 / K` on
`unitCoordCube d`. -/
lemma abs_sub_clampedGridCenter_le {d K : ℕ} (hK : 1 ≤ K) (b : Fin d → Bool) {x : Fin d → ℝ}
    (hx : x ∈ unitCoordCube d) :
    let q : Fin d → ℕ := fun i ↦ gridIdx (K + 1) (shiftCoord K (b i) (x i))
    ∀ i : Fin d, |x i - clampedGridCenter K b (flatGridIndex (K + 1) q) i| ≤ 1 / (K : ℝ) := by
  intro q i
  rw [mem_unitCoordCube_iff] at hx
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hdec : decodeGridIndex d (K + 1) (flatGridIndex (K + 1) q) i = q i :=
    decodeGridIndex_flatGridIndex (fun j ↦ gridIdx_lt (by omega) _) i
  have hgrid := abs_sub_gridIdx_div_le (by omega : 1 ≤ K + 1) (shiftCoord_mem_Icc K (b i) (hx i))
  have hprod : ((K + 1 : ℕ) : ℝ) * shiftCoord K (b i) (x i) =
      (K : ℝ) * x i + if b i then 1 / 2 else 0 := by rw [shiftCoord_def]; field_simp [hK1pos.ne']
  have hmul : |(K : ℝ) * x i + (if b i then 1 / 2 else 0) - (q i : ℝ)| ≤ 1 := by
    have heq : ((K + 1 : ℕ) : ℝ) * (shiftCoord K (b i) (x i) - (q i : ℝ) / ((K + 1 : ℕ) : ℝ)) =
        (K : ℝ) * x i + (if b i then 1 / 2 else 0) - (q i : ℝ) := by
      rw [mul_sub, hprod]; field_simp [hK1pos.ne']
    rw [← heq, abs_mul, abs_of_pos hK1pos]
    calc ((K + 1 : ℕ) : ℝ) * |shiftCoord K (b i) (x i) - (q i : ℝ) / ((K + 1 : ℕ) : ℝ)|
        ≤ ((K + 1 : ℕ) : ℝ) * (1 / ((K + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hgrid hK1pos.le
      _ = 1 := by field_simp [hK1pos.ne']
  set y : ℝ := (((q i : ℕ) : ℝ) - if b i then 1 / 2 else 0) / (K : ℝ)
  have hxy : |x i - y| ≤ 1 / (K : ℝ) := by
    have heq : x i - y = ((K : ℝ) * x i + (if b i then 1 / 2 else 0) - (q i : ℝ)) / (K : ℝ) := by
      dsimp only [y]; field_simp [hKpos.ne']; ring
    rw [heq, abs_div, abs_of_pos hKpos, div_le_div_iff_of_pos_right hKpos]
    exact hmul
  have hx_clamp : max (0 : ℝ) (min 1 (x i)) = x i := by
    rw [min_eq_right (hx i).2, max_eq_right (hx i).1]
  have hcenter : clampedGridCenter K b (flatGridIndex (K + 1) q) i = max (0 : ℝ) (min 1 y) := by
    rw [clampedGridCenter_def]; dsimp only; rw [hdec]
  rw [hcenter, ← hx_clamp]
  exact le_trans (abs_clampUnit_sub_clampUnit_le (x i) y) hxy

/-! ### ReLU Networks for Partition-of-Unity Weights and Shifted Table Lookup -/

namespace ANN

/-- Depth-2 chain realizing `gridWeight K b : ℝ → ℝ` with hidden width `K * 4`. -/
noncomputable def gridWeight1DReluChain (K : ℕ) (b : Bool) : ANNChain 1 1 :=
  ANNChain.cons
    ⟨Matrix.of fun (_ : Fin (K * 4)) (_ : Fin 1) ↦ 8 * (K : ℝ),
      fun row ↦
        let p := finProdFinEquiv.symm row;
        (-8) * (p.1.val : ℝ) -
          (if p.2 = (0 : Fin 4) then 1 else if p.2 = 1 then 2 else if p.2 = 2 then 6 else 7)⟩
    (ANNChain.single
      ⟨Matrix.of fun (_ : Fin 1) (row : Fin (K * 4)) ↦
          let p := finProdFinEquiv.symm row;
          (if b then (-1 : ℝ) else 1) *
            (if p.2 = (0 : Fin 4) then 1
             else if p.2 = 1 then -1 else if p.2 = 2 then -1 else 1),
        fun _ ↦ if b then 1 else 0⟩)

/-- Depth-2 ReLU network `ℝ¹ → ℝ¹` realizing `gridWeight K b` with hidden width `K * 4`. -/
noncomputable def gridWeight1DRelu (K : ℕ) (b : Bool) : ANN :=
  ANN.mk 1 1 (gridWeight1DReluChain K b)

lemma gridWeight1DRelu_def (K : ℕ) (b : Bool) :
    gridWeight1DRelu K b = ANN.mk 1 1 (gridWeight1DReluChain K b) := by rfl

@[simp, grind =] lemma inDim_gridWeight1DRelu (K : ℕ) (b : Bool) :
    (gridWeight1DRelu K b).inDim = 1 := by rfl

@[simp, grind =] lemma outDim_gridWeight1DRelu (K : ℕ) (b : Bool) :
    (gridWeight1DRelu K b).outDim = 1 := by rfl

@[simp, grind =] lemma length_gridWeight1DRelu (K : ℕ) (b : Bool) :
    (gridWeight1DRelu K b).length = 2 := by rw [gridWeight1DRelu_def]; rfl

@[simp, grind =] lemma dimAt_gridWeight1DRelu_one (K : ℕ) (b : Bool) :
    (gridWeight1DRelu K b).dimAt 1 = K * 4 := by rw [gridWeight1DRelu_def]; rfl

/-- Strictly positive layer dimensions of `ANN.gridWeight1DRelu K b` when `1 ≤ K`. -/
lemma hasPosDims_gridWeight1DRelu {K : ℕ} (hK : 1 ≤ K) (b : Bool) :
    (gridWeight1DRelu K b).HasPosDims := by
  rw [hasPosDims_iff, length_gridWeight1DRelu]
  intro k hk
  match k with
  | 0 => rw [dimAt_zero, inDim_gridWeight1DRelu]; exact Nat.one_pos
  | 1 => rw [dimAt_gridWeight1DRelu_one]; exact Nat.mul_pos hK (by decide)
  | 2 =>
    rw [← length_gridWeight1DRelu K b, dimAt_length, outDim_gridWeight1DRelu]; exact Nat.one_pos
  | _ + 3 => omega

/-- Exact realization of `ANN.gridWeight1DRelu K b` under `relu`. -/
theorem realizeAt_gridWeight1DRelu (K : ℕ) (b : Bool) (t : ℝ) :
    (gridWeight1DRelu K b).realizeAt relu (inDim_gridWeight1DRelu K b)
        (outDim_gridWeight1DRelu K b) ![t] 0 =
      gridWeight K b t := by
  rw [realizeAt_apply]
  change (ANN.mk 1 1 (gridWeight1DReluChain K b)).realize relu ![t] 0 = _
  rw [realize_mk]
  simp only [gridWeight1DReluChain, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    multidimAct_apply, Fin.sum_univ_one]
  have ht0 : (![t] : Fin 1 → ℝ) 0 = t := rfl
  simp only [ht0]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have hterm : ∀ r : Fin K,
      ∑ k : Fin 4,
        ((if b then (-1 : ℝ) else 1) *
            (if k = (0 : Fin 4) then 1 else if k = 1 then -1 else if k = 2 then -1 else 1)) *
          relu (8 * (K : ℝ) * t + ((-8) * (r.val : ℝ) -
            (if k = (0 : Fin 4) then 1 else if k = 1 then 2 else if k = 2 then 6 else 7))) =
        (if b then (-1 : ℝ) else 1) * trapBump ((K : ℝ) * t - (r.val : ℝ)) := fun r ↦ by
    simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_neg]
    rw [trapBump_def]
    have h1 : 8 * (K : ℝ) * t + ((-8) * (r.val : ℝ) - 1) =
        8 * ((K : ℝ) * t - r.val) - 1 := by ring
    have h2 : 8 * (K : ℝ) * t + ((-8) * (r.val : ℝ) - 2) =
        8 * ((K : ℝ) * t - r.val) - 2 := by ring
    have h3 : 8 * (K : ℝ) * t + ((-8) * (r.val : ℝ) - 6) =
        8 * ((K : ℝ) * t - r.val) - 6 := by ring
    have h4 : 8 * (K : ℝ) * t + ((-8) * (r.val : ℝ) - 7) =
        8 * ((K : ℝ) * t - r.val) - 7 := by ring
    rw [h1, h2, h3, h4]; cases b <;> simp <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun r ↦ trapBump ((K : ℝ) * t - (r : ℝ))) K]
  cases b <;> simp [gridWeight_def]; ring

/-- Depth-2 vector weight network `ℝ^d → ℝ^d` computing
`(gridWeight K (b i) (x i))_{i : Fin d}`. -/
noncomputable def gridWeightVecRelu (d K : ℕ) (b : Fin d → Bool) : ANN :=
  parallelizeConstInOut 2 1 1 (fun i : Fin d ↦ gridWeight1DRelu K (b i))
    (fun i ↦ length_gridWeight1DRelu K (b i))
    (fun i ↦ inDim_gridWeight1DRelu K (b i))
    (fun i ↦ outDim_gridWeight1DRelu K (b i))

lemma gridWeightVecRelu_def (d K : ℕ) (b : Fin d → Bool) :
    gridWeightVecRelu d K b =
      parallelizeConstInOut 2 1 1 (fun i : Fin d ↦ gridWeight1DRelu K (b i))
        (fun i ↦ length_gridWeight1DRelu K (b i))
        (fun i ↦ inDim_gridWeight1DRelu K (b i))
        (fun i ↦ outDim_gridWeight1DRelu K (b i)) := by rfl

@[simp, grind =] lemma inDim_gridWeightVecRelu (d K : ℕ) (b : Fin d → Bool) :
    (gridWeightVecRelu d K b).inDim = d := by
  rw [gridWeightVecRelu_def, inDim_parallelizeConstInOut, Nat.mul_one]

@[simp, grind =] lemma outDim_gridWeightVecRelu (d K : ℕ) (b : Fin d → Bool) :
    (gridWeightVecRelu d K b).outDim = d := by
  rw [gridWeightVecRelu_def, outDim_parallelizeConstInOut, Nat.mul_one]

@[simp, grind =] lemma length_gridWeightVecRelu (d K : ℕ) (b : Fin d → Bool) :
    (gridWeightVecRelu d K b).length = 2 := by
  rw [gridWeightVecRelu_def]; exact length_parallelizeConstInOut (by decide : 1 ≤ 2) 1 1 _ _ _ _

lemma dimAt_gridWeightVecRelu_one (d K : ℕ) (b : Fin d → Bool) :
    (gridWeightVecRelu d K b).dimAt 1 = d * (K * 4) := by
  rw [gridWeightVecRelu_def]
  exact dimAt_parallelizeConstInOut_of_eq (by decide : 1 ≤ 2) 1 1 (K * 4) _ _ _ _
    (by decide : 1 ≤ 2) (fun i ↦ dimAt_gridWeight1DRelu_one K (b i))

/-- Strictly positive layer dimensions of `ANN.gridWeightVecRelu` when `1 ≤ d` and `1 ≤ K`. -/
lemma hasPosDims_gridWeightVecRelu {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (b : Fin d → Bool) :
    (gridWeightVecRelu d K b).HasPosDims := by
  rw [hasPosDims_iff, length_gridWeightVecRelu]
  intro k hk
  match k with
  | 0 => rw [dimAt_zero, inDim_gridWeightVecRelu]; exact hd
  | 1 => rw [dimAt_gridWeightVecRelu_one]; positivity
  | 2 => rw [← length_gridWeightVecRelu d K b, dimAt_length, outDim_gridWeightVecRelu]; exact hd
  | _ + 3 => omega

/-- Exact coordinatewise realization of `ANN.gridWeightVecRelu` under `relu`. -/
theorem realizeAt_gridWeightVecRelu (d K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) (i : Fin d) :
    (gridWeightVecRelu d K b).realizeAt relu (inDim_gridWeightVecRelu d K b)
        (outDim_gridWeightVecRelu d K b) x i =
      gridWeight K (b i) (x i) := by
  have hgen : ∀ (Φ : ANN) (h : Φ = parallelizeConstInOut 2 1 1
      (fun k : Fin d ↦ gridWeight1DRelu K (b k)) (fun k ↦ length_gridWeight1DRelu K (b k))
      (fun k ↦ inDim_gridWeight1DRelu K (b k)) (fun k ↦ outDim_gridWeight1DRelu K (b k)))
      (hin : Φ.inDim = d) (hout : Φ.outDim = d),
      Φ.realizeAt relu hin hout x i = gridWeight K (b i) (x i) := by
    intro Φ h hin hout; subst h; rw [realizeAt_apply]
    have hinMul : (parallelizeConstInOut 2 1 1 (fun k : Fin d ↦ gridWeight1DRelu K (b k))
        (fun k ↦ length_gridWeight1DRelu K (b k)) (fun k ↦ inDim_gridWeight1DRelu K (b k))
        (fun k ↦ outDim_gridWeight1DRelu K (b k))).inDim = d * 1 :=
      inDim_parallelizeConstInOut 2 1 1 _ _ _ _
    have houtMul : (parallelizeConstInOut 2 1 1 (fun k : Fin d ↦ gridWeight1DRelu K (b k))
        (fun k ↦ length_gridWeight1DRelu K (b k)) (fun k ↦ inDim_gridWeight1DRelu K (b k))
        (fun k ↦ outDim_gridWeight1DRelu K (b k))).outDim = d * 1 :=
      outDim_parallelizeConstInOut 2 1 1 _ _ _ _
    have hcast : castVec hin x =
        castVec hinMul (concatVec (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k)) := by
      ext idx; rw [castVec_apply, castVec_apply]
      obtain ⟨⟨k, j⟩, hj⟩ := finProdFinEquiv.surjective (idx.cast hinMul); fin_cases j
      have hjv : (k : ℕ) = idx.val := by
        have hv := congrArg Fin.val hj
        simp only [finProdFinEquiv_apply_val, zero_add, one_mul] at hv
        exact hv
      rw [← hj, concatVec_apply]; congr 1; exact Fin.ext (by rw [Fin.val_cast, hjv])
    have hpar := realize_parallelizeConstInOut 2 1 1 (fun k : Fin d ↦ gridWeight1DRelu K (b k))
      (fun k ↦ length_gridWeight1DRelu K (b k)) (fun k ↦ inDim_gridWeight1DRelu K (b k))
      (fun k ↦ outDim_gridWeight1DRelu K (b k)) relu (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k)
    have hidx : i.cast hout.symm = (finProdFinEquiv (i, (0 : Fin 1))).cast houtMul.symm :=
      Fin.ext (by simp [finProdFinEquiv_apply_val]; rfl)
    rw [hcast]; change (parallelizeConstInOut 2 1 1 _ _ _ _).realize relu
      (concatVec (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k)) (i.cast hout.symm) = _
    rw [hpar, hidx]; change concatVec _ (finProdFinEquiv (i, (0 : Fin 1))) = _
    rw [concatVec_apply]
    have hvec : (fun _ : Fin 1 ↦ x i) = ![x i] := by ext j; fin_cases j; rfl
    rw [hvec]; exact realizeAt_gridWeight1DRelu K (b i) (x i)
  exact hgen _ (gridWeightVecRelu_def d K b) _ _

/-- ReLU product-weight network `prodGridWeightRelu d K m b` approximating
`prodGridWeight K b`. -/
noncomputable def prodGridWeightRelu (d K m : ℕ) (b : Fin d → Bool) : ANN :=
  concRelu (prodUnitRelu d m) (gridWeightVecRelu d K b)
    (inDim_prodUnitRelu d m) (outDim_gridWeightVecRelu d K b)

lemma prodGridWeightRelu_def (d K m : ℕ) (b : Fin d → Bool) :
    prodGridWeightRelu d K m b =
      concRelu (prodUnitRelu d m) (gridWeightVecRelu d K b)
        (inDim_prodUnitRelu d m) (outDim_gridWeightVecRelu d K b) := by rfl

@[simp, grind =] lemma inDim_prodGridWeightRelu (d K m : ℕ) (b : Fin d → Bool) :
    (prodGridWeightRelu d K m b).inDim = d := by
  rw [prodGridWeightRelu_def, inDim_concRelu, inDim_gridWeightVecRelu]

@[simp, grind =] lemma outDim_prodGridWeightRelu (d K m : ℕ) (b : Fin d → Bool) :
    (prodGridWeightRelu d K m b).outDim = 1 := by
  rw [prodGridWeightRelu_def, outDim_concRelu, outDim_prodUnitRelu]

lemma length_prodGridWeightRelu (d K m : ℕ) (b : Fin d → Bool) :
    (prodGridWeightRelu d K m b).length = (prodUnitRelu d m).length + 2 := by
  rw [prodGridWeightRelu_def, length_concRelu, length_gridWeightVecRelu]

lemma length_prodGridWeightRelu_le (d K m : ℕ) (b : Fin d → Bool) :
    (prodGridWeightRelu d K m b).length ≤ d * (m + 2) + 3 :=
  (length_prodGridWeightRelu d K m b).le.trans
    (Nat.add_le_add_right (length_prodUnitRelu_le d m) 2)

private lemma dimAt_concRelu_of_depthTwo {d : ℕ} (A B : ANN) (hA : A.inDim = d)
    (hB : B.outDim = d) (hBlen : B.length = 2) (k : ℕ) :
    (concRelu A B hA hB).dimAt k =
      if k < 2 then B.dimAt k else if k = 2 then 2 * d else A.dimAt (k - 2) := by
  change ((A.comp (idRelu d) (hA.trans (outDim_idRelu d).symm)).comp B
    ((inDim_comp _ _ _).trans ((inDim_idRelu d).trans hB.symm))).dimAt k = _
  rw [dimAt_comp, hBlen]
  by_cases hk2 : k < 2
  · simp [hk2]
  · rw [ite_eq_right hk2, dimAt_comp, length_idRelu]
    by_cases hkeq2 : k = 2
    · subst hkeq2; simp [dimAt_idRelu_one]
    · simp only [hk2, hkeq2, ↓reduceIte, show ¬ k + 1 - 2 < 2 by omega]
      rw [show k + 1 - 2 + 1 - 2 = k - 2 by omega]

lemma dimAt_prodGridWeightRelu_le (d K m : ℕ) (b : Fin d → Bool) (k : ℕ) (hk : 2 ≤ k) :
    (prodGridWeightRelu d K m b).dimAt k ≤ 2 * d + 10 := by
  rw [prodGridWeightRelu_def, dimAt_concRelu_of_depthTwo _ _ _ _ (length_gridWeightVecRelu d K b),
    ite_eq_right (by omega)]
  split_ifs with hk2
  · omega
  · set j := k - 2
    by_cases hj0 : j = 0
    · rw [hj0, dimAt_zero, inDim_prodUnitRelu]; omega
    · by_cases hjL : j < (prodUnitRelu d m).length
      · exact le_trans ((prodUnitRelu d m).dimAt_le_maxHiddenWidth (by omega) hjL)
          (maxHiddenWidth_prodUnitRelu_le d m)
      · by_cases hjeq : j = (prodUnitRelu d m).length
        · rw [hjeq, dimAt_length, outDim_prodUnitRelu]; omega
        · rw [(prodUnitRelu d m).dimAt_eq_zero_of_gt (by omega)]; omega

lemma dimAt_prodGridWeightRelu_one (d K m : ℕ) (b : Fin d → Bool) :
    (prodGridWeightRelu d K m b).dimAt 1 = d * (K * 4) := by
  rw [prodGridWeightRelu_def, dimAt_concRelu_of_depthTwo _ _ _ _ (length_gridWeightVecRelu d K b)]
  simp [dimAt_gridWeightVecRelu_one]

private lemma hasPosDims_yarotskyIterChain : ∀ k, (yarotskyIterChain k).HasPosDims
  | 0 => (ANNChain.hasPosDims_single _).mpr ⟨Nat.zero_lt_one, Nat.zero_lt_two⟩
  | k + 1 =>
    ANNChain.hasPosDims_comp
      ((ANNChain.hasPosDims_cons _ _).mpr
        ⟨Nat.zero_lt_two, (ANNChain.hasPosDims_single _).mpr ⟨by decide, Nat.zero_lt_two⟩⟩)
      (hasPosDims_yarotskyIterChain k)

private lemma hasPosDims_mulReluChain (B : ℝ) (m : ℕ) : (mulReluChain B m).HasPosDims := by
  have hsq : (yarotskySquareRelu m).HasPosDims :=
    (hasPosDims_mk _ _ _).mpr
      (ANNChain.hasPosDims_comp
        ((ANNChain.hasPosDims_single _).mpr ⟨Nat.zero_lt_two, Nat.zero_lt_one⟩)
        (hasPosDims_yarotskyIterChain m))
  have hpar : ((yarotskySquareChain m).parallel₂ (yarotskySquareChain m) rfl).HasPosDims :=
    hasPosDims_parallel₂ rfl hsq
  have habs : (absSumDiffChain B).HasPosDims :=
    (ANNChain.hasPosDims_cons _ _).mpr
      ⟨Nat.zero_lt_two, (ANNChain.hasPosDims_single _).mpr ⟨by decide, Nat.zero_lt_two⟩⟩
  refine ANNChain.hasPosDims_comp ?_ habs
  exact ANNChain.hasPosDims_comp
    ((ANNChain.hasPosDims_single _).mpr ⟨Nat.zero_lt_two, Nat.zero_lt_one⟩) hpar

private lemma hasPosDims_prodUnitRelu {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (prodUnitRelu d m).HasPosDims := by
  induction d, hd using Nat.le_induction with
  | base =>
    exact (hasPosDims_mk _ _ _).mpr
      ((ANNChain.hasPosDims_single _).mpr ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩)
  | succ j hj ih =>
    have hclip : (clipMulUnitChain m).HasPosDims :=
      ANNChain.hasPosDims_comp
        ((ANNChain.hasPosDims_cons _ _).mpr
          ⟨Nat.zero_lt_one,
            (ANNChain.hasPosDims_single _).mpr ⟨Nat.zero_lt_two, Nat.zero_lt_one⟩⟩)
        (hasPosDims_mulReluChain 1 m)
    rcases j with _ | j'
    · omega
    · refine (hasPosDims_mk _ _ _).mpr (ANNChain.hasPosDims_comp hclip ?_)
      change ((prodUnitRelu (j' + 1) m).parallel₂
        (idReluIter 1 ((prodUnitRelu (j' + 1) m).length - 1)) _).HasPosDims
      exact hasPosDims_parallel₂ _ ih

private lemma hasPosDims_concRelu_of {d : ℕ} (hd : 0 < d) {Φ₁ Φ₂ : ANN}
    (h₁ : Φ₁.inDim = d) (h₂ : Φ₂.outDim = d)
    (hp₁ : Φ₁.HasPosDims) (hp₂ : Φ₂.HasPosDims) :
    (concRelu Φ₁ Φ₂ h₁ h₂).HasPosDims := by
  change (concPsi Φ₁ (idRelu d) Φ₂ (h₁.trans (outDim_idRelu d).symm)
    ((inDim_idRelu d).trans h₂.symm)).HasPosDims
  rw [concPsi_def, comp₃_def]
  exact hasPosDims_comp _ (hasPosDims_comp _ hp₁ (hasPosDims_idRelu hd)) hp₂

/-- Strictly positive layer dimensions of `ANN.prodGridWeightRelu` when `1 ≤ d` and `1 ≤ K`. -/
lemma hasPosDims_prodGridWeightRelu {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (m : ℕ)
    (b : Fin d → Bool) : (prodGridWeightRelu d K m b).HasPosDims := by
  rw [prodGridWeightRelu_def]
  exact hasPosDims_concRelu_of hd _ _
    (hasPosDims_prodUnitRelu hd m) (hasPosDims_gridWeightVecRelu hd hK b)

/-- Global range bound and uniform approximation error for `ANN.prodGridWeightRelu`. -/
theorem realizeAt_prodGridWeightRelu_spec (d K m : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) :
    |(prodGridWeightRelu d K m b).realizeAt relu (inDim_prodGridWeightRelu d K m b)
        (outDim_prodGridWeightRelu d K m b) x 0| ≤ 1 ∧
    |(prodGridWeightRelu d K m b).realizeAt relu (inDim_prodGridWeightRelu d K m b)
        (outDim_prodGridWeightRelu d K m b) x 0 - prodGridWeight K b x| ≤
      (d : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := by
  have hy : (prodGridWeightRelu d K m b).realizeAt relu (inDim_prodGridWeightRelu d K m b)
      (outDim_prodGridWeightRelu d K m b) x 0 =
      (prodUnitRelu d m).realizeAt relu (inDim_prodUnitRelu d m) (outDim_prodUnitRelu d m)
        (fun i : Fin d ↦ gridWeight K (b i) (x i)) 0 := by
    have hgen : ∀ (Φ : ANN) (h : Φ = concRelu (prodUnitRelu d m) (gridWeightVecRelu d K b)
        (inDim_prodUnitRelu d m) (outDim_gridWeightVecRelu d K b))
        (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
        Φ.realizeAt relu hin hout x 0 =
          (prodUnitRelu d m).realizeAt relu (inDim_prodUnitRelu d m) (outDim_prodUnitRelu d m)
            (fun i : Fin d ↦ gridWeight K (b i) (x i)) 0 := by
      intro Φ h hin hout; subst h
      rw [realizeAt_concRelu (prodUnitRelu d m) (gridWeightVecRelu d K b)
        (inDim_prodUnitRelu d m) (outDim_prodUnitRelu d m) hin (outDim_gridWeightVecRelu d K b) x]
      congr 2; ext i; exact realizeAt_gridWeightVecRelu d K b x i
    exact hgen _ (prodGridWeightRelu_def d K m b) _ _
  rw [hy, prodGridWeight_def]
  exact realizeAt_prodUnitRelu_spec d m _ fun i ↦ abs_gridWeight_le_one K (b i) (x i)

/-- Affine shift layer `x ↦ (shiftCoord K (b i) (x i))_i` on `ℝ^d`. -/
noncomputable def shiftLayer (d K : ℕ) (b : Fin d → Bool) : AffineLayer d d where
  weight := Matrix.of fun i j ↦ if i = j then (K : ℝ) / ((K + 1 : ℕ) : ℝ) else 0
  bias := fun i ↦ if b i then 1 / (2 * ((K + 1 : ℕ) : ℝ)) else 0

lemma eval_shiftLayer (d K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) :
    (shiftLayer d K b).eval x = shiftVec K b x := by
  ext i
  simp only [shiftLayer, AffineLayer.eval_def, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    shiftVec_apply, shiftCoord_def]
  have hK1 : (1 + (K : ℝ)) ≠ 0 := by positivity
  cases b i
  · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp; ring
  · simp only [↓reduceIte]; push_cast; field_simp

/-- Depth-2 shifted grid-discretization network `ℝ^d → ℝ^{d + 1}`. -/
noncomputable def shiftedDiscretizeRelu (d K : ℕ) (b : Fin d → Bool) : ANN :=
  (gridDiscretizeRelu d (K + 1) (1 / (8 * ((K + 1 : ℕ) : ℝ)))).comp
    (single (shiftLayer d K b)) (by rw [inDim_gridDiscretizeRelu, outDim_single])

lemma shiftedDiscretizeRelu_def (d K : ℕ) (b : Fin d → Bool) :
    shiftedDiscretizeRelu d K b =
      (gridDiscretizeRelu d (K + 1) (1 / (8 * ((K + 1 : ℕ) : ℝ)))).comp
        (single (shiftLayer d K b)) (by rw [inDim_gridDiscretizeRelu, outDim_single]) := by
  rfl

@[simp, grind =] lemma inDim_shiftedDiscretizeRelu (d K : ℕ) (b : Fin d → Bool) :
    (shiftedDiscretizeRelu d K b).inDim = d := by
  rw [shiftedDiscretizeRelu_def, inDim_comp, inDim_single]

@[simp, grind =] lemma outDim_shiftedDiscretizeRelu (d K : ℕ) (b : Fin d → Bool) :
    (shiftedDiscretizeRelu d K b).outDim = d + 1 := by
  rw [shiftedDiscretizeRelu_def, outDim_comp, outDim_gridDiscretizeRelu]

@[simp, grind =] lemma length_shiftedDiscretizeRelu (d K : ℕ) (b : Fin d → Bool) :
    (shiftedDiscretizeRelu d K b).length = 2 := by
  rw [shiftedDiscretizeRelu_def, length_comp, length_gridDiscretizeRelu, length_single]

lemma dimAt_shiftedDiscretizeRelu_one_le (d K : ℕ) (b : Fin d → Bool) :
    (shiftedDiscretizeRelu d K b).dimAt 1 ≤ 2 * d * (K + 1) := by
  rw [shiftedDiscretizeRelu_def, dimAt_comp, length_single,
    ite_eq_right (by omega : ¬ (1 < 1)), Nat.add_sub_cancel]
  exact le_trans ((gridDiscretizeRelu d (K + 1) _).dimAt_le_maxHiddenWidth le_rfl
    (by rw [length_gridDiscretizeRelu]; omega))
    (maxHiddenWidth_gridDiscretizeRelu_le (by omega) _)

/-- Strictly positive layer dimensions of `ANN.shiftedDiscretizeRelu` when `1 ≤ d`. -/
lemma hasPosDims_shiftedDiscretizeRelu {d K : ℕ} (hd : 1 ≤ d) (b : Fin d → Bool) :
    (shiftedDiscretizeRelu d K b).HasPosDims := by
  rw [shiftedDiscretizeRelu_def]
  refine hasPosDims_comp _ ?_ (by rw [hasPosDims_single]; exact ⟨hd, hd⟩)
  rw [hasPosDims_iff, length_gridDiscretizeRelu]
  intro k hk
  match k with
  | 0 => rw [dimAt_zero, inDim_gridDiscretizeRelu]; exact hd
  | 1 =>
    change 0 < d * (2 * (K + 1 - 1)) + d * 2
    positivity
  | 2 =>
    rw [← length_gridDiscretizeRelu d (K + 1) _, dimAt_length, outDim_gridDiscretizeRelu]
    omega
  | _ + 3 => omega

private lemma realizeAt_shiftedDiscretizeRelu (d K : ℕ) (b : Fin d → Bool) (x : Fin d → ℝ) :
    (shiftedDiscretizeRelu d K b).realizeAt relu
        (inDim_shiftedDiscretizeRelu d K b) (outDim_shiftedDiscretizeRelu d K b) x =
      (gridDiscretizeRelu d (K + 1) (1 / (8 * ((K + 1 : ℕ) : ℝ)))).realizeAt relu
        (inDim_gridDiscretizeRelu d (K + 1) _) (outDim_gridDiscretizeRelu d (K + 1) _)
        (shiftVec K b x) := by
  have hgen : ∀ (Φ : ANN) (h : Φ =
      (gridDiscretizeRelu d (K + 1) (1 / (8 * ((K + 1 : ℕ) : ℝ)))).comp
        (single (shiftLayer d K b)) (by rw [inDim_gridDiscretizeRelu, outDim_single]))
      (hin : Φ.inDim = d) (hout : Φ.outDim = d + 1),
      Φ.realizeAt relu hin hout x =
        (gridDiscretizeRelu d (K + 1) (1 / (8 * ((K + 1 : ℕ) : ℝ)))).realizeAt relu
          (inDim_gridDiscretizeRelu d (K + 1) _) (outDim_gridDiscretizeRelu d (K + 1) _)
          (shiftVec K b x) := by
    intro Φ h hin hout; subst h
    rw [realizeAt_comp _ _ _ relu (inDim_single _) (outDim_single _)
      (inDim_gridDiscretizeRelu d (K + 1) _) (outDim_gridDiscretizeRelu d (K + 1) _) x]
    have hsh : (single (shiftLayer d K b)).realizeAt relu (inDim_single _) (outDim_single _) x =
        shiftVec K b x := by
      change (single (shiftLayer d K b)).realize relu x = _
      rw [realize_single, eval_shiftLayer]
    rw [hsh]
  exact hgen _ (shiftedDiscretizeRelu_def d K b) _ _

/-- Projection matrix selecting coordinate `0` of `(idx, Δ) ∈ ℝ^{d + 1}`. -/
def proj₀Matrix (d : ℕ) : Matrix (Fin 1) (Fin (d + 1)) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

lemma mulVec_proj₀Matrix (d : ℕ) (v : Fin (d + 1) → ℝ) : (proj₀Matrix d).mulVec v = ![v 0] := by
  ext i; fin_cases i; simp [proj₀Matrix, Matrix.mulVec, dotProduct]

/-- Depth-6 clipped table-lookup network `ℝ^{d + 1} → ℝ¹`. -/
noncomputable def clippedTableStage (d K : ℕ) (B : ℝ)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) : ANN :=
  (clipRelu B).comp
    ((tableLookupRelu B T).comp (matrixANN (proj₀Matrix d))
      (by rw [inDim_tableLookupRelu, outDim_matrixANN]))
    (by rw [inDim_clipRelu, outDim_comp, outDim_tableLookupRelu])

lemma clippedTableStage_def (d K : ℕ) (B : ℝ)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    clippedTableStage d K B T =
      (clipRelu B).comp
        ((tableLookupRelu B T).comp (matrixANN (proj₀Matrix d))
          (by rw [inDim_tableLookupRelu, outDim_matrixANN]))
        (by rw [inDim_clipRelu, outDim_comp, outDim_tableLookupRelu]) := by
  rfl

@[simp, grind =] lemma inDim_clippedTableStage (d K : ℕ) (B : ℝ)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (clippedTableStage d K B T).inDim = d + 1 := by
  rw [clippedTableStage_def, inDim_comp, inDim_comp, inDim_matrixANN]

@[simp, grind =] lemma outDim_clippedTableStage (d K : ℕ) (B : ℝ)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (clippedTableStage d K B T).outDim = 1 := by
  rw [clippedTableStage_def, outDim_comp, outDim_clipRelu]

@[simp, grind =] lemma length_clippedTableStage (d K : ℕ) (B : ℝ)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (clippedTableStage d K B T).length = 6 := by
  rw [clippedTableStage_def, length_comp, length_comp, length_clipRelu, length_tableLookupRelu,
    length_matrixANN]

lemma maxHiddenWidth_clippedTableStage_le (d K : ℕ) (B : ℝ)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (clippedTableStage d K B T).maxHiddenWidth ≤ 4 * (Nat.sqrt ((K + 1) ^ d) + 1) + 2 := by
  rw [clippedTableStage_def, maxHiddenWidth_comp, maxHiddenWidth_comp, maxHiddenWidth_clipRelu,
    maxHiddenWidth_matrixANN, max_zero]
  have ht := maxHiddenWidth_tableLookupRelu_le B T; omega

/-- Strictly positive layer dimensions of `ANN.clippedTableStage`. -/
lemma hasPosDims_clippedTableStage (d K : ℕ) (B : ℝ)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (clippedTableStage d K B T).HasPosDims := by
  rw [clippedTableStage_def]
  have hclip : (clipRelu B).HasPosDims := by
    rw [hasPosDims_iff, length_clipRelu]
    intro k hk
    match k with
    | 0 => rw [dimAt_zero, inDim_clipRelu]; exact Nat.one_pos
    | 1 => rw [dimAt_clipRelu_one]; decide
    | 2 => rw [← length_clipRelu B, dimAt_length, outDim_clipRelu]; exact Nat.one_pos
    | _ + 3 => omega
  have hproj : (matrixANN (proj₀Matrix d)).HasPosDims := by
    rw [hasPosDims_matrixANN]; exact ⟨Nat.succ_pos d, Nat.one_pos⟩
  have htab : (tableLookupRelu B T).HasPosDims := by
    rw [hasPosDims_iff, length_tableLookupRelu]
    have hW : 1 ≤ Nat.sqrt ((K + 1) ^ d) + 1 := Nat.succ_pos _
    intro k hk
    match k with
    | 0 => rw [dimAt_zero, inDim_tableLookupRelu]; exact Nat.one_pos
    | 1 => change 0 < (Nat.sqrt ((K + 1) ^ d) + 1) * 4 + 2; positivity
    | 2 => change 0 < (Nat.sqrt ((K + 1) ^ d) + 1) + 2; positivity
    | 3 =>
      change 0 < (Nat.sqrt ((K + 1) ^ d) + 1) + (Nat.sqrt ((K + 1) ^ d) + 1) * 3
      positivity
    | 4 => change 0 < 1 * (Nat.sqrt ((K + 1) ^ d) + 1); positivity
    | 5 =>
      rw [← length_tableLookupRelu B T, dimAt_length, outDim_tableLookupRelu]
      exact Nat.one_pos
    | _ + 6 => omega
  exact hasPosDims_comp _ hclip (hasPosDims_comp _ htab hproj)

private lemma realizeAt_clippedTableStage (d K : ℕ) (B : ℝ)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    (v : Fin (d + 1) → ℝ) :
    (clippedTableStage d K B T).realizeAt relu
        (inDim_clippedTableStage d K B T) (outDim_clippedTableStage d K B T) v =
      (clipRelu B).realizeAt relu (inDim_clipRelu B) (outDim_clipRelu B)
        ((tableLookupRelu B T).realizeAt relu (inDim_tableLookupRelu B T)
          (outDim_tableLookupRelu B T) ![v 0]) := by
  have hgen : ∀ (Φ : ANN) (h : Φ =
      (clipRelu B).comp
        ((tableLookupRelu B T).comp (matrixANN (proj₀Matrix d))
          (by rw [inDim_tableLookupRelu, outDim_matrixANN]))
        (by rw [inDim_clipRelu, outDim_comp, outDim_tableLookupRelu]))
      (hin : Φ.inDim = d + 1) (hout : Φ.outDim = 1),
      Φ.realizeAt relu hin hout v =
        (clipRelu B).realizeAt relu (inDim_clipRelu B) (outDim_clipRelu B)
          ((tableLookupRelu B T).realizeAt relu (inDim_tableLookupRelu B T)
            (outDim_tableLookupRelu B T) ![v 0]) := by
    intro Φ h hin hout; subst h
    rw [realizeAt_comp _ _ _ relu (by rw [inDim_comp, inDim_matrixANN])
      (by rw [outDim_comp, outDim_tableLookupRelu]) (inDim_clipRelu B) (outDim_clipRelu B) v]
    rw [realizeAt_comp _ _ _ relu (inDim_matrixANN (proj₀Matrix d))
      (outDim_matrixANN (proj₀Matrix d)) (inDim_tableLookupRelu B T) (outDim_tableLookupRelu B T)
      v]
    have hproj : (matrixANN (proj₀Matrix d)).realizeAt relu
        (inDim_matrixANN (proj₀Matrix d)) (outDim_matrixANN (proj₀Matrix d)) v = ![v 0] := by
      change (matrixANN (proj₀Matrix d)).realize relu v = _
      rw [realize_matrixANN, mulVec_proj₀Matrix]
    rw [hproj]
  exact hgen _ (clippedTableStage_def d K B T) _ _

/-- Depth-8 shifted table-lookup and clipping network `ℝ^d → ℝ¹`: globally bounded by `B`
everywhere on `ℝ^d`, and exact on `x ∈ [0, 1]^d` whenever `∀ i, 0 < gridWeight K (b i) (x i)`. -/
noncomputable def shiftedLookupRelu (d K : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) : ANN :=
  concRelu (clippedTableStage d K B T) (shiftedDiscretizeRelu d K b)
    (inDim_clippedTableStage d K B T) (outDim_shiftedDiscretizeRelu d K b)

lemma shiftedLookupRelu_def (d K : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    shiftedLookupRelu d K B b T =
      concRelu (clippedTableStage d K B T) (shiftedDiscretizeRelu d K b)
        (inDim_clippedTableStage d K B T) (outDim_shiftedDiscretizeRelu d K b) := by
  rfl

@[simp, grind =] lemma inDim_shiftedLookupRelu (d K : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (shiftedLookupRelu d K B b T).inDim = d := by
  rw [shiftedLookupRelu_def, inDim_concRelu, inDim_shiftedDiscretizeRelu]

@[simp, grind =] lemma outDim_shiftedLookupRelu (d K : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (shiftedLookupRelu d K B b T).outDim = 1 := by
  rw [shiftedLookupRelu_def, outDim_concRelu, outDim_clippedTableStage]

@[simp, grind =] lemma length_shiftedLookupRelu (d K : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (shiftedLookupRelu d K B b T).length = 8 := by
  rw [shiftedLookupRelu_def, length_concRelu, length_clippedTableStage,
    length_shiftedDiscretizeRelu]

lemma dimAt_shiftedLookupRelu_le (d K : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k < 8) :
    (shiftedLookupRelu d K B b T).dimAt k ≤
      2 * d * (K + 1) + 4 * (Nat.sqrt ((K + 1) ^ d) + 1) + 2 * (d + 1) + 2 := by
  rw [shiftedLookupRelu_def,
    dimAt_concRelu_of_depthTwo _ _ _ _ (length_shiftedDiscretizeRelu d K b)]
  split_ifs with hk2 hkeq2
  · have : k = 1 := by omega
    subst this; exact le_trans (dimAt_shiftedDiscretizeRelu_one_le d K b) (by omega)
  · omega
  · have hlt6 : k - 2 < (clippedTableStage d K B T).length := by
      rw [length_clippedTableStage]; omega
    exact le_trans ((clippedTableStage d K B T).dimAt_le_maxHiddenWidth (by omega) hlt6)
      (le_trans (maxHiddenWidth_clippedTableStage_le d K B T) (by omega))

/-- Strictly positive layer dimensions of `ANN.shiftedLookupRelu` when `1 ≤ d`. -/
lemma hasPosDims_shiftedLookupRelu {d K : ℕ} (hd : 1 ≤ d) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (shiftedLookupRelu d K B b T).HasPosDims := by
  rw [shiftedLookupRelu_def]
  exact hasPosDims_concRelu_of (by omega) _ _
    (hasPosDims_clippedTableStage d K B T) (hasPosDims_shiftedDiscretizeRelu hd b)

private lemma realizeAt_shiftedLookupRelu_eq (d K : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    (x : Fin d → ℝ) :
    (shiftedLookupRelu d K B b T).realizeAt relu
        (inDim_shiftedLookupRelu d K B b T) (outDim_shiftedLookupRelu d K B b T) x =
      (clippedTableStage d K B T).realizeAt relu
        (inDim_clippedTableStage d K B T) (outDim_clippedTableStage d K B T)
        ((shiftedDiscretizeRelu d K b).realizeAt relu
          (inDim_shiftedDiscretizeRelu d K b) (outDim_shiftedDiscretizeRelu d K b) x) := by
  have hgen : ∀ (Φ : ANN) (h : Φ = concRelu (clippedTableStage d K B T)
      (shiftedDiscretizeRelu d K b) (inDim_clippedTableStage d K B T)
      (outDim_shiftedDiscretizeRelu d K b)) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.realizeAt relu hin hout x =
        (clippedTableStage d K B T).realizeAt relu
          (inDim_clippedTableStage d K B T) (outDim_clippedTableStage d K B T)
          ((shiftedDiscretizeRelu d K b).realizeAt relu
            (inDim_shiftedDiscretizeRelu d K b) (outDim_shiftedDiscretizeRelu d K b) x) := by
    intro Φ h hin hout; subst h
    exact realizeAt_concRelu (clippedTableStage d K B T) (shiftedDiscretizeRelu d K b)
      (inDim_clippedTableStage d K B T) (outDim_clippedTableStage d K B T)
      (inDim_shiftedDiscretizeRelu d K b) (outDim_shiftedDiscretizeRelu d K b) x
  exact hgen _ (shiftedLookupRelu_def d K B b T) _ _

/-- Global output bound `|R_relu(shiftedLookupRelu)(x)| ≤ B` on all of `ℝ^d`. -/
theorem abs_realizeAt_shiftedLookupRelu_le (d K : ℕ) {B : ℝ} (hB : 0 ≤ B) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    (x : Fin d → ℝ) :
    |(shiftedLookupRelu d K B b T).realizeAt relu (inDim_shiftedLookupRelu d K B b T)
        (outDim_shiftedLookupRelu d K B b T) x 0| ≤ B := by
  rw [realizeAt_shiftedLookupRelu_eq, realizeAt_clippedTableStage]
  exact abs_realizeAt_clipRelu_le hB _

/-- Exact evaluation of `ANN.shiftedLookupRelu` when `x ∈ unitCoordCube d` and every 1D weight
`gridWeight K (b i) (x i)` is strictly positive. -/
theorem realizeAt_shiftedLookupRelu_of_pos {d K : ℕ} (hK : 1 ≤ K) {B : ℝ} (hB : 0 ≤ B)
    (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    (hT : ∀ r c, |T r c| ≤ B) {x : Fin d → ℝ} (hx : x ∈ unitCoordCube d)
    (hw : ∀ i : Fin d, 0 < gridWeight K (b i) (x i)) :
    let W := Nat.sqrt ((K + 1) ^ d) + 1
    let q : Fin d → ℕ := fun i ↦ gridIdx (K + 1) (shiftCoord K (b i) (x i))
    let idx := flatGridIndex (K + 1) q
    have hWpos : 0 < W := Nat.succ_pos _
    have hidx_lt : idx < W ^ 2 := lt_trans (flatGridIndex_lt fun i ↦ gridIdx_lt (by omega) _)
      (by simpa [W, sq] using Nat.lt_succ_sqrt ((K + 1) ^ d))
    let iRow : Fin W := ⟨idx / W, by rw [Nat.div_lt_iff_lt_mul hWpos]; simpa [sq] using hidx_lt⟩
    let jCol : Fin W := ⟨idx % W, Nat.mod_lt idx hWpos⟩
    (shiftedLookupRelu d K B b T).realizeAt relu (inDim_shiftedLookupRelu d K B b T)
        (outDim_shiftedLookupRelu d K B b T) x 0 =
      T iRow jCol := by
  intro W q idx hWpos hidx_lt iRow jCol
  have hij : iRow.val * W + jCol.val = idx := by
    simpa [iRow, jCol, mul_comm] using Nat.div_add_mod idx W
  have hshift_eval : (shiftedDiscretizeRelu d K b).realizeAt relu
      (inDim_shiftedDiscretizeRelu d K b) (outDim_shiftedDiscretizeRelu d K b) x 0 =
      (idx : ℝ) := by
    rw [realizeAt_shiftedDiscretizeRelu]
    exact (realizeAt_gridDiscretizeRelu (by omega : 1 ≤ K + 1)
      (by positivity : 0 < 1 / (8 * ((K + 1 : ℕ) : ℝ))) (WithLp.toLp 2 (shiftVec K b x))
      (shiftVec_mem_unitCube K b hx) (shiftVec_not_mem_triflingSet hK b hw)).1
  rw [realizeAt_shiftedLookupRelu_eq, realizeAt_clippedTableStage, hshift_eval, ← hij]
  have htab_vec : (tableLookupRelu B T).realizeAt relu (inDim_tableLookupRelu B T)
      (outDim_tableLookupRelu B T) ![((iRow.val * W + jCol.val : ℕ) : ℝ)] =
      ![T iRow jCol] := by
    ext k; fin_cases k
    simpa [W] using realizeAt_tableLookupRelu T hT iRow jCol
  rw [htab_vec, realizeAt_clipRelu hB]
  have hby := abs_le.mp (hT iRow jCol)
  change max (-B) (min B (T iRow jCol)) = T iRow jCol
  rw [min_eq_right hby.2, max_eq_right hby.1]

end ANN

end NeuralNetwork
