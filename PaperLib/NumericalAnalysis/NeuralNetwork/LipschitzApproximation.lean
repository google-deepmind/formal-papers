module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ShiftedGridWeights

/-!
# Everywhere Uniform Deep ReLU Approximation Architecture for Lipschitz Functions

This module assembles the `2^d`-branch partition-of-unity feedforward ReLU neural network
`NeuralNetwork.ANN.lipschitzApproxRelu` from the shifted-grid weight and clipped table-lookup
subnetworks of `ShiftedGridWeights`, achieving everywhere-uniform approximation (with no
trifling-set exception) on `[0, 1]^d` for `d ≥ 1` with depth `O(d * m + 1)`, parameter count
`O_d(K^d + m + 1)` for `d ≥ 2`, and error bounded by `Lg / K + O_{d, B}(4^{-(m + 1)})`, under
standard Lean axioms.

## Main declarations

* `NeuralNetwork.ANN.lipschitzMidLength`, `NeuralNetwork.ANN.boolFunEquiv`,
  `NeuralNetwork.ANN.lipschitzTermRelu`, `NeuralNetwork.ANN.lipschitzApproxRelu`:
  branch summand and full `2^d`-branch multivariate Lipschitz approximator on `[0, 1]^d`.
* `NeuralNetwork.ANN.hasPosDims_lipschitzTermRelu`,
  `NeuralNetwork.ANN.hasPosDims_lipschitzApproxRelu`: strictly positive layer dimensions for
  `d ≥ 1` and `K ≥ 1`.
* `NeuralNetwork.ANN.length_lipschitzApproxRelu`,
  `NeuralNetwork.ANN.dimAt_lipschitzApproxRelu_lt_eight`,
  `NeuralNetwork.ANN.dimAt_lipschitzApproxRelu_ge_eight`,
  `NeuralNetwork.ANN.sum_dimAt_le_of_lipschitzApprox_bound`,
  `NeuralNetwork.ANN.paramCount_lipschitzApproxRelu_le`,
  `NeuralNetwork.ANN.abs_realizeAt_lipschitzTermRelu_sub_le`,
  `NeuralNetwork.ANN.abs_realizeAt_lipschitzApproxRelu_sub_le`: depth, layer-width,
  parameter-count, and everywhere-uniform error bounds on `[0, 1]^d`.

## References

* Dixi Wang, Cheng Yu, *Learning operators for identifying weak solutions to the Navier-Stokes
  equations*, arXiv:2306.10685 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace NeuralNetwork

namespace ANN

/-! ### Partition-of-Unity Summands and Full Multivariate Lipschitz Network -/

/-- Synchronized intermediate depth for the product-weight and shifted-lookup branches. -/
noncomputable def lipschitzMidLength (d m : ℕ) : ℕ :=
  max ((prodUnitRelu d m).length + 2) 8

lemma lipschitzMidLength_def (d m : ℕ) :
    lipschitzMidLength d m = max ((prodUnitRelu d m).length + 2) 8 := by rfl

lemma eight_le_lipschitzMidLength (d m : ℕ) : 8 ≤ lipschitzMidLength d m := by
  rw [lipschitzMidLength_def]; exact le_max_right _ _

lemma lipschitzMidLength_le (d m : ℕ) : lipschitzMidLength d m ≤ d * (m + 2) + 8 := by
  rw [lipschitzMidLength_def]; have := length_prodUnitRelu_le d m; omega

private lemma dimAt_extendDepth_lt {Φ : ANN} (L' k : ℕ) (hk : k < Φ.length) :
    (extendDepth Φ L').dimAt k = Φ.dimAt k := by
  rw [extendDepth_def, dimAt_comp_of_lt _ _ _ hk]

private lemma dimAt_extendDepth_le_two {Φ : ANN} (hout : Φ.outDim = 1) (L' k : ℕ)
    (hL' : Φ.length ≤ L') (hk1 : Φ.length ≤ k) (hk2 : k ≤ L') :
    (extendDepth Φ L').dimAt k ≤ 2 := by
  rw [extendDepth_def, dimAt_comp_of_le _ _ _ hk1, hout,
    dimAt_idReluIter 1 (L' - Φ.length) (k + 1 - Φ.length) (by omega)]
  split_ifs <;> omega

private lemma prodGridWeightRelu_length_le_mid (d K m : ℕ) (b : Fin d → Bool) :
    (prodGridWeightRelu d K m b).length ≤ lipschitzMidLength d m := by
  rw [length_prodGridWeightRelu, lipschitzMidLength_def]; exact le_max_left _ _

private lemma shiftedLookupRelu_length_le_mid (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (shiftedLookupRelu d K B b T).length ≤ lipschitzMidLength d m := by
  rw [length_shiftedLookupRelu]; exact eight_le_lipschitzMidLength d m

private noncomputable def lipschitzTermPair (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) : ANN :=
  let W_ext := extendDepth (prodGridWeightRelu d K m b) (lipschitzMidLength d m)
  let V_ext := extendDepth (shiftedLookupRelu d K B b T) (lipschitzMidLength d m)
  (parallel₂ W_ext V_ext (by
    rw [length_extendDepth _ (prodGridWeightRelu_length_le_mid d K m b),
      length_extendDepth _ (shiftedLookupRelu_length_le_mid d K m B b T)])).comp
    (extensionANN d 2) (by
      rw [inDim_parallel₂, inDim_extendDepth, inDim_extendDepth, inDim_prodGridWeightRelu,
        inDim_shiftedLookupRelu, outDim_extensionANN]; ring)

private lemma inDim_lipschitzTermPair (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (lipschitzTermPair d K m B b T).inDim = d := by
  rw [lipschitzTermPair, inDim_comp, inDim_extensionANN]

private lemma outDim_lipschitzTermPair (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (lipschitzTermPair d K m B b T).outDim = 2 := by
  rw [lipschitzTermPair, outDim_comp, outDim_parallel₂, outDim_extendDepth, outDim_extendDepth,
    outDim_prodGridWeightRelu, outDim_shiftedLookupRelu]

private lemma length_lipschitzTermPair (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (lipschitzTermPair d K m B b T).length = lipschitzMidLength d m := by
  rw [lipschitzTermPair, length_comp, length_parallel₂,
    length_extendDepth _ (prodGridWeightRelu_length_le_mid d K m b), length_extensionANN]
  have := eight_le_lipschitzMidLength d m; omega

/-- Single partition-of-unity summand network `ℝ^d → ℝ¹` multiplying `prodGridWeightRelu` and
`shiftedLookupRelu` via `mulRelu B m`. -/
noncomputable def lipschitzTermRelu (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) : ANN :=
  (mulRelu B m).comp (lipschitzTermPair d K m B b T)
    (by rw [inDim_mulRelu, outDim_lipschitzTermPair])

private lemma lipschitzTermRelu_def (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    lipschitzTermRelu d K m B b T =
      (mulRelu B m).comp (lipschitzTermPair d K m B b T)
        (by rw [inDim_mulRelu, outDim_lipschitzTermPair]) := by
  rfl

@[simp, grind =] lemma inDim_lipschitzTermRelu (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (lipschitzTermRelu d K m B b T).inDim = d := by
  rw [lipschitzTermRelu_def, inDim_comp, inDim_lipschitzTermPair]

@[simp, grind =] lemma outDim_lipschitzTermRelu (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (lipschitzTermRelu d K m B b T).outDim = 1 := by
  rw [lipschitzTermRelu_def, outDim_comp, outDim_mulRelu]

lemma length_lipschitzTermRelu (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (lipschitzTermRelu d K m B b T).length = lipschitzMidLength d m + m + 1 := by
  rw [lipschitzTermRelu_def, length_comp, length_lipschitzTermPair, length_mulRelu]
  have := eight_le_lipschitzMidLength d m; omega

private lemma hasPosDims_yarotskyIterChain_local : ∀ k, (yarotskyIterChain k).HasPosDims
  | 0 => (ANNChain.hasPosDims_single _).mpr ⟨Nat.zero_lt_one, Nat.zero_lt_two⟩
  | k + 1 =>
    ANNChain.hasPosDims_comp
      ((ANNChain.hasPosDims_cons _ _).mpr
        ⟨Nat.zero_lt_two, (ANNChain.hasPosDims_single _).mpr ⟨by decide, Nat.zero_lt_two⟩⟩)
      (hasPosDims_yarotskyIterChain_local k)

private lemma hasPosDims_mulRelu_local (B : ℝ) (m : ℕ) : (mulRelu B m).HasPosDims := by
  have hsq : (yarotskySquareRelu m).HasPosDims :=
    (hasPosDims_mk _ _ _).mpr
      (ANNChain.hasPosDims_comp
        ((ANNChain.hasPosDims_single _).mpr ⟨Nat.zero_lt_two, Nat.zero_lt_one⟩)
        (hasPosDims_yarotskyIterChain_local m))
  have hpar : ((yarotskySquareChain m).parallel₂ (yarotskySquareChain m) rfl).HasPosDims :=
    hasPosDims_parallel₂ rfl hsq
  have habs : (absSumDiffChain B).HasPosDims :=
    (ANNChain.hasPosDims_cons _ _).mpr
      ⟨Nat.zero_lt_two, (ANNChain.hasPosDims_single _).mpr ⟨by decide, Nat.zero_lt_two⟩⟩
  refine (hasPosDims_mk _ _ _).mpr (ANNChain.hasPosDims_comp ?_ habs)
  exact ANNChain.hasPosDims_comp
    ((ANNChain.hasPosDims_single _).mpr ⟨Nat.zero_lt_two, Nat.zero_lt_one⟩) hpar

/-- Strictly positive layer dimensions of `ANN.lipschitzTermRelu` when `1 ≤ d` and `1 ≤ K`. -/
lemma hasPosDims_lipschitzTermRelu {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (m : ℕ) (B : ℝ)
    (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ) :
    (lipschitzTermRelu d K m B b T).HasPosDims := by
  rw [lipschitzTermRelu_def]
  refine hasPosDims_comp _ (hasPosDims_mulRelu_local B m) ?_
  rw [lipschitzTermPair]
  have hW : (extendDepth (prodGridWeightRelu d K m b) (lipschitzMidLength d m)).HasPosDims :=
    hasPosDims_extendDepth (hasPosDims_prodGridWeightRelu hd hK m b) _
  have hext : (extensionANN d 2).HasPosDims := by
    rw [extensionANN_def, hasPosDims_matrixANN]
    exact ⟨hd, by omega⟩
  exact hasPosDims_comp _ (hasPosDims_parallel₂ _ hW) hext

private lemma dimAt_prodExt_le (d K m : ℕ) (b : Fin d → Bool) {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ lipschitzMidLength d m) :
    (extendDepth (prodGridWeightRelu d K m b) (lipschitzMidLength d m)).dimAt k ≤
      if k = 1 then d * (K * 4) else 2 * d + 10 := by
  have hPL := prodGridWeightRelu_length_le_mid d K m b
  by_cases hlt : k < (prodGridWeightRelu d K m b).length
  · rw [dimAt_extendDepth_lt _ _ hlt]
    split_ifs with hk
    · subst hk; rw [dimAt_prodGridWeightRelu_one]
    · exact dimAt_prodGridWeightRelu_le d K m b k (by omega)
  · have h2 := dimAt_extendDepth_le_two (outDim_prodGridWeightRelu d K m b)
      (lipschitzMidLength d m) k hPL (by omega) hkL
    split_ifs with hk
    · subst hk
      have hlen3 : 3 ≤ (prodGridWeightRelu d K m b).length := by
        rw [length_prodGridWeightRelu]; have := (prodUnitRelu d m).one_le_length; omega
      omega
    · omega

private lemma dimAt_lookupExt_le (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ lipschitzMidLength d m) :
    (extendDepth (shiftedLookupRelu d K B b T) (lipschitzMidLength d m)).dimAt k ≤
      if k < 8 then 2 * d * (K + 1) + 4 * (Nat.sqrt ((K + 1) ^ d) + 1) + 2 * (d + 1) + 2
      else 2 := by
  have hVL := shiftedLookupRelu_length_le_mid d K m B b T
  split_ifs with hk8
  · rw [dimAt_extendDepth_lt _ _ (by rw [length_shiftedLookupRelu]; exact hk8)]
    exact dimAt_shiftedLookupRelu_le d K B b T hk1 hk8
  · exact dimAt_extendDepth_le_two (outDim_shiftedLookupRelu d K B b T)
      (lipschitzMidLength d m) k hVL (by rw [length_shiftedLookupRelu]; omega) hkL

lemma dimAt_lipschitzTermRelu_lt_eight (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k < 8) :
    (lipschitzTermRelu d K m B b T).dimAt k ≤
      6 * d * (K + 1) + 4 * (Nat.sqrt ((K + 1) ^ d) + 1) + 4 * d + 14 := by
  have hkL : k < lipschitzMidLength d m := lt_of_lt_of_le hk8 (eight_le_lipschitzMidLength d m)
  rw [lipschitzTermRelu_def, dimAt_comp, length_lipschitzTermPair, ite_eq_left hkL,
    lipschitzTermPair, dimAt_comp, length_extensionANN, ite_eq_right (by omega),
    show k + 1 - 1 = k by omega, dimAt_parallel₂]
  have hp := dimAt_prodExt_le d K m b hk1 hkL.le
  have hv := dimAt_lookupExt_le d K m B b T hk1 hkL.le
  rw [ite_eq_left hk8] at hv
  have hdk : d * (K * 4) ≤ 4 * d * (K + 1) := by nlinarith
  have h6 : 4 * d * (K + 1) + 2 * d * (K + 1) = 6 * d * (K + 1) := by ring
  have h26 : 2 * d * (K + 1) ≤ 6 * d * (K + 1) := by nlinarith
  split_ifs at hp <;> omega

lemma dimAt_lipschitzTermRelu_ge_eight (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    {k : ℕ} (hk8 : 8 ≤ k) (hkL : k < (lipschitzTermRelu d K m B b T).length) :
    (lipschitzTermRelu d K m B b T).dimAt k ≤ 2 * d + 12 := by
  rw [lipschitzTermRelu_def, dimAt_comp, length_lipschitzTermPair]
  by_cases hkM : k < lipschitzMidLength d m
  · rw [ite_eq_left hkM, lipschitzTermPair, dimAt_comp, length_extensionANN,
      ite_eq_right (by omega), show k + 1 - 1 = k by omega, dimAt_parallel₂]
    have hp := dimAt_prodExt_le d K m b (by omega) hkM.le
    have hv := dimAt_lookupExt_le d K m B b T (by omega) hkM.le
    rw [ite_eq_right (by omega : k ≠ 1)] at hp
    rw [ite_eq_right (by omega : ¬ k < 8)] at hv
    omega
  · rw [ite_eq_right hkM]
    have hlen_t := length_lipschitzTermRelu d K m B b T
    exact le_trans
      ((mulRelu B m).dimAt_le_maxHiddenWidth (by omega) (by rw [length_mulRelu]; omega))
      (le_trans (maxHiddenWidth_mulRelu_le B m) (by omega))

private lemma realizeAt_parallel₂_extension_two {d : ℕ} (W V : ANN) (hlen : W.length = V.length)
    (hWin : W.inDim = d) (hWout : W.outDim = 1) (hVin : V.inDim = d) (hVout : V.outDim = 1)
    (hExt : (W.parallel₂ V hlen).inDim = (extensionANN d 2).outDim) (x : Fin d → ℝ) :
    ((W.parallel₂ V hlen).comp (extensionANN d 2) hExt).realizeAt relu
      (by rw [inDim_comp, inDim_extensionANN])
      (by rw [outDim_comp, outDim_parallel₂, hWout, hVout])
      x = ![W.realizeAt relu hWin hWout x 0, V.realizeAt relu hVin hVout x 0] := by
  have hExt2 : (W.parallel₂ V hlen).inDim = 2 * d := hExt.trans (outDim_extensionANN d 2)
  have hOut2 : (W.parallel₂ V hlen).outDim = 2 := by rw [outDim_parallel₂, hWout, hVout]
  rw [realizeAt_comp _ _ _ relu (inDim_extensionANN d 2) (outDim_extensionANN d 2) hExt2 hOut2 x]
  have hext_val : (extensionANN d 2).realizeAt relu
      (inDim_extensionANN d 2) (outDim_extensionANN d 2) x = concatVec (fun _ : Fin 2 ↦ x) := by
    ext idx; rw [realizeAt_apply]
    have hcon := congrFun (realize_extensionANN d 2 relu
      (castVec (inDim_extensionANN d 2) x)) (idx.cast (outDim_extensionANN d 2).symm)
    simp
  rw [hext_val]
  have hcat : castVec ((inDim_parallel₂ W V hlen).symm.trans hExt2)
      (concatVec (fun _ : Fin 2 ↦ x)) = Fin.append (castVec hWin x) (castVec hVin x) := by
    ext idx; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) idx
    · rw [castVec_apply, Fin.append_left]
      have hfp : (Fin.castAdd V.inDim j₁).cast ((inDim_parallel₂ W V hlen).symm.trans hExt2) =
          finProdFinEquiv ((0 : Fin 2), j₁.cast hWin) := by
        apply Fin.ext; simp [Fin.val_cast, finProdFinEquiv_apply_val]
      rw [hfp, concatVec_apply, castVec_apply]
    · rw [castVec_apply, Fin.append_right]
      have hfp : (Fin.natAdd W.inDim j₂).cast ((inDim_parallel₂ W V hlen).symm.trans hExt2) =
          finProdFinEquiv ((1 : Fin 2), j₂.cast hVin) := by
        apply Fin.ext; simp [Fin.val_cast, finProdFinEquiv_apply_val, hWin]; omega
      rw [hfp, concatVec_apply, castVec_apply]
  have hvec : castVec hExt2 (concatVec (fun _ : Fin 2 ↦ x)) =
      castVec (inDim_parallel₂ W V hlen) (Fin.append (castVec hWin x) (castVec hVin x)) := by
    rw [← hcat, castVec_castVec]
  have hpar := realize_parallel₂ W V hlen relu (castVec hWin x) (castVec hVin x)
  ext k
  rw [realizeAt_apply]
  have harg : (W.parallel₂ V hlen).realize relu (castVec hExt2 (concatVec (fun _ : Fin 2 ↦ x))) =
      castVec (outDim_parallel₂ W V hlen)
        (Fin.append (W.realize relu (castVec hWin x)) (V.realize relu (castVec hVin x))) := by
    rw [hvec]; exact hpar
  rw [harg, castVec_apply]
  fin_cases k
  · have hidx0 : ((0 : Fin 2).cast hOut2.symm).cast (outDim_parallel₂ W V hlen) =
        Fin.castAdd V.outDim ((0 : Fin 1).cast hWout.symm) :=
      Fin.ext (by dsimp; rfl)
    change Fin.append _ _ (((0 : Fin 2).cast hOut2.symm).cast (outDim_parallel₂ W V hlen)) = _
    rw [hidx0, Fin.append_left]; rfl
  · have hidx1 : ((1 : Fin 2).cast hOut2.symm).cast (outDim_parallel₂ W V hlen) =
        Fin.natAdd W.outDim ((0 : Fin 1).cast hVout.symm) :=
      Fin.ext (by simp [hWout]; rfl)
    change Fin.append _ _ (((1 : Fin 2).cast hOut2.symm).cast (outDim_parallel₂ W V hlen)) = _
    rw [hidx1, Fin.append_right]; rfl

private lemma realizeAt_lipschitzTermRelu_eq (d K m : ℕ) (B : ℝ) (b : Fin d → Bool)
    (T : Fin (Nat.sqrt ((K + 1) ^ d) + 1) → Fin (Nat.sqrt ((K + 1) ^ d) + 1) → ℝ)
    (x : Fin d → ℝ) :
    (lipschitzTermRelu d K m B b T).realizeAt relu
        (inDim_lipschitzTermRelu d K m B b T) (outDim_lipschitzTermRelu d K m B b T) x =
      (mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
        ![(prodGridWeightRelu d K m b).realizeAt relu (inDim_prodGridWeightRelu d K m b)
            (outDim_prodGridWeightRelu d K m b) x 0,
          (shiftedLookupRelu d K B b T).realizeAt relu (inDim_shiftedLookupRelu d K B b T)
            (outDim_shiftedLookupRelu d K B b T) x 0] := by
  have hgen : ∀ (Φ : ANN) (h : Φ = (mulRelu B m).comp (lipschitzTermPair d K m B b T)
      (by rw [inDim_mulRelu, outDim_lipschitzTermPair]))
      (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.realizeAt relu hin hout x =
        (mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
          ![(prodGridWeightRelu d K m b).realizeAt relu (inDim_prodGridWeightRelu d K m b)
              (outDim_prodGridWeightRelu d K m b) x 0,
            (shiftedLookupRelu d K B b T).realizeAt relu (inDim_shiftedLookupRelu d K B b T)
              (outDim_shiftedLookupRelu d K B b T) x 0] := by
    intro Φ h hin hout; subst h
    rw [realizeAt_comp _ _ _ relu (inDim_lipschitzTermPair d K m B b T)
      (outDim_lipschitzTermPair d K m B b T) (inDim_mulRelu B m) (outDim_mulRelu B m) x]
    have hpair : (lipschitzTermPair d K m B b T).realizeAt relu
        (inDim_lipschitzTermPair d K m B b T) (outDim_lipschitzTermPair d K m B b T) x =
        ![(prodGridWeightRelu d K m b).realizeAt relu (inDim_prodGridWeightRelu d K m b)
            (outDim_prodGridWeightRelu d K m b) x 0,
          (shiftedLookupRelu d K B b T).realizeAt relu (inDim_shiftedLookupRelu d K B b T)
            (outDim_shiftedLookupRelu d K B b T) x 0] := by
      let W_ext := extendDepth (prodGridWeightRelu d K m b) (lipschitzMidLength d m)
      let V_ext := extendDepth (shiftedLookupRelu d K B b T) (lipschitzMidLength d m)
      have hpair0 := realizeAt_parallel₂_extension_two W_ext V_ext
        (by rw [length_extendDepth _ (prodGridWeightRelu_length_le_mid d K m b),
          length_extendDepth _ (shiftedLookupRelu_length_le_mid d K m B b T)])
        (by rw [inDim_extendDepth, inDim_prodGridWeightRelu])
        (by rw [outDim_extendDepth, outDim_prodGridWeightRelu])
        (by rw [inDim_extendDepth, inDim_shiftedLookupRelu])
        (by rw [outDim_extendDepth, outDim_shiftedLookupRelu])
        (by rw [inDim_parallel₂, inDim_extendDepth, inDim_extendDepth, inDim_prodGridWeightRelu,
          inDim_shiftedLookupRelu, outDim_extensionANN]; ring) x
      have hW_real : W_ext.realizeAt relu (by rw [inDim_extendDepth, inDim_prodGridWeightRelu])
          (by rw [outDim_extendDepth, outDim_prodGridWeightRelu]) x 0 =
          (prodGridWeightRelu d K m b).realizeAt relu (inDim_prodGridWeightRelu d K m b)
            (outDim_prodGridWeightRelu d K m b) x 0 := by
        rw [realizeAt_apply, realizeAt_apply]; dsimp only [W_ext]
        exact congrFun (realize_extendDepth (prodGridWeightRelu d K m b) (lipschitzMidLength d m)
          (castVec (inDim_prodGridWeightRelu d K m b) x)) _
      have hV_real : V_ext.realizeAt relu (by rw [inDim_extendDepth, inDim_shiftedLookupRelu])
          (by rw [outDim_extendDepth, outDim_shiftedLookupRelu]) x 0 =
          (shiftedLookupRelu d K B b T).realizeAt relu (inDim_shiftedLookupRelu d K B b T)
            (outDim_shiftedLookupRelu d K B b T) x 0 := by
        rw [realizeAt_apply, realizeAt_apply]; dsimp only [V_ext]
        exact congrFun (realize_extendDepth (shiftedLookupRelu d K B b T) (lipschitzMidLength d m)
          (castVec (inDim_shiftedLookupRelu d K B b T) x)) _
      rw [hW_real, hV_real] at hpair0
      exact hpair0
    rw [hpair]
  exact hgen _ (lipschitzTermRelu_def d K m B b T) _ _

/-- Realization error of a single `lipschitzTermRelu` summand on `unitCoordCube d`. -/
theorem abs_realizeAt_lipschitzTermRelu_sub_le {d K m : ℕ} (hK : 1 ≤ K)
    {B : ℝ} (hB1 : 1 ≤ B) (b : Fin d → Bool) {g : (Fin d → ℝ) → ℝ} {Lg : ℝ≥0}
    (hg_lip : LipschitzOnWith Lg g (unitCoordCube d))
    (hg_bd : ∀ u ∈ unitCoordCube d, |g u| ≤ B) {x : Fin d → ℝ} (hx : x ∈ unitCoordCube d) :
    let W := Nat.sqrt ((K + 1) ^ d) + 1
    let T : Fin W → Fin W → ℝ := fun r c ↦ g (clampedGridCenter K b (r.val * W + c.val))
    |(lipschitzTermRelu d K m B b T).realizeAt relu
        (inDim_lipschitzTermRelu d K m B b T) (outDim_lipschitzTermRelu d K m B b T) x 0 -
      prodGridWeight K b x * g x| ≤
      prodGridWeight K b x * ((Lg : ℝ) / (K : ℝ)) +
        (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1) := by
  intro W T
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hT_bd : ∀ r c, |T r c| ≤ B := fun r c ↦ hg_bd _ (clampedGridCenter_mem_unitCoordCube K b _)
  set wApprox := (prodGridWeightRelu d K m b).realizeAt relu (inDim_prodGridWeightRelu d K m b)
    (outDim_prodGridWeightRelu d K m b) x 0
  set vApprox := (shiftedLookupRelu d K B b T).realizeAt relu (inDim_shiftedLookupRelu d K B b T)
    (outDim_shiftedLookupRelu d K B b T) x 0
  have heval : (lipschitzTermRelu d K m B b T).realizeAt relu
      (inDim_lipschitzTermRelu d K m B b T) (outDim_lipschitzTermRelu d K m B b T) x 0 =
      (mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
        ![wApprox, vApprox] 0 :=
    congrFun (realizeAt_lipschitzTermRelu_eq d K m B b T x) 0
  have hw_spec := realizeAt_prodGridWeightRelu_spec d K m b x
  have hv_bd : |vApprox| ≤ B := abs_realizeAt_shiftedLookupRelu_le d K hBpos.le b T x
  have hmul := abs_realizeAt_mulRelu_sub_le hBpos m (le_trans hw_spec.1 hB1) hv_bd
  have htri : |(mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
      ![wApprox, vApprox] 0 - prodGridWeight K b x * g x| ≤
      |(mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
        ![wApprox, vApprox] 0 - wApprox * vApprox| +
      |wApprox - prodGridWeight K b x| * |vApprox| + prodGridWeight K b x * |vApprox - g x| := by
    have hpow :
        prodGridWeight K b x * |vApprox - g x| = |prodGridWeight K b x * (vApprox - g x)| := by
      rw [abs_mul, abs_of_nonneg (prodGridWeight_nonneg K b x)]
    have h1 := abs_add_le
      ((mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
        ![wApprox, vApprox] 0 - wApprox * vApprox)
      ((wApprox - prodGridWeight K b x) * vApprox)
    have h2 := abs_add_le
      (((mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
        ![wApprox, vApprox] 0 - wApprox * vApprox) + (wApprox - prodGridWeight K b x) * vApprox)
      (prodGridWeight K b x * (vApprox - g x))
    rw [show (mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
        ![wApprox, vApprox] 0 - prodGridWeight K b x * g x =
        ((mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m)
          ![wApprox, vApprox] 0 - wApprox * vApprox) +
        (wApprox - prodGridWeight K b x) * vApprox +
        prodGridWeight K b x * (vApprox - g x) by ring]
    rw [hpow, ← abs_mul (wApprox - prodGridWeight K b x) vApprox]
    linarith
  have hmid : |wApprox - prodGridWeight K b x| * |vApprox| ≤
      2 * (d : ℝ) * B * (4⁻¹ : ℝ) ^ (m + 1) := by
    calc |wApprox - prodGridWeight K b x| * |vApprox|
        ≤ ((d : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1))) * B :=
            mul_le_mul hw_spec.2 hv_bd (abs_nonneg _) (by positivity)
      _ = 2 * (d : ℝ) * B * (4⁻¹ : ℝ) ^ (m + 1) := by ring
  have hlast :
      prodGridWeight K b x * |vApprox - g x| ≤ prodGridWeight K b x * ((Lg : ℝ) / (K : ℝ)) := by
    by_cases hw0 : prodGridWeight K b x = 0
    · rw [hw0, zero_mul, zero_mul]
    · have hw_pos : ∀ i : Fin d, 0 < gridWeight K (b i) (x i) := fun i ↦
        lt_of_le_of_ne (gridWeight_nonneg K (b i) (x i)) fun hi0 ↦ hw0 (by
          rw [prodGridWeight_def]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi0.symm)
      have hv_exact := realizeAt_shiftedLookupRelu_of_pos hK hBpos.le b T hT_bd hx hw_pos
      dsimp only at hv_exact
      set q : Fin d → ℕ := fun i ↦ gridIdx (K + 1) (shiftCoord K (b i) (x i))
      set idx := flatGridIndex (K + 1) q
      have hWpos : 0 < W := Nat.succ_pos _
      have hidx_lt : idx < W ^ 2 := lt_trans (flatGridIndex_lt fun i ↦ gridIdx_lt (by omega) _)
        (by simpa [W, sq] using Nat.lt_succ_sqrt ((K + 1) ^ d))
      set iRow : Fin W := ⟨idx / W, by rw [Nat.div_lt_iff_lt_mul hWpos]; simpa [sq] using hidx_lt⟩
      set jCol : Fin W := ⟨idx % W, Nat.mod_lt idx hWpos⟩
      have hij : iRow.val * W + jCol.val = idx := by
        simpa [iRow, jCol, mul_comm] using Nat.div_add_mod idx W
      have hv_center : vApprox = g (clampedGridCenter K b idx) := by
        change (shiftedLookupRelu d K B b T).realizeAt relu _ _ x 0 = _
        rw [hv_exact]; simp only [T, hij]
      have hdist : dist (clampedGridCenter K b idx) x ≤ 1 / (K : ℝ) := by
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
        exact abs_sub_clampedGridCenter_le hK b hx i
      have hlip : |vApprox - g x| ≤ (Lg : ℝ) / (K : ℝ) := by
        rw [hv_center]
        have hdg := hg_lip.dist_le_mul (clampedGridCenter K b idx)
          (clampedGridCenter_mem_unitCoordCube K b idx) x hx
        rw [Real.dist_eq] at hdg
        calc |g (clampedGridCenter K b idx) - g x|
            ≤ (Lg : ℝ) * dist (clampedGridCenter K b idx) x := hdg
          _ ≤ (Lg : ℝ) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hdist Lg.coe_nonneg
          _ = (Lg : ℝ) / (K : ℝ) := by ring
      exact mul_le_mul_of_nonneg_left hlip (prodGridWeight_nonneg K b x)
  rw [heval]
  calc |(mulRelu B m).realizeAt relu _ _ ![wApprox, vApprox] 0 - prodGridWeight K b x * g x|
      ≤ 2 * B ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) + 2 * (d : ℝ) * B * (4⁻¹ : ℝ) ^ (m + 1) +
          prodGridWeight K b x * ((Lg : ℝ) / (K : ℝ)) :=
        le_trans htri (add_le_add (add_le_add hmul hmid) hlast)
    _ = prodGridWeight K b x * ((Lg : ℝ) / (K : ℝ)) +
          (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1) := by ring

/-- Equivalence between `Fin (2 ^ d)` and `Fin d → Bool`. -/
noncomputable def boolFunEquiv (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def lipschitzSumNet (d K m : ℕ) (B : ℝ) (g : (Fin d → ℝ) → ℝ) : ANN :=
  let W := Nat.sqrt ((K + 1) ^ d) + 1
  let e := boolFunEquiv d
  let term : Fin (2 ^ d) → ANN := fun r ↦
    lipschitzTermRelu d K m B (e r) fun a c ↦ g (clampedGridCenter K (e r) (a.val * W + c.val))
  sumSameLength (lipschitzMidLength d m + m + 1) 1 d term
    (fun r ↦ length_lipschitzTermRelu d K m B (e r) _)
    (fun r ↦ inDim_lipschitzTermRelu d K m B (e r) _)
    (fun r ↦ outDim_lipschitzTermRelu d K m B (e r) _)

/-- Full multivariate Lipschitz approximation network `ℝ^d → ℝ¹` summing all `2 ^ d` shifted
partition-of-unity terms and adding offset `f₀` in the final bias. -/
noncomputable def lipschitzApproxRelu (d K m : ℕ) (B f₀ : ℝ) (g : (Fin d → ℝ) → ℝ) : ANN :=
  (vectorANN ![f₀]).comp (lipschitzSumNet d K m B g)
    (by rw [inDim_vectorANN, lipschitzSumNet, outDim_sumSameLength])

private lemma lipschitzApproxRelu_def (d K m : ℕ) (B f₀ : ℝ) (g : (Fin d → ℝ) → ℝ) :
    lipschitzApproxRelu d K m B f₀ g =
      (vectorANN ![f₀]).comp (lipschitzSumNet d K m B g)
        (by rw [inDim_vectorANN, lipschitzSumNet, outDim_sumSameLength]) := by
  rfl

@[simp, grind =] lemma inDim_lipschitzApproxRelu (d K m : ℕ) (B f₀ : ℝ) (g : (Fin d → ℝ) → ℝ) :
    (lipschitzApproxRelu d K m B f₀ g).inDim = d := by
  rw [lipschitzApproxRelu_def, inDim_comp, lipschitzSumNet, inDim_sumSameLength]

@[simp, grind =] lemma outDim_lipschitzApproxRelu (d K m : ℕ) (B f₀ : ℝ) (g : (Fin d → ℝ) → ℝ) :
    (lipschitzApproxRelu d K m B f₀ g).outDim = 1 := by
  rw [lipschitzApproxRelu_def, outDim_comp, outDim_vectorANN]

/-- Exact depth `lipschitzMidLength d m + m + 1` of `ANN.lipschitzApproxRelu`. -/
lemma length_lipschitzApproxRelu (d K m : ℕ) (B f₀ : ℝ) (g : (Fin d → ℝ) → ℝ) :
    (lipschitzApproxRelu d K m B f₀ g).length = lipschitzMidLength d m + m + 1 := by
  rw [lipschitzApproxRelu_def]
  refine (length_eq_of_dims_eq (dims_vectorANN_comp _ _ _)).trans ?_
  exact length_sumSameLength _ 1 d _ _ _ _ (by have := eight_le_lipschitzMidLength d m; omega)

/-- Strictly positive layer dimensions of `ANN.lipschitzApproxRelu` when `1 ≤ d` and `1 ≤ K`. -/
lemma hasPosDims_lipschitzApproxRelu {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (m : ℕ) (B f₀ : ℝ)
    (g : (Fin d → ℝ) → ℝ) : (lipschitzApproxRelu d K m B f₀ g).HasPosDims := by
  rw [lipschitzApproxRelu_def]
  refine hasPosDims_comp _ ((hasPosDims_vectorANN ![f₀]).mpr Nat.one_pos) ?_
  rw [lipschitzSumNet]
  exact hasPosDims_sumSameLength (lipschitzMidLength d m + m + 1) 1 d _ _ _ _
    (Nat.pow_pos (n := d) Nat.zero_lt_two)
    fun r ↦ hasPosDims_lipschitzTermRelu hd hK m B (boolFunEquiv d r) _

/-- Upper bound on hidden-layer widths `1 ≤ k < 8` of `ANN.lipschitzApproxRelu`. -/
lemma dimAt_lipschitzApproxRelu_lt_eight (d K m : ℕ) (B f₀ : ℝ) (g : (Fin d → ℝ) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k < 8) :
    (lipschitzApproxRelu d K m B f₀ g).dimAt k ≤
      2 ^ d * (6 * d * (K + 1) + 4 * (Nat.sqrt ((K + 1) ^ d) + 1) + 4 * d + 14) := by
  have hL8 : 8 ≤ lipschitzMidLength d m + m + 1 := by
    have := eight_le_lipschitzMidLength d m; omega
  rw [lipschitzApproxRelu_def, dimAt_vectorANN_comp, lipschitzSumNet,
    dimAt_sumSameLength_of_lt _ 1 d _ _ _ _ hk1 (lt_of_lt_of_le hk8 hL8)]
  calc ∑ r : Fin (2 ^ d), (lipschitzTermRelu d K m B (boolFunEquiv d r) _).dimAt k
      ≤ ∑ _r : Fin (2 ^ d),
          (6 * d * (K + 1) + 4 * (Nat.sqrt ((K + 1) ^ d) + 1) + 4 * d + 14) :=
        Finset.sum_le_sum fun r _ ↦ dimAt_lipschitzTermRelu_lt_eight d K m B _ _ hk1 hk8
    _ = _ := by simp

/-- Upper bound on hidden-layer widths `8 ≤ k < L` of `ANN.lipschitzApproxRelu`. -/
lemma dimAt_lipschitzApproxRelu_ge_eight (d K m : ℕ) (B f₀ : ℝ) (g : (Fin d → ℝ) → ℝ)
    {k : ℕ} (hk8 : 8 ≤ k) (hkL : k < (lipschitzApproxRelu d K m B f₀ g).length) :
    (lipschitzApproxRelu d K m B f₀ g).dimAt k ≤ 2 ^ d * (2 * d + 12) := by
  rw [length_lipschitzApproxRelu] at hkL
  rw [lipschitzApproxRelu_def, dimAt_vectorANN_comp, lipschitzSumNet,
    dimAt_sumSameLength_of_lt _ 1 d _ _ _ _ (by omega) hkL]
  calc ∑ r : Fin (2 ^ d), (lipschitzTermRelu d K m B (boolFunEquiv d r) _).dimAt k
      ≤ ∑ _r : Fin (2 ^ d), (2 * d + 12) :=
        Finset.sum_le_sum fun r _ ↦ dimAt_lipschitzTermRelu_ge_eight d K m B _ _ hk8
          (by rw [length_lipschitzTermRelu]; exact hkL)
    _ = _ := by simp

private lemma lipschitz_succ_sqrt_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by
  have hs1 := Nat.sqrt_le n
  have hs2 := Nat.sqrt_le_self n
  nlinarith

private lemma sum_lipschitzApproxWidthBound_aux {d K m W U_big U_small L : ℕ}
    (hd : 2 ≤ d) (hK : 1 ≤ K) (hW_sq : W ^ 2 ≤ 4 * (K + 1) ^ d)
    (hU : U_big = 2 ^ d * (6 * d * (K + 1) + 4 * W + 4 * d + 14))
    (hUs : U_small = 2 ^ d * (2 * d + 12)) (hL8 : 8 ≤ L) (hLle : L ≤ (2 * d + 10) * (m + 1))
    (h1U : 1 ≤ U_big) (f : ℕ → ℕ)
    (hdim_big : ∀ k ≤ 8, f k ≤ U_big) (hdim_small : ∀ k, 8 ≤ k → k ≤ L → f k ≤ U_small) :
    ∑ k ∈ Finset.range L, f (k + 1) * (f k + 1) ≤
      (16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
        (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10)) * (K ^ d + m + 1) := by
  rw [show L = 8 + (L - 8) by omega, Finset.sum_range_add]
  have hhead : ∑ k ∈ Finset.range 8, f (k + 1) * (f k + 1) ≤ 16 * U_big ^ 2 := by
    have hterm : ∀ k ∈ Finset.range 8, f (k + 1) * (f k + 1) ≤ 2 * U_big ^ 2 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have h1 := hdim_big (k + 1) (by omega); have h2 := hdim_big k (by omega)
      nlinarith [sq U_big]
    calc _ ≤ ∑ _k ∈ Finset.range 8, 2 * U_big ^ 2 := Finset.sum_le_sum hterm
      _ = 16 * U_big ^ 2 := by simp; ring
  have htail : ∑ k ∈ Finset.range (L - 8), f (8 + k + 1) * (f (8 + k) + 1) ≤
      (U_small + 1) ^ 2 * L := by
    have hterm : ∀ k ∈ Finset.range (L - 8),
        f (8 + k + 1) * (f (8 + k) + 1) ≤ (U_small + 1) ^ 2 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have h1 := hdim_small (8 + k + 1) (by omega) (by omega)
      have h2 := hdim_small (8 + k) (by omega) (by omega)
      nlinarith
    calc _ ≤ ∑ _k ∈ Finset.range (L - 8), (U_small + 1) ^ 2 := Finset.sum_le_sum hterm
      _ = (L - 8) * (U_small + 1) ^ 2 := by simp
      _ ≤ (U_small + 1) ^ 2 * L := by nlinarith [Nat.sub_le L 8]
  have hK1_pow : (K + 1) ^ d ≤ 2 ^ d * K ^ d := by
    calc (K + 1) ^ d ≤ (2 * K) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 2 ^ d * K ^ d := Nat.mul_pow 2 K d
  have hK1_sq : (K + 1) ^ 2 ≤ (K + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
  have hinner : 6 * d * (K + 1) + 4 * W + 4 * d + 14 ≤ (18 * d + 12) * (K + 1) + 4 * W := by
    have : 2 ≤ K + 1 := by omega
    nlinarith
  have hsq2 : ∀ a b : ℕ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
    zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hU_big_sq : U_big ^ 2 ≤ 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) * K ^ d := by
    calc U_big ^ 2 = (2 ^ d) ^ 2 * (6 * d * (K + 1) + 4 * W + 4 * d + 14) ^ 2 := by
          rw [hU, mul_pow]
      _ ≤ (2 ^ d) ^ 2 * ((18 * d + 12) * (K + 1) + 4 * W) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinner 2)
      _ ≤ (2 ^ d) ^ 2 * (2 * (((18 * d + 12) * (K + 1)) ^ 2 + (4 * W) ^ 2)) :=
          Nat.mul_le_mul_left _ (hsq2 _ _)
      _ = 4 ^ d * (2 * ((18 * d + 12) ^ 2 * (K + 1) ^ 2 + 16 * W ^ 2)) := by
          have h4d : (2 ^ d) ^ 2 = 4 ^ d := by rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
          rw [h4d]; ring
      _ ≤ 4 ^ d * (2 * ((18 * d + 12) ^ 2 * (K + 1) ^ d + 16 * (4 * (K + 1) ^ d))) := by gcongr
      _ = 4 ^ d * (2 * ((18 * d + 12) ^ 2 + 64)) * (K + 1) ^ d := by ring
      _ ≤ 4 ^ d * (2 * ((18 * d + 12) ^ 2 + 64)) * (2 ^ d * K ^ d) :=
          Nat.mul_le_mul_left _ hK1_pow
      _ = 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64)) * K ^ d := by
          have h8d : 4 ^ d * 2 ^ d = 8 ^ d := by rw [← mul_pow]; norm_num
          calc _ = (4 ^ d * 2 ^ d) * (2 * ((18 * d + 12) ^ 2 + 64)) * K ^ d := by ring
            _ = _ := by rw [h8d]
      _ ≤ 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) * K ^ d := by gcongr; omega
  have hhead' : 16 * U_big ^ 2 ≤
      16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) * (K ^ d + m + 1) := by
    calc 16 * U_big ^ 2 ≤ 16 * (8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) * K ^ d) :=
          Nat.mul_le_mul_left 16 hU_big_sq
      _ = 16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) * K ^ d := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have htail' : (U_small + 1) ^ 2 * L ≤
      (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10) * (K ^ d + m + 1) := by
    calc (U_small + 1) ^ 2 * L ≤ (2 ^ d * (2 * d + 12) + 1) ^ 2 * ((2 * d + 10) * (m + 1)) := by
          rw [hUs]; exact Nat.mul_le_mul_left _ hLle
      _ = (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10) * (m + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ 16 * U_big ^ 2 + (U_small + 1) ^ 2 * L := Nat.add_le_add hhead htail
    _ ≤ _ := le_trans (Nat.add_le_add hhead' htail') (le_of_eq (by ring))

/-- Parameter-count sum bound `O_d(K^d + m + 1)` for any width profile `f` satisfying the
layer-wise `ANN.lipschitzApproxRelu` bounds (`2 ≤ d`, `1 ≤ K`). -/
theorem sum_dimAt_le_of_lipschitzApprox_bound {d K : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (m : ℕ)
    (f : ℕ → ℕ) (h0 : f 0 ≤ d)
    (hbig : ∀ k, 1 ≤ k → k < 8 →
      f k ≤ 2 ^ d * (6 * d * (K + 1) + 4 * (Nat.sqrt ((K + 1) ^ d) + 1) + 4 * d + 14))
    (hsmall : ∀ k, 8 ≤ k → k < lipschitzMidLength d m + m + 1 →
      f k ≤ 2 ^ d * (2 * d + 12))
    (hL : f (lipschitzMidLength d m + m + 1) ≤ 1) :
    ∑ k ∈ Finset.range (lipschitzMidLength d m + m + 1), f (k + 1) * (f k + 1) ≤
      (16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
        (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10)) * (K ^ d + m + 1) := by
  set L := lipschitzMidLength d m + m + 1
  set W := Nat.sqrt ((K + 1) ^ d) + 1
  set U_big : ℕ := 2 ^ d * (6 * d * (K + 1) + 4 * W + 4 * d + 14)
  set U_small : ℕ := 2 ^ d * (2 * d + 12)
  have hL_ge : 8 ≤ L := by have := eight_le_lipschitzMidLength d m; dsimp only [L]; omega
  have hL_le : L ≤ (2 * d + 10) * (m + 1) := by
    have := lipschitzMidLength_le d m; dsimp only [L]; nlinarith
  have hd_U : d ≤ U_big := by
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    calc d ≤ 1 * (6 * d * (K + 1) + 4 * W + 4 * d + 14) := by omega
      _ ≤ U_big := Nat.mul_le_mul_right _ h2d
  have hsmall_big : U_small ≤ U_big := Nat.mul_le_mul_left _ (by omega)
  have h1_small : 1 ≤ U_small := by
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide); dsimp only [U_small]; nlinarith
  have hdim_small : ∀ k, 8 ≤ k → k ≤ L → f k ≤ U_small := fun k hk8 hkL ↦ by
    rcases lt_or_eq_of_le hkL with hlt | rfl
    · exact hsmall k hk8 hlt
    · exact le_trans hL h1_small
  have hdim_big : ∀ k ≤ 8, f k ≤ U_big := fun k hk ↦ by
    cases k with
    | zero => exact le_trans h0 hd_U
    | succ k' =>
      by_cases hlt : k' + 1 < 8
      · exact hbig (k' + 1) (Nat.succ_pos _) hlt
      · have heq : k' + 1 = 8 := by omega
        rw [heq]; exact le_trans (hdim_small 8 le_rfl hL_ge) hsmall_big
  exact sum_lipschitzApproxWidthBound_aux hd hK
    (lipschitz_succ_sqrt_sq_le (Nat.one_le_pow d (K + 1) (by omega)))
    rfl rfl hL_ge hL_le (le_trans (by omega : 1 ≤ d) hd_U) f hdim_big hdim_small

/-- Parameter count bound `O_d(K^d + m + 1)` for `ANN.lipschitzApproxRelu` when `d ≥ 2` and
`K ≥ 1`. -/
theorem paramCount_lipschitzApproxRelu_le {d K : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (m : ℕ)
    (B f₀ : ℝ) (g : (Fin d → ℝ) → ℝ) :
    (lipschitzApproxRelu d K m B f₀ g).paramCount ≤
      (16 * 8 ^ d * (2 * ((18 * d + 12) ^ 2 + 64) + 1) +
        (2 ^ d * (2 * d + 12) + 1) ^ 2 * (2 * d + 10)) * (K ^ d + m + 1) := by
  rw [paramCount_eq_sum_dimAt, length_lipschitzApproxRelu]
  refine sum_dimAt_le_of_lipschitzApprox_bound hd hK m _ ?_ ?_ ?_ ?_
  · rw [dimAt_zero, inDim_lipschitzApproxRelu]
  · intro k hk1 hk8; exact dimAt_lipschitzApproxRelu_lt_eight d K m B f₀ g hk1 hk8
  · intro k hk8 hkL
    exact dimAt_lipschitzApproxRelu_ge_eight d K m B f₀ g hk8
      (by rw [length_lipschitzApproxRelu]; exact hkL)
  · rw [← length_lipschitzApproxRelu d K m B f₀ g, dimAt_length, outDim_lipschitzApproxRelu]

/-- Everywhere uniform approximation error bound for `ANN.lipschitzApproxRelu` on
`unitCoordCube d`. -/
theorem abs_realizeAt_lipschitzApproxRelu_sub_le {d K m : ℕ} (hK : 1 ≤ K)
    {B : ℝ} (hB1 : 1 ≤ B) (f₀ : ℝ) {g : (Fin d → ℝ) → ℝ} {Lg : ℝ≥0}
    (hg_lip : LipschitzOnWith Lg g (unitCoordCube d))
    (hg_bd : ∀ u ∈ unitCoordCube d, |g u| ≤ B) {x : Fin d → ℝ} (hx : x ∈ unitCoordCube d) :
    |(lipschitzApproxRelu d K m B f₀ g).realizeAt relu
        (inDim_lipschitzApproxRelu d K m B f₀ g)
        (outDim_lipschitzApproxRelu d K m B f₀ g) x 0 - (f₀ + g x)| ≤
      (Lg : ℝ) / (K : ℝ) + (2 : ℝ) ^ d * (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1) := by
  set W := Nat.sqrt ((K + 1) ^ d) + 1
  set e := boolFunEquiv d
  let term : Fin (2 ^ d) → ANN := fun r ↦
    lipschitzTermRelu d K m B (e r) fun a c ↦ g (clampedGridCenter K (e r) (a.val * W + c.val))
  have heval : (lipschitzApproxRelu d K m B f₀ g).realizeAt relu
      (inDim_lipschitzApproxRelu d K m B f₀ g) (outDim_lipschitzApproxRelu d K m B f₀ g) x 0 =
      f₀ + ∑ r : Fin (2 ^ d), (term r).realizeAt relu (inDim_lipschitzTermRelu d K m B (e r) _)
        (outDim_lipschitzTermRelu d K m B (e r) _) x 0 := by
    have hgen : ∀ (Φ : ANN) (h : Φ = (vectorANN ![f₀]).comp (lipschitzSumNet d K m B g)
        (by rw [inDim_vectorANN, lipschitzSumNet, outDim_sumSameLength]))
        (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
        Φ.realizeAt relu hin hout x 0 =
          f₀ + ∑ r : Fin (2 ^ d), (term r).realizeAt relu
            (inDim_lipschitzTermRelu d K m B (e r) _)
            (outDim_lipschitzTermRelu d K m B (e r) _) x 0 := by
      intro Φ h hin hout; subst h
      rw [realizeAt_comp _ _ _ relu (by rw [lipschitzSumNet, inDim_sumSameLength])
        (by rw [lipschitzSumNet, outDim_sumSameLength]) (inDim_vectorANN ![f₀])
        (outDim_vectorANN ![f₀]) x]
      rw [realizeAt_apply]
      have hsum : (lipschitzSumNet d K m B g).realizeAt relu
          (by rw [lipschitzSumNet, inDim_sumSameLength])
          (by rw [lipschitzSumNet, outDim_sumSameLength]) x 0 =
          ∑ r : Fin (2 ^ d), (term r).realizeAt relu
            (inDim_lipschitzTermRelu d K m B (e r) _)
            (outDim_lipschitzTermRelu d K m B (e r) _) x 0 := by
        have h1 : ∀ (Φ : ANN) (h : Φ = sumSameLength (lipschitzMidLength d m + m + 1) 1 d term
            (fun r ↦ length_lipschitzTermRelu d K m B (e r) _)
            (fun r ↦ inDim_lipschitzTermRelu d K m B (e r) _)
            (fun r ↦ outDim_lipschitzTermRelu d K m B (e r) _))
            (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
            Φ.realizeAt relu hin hout x 0 =
              ∑ r : Fin (2 ^ d), (term r).realizeAt relu
                (inDim_lipschitzTermRelu d K m B (e r) _)
                (outDim_lipschitzTermRelu d K m B (e r) _) x 0 := by
          intro Φ h hin hout; subst h
          rw [realizeAt_sumSameLength]
          simp only [Finset.sum_apply]
        exact h1 _ rfl _ _
      have hrv : (vectorANN ![f₀]).realize relu
          (castVec (inDim_vectorANN ![f₀]) ((lipschitzSumNet d K m B g).realizeAt relu
            (by rw [lipschitzSumNet, inDim_sumSameLength])
            (by rw [lipschitzSumNet, outDim_sumSameLength]) x))
          ((0 : Fin 1).cast (outDim_vectorANN ![f₀]).symm) =
          (lipschitzSumNet d K m B g).realizeAt relu
            (by rw [lipschitzSumNet, inDim_sumSameLength])
            (by rw [lipschitzSumNet, outDim_sumSameLength]) x 0 + f₀ := by
        have h1 := congrFun (realize_vectorANN ![f₀] relu
          (castVec (inDim_vectorANN ![f₀]) ((lipschitzSumNet d K m B g).realizeAt relu
            (by rw [lipschitzSumNet, inDim_sumSameLength])
            (by rw [lipschitzSumNet, outDim_sumSameLength]) x))) (0 : Fin 1)
        exact h1
      rw [hrv, hsum, add_comm]
    exact hgen _ (lipschitzApproxRelu_def d K m B f₀ g) _ _
  have hgx : g x = ∑ r : Fin (2 ^ d), prodGridWeight K (e r) x * g x := by
    rw [← Finset.sum_mul, e.sum_comp fun b ↦ prodGridWeight K b x, sum_prodGridWeight, one_mul]
  rw [heval]
  have hdiff : (f₀ + ∑ r : Fin (2 ^ d), (term r).realizeAt relu
      (inDim_lipschitzTermRelu d K m B (e r) _)
      (outDim_lipschitzTermRelu d K m B (e r) _) x 0) - (f₀ + g x) =
      ∑ r : Fin (2 ^ d), ((term r).realizeAt relu (inDim_lipschitzTermRelu d K m B (e r) _)
        (outDim_lipschitzTermRelu d K m B (e r) _) x 0 - prodGridWeight K (e r) x * g x) := by
    conv_lhs => rw [hgx]
    rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  calc |∑ r : Fin (2 ^ d), _|
      ≤ ∑ r : Fin (2 ^ d), |(term r).realizeAt relu (inDim_lipschitzTermRelu d K m B (e r) _)
          (outDim_lipschitzTermRelu d K m B (e r) _) x 0 - prodGridWeight K (e r) x * g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin (2 ^ d), (prodGridWeight K (e r) x * ((Lg : ℝ) / (K : ℝ)) +
          (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1)) :=
        Finset.sum_le_sum fun r _ ↦
          abs_realizeAt_lipschitzTermRelu_sub_le hK hB1 (e r) hg_lip hg_bd hx
    _ = (∑ r : Fin (2 ^ d), prodGridWeight K (e r) x) * ((Lg : ℝ) / (K : ℝ)) +
          ∑ _r : Fin (2 ^ d), (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (Lg : ℝ) / (K : ℝ) +
          (2 : ℝ) ^ d * (2 * B ^ 2 + 2 * (d : ℝ) * B) * (4⁻¹ : ℝ) ^ (m + 1) := by
        rw [e.sum_comp fun b ↦ prodGridWeight K b x, sum_prodGridWeight, one_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        ring

end ANN

end NeuralNetwork
