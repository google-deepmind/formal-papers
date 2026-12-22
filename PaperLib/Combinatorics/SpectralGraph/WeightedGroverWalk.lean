/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.GroverWalk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Weighted Discrete-Time Grover Walks and Exact Spectral Mapping

Develops edge-weighted discrete-time Grover walks on finite simple graphs `G : SimpleGraph V`
equipped with a dart weight `w : G.Dart → ℝ`:

1. **Weighted measures, transition probabilities, and coin/shift operators**:
   `SimpleGraph.weightedMeasure`, `SimpleGraph.weightedTransProb`,
   `SimpleGraph.weightedDartIncidence`, `SimpleGraph.weightedBoundaryMatrix`,
   `SimpleGraph.weightedGroverRealMatrix`, and `SimpleGraph.weightedGroverMatrix`.
2. **Factorization, orthogonality, unitarity, and unit-weight specialization**:
   proves `D * (Dᵀ * D) = D`, orthogonality of `weightedGroverRealMatrix`, unitarity of
   `weightedGroverMatrix` for every nonnegative dart weight `w` (including weights vanishing on
   subsets of edges), the shift-coin factorization `U = S * (2 d* d - I)`, and agreement with
   `SimpleGraph.groverMatrix` when `w = fun _ ↦ 1`.
3. **Weighted random walk and exact eigenvector lift (Spectral Mapping)**:
   `SimpleGraph.weightedWalkMatrix` and `SimpleGraph.weightedSymWalkMatrix`, the similarity
   `W_sym = M^{1/2} W M^{-1/2}`, stationary vector `W *ᵥ 1 = 1`, and the exact closed-form lift
   `ψ a = √(w a) (f (t a) - μ f (o a))` from `W f = c • f` to `U ψ = μ • ψ` whenever
   `μ^2 - 2 c μ + 1 = 0`, together with exact `L²` norm formulas for `μ = exp (±i θ)` and
   `μ = ±1`.
4. **Concrete witnesses**: weighted Grover walks on `K₂` and `K₃` with explicit non-uniform
   weights verifying unitarity, stationary vectors, and exact eigenvalue lifting.

## Main declarations

- `SimpleGraph.weightedMeasure` (`_def`, `_apply`, `_nonneg`, `_pos_of_exists`, `_one`).
- `SimpleGraph.weightedTransProb` (`_def`, `_apply`, `_nonneg`, `_one`).
- `SimpleGraph.weightedDartIncidence` (`_def`, `_apply`, `_one`,
  `weightedDartIncidence_transpose_mul_apply`,
  `weightedDartIncidence_mul_transpose_mul_self`,
  `weightedDartIncidence_mul_transpose_apply`).
- `SimpleGraph.weightedBoundaryMatrix` (`_def`, `_apply`,
  `weightedBoundaryMatrix_eq_transpose_mul_dartReversal`).
- `SimpleGraph.weightedGroverRealMatrix` (`_def`, `_apply`, `_one`,
  `weightedGroverRealMatrix_mul_transpose`, `transpose_mul_weightedGroverRealMatrix`).
- `SimpleGraph.weightedGroverMatrix` (`_def`, `_apply`, `_one`,
  `weightedGroverMatrix_eq_shift_mul_coin`, `weightedGroverMatrix_mem_unitaryGroup`,
  `isStarNormal_weightedGroverMatrix`).
- `SimpleGraph.weightedWalkMatrix` (`_def`, `_apply`, `_mulVec_one`, `_apply_of_not_adj`),
  `SimpleGraph.weightedSymWalkMatrix` (`_def`, `_apply`, `isSymm_weightedSymWalkMatrix`,
  `weightedSymWalkMatrix_eq_conj_weightedWalkMatrix`).
- `SimpleGraph.weightedGroverMatrix_mulVec_lift`,
  `SimpleGraph.weightedGroverMatrix_mulVec_lift_exp_I`,
  `SimpleGraph.weightedGroverMatrix_mulVec_lift_neg_exp_I`,
  `SimpleGraph.normSq_lift_exp_I`,
  `SimpleGraph.weightedWalkMatrix_eq_sign_of_mulVec`,
  `SimpleGraph.weightedGroverMatrix_mulVec_lift_sign`,
  `SimpleGraph.normSq_lift_sign`,
  `SimpleGraph.weightedGroverMatrix_mulVec_one_of_const`,
  `SimpleGraph.weightedSymWalkMatrix_quadForm_sub`,
  `SimpleGraph.weightedSymWalkMatrix_quadForm_add`.
- `SimpleGraph.weightedGroverMatrix_top_fin_two_unitary_witness`,
  `SimpleGraph.weightedGroverMatrix_top_fin_three_lift_witness`.

## References

* Taisuke Hosaka, Etsuo Segawa, *Pulsation of quantum walk between two arbitrary graphs with
  weakly connected bridge*, arXiv:2511.12872 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix Complex

namespace SimpleGraph
private lemma sqrt_div_mul_sqrt_div {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m) :
    Real.sqrt (x / m) * Real.sqrt (y / m) = Real.sqrt x * Real.sqrt y / m := by
  rw [Real.sqrt_div hx, Real.sqrt_div hy]
  have hm_sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  calc Real.sqrt x / Real.sqrt m * (Real.sqrt y / Real.sqrt m)
      = (Real.sqrt x * Real.sqrt y) / (Real.sqrt m * Real.sqrt m) := by ring
    _ = Real.sqrt x * Real.sqrt y / m := by rw [hm_sq]

private lemma normSq_exp_mul_I (r : ℝ) : Complex.normSq (Complex.exp (r * Complex.I)) = 1 := by
  rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self, ← Complex.exp_conj,
    ← Complex.exp_add]
  simp

/-! ### 1. Weighted Vertex Measures, Transition Probabilities, and Coin/Shift Matrices -/

section WeightedDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : G.Dart → ℝ)

/-- The weighted out-degree measure `m_w(x) = ∑_{o(a) = x} w(a)` at vertex `x : V`. -/
noncomputable def weightedMeasure (x : V) : ℝ :=
  ∑ a : G.Dart, if a.fst = x then w a else 0

/-- Definitional expansion of `SimpleGraph.weightedMeasure`. -/
theorem weightedMeasure_def (x : V) :
    G.weightedMeasure w x = ∑ a : G.Dart, if a.fst = x then w a else 0 := rfl

/-- Entrywise evaluation of `SimpleGraph.weightedMeasure`. -/
@[simp, grind =]
theorem weightedMeasure_apply (x : V) :
    G.weightedMeasure w x = ∑ a : G.Dart, if a.fst = x then w a else 0 := rfl

/-- When all dart weights are nonnegative, `G.weightedMeasure w x ≥ 0`. -/
theorem weightedMeasure_nonneg (hw : ∀ a, 0 ≤ w a) (x : V) : 0 ≤ G.weightedMeasure w x := by
  refine Finset.sum_nonneg fun a _ ↦ ?_
  split_ifs
  · exact hw a
  · exact le_rfl

/-- If `w ≥ 0` everywhere and `0 < w a` for some dart `a` with `a.fst = x`, then
`0 < G.weightedMeasure w x`. -/
theorem weightedMeasure_pos_of_exists (hw : ∀ a, 0 ≤ w a) {x : V}
    (ha : ∃ a : G.Dart, a.fst = x ∧ 0 < w a) : 0 < G.weightedMeasure w x := by
  obtain ⟨a₀, ha₀_fst, ha₀_pos⟩ := ha
  refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, by simp [ha₀_fst, ha₀_pos]⟩
  split_ifs
  · exact hw a
  · exact le_rfl

/-- For unit weights `w = fun _ ↦ 1`, `G.weightedMeasure` equals the graph degree. -/
theorem weightedMeasure_one (x : V) :
    G.weightedMeasure (fun _ ↦ 1) x = (G.degree x : ℝ) := by
  rw [weightedMeasure_apply, ← G.card_neighborFinset_eq_degree, ← Finset.sum_filter]
  have hbij :
      (∑ a ∈ Finset.univ.filter (fun a : G.Dart ↦ a.fst = x), (1 : ℝ)) =
        ∑ _ ∈ G.neighborFinset x, (1 : ℝ) := by
    refine Finset.sum_bij (fun a _ ↦ a.snd) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      (fun v hv ↦ ⟨⟨(x, v), (G.mem_neighborFinset x v).mp hv⟩, by simp, rfl⟩)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at ha
      rw [G.mem_neighborFinset, ← ha.2]
      exact a.adj
    · rw [Finset.mem_filter] at ha₁ ha₂
      exact Dart.ext _ _ (Prod.ext (ha₁.2.trans ha₂.2.symm) h)
  rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The weighted random-walk transition probability `p_w(a) = w(a) / m_w(o(a))`. -/
noncomputable def weightedTransProb (a : G.Dart) : ℝ :=
  w a / G.weightedMeasure w a.fst

/-- Definitional expansion of `SimpleGraph.weightedTransProb`. -/
theorem weightedTransProb_def (a : G.Dart) :
    G.weightedTransProb w a = w a / G.weightedMeasure w a.fst := rfl

/-- Entrywise evaluation of `SimpleGraph.weightedTransProb`. -/
@[simp, grind =]
theorem weightedTransProb_apply (a : G.Dart) :
    G.weightedTransProb w a = w a / G.weightedMeasure w a.fst := rfl

/-- When all dart weights are nonnegative, `0 ≤ G.weightedTransProb w a`. -/
theorem weightedTransProb_nonneg (hw : ∀ a, 0 ≤ w a) (a : G.Dart) :
    0 ≤ G.weightedTransProb w a :=
  div_nonneg (hw a) (G.weightedMeasure_nonneg w hw a.fst)

/-- For unit weights, `G.weightedTransProb` equals `(G.degree a.fst : ℝ)⁻¹`. -/
theorem weightedTransProb_one (a : G.Dart) :
    G.weightedTransProb (fun _ ↦ 1) a = (G.degree a.fst : ℝ)⁻¹ := by
  rw [weightedTransProb_apply, weightedMeasure_one, one_div]

/-- Normalized weighted dart-to-vertex incidence matrix `D_w : Matrix G.Dart V ℝ` with entry
`√(p_w(a))` when `a.fst = x` and `0` otherwise. -/
noncomputable def weightedDartIncidence : Matrix G.Dart V ℝ :=
  Matrix.of fun a x ↦ if a.fst = x then Real.sqrt (G.weightedTransProb w a) else 0

/-- Definitional expansion of `SimpleGraph.weightedDartIncidence`. -/
theorem weightedDartIncidence_def :
    G.weightedDartIncidence w =
      Matrix.of fun a x ↦ if a.fst = x then Real.sqrt (G.weightedTransProb w a) else 0 := rfl

/-- Entrywise evaluation of `SimpleGraph.weightedDartIncidence`. -/
@[simp, grind =]
theorem weightedDartIncidence_apply (a : G.Dart) (x : V) :
    G.weightedDartIncidence w a x =
      if a.fst = x then Real.sqrt (G.weightedTransProb w a) else 0 := rfl

/-- For unit weights, `G.weightedDartIncidence` equals `G.dartIncidence`. -/
@[simp]
theorem weightedDartIncidence_one :
    G.weightedDartIncidence (fun _ ↦ 1) = G.dartIncidence := by
  ext a x
  rw [weightedDartIncidence_apply, dartIncidence_apply, weightedTransProb_one]
  split_ifs with ha
  · subst ha
    rw [Real.sqrt_inv]
  · rfl

/-- Entrywise formula for `D_wᵀ * D_w`: diagonal with `1` at vertices of positive measure and `0`
at vertices of zero measure. -/
theorem weightedDartIncidence_transpose_mul_apply (hw : ∀ a, 0 ≤ w a) (x y : V) :
    ((G.weightedDartIncidence w)ᵀ * G.weightedDartIncidence w) x y =
      if x = y then (if G.weightedMeasure w x = 0 then 0 else 1) else 0 := by
  rw [Matrix.mul_apply]
  rcases eq_or_ne x y with rfl | hxy
  · simp only [↓reduceIte, Matrix.transpose_apply, weightedDartIncidence_apply]
    have hsum :
        (∑ a : G.Dart,
            (if a.fst = x then Real.sqrt (G.weightedTransProb w a) else 0) *
              (if a.fst = x then Real.sqrt (G.weightedTransProb w a) else 0)) =
          ∑ a : G.Dart, if a.fst = x then G.weightedTransProb w a else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases eq_or_ne a.fst x with rfl | ha
      · simp only [↓reduceIte, Real.mul_self_sqrt (G.weightedTransProb_nonneg w hw a)]
      · simp [ha]
    rw [hsum]
    have hdiv :
        (∑ a : G.Dart, if a.fst = x then G.weightedTransProb w a else 0) =
          G.weightedMeasure w x / G.weightedMeasure w x := by
      rw [weightedMeasure_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases eq_or_ne a.fst x with rfl | ha
      · simp [weightedTransProb_apply]
      · simp [ha]
    rw [hdiv]
    by_cases hm : G.weightedMeasure w x = 0
    · simp only [hm, div_zero, ↓reduceIte]
    · simp only [hm, div_self hm, ↓reduceIte]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a.fst = x <;> simp [ha, hxy]

/-- Unconditional identity `D_w * (D_wᵀ * D_w) = D_w` for all nonnegative dart weights `w`
(including weights vanishing on a subset of darts). -/
theorem weightedDartIncidence_mul_transpose_mul_self (hw : ∀ a, 0 ≤ w a) :
    G.weightedDartIncidence w * ((G.weightedDartIncidence w)ᵀ * G.weightedDartIncidence w) =
      G.weightedDartIncidence w := by
  ext a x
  rw [Matrix.mul_apply]
  have hsingle :
      (∑ y : V,
          G.weightedDartIncidence w a y *
            ((G.weightedDartIncidence w)ᵀ * G.weightedDartIncidence w) y x) =
        G.weightedDartIncidence w a a.fst *
          ((G.weightedDartIncidence w)ᵀ * G.weightedDartIncidence w) a.fst x :=
    Finset.sum_eq_single a.fst (fun y _ hy ↦ by simp [Ne.symm hy])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsingle, G.weightedDartIncidence_transpose_mul_apply w hw a.fst x]
  rcases eq_or_ne a.fst x with hax | hax
  · rw [← hax]
    simp only [↓reduceIte, weightedDartIncidence_apply]
    by_cases hm : G.weightedMeasure w a.fst = 0
    · simp only [hm, ↓reduceIte, mul_zero]
      have hwa : w a = 0 := by
        by_contra hne
        exact absurd hm (G.weightedMeasure_pos_of_exists w hw
          ⟨a, rfl, (hw a).lt_of_ne' hne⟩).ne'
      simp [weightedTransProb_apply, hwa]
    · simp only [hm, ↓reduceIte, mul_one]
  · simp [hax]

/-- Entrywise formula for the coin projection `D_w * D_wᵀ`. -/
theorem weightedDartIncidence_mul_transpose_apply (a b : G.Dart) :
    (G.weightedDartIncidence w * (G.weightedDartIncidence w)ᵀ) a b =
      if a.fst = b.fst then
        Real.sqrt (G.weightedTransProb w a) * Real.sqrt (G.weightedTransProb w b)
      else 0 := by
  rw [Matrix.mul_apply]
  have hsingle :
      (∑ x : V, G.weightedDartIncidence w a x * (G.weightedDartIncidence w)ᵀ x b) =
        G.weightedDartIncidence w a a.fst * (G.weightedDartIncidence w)ᵀ a.fst b :=
    Finset.sum_eq_single a.fst (fun x _ hx ↦ by simp [Ne.symm hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsingle]
  by_cases hab : a.fst = b.fst
  · simp only [hab, ↓reduceIte, Matrix.transpose_apply, weightedDartIncidence_apply]
  · have hba : b.fst ≠ a.fst := Ne.symm hab
    simp [hab, hba]

/-- Complex boundary operator `d_w : Matrix V G.Dart ℂ` sending `(x, a)` to
`√(p_w(a.symm))` if `a.snd = x` and `0` otherwise. -/
noncomputable def weightedBoundaryMatrix : Matrix V G.Dart ℂ :=
  Matrix.of fun x a ↦ if a.snd = x then (Real.sqrt (G.weightedTransProb w a.symm) : ℂ) else 0

/-- Definitional expansion of `SimpleGraph.weightedBoundaryMatrix`. -/
theorem weightedBoundaryMatrix_def :
    G.weightedBoundaryMatrix w =
      Matrix.of fun x a ↦
        if a.snd = x then (Real.sqrt (G.weightedTransProb w a.symm) : ℂ) else 0 := rfl

/-- Entrywise evaluation of `SimpleGraph.weightedBoundaryMatrix`. -/
@[simp, grind =]
theorem weightedBoundaryMatrix_apply (x : V) (a : G.Dart) :
    G.weightedBoundaryMatrix w x a =
      if a.snd = x then (Real.sqrt (G.weightedTransProb w a.symm) : ℂ) else 0 := rfl

/-- Relates the complex boundary matrix `d_w` to `D_wᵀ * S`. -/
theorem weightedBoundaryMatrix_eq_transpose_mul_dartReversal :
    G.weightedBoundaryMatrix w =
      ((G.weightedDartIncidence w)ᵀ * G.dartReversal).map Complex.ofRealHom := by
  ext x a
  rw [Matrix.map_apply, Matrix.mul_apply,
    Finset.sum_eq_single a.symm
      (fun b _ hb ↦ by simp [show b ≠ a.symm from hb])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    G.dartReversal_apply]
  simp only [↓reduceIte, mul_one, Matrix.transpose_apply, G.weightedDartIncidence_apply,
    Dart.fst_symm, G.weightedBoundaryMatrix_apply]
  by_cases hx : a.snd = x <;> simp [hx]
end WeightedDefinitions

/-! ### 2. Weighted Grover Evolution Matrix, Shift-Coin Factorization, and Unitarity -/

section WeightedGrover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : G.Dart → ℝ)

/-- Real weighted Grover time evolution matrix `U_ℝ(G, w) = (2 D_w D_wᵀ - I) S`. -/
noncomputable def weightedGroverRealMatrix : Matrix G.Dart G.Dart ℝ :=
  ((2 : ℝ) • (G.weightedDartIncidence w * (G.weightedDartIncidence w)ᵀ) - 1) * G.dartReversal

/-- Definitional expansion of `SimpleGraph.weightedGroverRealMatrix`. -/
theorem weightedGroverRealMatrix_def :
    G.weightedGroverRealMatrix w =
      ((2 : ℝ) • (G.weightedDartIncidence w * (G.weightedDartIncidence w)ᵀ) - 1) *
        G.dartReversal := rfl

/-- Explicit entrywise formula for `SimpleGraph.weightedGroverRealMatrix`. -/
@[simp, grind =]
theorem weightedGroverRealMatrix_apply (a b : G.Dart) :
    G.weightedGroverRealMatrix w a b =
      if a = b.symm then
        2 * Real.sqrt (G.weightedTransProb w a) * Real.sqrt (G.weightedTransProb w b.symm) - 1
      else if b.snd = a.fst then
        2 * Real.sqrt (G.weightedTransProb w a) * Real.sqrt (G.weightedTransProb w b.symm)
      else 0 := by
  rw [weightedGroverRealMatrix_def, Matrix.mul_apply,
    Finset.sum_eq_single b.symm
      (fun c _ hc ↦ by simp [show c ≠ b.symm from hc])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    G.dartReversal_apply]
  simp only [↓reduceIte, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    G.weightedDartIncidence_mul_transpose_apply w a b.symm, Dart.fst_symm, Matrix.one_apply]
  by_cases h1 : a = b.symm
  · simp only [h1, Dart.fst_symm, ↓reduceIte, mul_assoc]
  · by_cases h2 : b.snd = a.fst
    · simp only [h1, ↓reduceIte, h2, sub_zero, mul_assoc]
    · have hne : a.fst ≠ b.snd := Ne.symm h2
      simp [h1, h2, hne]

/-- For unit weights, `G.weightedGroverRealMatrix` coincides with `G.groverRealMatrix`. -/
@[simp]
theorem weightedGroverRealMatrix_one :
    G.weightedGroverRealMatrix (fun _ ↦ 1) = G.groverRealMatrix := by
  ext a b
  rw [weightedGroverRealMatrix_def, G.weightedDartIncidence_one, ← G.groverRealMatrix_def]

private lemma weightedCoin_mul_self (hw : ∀ a, 0 ≤ w a) :
    let C : Matrix G.Dart G.Dart ℝ :=
      (2 : ℝ) • (G.weightedDartIncidence w * (G.weightedDartIncidence w)ᵀ) - 1
    C * C = 1 := by
  intro C
  set P : Matrix G.Dart G.Dart ℝ := G.weightedDartIncidence w * (G.weightedDartIncidence w)ᵀ
  have hP2 : P * P = P := by
    calc P * P
        = G.weightedDartIncidence w *
            ((G.weightedDartIncidence w)ᵀ * G.weightedDartIncidence w) *
            (G.weightedDartIncidence w)ᵀ := by simp only [P, Matrix.mul_assoc]
      _ = G.weightedDartIncidence w * (G.weightedDartIncidence w)ᵀ := by
            rw [G.weightedDartIncidence_mul_transpose_mul_self w hw]
  rw [show C = (2 : ℝ) • P - 1 from rfl, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP2]
  ext a b
  simp
  ring

private lemma weightedCoin_isSymm :
    ((2 : ℝ) • (G.weightedDartIncidence w * (G.weightedDartIncidence w)ᵀ) - 1 :
      Matrix G.Dart G.Dart ℝ).IsSymm := by
  have hP : (G.weightedDartIncidence w * (G.weightedDartIncidence w)ᵀ).IsSymm := by
    ext a b
    rw [Matrix.transpose_apply, G.weightedDartIncidence_mul_transpose_apply w,
      G.weightedDartIncidence_mul_transpose_apply w]
    by_cases h : a.fst = b.fst
    · rw [h]
      simp [mul_comm]
    · simp [h, Ne.symm h]
  ext a b
  simp [Matrix.transpose_apply, hP.apply, Matrix.one_apply, eq_comm]

/-- Right orthogonality of `G.weightedGroverRealMatrix w`: `U_ℝ * U_ℝᵀ = 1` for every `w ≥ 0`. -/
theorem weightedGroverRealMatrix_mul_transpose (hw : ∀ a, 0 ≤ w a) :
    G.weightedGroverRealMatrix w * (G.weightedGroverRealMatrix w)ᵀ = 1 := by
  rw [weightedGroverRealMatrix_def, Matrix.transpose_mul, G.isSymm_dartReversal.eq,
    (G.weightedCoin_isSymm w).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc G.dartReversal G.dartReversal, G.dartReversal_mul_dartReversal,
    Matrix.one_mul, G.weightedCoin_mul_self w hw]

/-- Left orthogonality of `G.weightedGroverRealMatrix w`: `U_ℝᵀ * U_ℝ = 1` for every `w ≥ 0`. -/
theorem transpose_mul_weightedGroverRealMatrix (hw : ∀ a, 0 ≤ w a) :
    (G.weightedGroverRealMatrix w)ᵀ * G.weightedGroverRealMatrix w = 1 := by
  rw [weightedGroverRealMatrix_def, Matrix.transpose_mul, G.isSymm_dartReversal.eq,
    (G.weightedCoin_isSymm w).eq, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ G.dartReversal,
    G.weightedCoin_mul_self w hw, Matrix.one_mul, G.dartReversal_mul_dartReversal]

/-- Complex weighted Grover time evolution matrix `U(G, w) ∈ M_{A(G)}(ℂ)`. -/
noncomputable def weightedGroverMatrix : Matrix G.Dart G.Dart ℂ :=
  (G.weightedGroverRealMatrix w).map Complex.ofRealHom

/-- Definitional expansion of `SimpleGraph.weightedGroverMatrix`. -/
theorem weightedGroverMatrix_def :
    G.weightedGroverMatrix w = (G.weightedGroverRealMatrix w).map Complex.ofRealHom := rfl

/-- Entrywise coercion formula for `SimpleGraph.weightedGroverMatrix`. -/
@[simp, grind =]
theorem weightedGroverMatrix_apply (a b : G.Dart) :
    G.weightedGroverMatrix w a b = (G.weightedGroverRealMatrix w a b : ℂ) := rfl

/-- For unit weights, `G.weightedGroverMatrix` coincides with `G.groverMatrix`. -/
@[simp]
theorem weightedGroverMatrix_one :
    G.weightedGroverMatrix (fun _ ↦ 1) = G.groverMatrix := by
  rw [weightedGroverMatrix_def, G.weightedGroverRealMatrix_one, ← G.groverMatrix_def]

/-- Shift-coin factorization `U(G, w) = S * (2 • (d_wᴴ * d_w) - 1)` matching the boundary-matrix
formulation of discrete-time weighted Grover walks. -/
theorem weightedGroverMatrix_eq_shift_mul_coin :
    G.weightedGroverMatrix w =
      G.dartReversal.map Complex.ofRealHom *
        ((2 : ℂ) • ((G.weightedBoundaryMatrix w)ᴴ * G.weightedBoundaryMatrix w) - 1) := by
  let S_ℂ : Matrix G.Dart G.Dart ℂ := G.dartReversal.map Complex.ofRealHom
  let D_ℂ : Matrix G.Dart V ℂ := (G.weightedDartIncidence w).map Complex.ofRealHom
  have hS_sq : S_ℂ * S_ℂ = 1 := by
    rw [← Matrix.map_mul, G.dartReversal_mul_dartReversal]
    ext a b
    simp [Matrix.one_apply]
  have hd_eq : G.weightedBoundaryMatrix w = D_ℂᵀ * S_ℂ := by
    rw [G.weightedBoundaryMatrix_eq_transpose_mul_dartReversal]
    ext x a
    simp [D_ℂ, S_ℂ, Matrix.mul_apply]
  have hstar_d : (G.weightedBoundaryMatrix w)ᴴ = S_ℂ * D_ℂ := by
    rw [hd_eq, Matrix.conjTranspose_mul]
    have hS_conj : S_ℂᴴ = S_ℂ := by
      ext a b
      simp only [S_ℂ, Matrix.conjTranspose_apply, Matrix.map_apply]
      rw [G.isSymm_dartReversal.apply a b]
      simp
    have hD_conj : (D_ℂᵀ)ᴴ = D_ℂ := by
      ext a x
      simp [D_ℂ, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hS_conj, hD_conj]
  have hU_map : G.weightedGroverMatrix w =
      ((2 : ℂ) • (D_ℂ * D_ℂᵀ) - 1) * S_ℂ := by
    let D : Matrix G.Dart V ℝ := G.weightedDartIncidence w
    let S : Matrix G.Dart G.Dart ℝ := G.dartReversal
    have hR : G.weightedGroverRealMatrix w = ((2 : ℝ) • (D * Dᵀ) - 1) * S := rfl
    rw [weightedGroverMatrix_def, hR, Matrix.map_mul]
    ext a b
    simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, D_ℂ, S_ℂ,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases haj : a = j <;> simp [haj, D, S, apply_ite Complex.ofReal, Complex.ofReal_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq]
  rw [hU_map, hstar_d, hd_eq]
  have hL :
      ((2 : ℂ) • (D_ℂ * D_ℂᵀ) - 1) * S_ℂ =
        (2 : ℂ) • (D_ℂ * D_ℂᵀ * S_ℂ) - S_ℂ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have hR :
      S_ℂ * ((2 : ℂ) • ((S_ℂ * D_ℂ) * (D_ℂᵀ * S_ℂ)) - 1) =
        (2 : ℂ) • (D_ℂ * D_ℂᵀ * S_ℂ) - S_ℂ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc S_ℂ,
      ← Matrix.mul_assoc S_ℂ, hS_sq, Matrix.one_mul, Matrix.mul_assoc]
  exact hL.trans hR.symm

private lemma star_weightedGroverMatrix_eq_map :
    star (G.weightedGroverMatrix w) =
      (G.weightedGroverRealMatrix w)ᵀ.map Complex.ofRealHom := by
  ext a b
  simp [Matrix.star_apply, Matrix.transpose_apply]

/-- Right unitarity of `G.weightedGroverMatrix w` for every `w ≥ 0`. -/
theorem weightedGroverMatrix_mul_star (hw : ∀ a, 0 ≤ w a) :
    G.weightedGroverMatrix w * star (G.weightedGroverMatrix w) = 1 := by
  rw [G.star_weightedGroverMatrix_eq_map, G.weightedGroverMatrix_def, ← Matrix.map_mul,
    G.weightedGroverRealMatrix_mul_transpose w hw]
  ext a b
  simp [Matrix.one_apply]

/-- Left unitarity of `G.weightedGroverMatrix w` for every `w ≥ 0`. -/
theorem star_mul_weightedGroverMatrix (hw : ∀ a, 0 ≤ w a) :
    star (G.weightedGroverMatrix w) * G.weightedGroverMatrix w = 1 := by
  rw [G.star_weightedGroverMatrix_eq_map, G.weightedGroverMatrix_def, ← Matrix.map_mul,
    G.transpose_mul_weightedGroverRealMatrix w hw]
  ext a b
  simp [Matrix.one_apply]

/-- `G.weightedGroverMatrix w` belongs to `Matrix.unitaryGroup G.Dart ℂ` for every `w ≥ 0`. -/
theorem weightedGroverMatrix_mem_unitaryGroup (hw : ∀ a, 0 ≤ w a) :
    G.weightedGroverMatrix w ∈ Matrix.unitaryGroup G.Dart ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (G.weightedGroverMatrix_mul_star w hw)

/-- `G.weightedGroverMatrix w` is normal for every `w ≥ 0`. -/
theorem isStarNormal_weightedGroverMatrix (hw : ∀ a, 0 ≤ w a) :
    IsStarNormal (G.weightedGroverMatrix w) :=
  ⟨(G.star_mul_weightedGroverMatrix w hw).trans (G.weightedGroverMatrix_mul_star w hw).symm⟩
end WeightedGrover

/-! ### 3. Weighted Random Walk Matrices and Exact Spectral Mapping -/

section WeightedSMT

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : G.Dart → ℝ)

/-- Weighted random walk transition matrix `W_w : Matrix V V ℝ` on `G` with entry `p_w(a)`
along each dart `a = (x, y)` and `0` for non-adjacent pairs. -/
noncomputable def weightedWalkMatrix : Matrix V V ℝ :=
  Matrix.of fun x y ↦ ∑ a : G.Dart, if a.fst = x ∧ a.snd = y then G.weightedTransProb w a else 0

/-- Definitional expansion of `SimpleGraph.weightedWalkMatrix`. -/
theorem weightedWalkMatrix_def :
    G.weightedWalkMatrix w =
      Matrix.of fun x y ↦
        ∑ a : G.Dart, if a.fst = x ∧ a.snd = y then G.weightedTransProb w a else 0 := rfl

/-- Entrywise evaluation of `SimpleGraph.weightedWalkMatrix`. -/
@[simp, grind =]
theorem weightedWalkMatrix_apply (x y : V) :
    G.weightedWalkMatrix w x y =
      ∑ a : G.Dart, if a.fst = x ∧ a.snd = y then G.weightedTransProb w a else 0 := rfl

/-- For a dart `a : G.Dart`, `G.weightedWalkMatrix w a.fst a.snd = G.weightedTransProb w a`. -/
theorem weightedWalkMatrix_apply_dart (a : G.Dart) :
    G.weightedWalkMatrix w a.fst a.snd = G.weightedTransProb w a := by
  rw [weightedWalkMatrix_apply,
    Finset.sum_eq_single a
      (fun b _ hb ↦ by
        have hne : ¬ (b.fst = a.fst ∧ b.snd = a.snd) :=
          fun ⟨h1, h2⟩ ↦ hb (Dart.ext _ _ (Prod.ext h1 h2))
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- For non-adjacent vertices `¬ G.Adj x y`, `G.weightedWalkMatrix w x y = 0`. -/
theorem weightedWalkMatrix_apply_of_not_adj {x y : V} (hadj : ¬ G.Adj x y) :
    G.weightedWalkMatrix w x y = 0 := by
  rw [weightedWalkMatrix_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hne : ¬ (a.fst = x ∧ a.snd = y) := fun ⟨h1, h2⟩ ↦ hadj (h1 ▸ h2 ▸ a.adj)
  simp [hne]

/-- Entrywise sum formula for `(G.weightedWalkMatrix w *ᵥ f) x`. -/
theorem weightedWalkMatrix_mulVec_apply (f : V → ℝ) (x : V) :
    (G.weightedWalkMatrix w *ᵥ f) x =
      ∑ a : G.Dart, if a.fst = x then G.weightedTransProb w a * f a.snd else 0 := by
  change (∑ y : V, G.weightedWalkMatrix w x y * f y) = _
  simp only [G.weightedWalkMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.fst = x
  · simp only [ha, true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp [ha]

/-- The all-ones vector is stationary for `G.weightedWalkMatrix w` whenever every vertex has
nonzero weighted measure. -/
theorem weightedWalkMatrix_mulVec_one (hm : ∀ x, G.weightedMeasure w x ≠ 0) :
    G.weightedWalkMatrix w *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext x
  rw [G.weightedWalkMatrix_mulVec_apply]
  have hdiv :
      (∑ a : G.Dart, if a.fst = x then G.weightedTransProb w a * 1 else 0) =
        G.weightedMeasure w x / G.weightedMeasure w x := by
    rw [weightedMeasure_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases eq_or_ne a.fst x with ha | ha
    · simp [ha, weightedTransProb_apply]
    · simp [ha]
  rw [hdiv, div_self (hm x)]

/-- Symmetric weighted transition matrix `W_sym(G, w) = D_wᵀ * S * D_w`. -/
noncomputable def weightedSymWalkMatrix : Matrix V V ℝ :=
  (G.weightedDartIncidence w)ᵀ * G.dartReversal * G.weightedDartIncidence w

/-- Definitional expansion of `SimpleGraph.weightedSymWalkMatrix`. -/
theorem weightedSymWalkMatrix_def :
    G.weightedSymWalkMatrix w =
      (G.weightedDartIncidence w)ᵀ * G.dartReversal * G.weightedDartIncidence w := rfl

/-- Entrywise formula for `G.weightedSymWalkMatrix w`. -/
@[simp, grind =]
theorem weightedSymWalkMatrix_apply (x y : V) :
    G.weightedSymWalkMatrix w x y =
      ∑ a : G.Dart,
        if a.fst = x ∧ a.snd = y then
          Real.sqrt (G.weightedTransProb w a) * Real.sqrt (G.weightedTransProb w a.symm)
        else 0 := by
  rw [weightedSymWalkMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, G.dartReversal_apply,
    G.weightedDartIncidence_apply]
  have hrow (a : G.Dart) :
      (∑ b : G.Dart,
          (if a = b.symm then (1 : ℝ) else 0) *
            (if b.fst = y then Real.sqrt (G.weightedTransProb w b) else 0)) =
        if a.snd = y then Real.sqrt (G.weightedTransProb w a.symm) else 0 := by
    rw [Finset.sum_eq_single a.symm
      (fun b _ hne ↦ by
        have h1 : a ≠ b.symm := fun h ↦ hne (by simp [h])
        simp [h1])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  simp_rw [hrow]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hx : a.fst = x <;> by_cases hy : a.snd = y <;> simp [hx, hy]

/-- For every dart weight `w : G.Dart → ℝ`, `G.weightedSymWalkMatrix w` is symmetric. -/
theorem isSymm_weightedSymWalkMatrix :
    (G.weightedSymWalkMatrix w).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, G.weightedSymWalkMatrix_apply, G.weightedSymWalkMatrix_apply]
  refine Finset.sum_bij (fun a _ ↦ a.symm) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congrArg Dart.symm h)
    (fun b _ ↦ ⟨b.symm, Finset.mem_univ _, by simp⟩) (fun a _ ↦ ?_)
  rcases eq_or_ne a.fst y with h1 | h1 <;> rcases eq_or_ne a.snd x with h2 | h2
  · have ha : a.fst = y ∧ a.snd = x := ⟨h1, h2⟩
    have hb : a.symm.fst = x ∧ a.symm.snd = y := ⟨h2, h1⟩
    simp only [ha, hb, Dart.symm_symm, mul_comm]
  · have ha : ¬ (a.fst = y ∧ a.snd = x) := fun ⟨_, h2'⟩ ↦ h2 h2'
    have hb : ¬ (a.symm.fst = x ∧ a.symm.snd = y) := fun ⟨h1', _⟩ ↦ h2 h1'
    simp only [ha, hb, ↓reduceIte]
  · have ha : ¬ (a.fst = y ∧ a.snd = x) := fun ⟨h1', _⟩ ↦ h1 h1'
    have hb : ¬ (a.symm.fst = x ∧ a.symm.snd = y) := fun ⟨_, h2'⟩ ↦ h1 h2'
    simp only [ha, hb, ↓reduceIte]
  · have ha : ¬ (a.fst = y ∧ a.snd = x) := fun ⟨h1', _⟩ ↦ h1 h1'
    have hb : ¬ (a.symm.fst = x ∧ a.symm.snd = y) := fun ⟨h1', _⟩ ↦ h2 h1'
    simp only [ha, hb, ↓reduceIte]

/-- Exact similarity `W_sym(G, w) = M_w^{1/2} * W_w * M_w^{-1/2}` for symmetric positive
dart weights. -/
theorem weightedSymWalkMatrix_eq_conj_weightedWalkMatrix
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 < w a) :
    G.weightedSymWalkMatrix w =
      Matrix.diagonal (fun x ↦ Real.sqrt (G.weightedMeasure w x)) *
        G.weightedWalkMatrix w *
        Matrix.diagonal (fun x ↦ (Real.sqrt (G.weightedMeasure w x))⁻¹) := by
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ (hw a).le
  ext x y
  rw [G.weightedSymWalkMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    G.weightedWalkMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.fst = x ∧ a.snd = y
  · rcases ha with ⟨rfl, rfl⟩
    simp only [weightedTransProb_apply, Dart.fst_symm, hsymm a]
    have hx_pos : 0 < G.weightedMeasure w a.fst :=
      G.weightedMeasure_pos_of_exists w hw0 ⟨a, rfl, hw a⟩
    have hy_pos : 0 < G.weightedMeasure w a.snd :=
      G.weightedMeasure_pos_of_exists w hw0 ⟨a.symm, rfl, hw a.symm⟩
    rw [Real.sqrt_div (hw0 a), Real.sqrt_div (hw0 a)]
    have hsq : Real.sqrt (w a) * Real.sqrt (w a) = w a := Real.mul_self_sqrt (hw0 a)
    have hsx : Real.sqrt (G.weightedMeasure w a.fst) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hsy : Real.sqrt (G.weightedMeasure w a.snd) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    calc (Real.sqrt (w a) / Real.sqrt (G.weightedMeasure w a.fst)) *
          (Real.sqrt (w a) / Real.sqrt (G.weightedMeasure w a.snd))
        = (Real.sqrt (w a) * Real.sqrt (w a)) /
            (Real.sqrt (G.weightedMeasure w a.fst) * Real.sqrt (G.weightedMeasure w a.snd)) := by
            ring
      _ = w a /
            (Real.sqrt (G.weightedMeasure w a.fst) * Real.sqrt (G.weightedMeasure w a.snd)) := by
            rw [hsq]
      _ = (Real.sqrt (G.weightedMeasure w a.fst) * (w a / G.weightedMeasure w a.fst)) *
            (Real.sqrt (G.weightedMeasure w a.snd))⁻¹ := by
            field_simp [hsx, hsy]
            rw [Real.sq_sqrt hx_pos.le]
  · simp [ha]

private lemma groverEntry_mul_sqrt {a b : G.Dart}
    (hw : ∀ d, 0 ≤ w d) (hsymm : ∀ d, w d.symm = w d)
    (hm_pos : 0 < G.weightedMeasure w a.fst) (hbst : b.snd = a.fst) :
    2 * Real.sqrt (G.weightedTransProb w a) * Real.sqrt (G.weightedTransProb w b.symm) *
        Real.sqrt (w b) =
      2 * Real.sqrt (w a) * (w b / G.weightedMeasure w a.fst) := by
  simp_rw [G.weightedTransProb_apply, Dart.fst_symm, hbst, hsymm b]
  rw [mul_assoc (2 : ℝ), sqrt_div_mul_sqrt_div (hw a) (hw b) hm_pos]
  have hsq : Real.sqrt (w b) * Real.sqrt (w b) = w b := Real.mul_self_sqrt (hw b)
  calc 2 * (Real.sqrt (w a) * Real.sqrt (w b) / G.weightedMeasure w a.fst) * Real.sqrt (w b)
      = 2 * Real.sqrt (w a) *
          ((Real.sqrt (w b) * Real.sqrt (w b)) / G.weightedMeasure w a.fst) := by
          ring
    _ = 2 * Real.sqrt (w a) * (w b / G.weightedMeasure w a.fst) := by rw [hsq]

/-- Exact weighted Spectral Mapping eigenvector lift: if `w` is symmetric and positive,
`(W_w).map (↑) *ᵥ f = c • f`, and `μ^2 - 2 c μ + 1 = 0`, then
`ψ a = √(w a) * (f a.snd - μ * f a.fst)` satisfies `U(G, w) *ᵥ ψ = μ • ψ`. -/
theorem weightedGroverMatrix_mulVec_lift
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 < w a)
    {c : ℝ} {μ : ℂ} (hpoly : μ ^ 2 - 2 * (c : ℂ) * μ + 1 = 0)
    (f : V → ℂ) (hf : (G.weightedWalkMatrix w).map Complex.ofRealHom *ᵥ f = (c : ℂ) • f) :
    let ψ : G.Dart → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ) * (f a.snd - μ * f a.fst)
    G.weightedGroverMatrix w *ᵥ ψ = μ • ψ := by
  intro ψ
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ (hw a).le
  ext a
  rw [Matrix.mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hm_pos : 0 < G.weightedMeasure w a.fst :=
    G.weightedMeasure_pos_of_exists w hw0 ⟨a, rfl, hw a⟩
  have hm_ne : (G.weightedMeasure w a.fst : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  have hterm (b : G.Dart) :
      G.weightedGroverMatrix w a b * ψ b =
        (if b.snd = a.fst then
          (2 : ℂ) * (Real.sqrt (w a) : ℂ) * ((w b : ℂ) / (G.weightedMeasure w a.fst : ℂ)) *
            (f a.fst - μ * f b.fst)
        else 0) - (if a = b.symm then ψ b else 0) := by
    rw [G.weightedGroverMatrix_apply, G.weightedGroverRealMatrix_apply w a b]
    by_cases hsymm_ab : a = b.symm
    · have hbst : b.snd = a.fst := by rw [hsymm_ab]; rfl
      have hreal := congrArg Complex.ofReal (groverEntry_mul_sqrt G w hw0 hsymm hm_pos hbst)
      push_cast at hreal
      rw [hsymm_ab] at hreal ⊢
      simp only [↓reduceIte, Dart.fst_symm, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_one, ψ]
      rw [sub_mul, one_mul]
      calc (2 : ℂ) * (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
              (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
            ((Real.sqrt (w b) : ℂ) * (f b.symm.fst - μ * f b.fst)) -
            (Real.sqrt (w b) : ℂ) * (f b.symm.fst - μ * f b.fst)
          = ((2 : ℂ) * (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
              (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
              (Real.sqrt (w b) : ℂ)) * (f b.symm.fst - μ * f b.fst) -
            (Real.sqrt (w b) : ℂ) * (f b.symm.fst - μ * f b.fst) := by ring
        _ = (2 : ℂ) * (Real.sqrt (w b.symm) : ℂ) *
              ((w b : ℂ) / (G.weightedMeasure w b.symm.fst : ℂ)) *
              (f b.symm.fst - μ * f b.fst) -
            (Real.sqrt (w b) : ℂ) * (f b.symm.fst - μ * f b.fst) := by rw [hreal]
    · by_cases hbst : b.snd = a.fst
      · have hreal := congrArg Complex.ofReal (groverEntry_mul_sqrt G w hw0 hsymm hm_pos hbst)
        push_cast at hreal
        simp only [hsymm_ab, ↓reduceIte, hbst, Complex.ofReal_mul, Complex.ofReal_ofNat,
          sub_zero, ψ]
        calc ((2 : ℂ) * (Real.sqrt (G.weightedTransProb w a) : ℂ) *
              (Real.sqrt (G.weightedTransProb w b.symm) : ℂ)) *
              ((Real.sqrt (w b) : ℂ) * (f a.fst - μ * f b.fst))
            = ((2 : ℂ) * (Real.sqrt (G.weightedTransProb w a) : ℂ) *
                (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
                (Real.sqrt (w b) : ℂ)) * (f a.fst - μ * f b.fst) := by ring
          _ = (2 : ℂ) * (Real.sqrt (w a) : ℂ) * ((w b : ℂ) / (G.weightedMeasure w a.fst : ℂ)) *
                (f a.fst - μ * f b.fst) := by rw [hreal]
      · simp only [hsymm_ab, ↓reduceIte, hbst, Complex.ofReal_zero, zero_mul, sub_zero]
  change (∑ b : G.Dart, G.weightedGroverMatrix w a b * ψ b) = _
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_sub_distrib]
  have hsymm_sum : (∑ b : G.Dart, if a = b.symm then ψ b else 0) = ψ a.symm := by
    rw [Finset.sum_eq_single a.symm
      (fun b _ hb ↦ by
        have h1 : a ≠ b.symm := fun h ↦ hb (by simp [h])
        simp [h1])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hmain_sum :
      (∑ b : G.Dart,
          if b.snd = a.fst then
            (2 : ℂ) * (Real.sqrt (w a) : ℂ) * ((w b : ℂ) / (G.weightedMeasure w a.fst : ℂ)) *
              (f a.fst - μ * f b.fst)
          else 0) =
        (2 : ℂ) * (Real.sqrt (w a) : ℂ) * (f a.fst - μ * (c : ℂ) * f a.fst) := by
    have hbij :
        (∑ b : G.Dart,
            if b.snd = a.fst then
              (2 : ℂ) * (Real.sqrt (w a) : ℂ) * ((w b : ℂ) / (G.weightedMeasure w a.fst : ℂ)) *
                (f a.fst - μ * f b.fst)
            else 0) =
          ∑ d : G.Dart,
            if d.fst = a.fst then
              (2 : ℂ) * (Real.sqrt (w a) : ℂ) *
                ((G.weightedTransProb w d : ℂ) * (f a.fst - μ * f d.snd))
            else 0 := by
      refine Finset.sum_bij (fun b _ ↦ b.symm) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by simpa using congrArg Dart.symm h)
        (fun d _ ↦ ⟨d.symm, Finset.mem_univ _, by simp⟩) (fun b _ ↦ ?_)
      by_cases hb : b.snd = a.fst
      · have hd : b.symm.fst = a.fst := hb
        have hsnd : b.symm.snd = b.fst := rfl
        simp only [hb, ↓reduceIte, hd, hsnd, G.weightedTransProb_apply, hsymm b]
        push_cast
        ring
      · simp [hb]
    rw [hbij]
    have hsplit :
        (∑ d : G.Dart,
            if d.fst = a.fst then
              (2 : ℂ) * (Real.sqrt (w a) : ℂ) *
                ((G.weightedTransProb w d : ℂ) * (f a.fst - μ * f d.snd))
            else 0) =
          (2 : ℂ) * (Real.sqrt (w a) : ℂ) * f a.fst *
            (∑ d : G.Dart, if d.fst = a.fst then (G.weightedTransProb w d : ℂ) else 0) -
          (2 : ℂ) * (Real.sqrt (w a) : ℂ) * μ *
            (∑ d : G.Dart,
              if d.fst = a.fst then (G.weightedTransProb w d : ℂ) * f d.snd else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
    have hsum_prob :
        (∑ d : G.Dart, if d.fst = a.fst then (G.weightedTransProb w d : ℂ) else 0) = 1 := by
      have hreal : (∑ d : G.Dart, if d.fst = a.fst then G.weightedTransProb w d else 0) = 1 := by
        have hdiv :
            (∑ d : G.Dart, if d.fst = a.fst then G.weightedTransProb w d else 0) =
              G.weightedMeasure w a.fst / G.weightedMeasure w a.fst := by
          rw [weightedMeasure_apply, Finset.sum_div]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rcases eq_or_ne d.fst a.fst with hd | hd
          · simp [hd, weightedTransProb_apply]
          · simp [hd]
        rw [hdiv, div_self hm_pos.ne']
      simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
        Complex.ofReal_one] using congrArg Complex.ofReal hreal
    have hsum_walk :
        (∑ d : G.Dart, if d.fst = a.fst then (G.weightedTransProb w d : ℂ) * f d.snd else 0) =
          (c : ℂ) * f a.fst := by
      have hrow := congrFun hf a.fst
      change (∑ y : V, (G.weightedWalkMatrix w a.fst y : ℂ) * f y) = (c : ℂ) * f a.fst at hrow
      rw [← hrow]
      simp only [G.weightedWalkMatrix_apply, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : d.fst = a.fst
      · simp only [hd, true_and, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp [hd]
    rw [hsplit, hsum_prob, hsum_walk]
    ring
  rw [hsymm_sum, hmain_sum]
  dsimp only [ψ]
  have hsnd : a.symm.snd = a.fst := rfl
  rw [hsymm a, Dart.fst_symm, hsnd]
  have hmu : μ ^ 2 = 2 * (c : ℂ) * μ - 1 := by linear_combination hpoly
  calc (2 : ℂ) * (Real.sqrt (w a) : ℂ) * (f a.fst - μ * (c : ℂ) * f a.fst) -
        (Real.sqrt (w a) : ℂ) * (f a.fst - μ * f a.snd)
      = (Real.sqrt (w a) : ℂ) * (μ * f a.snd + (1 - 2 * (c : ℂ) * μ) * f a.fst) := by ring
    _ = (Real.sqrt (w a) : ℂ) * (μ * f a.snd - μ ^ 2 * f a.fst) := by rw [hmu]; ring
    _ = μ * ((Real.sqrt (w a) : ℂ) * (f a.snd - μ * f a.fst)) := by ring

/-- Specialization of `weightedGroverMatrix_mulVec_lift` to `μ = exp (i θ)` and `c = cos θ`. -/
theorem weightedGroverMatrix_mulVec_lift_exp_I
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 < w a) (θ : ℝ)
    (f : V → ℂ)
    (hf : (G.weightedWalkMatrix w).map Complex.ofRealHom *ᵥ f = (Real.cos θ : ℂ) • f) :
    let μ := Complex.exp (Complex.I * θ)
    let ψ : G.Dart → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ) * (f a.snd - μ * f a.fst)
    G.weightedGroverMatrix w *ᵥ ψ = μ • ψ := by
  intro μ
  have hpoly : μ ^ 2 - 2 * (Real.cos θ : ℂ) * μ + 1 = 0 := by
    have hcos : (Real.cos θ : ℂ) = (μ + Complex.exp (-Complex.I * θ)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      simp [μ, mul_comm Complex.I (θ : ℂ)]
    have hmul : μ * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [hcos]
    calc μ ^ 2 - 2 * ((μ + Complex.exp (-Complex.I * θ)) / 2) * μ + 1
        = 1 - μ * Complex.exp (-Complex.I * θ) := by ring
      _ = 0 := by rw [hmul, sub_self]
  exact G.weightedGroverMatrix_mulVec_lift w hsymm hw hpoly f hf

/-- Specialization of `weightedGroverMatrix_mulVec_lift` to `μ = exp (-i θ)` and `c = cos θ`. -/
theorem weightedGroverMatrix_mulVec_lift_neg_exp_I
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 < w a) (θ : ℝ)
    (f : V → ℂ)
    (hf : (G.weightedWalkMatrix w).map Complex.ofRealHom *ᵥ f = (Real.cos θ : ℂ) • f) :
    let μ := Complex.exp (-Complex.I * θ)
    let ψ : G.Dart → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ) * (f a.snd - μ * f a.fst)
    G.weightedGroverMatrix w *ᵥ ψ = μ • ψ := by
  simpa using G.weightedGroverMatrix_mulVec_lift_exp_I w hsymm hw (-θ) f (by simpa using hf)

private lemma sum_weightedMeasure_mul (g : V → ℝ) :
    ∑ x : V, G.weightedMeasure w x * g x = ∑ a : G.Dart, w a * g a.fst := by
  simp_rw [G.weightedMeasure_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_eq_single a.fst (fun x _ hx ↦ by simp [Ne.symm hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

omit [DecidableEq V] in
private lemma sum_dart_weight_mul_snd (hsymm : ∀ a, w a.symm = w a) (g : V → ℝ) :
    (∑ a : G.Dart, w a * g a.snd) = ∑ a : G.Dart, w a * g a.fst := by
  refine Finset.sum_bij (fun a _ ↦ a.symm) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congrArg Dart.symm h)
    (fun b _ ↦ ⟨b.symm, Finset.mem_univ _, by simp⟩) (fun a _ ↦ ?_)
  rw [hsymm a, Dart.fst_symm]

private lemma sum_dart_weight_mul_conj_snd_of_walk_mulVec
    (hw0 : ∀ a, 0 ≤ w a) (θ : ℝ) (μ : ℂ) (f : V → ℂ)
    (hf : (G.weightedWalkMatrix w).map Complex.ofRealHom *ᵥ f = (Real.cos θ : ℂ) • f) :
    (∑ a : G.Dart, starRingEnd ℂ μ * ((w a : ℂ) * starRingEnd ℂ (f a.fst) * f a.snd)) =
      starRingEnd ℂ μ * (Real.cos θ : ℂ) *
        ∑ x : V, ((G.weightedMeasure w x : ℂ) * Complex.normSq (f x)) := by
  have hwalk (x : V) :
      (∑ a : G.Dart, if a.fst = x then (w a : ℂ) * f a.snd else 0) =
        (G.weightedMeasure w x : ℂ) * ((Real.cos θ : ℂ) * f x) := by
    rcases lt_or_eq_of_le (G.weightedMeasure_nonneg w hw0 x) with hpos | hzero
    · have hrow := congrFun hf x
      change (∑ y : V, (G.weightedWalkMatrix w x y : ℂ) * f y) = (Real.cos θ : ℂ) * f x at hrow
      simp only [G.weightedWalkMatrix_apply, Complex.ofReal_sum, Finset.sum_mul] at hrow
      rw [Finset.sum_comm] at hrow
      have hsum_w :
          (∑ a : G.Dart,
              ∑ y : V,
                ((if a.fst = x ∧ a.snd = y then G.weightedTransProb w a else 0 : ℝ) : ℂ) *
                  f y) =
            ∑ a : G.Dart, if a.fst = x then (G.weightedTransProb w a : ℂ) * f a.snd else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a.fst = x
        · simp only [ha, true_and, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp [ha]
      rw [hsum_w] at hrow
      have hm_ne : (G.weightedMeasure w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      calc (∑ a : G.Dart, if a.fst = x then (w a : ℂ) * f a.snd else 0)
          = (G.weightedMeasure w x : ℂ) *
              ∑ a : G.Dart,
                if a.fst = x then (G.weightedTransProb w a : ℂ) * f a.snd else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rcases eq_or_ne a.fst x with rfl | ha
              · simp only [↓reduceIte, G.weightedTransProb_apply]
                push_cast
                field_simp [hm_ne]
              · simp [ha]
        _ = (G.weightedMeasure w x : ℂ) * ((Real.cos θ : ℂ) * f x) := by rw [hrow]
    · have hw_zero : ∀ a : G.Dart, a.fst = x → w a = 0 := by
        intro a ha
        by_contra hne
        have hpos : 0 < G.weightedMeasure w x :=
          G.weightedMeasure_pos_of_exists w hw0 ⟨a, ha, (hw0 a).lt_of_ne' hne⟩
        linarith
      rw [← hzero, Complex.ofReal_zero, zero_mul]
      exact Finset.sum_eq_zero fun a _ ↦ by
        by_cases ha : a.fst = x <;> simp [ha, hw_zero a]
  calc (∑ a : G.Dart, starRingEnd ℂ μ * ((w a : ℂ) * starRingEnd ℂ (f a.fst) * f a.snd))
      = starRingEnd ℂ μ * ∑ x : V, starRingEnd ℂ (f x) *
          ∑ a : G.Dart, if a.fst = x then (w a : ℂ) * f a.snd else 0 := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a.fst
          (fun x _ hx ↦ by simp [Ne.symm hx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]
        ring
    _ = starRingEnd ℂ μ * ∑ x : V, starRingEnd ℂ (f x) *
          ((G.weightedMeasure w x : ℂ) * ((Real.cos θ : ℂ) * f x)) := by
        congr 1
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hwalk x]
    _ = starRingEnd ℂ μ * (Real.cos θ : ℂ) *
          ∑ x : V, ((G.weightedMeasure w x : ℂ) * Complex.normSq (f x)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hconj_f : f x * starRingEnd ℂ (f x) = (Complex.normSq (f x) : ℂ) :=
          Complex.mul_conj (f x)
        calc starRingEnd ℂ μ *
              (starRingEnd ℂ (f x) * ((G.weightedMeasure w x : ℂ) * ((Real.cos θ : ℂ) * f x)))
            = starRingEnd ℂ μ * (Real.cos θ : ℂ) *
                ((G.weightedMeasure w x : ℂ) * (f x * starRingEnd ℂ (f x))) := by ring
          _ = starRingEnd ℂ μ * (Real.cos θ : ℂ) *
                ((G.weightedMeasure w x : ℂ) * (Complex.normSq (f x) : ℂ)) := by
                rw [hconj_f]

/-- Exact squared Euclidean norm of the lifted eigenvector
`ψ a = √(w a) * (f a.snd - exp(±iθ) f a.fst)` when `(W_w).map (↑) *ᵥ f = cos θ • f`:
`∑ a, ‖ψ a‖² = 2 sin² θ ∑ x, m_w(x) ‖f x‖²`. -/
theorem normSq_lift_exp_I
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 < w a) (θ : ℝ) (s : ℝ) (hs : s ^ 2 = 1)
    (f : V → ℂ)
    (hf : (G.weightedWalkMatrix w).map Complex.ofRealHom *ᵥ f = (Real.cos θ : ℂ) • f) :
    let μ := Complex.exp ((s : ℂ) * Complex.I * θ)
    ∑ a : G.Dart, Complex.normSq ((Real.sqrt (w a) : ℂ) * (f a.snd - μ * f a.fst)) =
      2 * (Real.sin θ) ^ 2 * ∑ x : V, G.weightedMeasure w x * Complex.normSq (f x) := by
  intro μ
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ (hw a).le
  have hmu_norm : Complex.normSq μ = 1 := by
    have harg : (s : ℂ) * Complex.I * (θ : ℂ) = ((s * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    change Complex.normSq (Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ))) = 1
    rw [harg]
    exact normSq_exp_mul_I (s * θ)
  have hmu_add : μ + starRingEnd ℂ μ = (2 * Real.cos θ : ℂ) := by
    have hconj : starRingEnd ℂ μ = Complex.exp (-(s : ℂ) * Complex.I * θ) := by
      simp [μ, ← Complex.exp_conj]
    rw [hconj, Complex.ofReal_cos, Complex.cos]
    have hmul :
        Complex.exp ((s : ℂ) * Complex.I * θ) + Complex.exp (-(s : ℂ) * Complex.I * θ) =
          Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · simp [mul_comm Complex.I (θ : ℂ)]
      · simp [mul_comm Complex.I (θ : ℂ), add_comm]
    rw [hmul]
    ring
  have hterm (a : G.Dart) :
      Complex.normSq ((Real.sqrt (w a) : ℂ) * (f a.snd - μ * f a.fst)) =
        w a * Complex.normSq (f a.snd) + w a * Complex.normSq (f a.fst) -
          2 * Complex.re (starRingEnd ℂ μ * ((w a : ℂ) * starRingEnd ℂ (f a.fst) * f a.snd)) := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hw0 a),
      Complex.normSq_sub, Complex.normSq_mul, hmu_norm, one_mul]
    have hprod :
        f a.snd * starRingEnd ℂ (μ * f a.fst) =
          starRingEnd ℂ μ * (starRingEnd ℂ (f a.fst) * f a.snd) := by
      rw [map_mul]
      ring
    have hre_scale :
        Complex.re (starRingEnd ℂ μ * ((w a : ℂ) * starRingEnd ℂ (f a.fst) * f a.snd)) =
          w a * Complex.re (starRingEnd ℂ μ * (starRingEnd ℂ (f a.fst) * f a.snd)) := by
      have hassoc :
          starRingEnd ℂ μ * ((w a : ℂ) * starRingEnd ℂ (f a.fst) * f a.snd) =
            (w a : ℂ) * (starRingEnd ℂ μ * (starRingEnd ℂ (f a.fst) * f a.snd)) := by ring
      rw [hassoc, Complex.re_ofReal_mul]
    rw [hprod, hre_scale]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hfst :
      (∑ a : G.Dart, w a * Complex.normSq (f a.fst)) =
        ∑ x : V, G.weightedMeasure w x * Complex.normSq (f x) :=
    (sum_weightedMeasure_mul G w (fun x ↦ Complex.normSq (f x))).symm
  have hsnd :
      (∑ a : G.Dart, w a * Complex.normSq (f a.snd)) =
        ∑ x : V, G.weightedMeasure w x * Complex.normSq (f x) :=
    (sum_dart_weight_mul_snd G w hsymm (fun x ↦ Complex.normSq (f x))).trans hfst
  have hcross_eq := sum_dart_weight_mul_conj_snd_of_walk_mulVec G w hw0 θ μ f hf
  have hsum_real :
      (∑ x : V, ((G.weightedMeasure w x : ℂ) * Complex.normSq (f x))) =
        ((∑ x : V, G.weightedMeasure w x * Complex.normSq (f x) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hfst, hsnd]
  have hsum_re :
      (∑ a : G.Dart,
          2 * Complex.re (starRingEnd ℂ μ * ((w a : ℂ) * starRingEnd ℂ (f a.fst) * f a.snd))) =
        2 * Complex.re (starRingEnd ℂ μ * (Real.cos θ : ℂ) *
          ((∑ x : V, G.weightedMeasure w x * Complex.normSq (f x) : ℝ) : ℂ)) := by
    rw [← Finset.mul_sum, ← Complex.re_sum, hcross_eq, hsum_real]
  rw [hsum_re]
  set S_norm : ℝ := ∑ x : V, G.weightedMeasure w x * Complex.normSq (f x)
  have hre :
      Complex.re (starRingEnd ℂ μ * (Real.cos θ : ℂ) * (S_norm : ℂ)) =
        Real.cos θ * Real.cos θ * S_norm := by
    have hmul : Complex.re (starRingEnd ℂ μ * (Real.cos θ : ℂ) * (S_norm : ℂ)) =
        Complex.re (starRingEnd ℂ μ) * (Real.cos θ * S_norm) := by
      have hcr : ((Real.cos θ : ℂ) * (S_norm : ℂ)) = ((Real.cos θ * S_norm : ℝ) : ℂ) := by
        push_cast; rfl
      rw [mul_assoc, hcr, Complex.re_mul_ofReal]
    have hmu_re : Complex.re μ = Real.cos θ := by
      have h2 := congrArg Complex.re hmu_add
      simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat] at h2
      linarith
    rw [hmul, Complex.conj_re, hmu_re]
    ring
  rw [hre]
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ * Real.cos θ := by
    rw [← sq]; exact Real.sin_sq θ
  rw [hsin]
  ring

/-- For eigenvalue `σ ∈ {1, -1}` of `W_w` (`W_w *ᵥ f = σ • f`) with symmetric positive weights
`w`, every dart `a : G.Dart` satisfies `f a.snd = σ * f a.fst`. -/
theorem weightedWalkMatrix_eq_sign_of_mulVec
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 < w a)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (f : V → ℝ) (hf : G.weightedWalkMatrix w *ᵥ f = σ • f)
    (a : G.Dart) :
    f a.snd = σ * f a.fst := by
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ (hw a).le
  have hsum_sq : (∑ d : G.Dart, w d * (f d.snd - σ * f d.fst) ^ 2) = 0 := by
    have hexp (d : G.Dart) :
        w d * (f d.snd - σ * f d.fst) ^ 2 =
          w d * f d.snd ^ 2 + σ ^ 2 * (w d * f d.fst ^ 2) -
            2 * σ * (w d * f d.fst * f d.snd) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfst :
        (∑ d : G.Dart, w d * f d.fst ^ 2) = ∑ x : V, G.weightedMeasure w x * f x ^ 2 :=
      (sum_weightedMeasure_mul G w (fun x ↦ f x ^ 2)).symm
    have hsnd :
        (∑ d : G.Dart, w d * f d.snd ^ 2) = ∑ x : V, G.weightedMeasure w x * f x ^ 2 :=
      (sum_dart_weight_mul_snd G w hsymm (fun x ↦ f x ^ 2)).trans hfst
    have hrow_sum (x : V) :
        (∑ d : G.Dart, if d.fst = x then w d * f d.snd else 0) =
          G.weightedMeasure w x * (σ * f x) := by
      by_cases hm : G.weightedMeasure w x = 0
      · have hw_zero : ∀ d : G.Dart, d.fst = x → w d = 0 := by
          intro d hd
          by_contra hne
          have hpos : 0 < G.weightedMeasure w x :=
            G.weightedMeasure_pos_of_exists w hw0 ⟨d, hd, (hw0 d).lt_of_ne' hne⟩
          linarith
        rw [hm, zero_mul]
        exact Finset.sum_eq_zero fun d _ ↦ by
          by_cases hd : d.fst = x <;> simp [hd, hw_zero d]
      · have hrow := congrFun hf x
        rw [weightedWalkMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
        calc (∑ d : G.Dart, if d.fst = x then w d * f d.snd else 0)
            = G.weightedMeasure w x *
                ∑ d : G.Dart,
                  if d.fst = x then G.weightedTransProb w d * f d.snd else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                rcases eq_or_ne d.fst x with rfl | hd
                · simp only [↓reduceIte, G.weightedTransProb_apply]
                  field_simp [hm]
                · simp [hd]
          _ = G.weightedMeasure w x * (σ * f x) := by rw [hrow]
    have hcross :
        (∑ d : G.Dart, w d * f d.fst * f d.snd) =
          σ * ∑ x : V, G.weightedMeasure w x * f x ^ 2 := by
      have hpart :
          (∑ x : V, f x * ∑ d : G.Dart, if d.fst = x then w d * f d.snd else 0) =
            ∑ d : G.Dart, w d * f d.fst * f d.snd := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_eq_single d.fst
          (fun x _ hx ↦ by simp [Ne.symm hx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]
        ring
      calc (∑ d : G.Dart, w d * f d.fst * f d.snd)
          = ∑ x : V, f x * ∑ d : G.Dart, if d.fst = x then w d * f d.snd else 0 := hpart.symm
        _ = ∑ x : V, f x * (G.weightedMeasure w x * (σ * f x)) := by
              refine Finset.sum_congr rfl fun x _ ↦ by rw [hrow_sum x]
        _ = σ * ∑ x : V, G.weightedMeasure w x * f x ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
    rw [hfst, hsnd, hcross]
    calc (∑ x : V, G.weightedMeasure w x * f x ^ 2) +
          σ ^ 2 * (∑ x : V, G.weightedMeasure w x * f x ^ 2) -
          2 * σ * (σ * ∑ x : V, G.weightedMeasure w x * f x ^ 2)
        = (1 + σ ^ 2 - 2 * σ ^ 2) * ∑ x : V, G.weightedMeasure w x * f x ^ 2 := by ring
      _ = (1 + 1 - 2 * 1) * ∑ x : V, G.weightedMeasure w x * f x ^ 2 := by rw [hσ]
      _ = 0 := by ring
  have hall :
      ∀ d ∈ (Finset.univ : Finset G.Dart), w d * (f d.snd - σ * f d.fst) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦
      mul_nonneg (hw0 d) (sq_nonneg _)).mp hsum_sq
  have ha0 := hall a (Finset.mem_univ a)
  rcases mul_eq_zero.mp ha0 with hwa | hsq
  · exact absurd hwa (hw a).ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For eigenvalue `σ ∈ {1, -1}` of `W_w` (`W_w *ᵥ f = σ • f`), `ψ a = √(w a) * f a.snd` is an
exact `σ`-eigenvector of `U(G, w)`. -/
theorem weightedGroverMatrix_mulVec_lift_sign
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 < w a)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (f : V → ℝ) (hf : G.weightedWalkMatrix w *ᵥ f = σ • f) :
    let ψ : G.Dart → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ) * (f a.snd : ℂ)
    G.weightedGroverMatrix w *ᵥ ψ = (σ : ℂ) • ψ := by
  intro ψ
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ (hw a).le
  have hwalk_symm : ∀ a : G.Dart, f a.snd = σ * f a.fst :=
    G.weightedWalkMatrix_eq_sign_of_mulVec w hsymm hw hσ f hf
  ext a
  rw [Matrix.mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hm_pos : 0 < G.weightedMeasure w a.fst :=
    G.weightedMeasure_pos_of_exists w hw0 ⟨a, rfl, hw a⟩
  have hm_ne : (G.weightedMeasure w a.fst : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  have hterm (b : G.Dart) :
      G.weightedGroverMatrix w a b * ψ b =
        (if b.snd = a.fst then
          (2 : ℂ) * (Real.sqrt (w a) : ℂ) * ((w b : ℂ) / (G.weightedMeasure w a.fst : ℂ)) *
            (f a.fst : ℂ)
        else 0) - (if a = b.symm then ψ b else 0) := by
    rw [G.weightedGroverMatrix_apply, G.weightedGroverRealMatrix_apply w a b]
    by_cases hsymm_ab : a = b.symm
    · have hbst : b.snd = a.fst := by rw [hsymm_ab]; rfl
      have hreal := congrArg Complex.ofReal (groverEntry_mul_sqrt G w hw0 hsymm hm_pos hbst)
      push_cast at hreal
      rw [hsymm_ab] at hreal ⊢
      simp only [↓reduceIte, Dart.fst_symm, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_one, ψ]
      rw [sub_mul, one_mul]
      calc (2 : ℂ) * (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
              (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
            ((Real.sqrt (w b) : ℂ) * (f b.symm.fst : ℂ)) -
            (Real.sqrt (w b) : ℂ) * (f b.symm.fst : ℂ)
          = ((2 : ℂ) * (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
              (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
              (Real.sqrt (w b) : ℂ)) * (f b.symm.fst : ℂ) -
            (Real.sqrt (w b) : ℂ) * (f b.symm.fst : ℂ) := by ring
        _ = (2 : ℂ) * (Real.sqrt (w b.symm) : ℂ) *
              ((w b : ℂ) / (G.weightedMeasure w b.symm.fst : ℂ)) *
              (f b.symm.fst : ℂ) -
            (Real.sqrt (w b) : ℂ) * (f b.symm.fst : ℂ) := by rw [hreal]
    · by_cases hbst : b.snd = a.fst
      · have hreal := congrArg Complex.ofReal (groverEntry_mul_sqrt G w hw0 hsymm hm_pos hbst)
        push_cast at hreal
        simp only [hsymm_ab, ↓reduceIte, hbst, Complex.ofReal_mul, Complex.ofReal_ofNat,
          sub_zero, ψ]
        calc ((2 : ℂ) * (Real.sqrt (G.weightedTransProb w a) : ℂ) *
              (Real.sqrt (G.weightedTransProb w b.symm) : ℂ)) *
              ((Real.sqrt (w b) : ℂ) * (f a.fst : ℂ))
            = ((2 : ℂ) * (Real.sqrt (G.weightedTransProb w a) : ℂ) *
                (Real.sqrt (G.weightedTransProb w b.symm) : ℂ) *
                (Real.sqrt (w b) : ℂ)) * (f a.fst : ℂ) := by ring
          _ = (2 : ℂ) * (Real.sqrt (w a) : ℂ) * ((w b : ℂ) / (G.weightedMeasure w a.fst : ℂ)) *
                (f a.fst : ℂ) := by rw [hreal]
      · simp only [hsymm_ab, ↓reduceIte, hbst, Complex.ofReal_zero, zero_mul, sub_zero]
  change (∑ b : G.Dart, G.weightedGroverMatrix w a b * ψ b) = _
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_sub_distrib]
  have hsymm_sum : (∑ b : G.Dart, if a = b.symm then ψ b else 0) = ψ a.symm := by
    rw [Finset.sum_eq_single a.symm
      (fun b _ hb ↦ by
        have h1 : a ≠ b.symm := fun h ↦ hb (by simp [h])
        simp [h1])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hmain_sum :
      (∑ b : G.Dart,
          if b.snd = a.fst then
            (2 : ℂ) * (Real.sqrt (w a) : ℂ) * ((w b : ℂ) / (G.weightedMeasure w a.fst : ℂ)) *
              (f a.fst : ℂ)
          else 0) =
        (2 : ℂ) * (Real.sqrt (w a) : ℂ) * (f a.fst : ℂ) := by
    have hbij :
        (∑ b : G.Dart,
            if b.snd = a.fst then
              (2 : ℂ) * (Real.sqrt (w a) : ℂ) * ((w b : ℂ) / (G.weightedMeasure w a.fst : ℂ)) *
                (f a.fst : ℂ)
            else 0) =
          (2 : ℂ) * (Real.sqrt (w a) : ℂ) * (f a.fst : ℂ) *
            ((∑ d : G.Dart, if d.fst = a.fst then (w d : ℂ) else 0) /
              (G.weightedMeasure w a.fst : ℂ)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_bij (fun b _ ↦ b.symm) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by simpa using congrArg Dart.symm h)
        (fun d _ ↦ ⟨d.symm, Finset.mem_univ _, by simp⟩) (fun b _ ↦ ?_)
      by_cases hb : b.snd = a.fst
      · have hd : b.symm.fst = a.fst := hb
        simp only [hb, ↓reduceIte, hd, hsymm b]
        ring
      · simp [hb]
    have hm_sum : (∑ d : G.Dart, if d.fst = a.fst then (w d : ℂ) else 0) =
        (G.weightedMeasure w a.fst : ℂ) := by
      rw [G.weightedMeasure_apply]
      simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    rw [hbij, hm_sum, div_self hm_ne, mul_one]
  rw [hsymm_sum, hmain_sum]
  dsimp only [ψ]
  have hsnd : a.symm.snd = a.fst := rfl
  rw [hsymm a, hsnd]
  have hrel : (f a.fst : ℂ) = (σ : ℂ) * (f a.snd : ℂ) := by
    have hr := hwalk_symm a
    have h1 : f a.fst = σ * f a.snd := by
      calc f a.fst = σ ^ 2 * f a.fst := by rw [hσ, one_mul]
        _ = σ * (σ * f a.fst) := by ring
        _ = σ * f a.snd := by rw [hr]
    exact_mod_cast h1
  rw [hrel]
  ring

/-- Squared Euclidean norm of `ψ a = √(w a) * f a.snd`:
`∑ a, ‖ψ a‖² = ∑ x, m_w(x) * f(x)²`. -/
theorem normSq_lift_sign (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 ≤ w a) (f : V → ℝ) :
    ∑ a : G.Dart, Complex.normSq ((Real.sqrt (w a) : ℂ) * (f a.snd : ℂ)) =
      ∑ x : V, G.weightedMeasure w x * f x ^ 2 := by
  have hterm (a : G.Dart) :
      Complex.normSq ((Real.sqrt (w a) : ℂ) * (f a.snd : ℂ)) = w a * f a.snd ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      Real.mul_self_sqrt (hw a), sq]
  simp_rw [hterm]
  rw [sum_dart_weight_mul_snd G w hsymm (fun x ↦ f x ^ 2)]
  exact (sum_weightedMeasure_mul G w (fun x ↦ f x ^ 2)).symm

/-- For symmetric positive weights `w` on a graph with no isolated vertices, the vector
`ψ a = √(w a)` is an exact `1`-eigenvector of `U(G, w)` with squared norm
`∑ a, w a = ∑ x, m_w(x)`. -/
theorem weightedGroverMatrix_mulVec_one_of_const
    (hdeg : ∀ x, 0 < G.degree x) (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 < w a) :
    let ψ : G.Dart → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ)
    G.weightedGroverMatrix w *ᵥ ψ = ψ := by
  intro ψ
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ (hw a).le
  have hm : ∀ x, G.weightedMeasure w x ≠ 0 := by
    intro x
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree x ▸ hdeg x)
    let a : G.Dart := ⟨(x, y), (G.mem_neighborFinset x y).mp hy⟩
    exact (G.weightedMeasure_pos_of_exists w hw0 ⟨a, rfl, hw a⟩).ne'
  have h1 : G.weightedWalkMatrix w *ᵥ (fun _ ↦ 1) = (1 : ℝ) • (fun _ ↦ 1) := by
    rw [one_smul]
    exact G.weightedWalkMatrix_mulVec_one w hm
  simpa [ψ] using G.weightedGroverMatrix_mulVec_lift_sign w hsymm hw (σ := 1) (by norm_num)
    (fun _ ↦ 1) h1

/-- Dirichlet quadratic form identity for `I - W_sym(G, w)`: setting `y x = √(m_w(x)) * z x`,
`∑ x, y x ^ 2 - dotProduct y (W_sym *ᵥ y) = (1 / 2) * ∑ a, w a * (z a.fst - z a.snd) ^ 2`. -/
theorem weightedSymWalkMatrix_quadForm_sub
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 ≤ w a) (z : V → ℝ) :
    let y : V → ℝ := fun x ↦ Real.sqrt (G.weightedMeasure w x) * z x
    ∑ x : V, y x ^ 2 - dotProduct y (G.weightedSymWalkMatrix w *ᵥ y) =
      (1 / 2 : ℝ) * ∑ a : G.Dart, w a * (z a.fst - z a.snd) ^ 2 := by
  intro y
  have hy (x : V) : y x ^ 2 = G.weightedMeasure w x * z x ^ 2 := by
    dsimp only [y]
    rw [mul_pow, Real.sq_sqrt (G.weightedMeasure_nonneg w hw x)]
  have hnorm : ∑ x : V, y x ^ 2 = ∑ a : G.Dart, w a * z a.fst ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ ↦ hy x, sum_weightedMeasure_mul G w (fun x ↦ z x ^ 2)]
  have hswap : (∑ a : G.Dart, w a * z a.snd ^ 2) = ∑ a : G.Dart, w a * z a.fst ^ 2 :=
    sum_dart_weight_mul_snd G w hsymm (fun x ↦ z x ^ 2)
  have hcross : dotProduct y (G.weightedSymWalkMatrix w *ᵥ y) =
      ∑ a : G.Dart, w a * z a.fst * z a.snd := by
    change (∑ x : V, y x * ∑ x₁ : V, G.weightedSymWalkMatrix w x x₁ * y x₁) = _
    simp only [G.weightedSymWalkMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset G.Dart))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))]
    have h1 :
        (∑ x₁ : V, ∑ x : V,
            y x * (if a.fst = x ∧ a.snd = x₁ then
              Real.sqrt (G.weightedTransProb w a) * Real.sqrt (G.weightedTransProb w a.symm)
            else 0) * y x₁) =
          ∑ x₁ : V, if a.snd = x₁ then
            y a.fst * (Real.sqrt (G.weightedTransProb w a) *
              Real.sqrt (G.weightedTransProb w a.symm)) * y x₁ else 0 := by
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      by_cases hx1 : a.snd = x₁
      · simp only [hx1, and_true, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      · simp [hx1]
    have h1' :
        (∑ x₁ : V, ∑ x : V,
            y x * ((if a.fst = x ∧ a.snd = x₁ then
              Real.sqrt (G.weightedTransProb w a) * Real.sqrt (G.weightedTransProb w a.symm)
            else 0) * y x₁)) =
          ∑ x₁ : V, if a.snd = x₁ then
            y a.fst * (Real.sqrt (G.weightedTransProb w a) *
              Real.sqrt (G.weightedTransProb w a.symm)) * y x₁ else 0 := by
      simpa only [mul_assoc] using h1
    rw [h1', Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, y, G.weightedTransProb_apply, Dart.fst_symm, hsymm a]
    have hsqrt_cancel (u : V) (hu : u = a.fst ∨ u = a.snd) :
        Real.sqrt (G.weightedMeasure w u) * Real.sqrt (w a / G.weightedMeasure w u) =
          Real.sqrt (w a) := by
      rcases eq_or_lt_of_le (hw a) with h0 | hwa
      · simp [← h0]
      · have hm_pos : 0 < G.weightedMeasure w u := by
          rcases hu with rfl | rfl
          · exact G.weightedMeasure_pos_of_exists w hw ⟨a, rfl, hwa⟩
          · exact G.weightedMeasure_pos_of_exists w hw ⟨a.symm, rfl, hsymm a ▸ hwa⟩
        rw [Real.sqrt_div (hw a), mul_div_cancel₀ _ (Real.sqrt_pos.mpr hm_pos).ne']
    calc Real.sqrt (G.weightedMeasure w a.fst) * z a.fst *
          (Real.sqrt (w a / G.weightedMeasure w a.fst) *
            Real.sqrt (w a / G.weightedMeasure w a.snd)) *
          (Real.sqrt (G.weightedMeasure w a.snd) * z a.snd)
        = (Real.sqrt (G.weightedMeasure w a.fst) * Real.sqrt (w a / G.weightedMeasure w a.fst)) *
          (Real.sqrt (G.weightedMeasure w a.snd) * Real.sqrt (w a / G.weightedMeasure w a.snd)) *
          (z a.fst * z a.snd) := by ring
      _ = (Real.sqrt (w a) * Real.sqrt (w a)) * (z a.fst * z a.snd) := by
            rw [hsqrt_cancel a.fst (Or.inl rfl), hsqrt_cancel a.snd (Or.inr rfl)]
      _ = w a * z a.fst * z a.snd := by rw [Real.mul_self_sqrt (hw a)]; ring
  rw [hnorm, hcross]
  have hexp :
      (∑ a : G.Dart, w a * (z a.fst - z a.snd) ^ 2) =
        (∑ a : G.Dart, w a * z a.fst ^ 2) + (∑ a : G.Dart, w a * z a.snd ^ 2) -
          2 * ∑ a : G.Dart, w a * z a.fst * z a.snd := by
    have hterm (a : G.Dart) :
        w a * (z a.fst - z a.snd) ^ 2 =
          w a * z a.fst ^ 2 + w a * z a.snd ^ 2 - 2 * (w a * z a.fst * z a.snd) := by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hswap]
  ring

/-- Sign-flipped quadratic form identity for `I + W_sym(G, w)`: setting `y x = √(m_w(x)) * z x`,
`∑ x, y x ^ 2 + dotProduct y (W_sym *ᵥ y) = (1 / 2) * ∑ a, w a * (z a.fst + z a.snd) ^ 2`. -/
theorem weightedSymWalkMatrix_quadForm_add
    (hsymm : ∀ a, w a.symm = w a) (hw : ∀ a, 0 ≤ w a) (z : V → ℝ) :
    let y : V → ℝ := fun x ↦ Real.sqrt (G.weightedMeasure w x) * z x
    ∑ x : V, y x ^ 2 + dotProduct y (G.weightedSymWalkMatrix w *ᵥ y) =
      (1 / 2 : ℝ) * ∑ a : G.Dart, w a * (z a.fst + z a.snd) ^ 2 := by
  intro y
  have hsub := G.weightedSymWalkMatrix_quadForm_sub w hsymm hw z
  dsimp only [y] at hsub ⊢
  have hsum_eq :
      (∑ a : G.Dart, w a * (z a.fst + z a.snd) ^ 2) +
          (∑ a : G.Dart, w a * (z a.fst - z a.snd) ^ 2) =
        2 * ∑ a : G.Dart, (w a * z a.fst ^ 2 + w a * z a.snd ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hy (x : V) :
      (Real.sqrt (G.weightedMeasure w x) * z x) ^ 2 = G.weightedMeasure w x * z x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (G.weightedMeasure_nonneg w hw x)]
  have hswap : (∑ a : G.Dart, w a * z a.snd ^ 2) = ∑ a : G.Dart, w a * z a.fst ^ 2 :=
    sum_dart_weight_mul_snd G w hsymm (fun x ↦ z x ^ 2)
  have hnorm :
      (∑ x : V, (Real.sqrt (G.weightedMeasure w x) * z x) ^ 2) =
        (1 / 2 : ℝ) * ∑ a : G.Dart, (w a * z a.fst ^ 2 + w a * z a.snd ^ 2) := by
    rw [Finset.sum_congr rfl fun x _ ↦ hy x, sum_weightedMeasure_mul G w (fun x ↦ z x ^ 2),
      Finset.sum_add_distrib, hswap]
    ring
  linarith
end WeightedSMT

/-! ### 4. Concrete Weighted Grover Walk Witnesses -/

section WeightedWitnesses

/-- Concrete unitary witness on `K₂ = (⊤ : SimpleGraph (Fin 2))` with positive edge weight `1 / 4`:
`U(K₂, w)` belongs to `Matrix.unitaryGroup (⊤ : SimpleGraph (Fin 2)).Dart ℂ`. -/
theorem weightedGroverMatrix_top_fin_two_unitary_witness :
    (⊤ : SimpleGraph (Fin 2)).weightedGroverMatrix (fun _ ↦ (1 : ℝ) / 4) ∈
      Matrix.unitaryGroup (⊤ : SimpleGraph (Fin 2)).Dart ℂ :=
  (⊤ : SimpleGraph (Fin 2)).weightedGroverMatrix_mem_unitaryGroup _ fun _ ↦ by norm_num

/-- Concrete spectral-mapping witness on `K₃ = (⊤ : SimpleGraph (Fin 3))` with positive edge weight
`1 / 3`: the vector `ψ a = √(1 / 3)` is an exact `1`-eigenvector of `U(K₃, w)` with squared norm
`2`. -/
theorem weightedGroverMatrix_top_fin_three_lift_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : G.Dart → ℝ := fun _ ↦ (1 : ℝ) / 3
    let ψ : G.Dart → ℂ := fun a ↦ (Real.sqrt (w a) : ℂ)
    G.weightedGroverMatrix w *ᵥ ψ = ψ ∧
      ∑ a : G.Dart, Complex.normSq (ψ a) = 2 := by
  intro G w ψ
  have hdeg : ∀ x : Fin 3, 0 < G.degree x :=
    fun x ↦ IsRegularOfDegree.top.degree_eq x ▸ by decide
  have hsymm : ∀ a : G.Dart, w a.symm = w a := fun _ ↦ rfl
  have hw : ∀ a : G.Dart, 0 < w a := fun _ ↦ by norm_num
  refine ⟨G.weightedGroverMatrix_mulVec_one_of_const w hdeg hsymm hw, ?_⟩
  have hnorm :
      (∑ a : G.Dart, Complex.normSq (ψ a)) =
        ∑ x : Fin 3, G.weightedMeasure w x * (1 : ℝ) ^ 2 := by
    simpa [ψ] using G.normSq_lift_sign w hsymm (fun a ↦ (hw a).le) (fun _ ↦ 1)
  rw [hnorm]
  have hm (x : Fin 3) : G.weightedMeasure w x = 2 / 3 := by
    rw [G.weightedMeasure_apply]
    have hsum :
        (∑ a : G.Dart, if a.fst = x then ((1 : ℝ) / 3) else 0) =
          (1 / 3 : ℝ) * ∑ a : G.Dart, if a.fst = x then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    have hdeg_x : (∑ a : G.Dart, if a.fst = x then (1 : ℝ) else 0) = (G.degree x : ℝ) := by
      simpa using G.weightedMeasure_one x
    rw [hsum, hdeg_x, IsRegularOfDegree.top.degree_eq x]
    norm_num
  simp_rw [hm]
  norm_num
end WeightedWitnesses
end SimpleGraph
