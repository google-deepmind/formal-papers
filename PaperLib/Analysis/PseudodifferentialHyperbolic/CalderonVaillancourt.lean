module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import PaperLib.Analysis.PseudodifferentialHyperbolic.RhoDeltaBound
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.CotlarStein
import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# The Calderón–Vaillancourt Theorem for Hörmander Symbol Classes `S^m_{ρ, δ}`

Uniform Hörmander symbol classes `S^m_{ρ, δ}(ℝⁿ; 𝓛(V, W))` (`TauCeti.IsUniformSymbol`), (Lean with
standard axioms)
Calderón–Vaillancourt (1971) `L²`-boundedness for `S^0_{0,0}` and bounded multiplier base cases,
(under standard Lean axioms) hypothesis-sharpness counterexamples (`m > 0`, non-uniform spatial
growth), and the
pure-proof under standard Lean axioms of Calderón–Vaillancourt (1972) on `S^0_{ρ, δ}` (`0 ≤ δ ≤ ρ
< 1`) with standard
corollaries.

## Main declarations

* `TauCeti.IsUniformSymbol`, `TauCeti.isUniformSymbol_def`, `TauCeti.isUniformSymbol_iff`,
  `TauCeti.isUniformSymbol_zero_zero_zero_iff`, `TauCeti.IsUniformSymbol.mono`,
  `TauCeti.Symbol.isUniform_iff_isUniformSymbol`, `TauCeti.IsUniformSymbol.comp`,
  `TauCeti.IsUniformSymbol.adjoint`, `TauCeti.isUniformSymbol_ofSpatial`,
  `TauCeti.isUniformSymbol_ofFrequency`
* `TauCeti.exists_quantize_S00_Lp`, `TauCeti.exists_quantize_ofFrequency_bounded_Lp`,
  `TauCeti.exists_quantize_ofSpatial_bounded_Lp`, `TauCeti.isUniformSymbol_besselWeight`,
  `TauCeti.not_exists_quantizeLp_besselWeight_of_pos`, `TauCeti.not_isUniformSymbol_coord_mul`,
  `TauCeti.not_exists_quantizeLp_coord_mul`
* `TauCeti.calderonVaillancourt_rhoDelta_Lp`, `TauCeti.calderonVaillancourt_diagonal_Lp`,
  `TauCeti.exists_norm_quantize_le_of_isUniformSymbol`,
  `TauCeti.exists_abs_re_integral_inner_quantize_le_of_isUniformSymbol`,
  `TauCeti.exists_quantize_sobolevToLp_of_isUniformSymbol`,
  `TauCeti.exists_quantize_H0_of_isUniformSymbol`
-/

public section

open scoped SchwartzMap FourierTransform RealInnerProductSpace InnerProductSpace ENNReal NNReal
  ContDiff BesselPotentialSpace
open MeasureTheory Real Finset ContinuousLinearMap Metric

noncomputable section

namespace TauCeti

/-! ### Uniform Hörmander symbol classes `S^m_{ρ, δ}` -/

section UniformSymbol

variable {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- The uniform Hörmander symbol class `S^m_{ρ, δ}(ℝⁿ; 𝓛(V, W))`: smooth maps
`a : ℝⁿ × ℝⁿ → (V →L[ℂ] W)` satisfying
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C_{α, β} ⟨ξ⟩^{m + δ|α| - ρ|β|}` uniformly in `x` and `ξ`. -/
def IsUniformSymbol (m ρ δ : ℝ)
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) : Prop :=
  ContDiff ℝ ∞ a ∧
    ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + δ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2)

variable {m m' ρ δ : ℝ} {a b : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}

/-- Definitional unfolding of `TauCeti.IsUniformSymbol`. -/
theorem isUniformSymbol_def : IsUniformSymbol m ρ δ a ↔
    ContDiff ℝ ∞ a ∧ ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + δ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2) := Iff.rfl

/-- Characterization of `TauCeti.IsUniformSymbol` by smoothness and uniform derivative bounds. -/
@[simp, grind =]
theorem isUniformSymbol_iff : IsUniformSymbol m ρ δ a ↔
    ContDiff ℝ ∞ a ∧ ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + δ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2) := Iff.rfl

/-- `S^0_{0,0}` consists precisely of smooth symbols with uniformly bounded mixed derivatives. -/
theorem isUniformSymbol_zero_zero_zero_iff : IsUniformSymbol 0 0 0 a ↔
    ContDiff ℝ ∞ a ∧ ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤ C := by simp [IsUniformSymbol]

/-- Monotonicity: `S^{m₁}_{ρ₁, δ₁} ⊆ S^{m₂}_{ρ₂, δ₂}` for `m₁ ≤ m₂`, `ρ₂ ≤ ρ₁`, `δ₁ ≤ δ₂`. -/
theorem IsUniformSymbol.mono {m₁ m₂ ρ₁ ρ₂ δ₁ δ₂ : ℝ} (ha : IsUniformSymbol m₁ ρ₁ δ₁ a)
    (hm : m₁ ≤ m₂) (hρ : ρ₂ ≤ ρ₁) (hδ : δ₁ ≤ δ₂) : IsUniformSymbol m₂ ρ₂ δ₂ a :=
  ⟨ha.1, fun α β ↦ by
    obtain ⟨C, hC0, hC⟩ := ha.2 α β
    have : (0 : ℝ) ≤ α.length := Nat.cast_nonneg _; have : (0 : ℝ) ≤ β.length := Nat.cast_nonneg _
    exact ⟨C, hC0, fun x ξ ↦ (hC x ξ).trans
      (mul_le_mul_of_nonneg_left (rpow_weight_le_rpow_weight ξ (by nlinarith)) hC0)⟩⟩

/-- Uniform `TauCeti.Symbol` estimates coincide with `IsUniformSymbol m 1 0`. -/
theorem Symbol.isUniform_iff_isUniformSymbol {s : Symbol n V W m} :
    s.IsUniform ↔ IsUniformSymbol m 1 0 s.coefficient := by
  simp [Symbol.isUniform_iff, IsUniformSymbol, s.contDiff_coefficient]

/-- The zero symbol belongs to every class `S^m_{ρ, δ}`. -/
theorem isUniformSymbol_zero (m ρ δ : ℝ) :
    IsUniformSymbol m ρ δ (0 : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) :=
  ⟨contDiff_const, fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp [mixedDeriv_zero]⟩⟩

/-- A constant operator-valued symbol belongs to `S^m_{ρ, δ}` whenever `0 ≤ m`. -/
theorem isUniformSymbol_const (hm : 0 ≤ m) (ρ δ : ℝ) (T : V →L[ℂ] W) :
    IsUniformSymbol m ρ δ (fun _ : CoordinateSpace n × CoordinateSpace n ↦ T) :=
  ⟨contDiff_const, fun α β ↦ by
    rcases eq_or_ne β [] with rfl | hβ
    · rcases eq_or_ne α [] with rfl | hα
      · exact ⟨‖T‖, norm_nonneg T, fun _ ξ ↦ by
          simpa using le_mul_of_one_le_right (norm_nonneg T)
            (Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith))⟩
      · exact ⟨0, le_rfl, fun _ _ ↦ by
          simp [mixedDeriv_nil_comp_fst (fun _ ↦ T) α, coordinateDeriv_const T hα]⟩
    · exact ⟨0, le_rfl, fun _ _ ↦ by simp [mixedDeriv_comp_fst (fun _ ↦ T) α hβ]⟩⟩

/-- Addition preserves `S^m_{ρ, δ}`. -/
theorem IsUniformSymbol.add (ha : IsUniformSymbol m ρ δ a) (hb : IsUniformSymbol m ρ δ b) :
    IsUniformSymbol m ρ δ (a + b) :=
  ⟨ha.1.add hb.1, fun α β ↦ by
    obtain ⟨C, hC0, hC⟩ := ha.2 α β; obtain ⟨D, hD0, hD⟩ := hb.2 α β
    exact ⟨C + D, add_nonneg hC0 hD0, fun x ξ ↦ norm_mixedDeriv_add_le ha.1 hb.1 (hC x ξ) (hD x ξ)⟩⟩

/-- Negation preserves `S^m_{ρ, δ}`. -/
theorem IsUniformSymbol.neg (ha : IsUniformSymbol m ρ δ a) : IsUniformSymbol m ρ δ (-a) :=
  ⟨ha.1.neg, fun α β ↦ by
    obtain ⟨C, hC0, hC⟩ := ha.2 α β
    exact ⟨C, hC0, fun x ξ ↦ by rw [mixedDeriv_neg, norm_neg]; exact hC x ξ⟩⟩

/-- Subtraction preserves `S^m_{ρ, δ}`. -/
theorem IsUniformSymbol.sub (ha : IsUniformSymbol m ρ δ a) (hb : IsUniformSymbol m ρ δ b) :
    IsUniformSymbol m ρ δ (a - b) := by rw [sub_eq_add_neg]; exact ha.add hb.neg

/-- Complex scalar multiplication preserves `S^m_{ρ, δ}`. -/
theorem IsUniformSymbol.smul (ha : IsUniformSymbol m ρ δ a) (c : ℂ) :
    IsUniformSymbol m ρ δ (c • a) :=
  ⟨ha.1.const_smul c, fun α β ↦ by
    obtain ⟨C, hC0, hC⟩ := ha.2 α β
    exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC0, fun x ξ ↦ norm_mixedDeriv_smul_le c (hC x ξ)⟩⟩

/-- Postcomposition by a continuous `ℝ`-linear map of operator spaces preserves `S^m_{ρ, δ}`. -/
theorem IsUniformSymbol.map {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] (ha : IsUniformSymbol m ρ δ a)
    (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) : IsUniformSymbol m ρ δ (Φ ∘ a) :=
  ⟨Φ.contDiff.comp ha.1, fun α β ↦ by
    obtain ⟨C, hC0, hC⟩ := ha.2 α β
    exact ⟨‖Φ‖ * C, by positivity, fun x ξ ↦ by
      rw [Φ.mixedDeriv_comp_left ha.1, mul_assoc]; exact Φ.le_opNorm_of_le (hC x ξ)⟩⟩

/-- Pointwise operator composition maps `S^{m'}_{ρ, δ} × S^m_{ρ, δ}` into `S^{m' + m}_{ρ, δ}`. -/
theorem IsUniformSymbol.comp {c : CoordinateSpace n × CoordinateSpace n → W →L[ℂ] U}
    (hc : IsUniformSymbol m' ρ δ c) (ha : IsUniformSymbol m ρ δ a) :
    IsUniformSymbol (m' + m) ρ δ (fun p ↦ (c p).comp (a p)) := by
  let B := (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound₂ zero_le_one fun u v ↦ by
    simpa [B] using ContinuousLinearMap.opNorm_comp_le u v
  refine ⟨(B.isBoundedBilinearMap.contDiff (n := ∞)).comp (hc.1.prodMk ha.1), fun α β ↦ ?_⟩
  choose C hC0 hC using hc.2; choose D hD0 hD using ha.2
  refine ⟨(β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦
    C s.1 t.1 * D s.2 t.2).sum).sum, List.sum_nonneg fun _ ht ↦ by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
      exact List.sum_nonneg fun _ hs ↦ by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hs; exact mul_nonneg (hC0 _ _) (hD0 _ _),
    fun x ξ ↦ ?_⟩
  have hlen {l : List (Fin n)} {q} (hq : q ∈ l.sublists'.revzip) :
      q.1.length + q.2.length = l.length := by
    rw [← List.length_append, (List.revzip_sublists' _ _ _ hq).length_eq]
  change ‖mixedDeriv α β (fun p ↦ B (c p) (a p)) x ξ‖ ≤ _
  rw [B.mixedDeriv_of_bilinear (hc.1.of_le (mod_cast le_top)) (ha.1.of_le (mod_cast le_top)),
    ← List.sum_map_mul_right]
  refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
  rw [List.map_map]; refine List.sum_le_sum fun t ht ↦
    (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
  rw [List.map_map, ← List.sum_map_mul_right]; refine List.sum_le_sum fun s hs ↦ ?_
  have hw : (1 + ‖ξ‖ ^ 2) ^ ((m' + m + δ * α.length - ρ * β.length) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((m' + δ * s.1.length - ρ * t.1.length) / 2) *
        (1 + ‖ξ‖ ^ 2) ^ ((m + δ * s.2.length - ρ * t.2.length) / 2) := by
    rw [← Real.rpow_add (by positivity), ← hlen hs, ← hlen ht]; push_cast; ring_nf
  exact (B.le_opNorm₂ _ _).trans ((mul_le_mul (mul_le_mul hB (hC s.1 t.1 x ξ) (norm_nonneg _)
    zero_le_one) (hD s.2 t.2 x ξ) (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg (hC0 _ _)
      (rpow_weight_pos ξ _).le))).trans_eq (by rw [hw]; ring))

/-- Taking the pointwise Hilbert-space adjoint preserves `S^m_{ρ, δ}`. -/
theorem IsUniformSymbol.adjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {s : CoordinateSpace n × CoordinateSpace n → H₁ →L[ℂ] H₂} (hs : IsUniformSymbol m ρ δ s) :
    IsUniformSymbol m ρ δ (fun p ↦ ContinuousLinearMap.adjoint (s p)) := by
  simpa [Function.comp_def] using hs.map ContinuousLinearMap.adjointRealCLM

/-- A smooth spatial multiplier with all derivatives uniformly bounded belongs to `S^m_{ρ, δ}` for
every `0 ≤ m` and `0 ≤ δ`. -/
theorem isUniformSymbol_ofSpatial (hm : 0 ≤ m) (hδ : 0 ≤ δ) {f : CoordinateSpace n → V →L[ℂ] W}
    (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ α : List (Fin n), ∃ C : ℝ, ∀ x : CoordinateSpace n, ‖coordinateDeriv α f x‖ ≤ C) :
    IsUniformSymbol m ρ δ (fun p ↦ f p.1) :=
  ⟨hf.comp contDiff_fst, fun α β ↦ by
    rcases eq_or_ne β [] with rfl | hβ
    · obtain ⟨C, hC⟩ := hbound α
      exact ⟨max C 0, le_max_right _ _, fun x ξ ↦ by
        rw [mixedDeriv_nil_comp_fst]
        exact ((hC x).trans (le_max_left _ _)).trans (le_mul_of_one_le_right (le_max_right _ _)
          (Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖])
            (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) α.length])))⟩
    · exact ⟨0, le_rfl, fun _ _ ↦ by simp [mixedDeriv_comp_fst f α hβ]⟩⟩

/-- A smooth frequency multiplier satisfying `‖D^k f(ξ)‖ ≤ C_k ⟨ξ⟩^{m - ρ k}` belongs to
`S^m_{ρ, δ}` for every `δ`. -/
theorem isUniformSymbol_ofFrequency {f : CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k f ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - ρ * (k : ℝ)) / 2)) :
    IsUniformSymbol m ρ δ (fun p ↦ f p.2) :=
  ⟨hf.comp contDiff_snd, fun α β ↦ by
    rcases eq_or_ne α [] with rfl | hα
    · obtain ⟨C, hC⟩ := hbound β.length
      exact ⟨max C 0, le_max_right _ _, fun _ ξ ↦ by
        rw [mixedDeriv_nil_comp_snd]; simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero]
        exact (norm_coordinateDeriv_le β (hf.of_le (mod_cast le_top)) ξ).trans
          ((hC ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_weight_pos ξ _).le))⟩
    · exact ⟨0, le_rfl, fun _ _ ↦ by simp [mixedDeriv_comp_snd f hα]⟩⟩

end UniformSymbol

/-! ### standard Lean axioms Calderón–Vaillancourt (1971) for `S^0_{0,0}` and multiplier base
cases -/

section BaseCases

private def cellVolume (n : ℕ) : ℝ≥0 := (volume (closedBall (0 : CoordinateSpace n) √n)).toNNReal

private lemma volume_closedBall_eq_cellVolume {n : ℕ} (c : CoordinateSpace n) :
    volume (closedBall c √n) = cellVolume n := by
  rw [cellVolume, Measure.addHaar_closedBall_center, ENNReal.coe_toNNReal
    measure_closedBall_lt_top.ne]

private lemma inv_one_add_norm_pow_le {n : ℕ} {x y : CoordinateSpace n} {j j' : Fin n → ℤ}
    (hx : x ∈ closedBall (latticePoint j) √n) (hy : y ∈ closedBall (latticePoint j') √n) :
    ((1 + ‖x - y‖) ^ (4 * n))⁻¹ ≤ (1 + 2 * √n) ^ (4 * n) * latticeWeight (j - j') ^ 2 := by
  set d := j - j'
  have hd : 1 + ‖latticePoint d‖ ≤ (1 + 2 * √n) * (1 + ‖x - y‖) := by
    rw [mem_closedBall, dist_eq_norm] at hx hy
    have h := norm_add₃_le (a := x - y) (b := -(x - latticePoint j)) (c := y - latticePoint j')
    rw [norm_neg, ← sub_eq_add_neg, show (x - y) - (x - latticePoint j) + (y - latticePoint j') =
      latticePoint d by rw [latticePoint_sub]; abel] at h
    nlinarith [norm_nonneg (x - y), Real.sqrt_nonneg n]
  have hprod : ∏ i, (1 + |(d i : ℝ)|) ^ 4 ≤ (1 + ‖latticePoint d‖) ^ (4 * n) := by
    rw [pow_mul, ← Fin.prod_const]; exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
      gcongr; simpa using PiLp.norm_apply_le (latticePoint d) i
  have hpos : 0 < ∏ i, (1 + |(d i : ℝ)|) ^ 4 := prod_pos fun _ _ ↦ by positivity
  rw [show latticeWeight d ^ 2 = (∏ i, (1 + |(d i : ℝ)|) ^ 4)⁻¹ by
    rw [latticeWeight_def, ← prod_pow, ← prod_inv_distrib]
    exact prod_congr rfl fun _ _ ↦ by rw [inv_pow, ← pow_mul]]
  exact (show ((1 + ‖x - y‖) ^ (4 * n))⁻¹ =
      (1 + 2 * √n) ^ (4 * n) * (((1 + 2 * √n) * (1 + ‖x - y‖)) ^ (4 * n))⁻¹ by
    rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]).le.trans
    (by gcongr; exact hprod.trans (by gcongr))

private lemma ae_lintegral_enorm_le_of_cell {n : ℕ} {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K : CoordinateSpace n → CoordinateSpace n → Y →L[ℂ] Z} {c : ℝ≥0} {j k : Fin n → ℤ}
    (hsupp : ∀ x y, K x y ≠ 0 →
      x ∈ closedBall (latticePoint j) √n ∧ y ∈ closedBall (latticePoint k) √n)
    (hc : ∀ x y, ‖K x y‖ ≤ c) :
    (∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ ↑(c * cellVolume n)) ∧
      ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ ↑(c * cellVolume n) := by
  have h (x y : CoordinateSpace n) : ‖K x y‖ₑ ≤ (closedBall (latticePoint j) √n).indicator
      (fun _ ↦ (closedBall (latticePoint k) √n).indicator (fun _ ↦ (c : ℝ≥0∞)) y) x := by
    by_cases hK : K x y = 0
    · rw [hK, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero]; exact zero_le
    obtain ⟨hx, hy⟩ := hsupp x y hK; simpa [hx, hy, eNorm_le_coe, ← NNReal.coe_le_coe] using hc x y
  exact ⟨.of_forall fun x ↦ (lintegral_enorm_row_le_of_le_indicator measurableSet_closedBall h x)
      |>.trans_eq (by rw [volume_closedBall_eq_cellVolume, ENNReal.coe_mul]),
    .of_forall fun y ↦ (lintegral_enorm_column_le_of_le_indicator measurableSet_closedBall h y)
      |>.trans_eq (by rw [volume_closedBall_eq_cellVolume, ENNReal.coe_mul])⟩

private def pieceConst (n : ℕ) (Cχ C : ℝ) : ℝ :=
  2 ^ (4 * n) * (4 ^ (4 * n) * (2 ^ (4 * n) * (Cχ * Cχ) * (C * C)) * cellVolume n) *
    ((1 + 2 * √n) ^ (4 * n) * 16 ^ n)

private lemma norm_cutoff_smul_fourier_cutoff_bilinear_le {n : ℕ} {F G U : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℂ U] (B : F →L[ℝ] G →L[ℝ] U) (hB : ‖B‖ ≤ 1)
    {f : CoordinateSpace n → F} {g : CoordinateSpace n → G}
    (hf : ContDiff ℝ (4 * n) f) (hg : ContDiff ℝ (4 * n) g) {Cχ C : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hfC : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    (hgC : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C) (j j' k k' : Fin n → ℤ)
    {x y w : CoordinateSpace n} (hw : ‖w‖ = ‖x - y‖) :
    ‖((latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') : ℝ) : ℂ) •
      𝓕 (fun z ↦ (latticeBump n (z - latticePoint j) * latticeBump n (z - latticePoint j')) •
        B (f z) (g z)) w‖ ≤
      pieceConst n Cχ C * (latticeWeight (j - j') * latticeWeight (k - k')) ^ 2 := by
  rw [norm_smul, Complex.norm_real]
  have hPC : 0 ≤ pieceConst n Cχ C := by
    dsimp only [pieceConst]; have := mul_self_nonneg Cχ; have := mul_self_nonneg C; positivity
  have hRHS := mul_nonneg hPC (sq_nonneg (latticeWeight (j - j') * latticeWeight (k - k')))
  by_cases hc : latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') = 0
  · simpa [hc] using hRHS
  by_cases hj : ∀ i, |(j - j') i| ≤ 1
  · have hχ' (c p) (hp : p ≤ 4 * n) (z : CoordinateSpace n) :
        ‖iteratedFDeriv ℝ p (fun u ↦ latticeBump n (u - c)) z‖ ≤ Cχ := by
      rw [iteratedFDeriv_comp_sub]; exact hχ p hp _
    have hc1 (c : CoordinateSpace n) : ContDiff ℝ (4 * n) fun u ↦ latticeBump n (u - c) :=
      contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)
    have hφ' (p) (hp : p ≤ 4 * n) (z : CoordinateSpace n) : ‖iteratedFDeriv ℝ p
        (fun u ↦ latticeBump n (u - latticePoint j) * latticeBump n (u - latticePoint j')) z‖ ≤
          2 ^ (4 * n) * (Cχ * Cχ) := by
      simpa only [mul_apply', Function.comp_def, id] using
        ((mul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear (opNorm_mul_le ℝ ℝ)
          (hc1 _) (hc1 _) (fun q hq ↦ hχ' _ q hq z) (fun q hq ↦ hχ' _ q hq z) hp).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp) (mul_self_nonneg Cχ))
    have hsmul (p) (hp : p ≤ 4 * n) (z : CoordinateSpace n) :
        ‖iteratedFDeriv ℝ p (fun u ↦ (latticeBump n (u - latticePoint j) *
          latticeBump n (u - latticePoint j')) • B (f u) (g u)) z‖ ≤
            4 ^ (4 * n) * (2 ^ (4 * n) * (Cχ * Cχ) * (C * C)) := by
      have h := (lsmul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear opNorm_lsmul_le
        ((hc1 _).mul (hc1 _)) ((B.contDiff.comp hf).clm_apply hg)
        (fun q hq ↦ hφ' q hq z)
        (fun q hq ↦ (B.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hB hf hg
          (fun r hr ↦ hfC r hr z) (fun r hr ↦ hgC r hr z) hq).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hq) (mul_self_nonneg C))) hp
      simp only [lsmul_apply] at h; have := mul_self_nonneg Cχ; have := mul_self_nonneg C
      exact h.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp)
        (by positivity)).trans_eq (by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring))
    have hF := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
      (((hc1 _).mul (hc1 _)).smul ((B.contDiff.comp hf).clm_apply hg))
      measure_closedBall_lt_top.ne (closure_minimal (fun _ hz ↦
        mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_smul hz)))
        isClosed_closedBall) hsmul w
    rw [Measure.real, volume_closedBall_eq_cellVolume, ENNReal.coe_toReal, hw, mul_comm,
      ← le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (1 + ‖x - y‖) ^ (4 * n))] at hF
    have h1 : 1 ≤ 16 ^ n * latticeWeight (j - j') ^ 2 := by
      have hle : (16 : ℝ)⁻¹ ^ n ≤ latticeWeight (j - j') ^ 2 := by
        rw [latticeWeight_def, ← prod_pow, ← Fin.prod_const]
        refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        have : |((j - j') i : ℝ)| ≤ 1 := by exact_mod_cast hj i
        rw [inv_pow, ← pow_mul]
        exact (show (16 : ℝ)⁻¹ = (2 ^ (2 * 2))⁻¹ by norm_num).le.trans (by gcongr; linarith)
      rw [inv_pow] at hle
      exact (mul_inv_cancel₀ (by positivity : (16 : ℝ) ^ n ≠ 0)).symm.le.trans (by gcongr)
    set K := 2 ^ (4 * n) * (4 ^ (4 * n) * (2 ^ (4 * n) * (Cχ * Cχ) * (C * C)) * cellVolume n)
    have hK0 : 0 ≤ K := by have := mul_self_nonneg Cχ; have := mul_self_nonneg C; positivity
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_latticeBump_mul_le _ _)).trans
      ((hF.trans (mul_le_mul_of_nonneg_left (inv_one_add_norm_pow_le
        (mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hc))
        (mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hc))) hK0)).trans
        ((le_mul_of_one_le_right (by positivity) h1).trans_eq (by dsimp [K, pieceConst]; ring)))
  · obtain ⟨i, hi⟩ := not_forall.1 hj
    have hzero : (fun z ↦ (latticeBump n (z - latticePoint j) *
        latticeBump n (z - latticePoint j')) • B (f z) (g z)) = 0 := funext fun z ↦ by
      rw [latticeBump_mul_eq_zero_of_one_lt_abs (by simpa using not_le.1 hi) z, zero_smul]; rfl
    simpa [hzero, Real.fourier_eq, Circle.smul_def] using hRHS

private lemma exists_norm_iteratedFDeriv_le_of_S00 {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 0 0 0 a) (N : ℕ) :
    ∃ C : ℝ, ∀ p ≤ N, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ C := by
  obtain ⟨ha_smooth, ha_bd⟩ := isUniformSymbol_zero_zero_zero_iff.1 ha
  choose B hB0 hB using ha_bd
  set S : ℕ → ℝ := fun p ↦ ∑ r : Fin p → Fin n, (B (List.ofFn r) [] + B [] (List.ofFn r))
  refine ⟨∑ p ∈ range (N + 1), S p, fun p hp x ξ ↦ ?_⟩
  have hle : S p ≤ ∑ q ∈ range (N + 1), S q := single_le_sum (f := S)
    (fun q _ ↦ sum_nonneg fun _ _ ↦ add_nonneg (hB0 _ _) (hB0 _ _))
    (mem_range.2 (Nat.lt_succ_of_le hp))
  refine ⟨(norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1
      (ha_smooth.comp (contDiff_id.prodMk contDiff_const)) p) x).trans
      ((sum_le_sum fun r _ ↦ le_trans (by
          simpa [mixedDeriv_def, Function.comp_def] using hB (List.ofFn r) [] x ξ)
        (le_add_of_nonneg_right (hB0 _ _))).trans hle),
    (norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1
      (ha_smooth.comp (contDiff_const.prodMk contDiff_id)) p) ξ).trans
      ((sum_le_sum fun r _ ↦ le_trans (by
          simpa [mixedDeriv_def, Function.comp_def] using hB [] (List.ofFn r) x ξ)
        (le_add_of_nonneg_left (hB0 _ _))).trans hle)⟩

section S00Proof

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private def pieceKernel (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) (x ζ : CoordinateSpace n) : V →L[ℂ] W :=
  𝐞 ⟪ζ, x⟫ • ((latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) •
    a (x, (2 * π) • ζ))

private lemma continuous_pieceKernel {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : Continuous a) (ν : (Fin n → ℤ) × (Fin n → ℤ)) :
    Continuous (Function.uncurry (pieceKernel a ν)) :=
  (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst)).smul
    ((((contDiff_latticeBump (k := 0)).continuous.comp (continuous_fst.sub continuous_const)).mul
      ((contDiff_latticeBump (k := 0)).continuous.comp (continuous_snd.sub continuous_const))).smul
        (ha.comp (continuous_fst.prodMk (continuous_snd.const_smul (2 * π)))))

variable [CompleteSpace V] [CompleteSpace W]

private lemma integral_adjoint_pieceKernel_comp
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (ζ' ζ : CoordinateSpace n) :
    ∫ x, adjoint (pieceKernel a ν x ζ') ∘L pieceKernel a μ x ζ =
      ((latticeBump n (ζ' - latticePoint ν.2) * latticeBump n (ζ - latticePoint μ.2) : ℝ) : ℂ) •
        𝓕 (fun x ↦ (latticeBump n (x - latticePoint ν.1) * latticeBump n (x - latticePoint μ.1)) •
          adjointCompL (a (x, (2 * π) • ζ')) (a (x, (2 * π) • ζ))) (ζ' - ζ) := by
  rw [Real.fourier_eq, ← integral_smul]; congr 1; funext x
  simp only [pieceKernel, adjointCompL_apply, Circle.smul_def, ← Complex.coe_smul, map_smulₛₗ,
    smul_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  congr 1; rw [show (𝐞 (-⟪x, ζ' - ζ⟫) : ℂ) = (starRingEnd ℂ) (𝐞 ⟪ζ', x⟫ : ℂ) * 𝐞 ⟪ζ, x⟫ by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, inner_sub_right, real_inner_comm x ζ', real_inner_comm x ζ,
      neg_sub, neg_add_eq_sub], map_mul, Complex.conj_ofReal]; push_cast; ring

private lemma integral_pieceKernel_comp_adjoint
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (x y : CoordinateSpace n) :
    ∫ ζ, pieceKernel a ν x ζ ∘L adjoint (pieceKernel a μ y ζ) =
      ((latticeBump n (x - latticePoint ν.1) * latticeBump n (y - latticePoint μ.1) : ℝ) : ℂ) •
        𝓕 (fun ζ ↦ (latticeBump n (ζ - latticePoint ν.2) * latticeBump n (ζ - latticePoint μ.2)) •
          compAdjointL (a (y, (2 * π) • ζ)) (a (x, (2 * π) • ζ))) (y - x) := by
  rw [Real.fourier_eq, ← integral_smul]; congr 1; funext ζ
  simp only [pieceKernel, compAdjointL_apply, Circle.smul_def, ← Complex.coe_smul, map_smulₛₗ,
    smul_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  congr 1; rw [show (𝐞 (-⟪ζ, y - x⟫) : ℂ) = (𝐞 ⟪ζ, x⟫ : ℂ) * (starRingEnd ℂ) (𝐞 ⟪ζ, y⟫ : ℂ) by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, inner_sub_right, neg_sub, sub_eq_add_neg],
    map_mul, Complex.conj_ofReal]; push_cast; ring

private def pieceOp {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (ha : Continuous a)
    {C : ℝ≥0} (hC : ∀ p, ‖a p‖ ≤ C) (ν : (Fin n → ℤ) × (Fin n → ℤ)) :
    Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n)) :=
  have hcell := ae_lintegral_enorm_le_of_cell (K := pieceKernel a ν) (c := C)
    (fun _ _ h ↦ have h' := left_ne_zero_of_smul (right_ne_zero_of_smul h)
      ⟨mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h'),
        mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h')⟩)
    fun x ζ ↦ by
      rw [pieceKernel, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_latticeBump_mul_le _ _)).trans (hC _)
  integralOperatorLp (pieceKernel a ν) 2 (continuous_pieceKernel ha ν).aestronglyMeasurable
    hcell.1 hcell.2

private lemma norm_le_of_eq_integralOperatorLp {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K F : CoordinateSpace n → CoordinateSpace n → Y →L[ℂ] Z} {k k' : Fin n → ℤ}
    {hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)}
    (hKF : ∀ x y, K x y =
      ((latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') : ℝ) : ℂ) •
        F x y)
    {r : ℝ} (hr : 0 ≤ r) (hKr : ∀ x y, ‖K x y‖ ≤ r)
    {T : Lp Y 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp Z 2 (volume : Measure (CoordinateSpace n))}
    (hT : ∀ {A B : ℝ≥0} (hA : ∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ A)
      (hB : ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ B), T = integralOperatorLp K 2 hK hA hB) :
    ‖T‖ ≤ r * cellVolume n := by
  obtain ⟨hA, hB⟩ := ae_lintegral_enorm_le_of_cell (fun x y h ↦ by
    rw [hKF] at h; have h' := Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul h)
    exact ⟨mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h'),
      mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h')⟩)
    fun x y ↦ (hKr x y).trans (Real.le_coe_toNNReal _)
  rw [hT hA hB]
  exact norm_integralOperatorLp_le_max.trans
    (by rw [max_self, NNReal.coe_mul, Real.coe_toNNReal _ hr])

private def pw {n : ℕ} (d : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
  latticeWeight d.1 * latticeWeight d.2

private lemma pw_nonneg {n : ℕ} (d : (Fin n → ℤ) × (Fin n → ℤ)) : 0 ≤ pw d :=
  mul_nonneg (latticeWeight_nonneg _) (latticeWeight_nonneg _)

private lemma summable_pw {n : ℕ} : Summable (pw (n := n)) :=
  summable_latticeWeight.mul_of_nonneg summable_latticeWeight
    (fun _ ↦ latticeWeight_nonneg _) (fun _ ↦ latticeWeight_nonneg _)

private lemma sum_sqrt_le_mul_tsum_pw {n : ℕ} {Cχ C : ℝ}
    {P : (Fin n → ℤ) × (Fin n → ℤ) → ℝ} {ν : (Fin n → ℤ) × (Fin n → ℤ)}
    (hPC : 0 ≤ pieceConst n Cχ C)
    (hP : ∀ μ, P μ ≤ pieceConst n Cχ C * pw (ν - μ) ^ 2 * cellVolume n)
    (s : Finset ((Fin n → ℤ) × (Fin n → ℤ))) :
    ∑ μ ∈ s, √(P μ) ≤ √(pieceConst n Cχ C * cellVolume n) * ∑' d, pw (n := n) d := by
  refine (sum_le_sum fun μ _ ↦ (Real.sqrt_le_sqrt (hP μ)).trans_eq (by
    rw [show pieceConst n Cχ C * pw (ν - μ) ^ 2 * cellVolume n =
      (pieceConst n Cχ C * cellVolume n) * pw (ν - μ) ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg hPC (NNReal.coe_nonneg _)), Real.sqrt_sq (pw_nonneg _)])).trans ?_
  rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← (Equiv.subLeft ν).tsum_eq]
  exact ((Equiv.subLeft ν).summable_iff.2 summable_pw).sum_le_tsum s fun _ _ ↦ pw_nonneg _

private lemma norm_integral_adjoint_pieceKernel_comp_le
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {Cχ C' : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hx : ∀ p ≤ 4 * n, ∀ x ξ, ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ C')
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (ζ' ζ : CoordinateSpace n) :
    ‖∫ x, adjoint (pieceKernel a ν x ζ') ∘L pieceKernel a μ x ζ‖ ≤
      pieceConst n Cχ C' * pw (ν - μ) ^ 2 := by
  rw [integral_adjoint_pieceKernel_comp, pw, Prod.fst_sub, Prod.snd_sub]
  have hf (ξ) : ContDiff ℝ (4 * n) fun y ↦ a (y, ξ) :=
    contDiff_infty.1 (ha.comp (contDiff_id.prodMk contDiff_const)) _
  exact norm_cutoff_smul_fourier_cutoff_bilinear_le (adjointCompL (𝕜 := ℂ) (V := V) (W := W))
    (opNorm_le_bound₂ _ zero_le_one fun S T ↦ by
      rw [one_mul]; exact norm_adjointCompL_apply_le S T)
    (hf _) (hf _) hχ (fun p hp x ↦ hx p hp x _)
    (fun p hp x ↦ hx p hp x _) ν.1 μ.1 ν.2 μ.2 rfl

private lemma norm_integral_pieceKernel_comp_adjoint_le
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {Cχ C' : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hξ : ∀ z p, p ≤ 4 * n → ∀ ζ, ‖iteratedFDeriv ℝ p (fun ζ ↦ a (z, (2 * π) • ζ)) ζ‖ ≤ C')
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (x y : CoordinateSpace n) :
    ‖∫ ζ, pieceKernel a ν x ζ ∘L adjoint (pieceKernel a μ y ζ)‖ ≤
      pieceConst n Cχ C' * pw (ν - μ) ^ 2 := by
  rw [integral_pieceKernel_comp_adjoint, pw, Prod.fst_sub, Prod.snd_sub, mul_comm (latticeWeight _)]
  have hf (z) : ContDiff ℝ (4 * n) fun η ↦ a (z, η) :=
    contDiff_infty.1 (ha.comp (contDiff_const.prodMk contDiff_id)) _
  have hfc (z) : ContDiff ℝ (4 * n) fun ζ ↦ a (z, (2 * π) • ζ) :=
    (hf z).comp (contDiff_const_smul (2 * π))
  exact norm_cutoff_smul_fourier_cutoff_bilinear_le (compAdjointL (𝕜 := ℂ) (V := V) (W := W))
    (opNorm_le_bound₂ _ zero_le_one fun T S ↦ by
      rw [one_mul]; exact norm_compAdjointL_apply_le T S)
    (hfc y) (hfc x) hχ (hξ y) (hξ x) ν.2 μ.2 ν.1 μ.1 (norm_sub_rev y x)

private lemma norm_adjoint_pieceOp_comp_pieceOp_le
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {C₀ : ℝ≥0} (h0 : ∀ p, ‖a p‖ ≤ C₀) {Cχ C' : ℝ}
    (hPC : 0 ≤ pieceConst n Cχ C')
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hx : ∀ p ≤ 4 * n, ∀ x ξ, ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ C')
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖adjoint (pieceOp ha.continuous h0 ν) ∘L pieceOp ha.continuous h0 μ‖ ≤
      pieceConst n Cχ C' * pw (ν - μ) ^ 2 * cellVolume n :=
  norm_le_of_eq_integralOperatorLp (integral_adjoint_pieceKernel_comp a ν μ)
    (mul_nonneg hPC (sq_nonneg _)) (norm_integral_adjoint_pieceKernel_comp_le ha hχ hx ν μ)
    fun hA hB ↦ by
      rw [pieceOp, pieceOp, adjoint_comp_integralOperatorLp (hA := hA) (hB := hB)]

private lemma norm_pieceOp_comp_adjoint_pieceOp_le
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : ContDiff ℝ ∞ a) {C₀ : ℝ≥0} (h0 : ∀ p, ‖a p‖ ≤ C₀) {Cχ C' : ℝ}
    (hPC : 0 ≤ pieceConst n Cχ C')
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hξ : ∀ z p, p ≤ 4 * n → ∀ ζ, ‖iteratedFDeriv ℝ p (fun ζ ↦ a (z, (2 * π) • ζ)) ζ‖ ≤ C')
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖pieceOp ha.continuous h0 ν ∘L adjoint (pieceOp ha.continuous h0 μ)‖ ≤
      pieceConst n Cχ C' * pw (ν - μ) ^ 2 * cellVolume n :=
  norm_le_of_eq_integralOperatorLp (integral_pieceKernel_comp_adjoint a ν μ)
    (mul_nonneg hPC (sq_nonneg _)) (norm_integral_pieceKernel_comp_adjoint_le ha hχ hξ ν μ)
    fun hA hB ↦ by
      rw [pieceOp, pieceOp, integralOperatorLp_comp_adjoint (hA := hA) (hB := hB)]

private lemma exists_hasSum_pieceOp {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 0 0 0 a) :
    ∃ (C : ℝ≥0) (hC : ∀ p, ‖a p‖ ≤ C)
      (S : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n))),
      ∀ f, HasSum (fun ν ↦ pieceOp ha.1.continuous hC ν f) (S f) := by
  obtain ⟨Cχ, -, hχ⟩ := hasCompactSupport_latticeBump.exists_bound_iteratedFDeriv
    (contDiff_latticeBump (n := n)) (4 * n)
  obtain ⟨Ca, hCa⟩ := exists_norm_iteratedFDeriv_le_of_S00 ha (4 * n)
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0 (Nat.zero_le _) 0 0).1
  have h0 : ∀ p, ‖a p‖ ≤ (⟨Ca, hCa0⟩ : ℝ≥0) := fun p ↦ by
    simpa using (hCa 0 (Nat.zero_le _) p.1 p.2).1
  set C' := (2 * π) ^ (4 * n) * Ca
  have hCaC' : Ca ≤ C' := le_mul_of_one_le_left hCa0 (one_le_pow₀ (by linarith [two_le_pi]))
  have h2π : 1 ≤ ‖2 * π‖ := by rw [Real.norm_of_nonneg two_pi_pos.le]; linarith [two_le_pi]
  have hPC : 0 ≤ pieceConst n Cχ C' := by
    dsimp only [pieceConst]; have := mul_self_nonneg Cχ; have := mul_self_nonneg C'; positivity
  have hξ (z p) (hp : p ≤ 4 * n) (ζ) :
      ‖iteratedFDeriv ℝ p (fun ζ ↦ a (z, (2 * π) • ζ)) ζ‖ ≤ C' := by
    have hf : ContDiff ℝ (4 * n) fun η ↦ a (z, η) :=
      contDiff_infty.1 (ha.1.comp (contDiff_const.prodMk contDiff_id)) _
    simpa only [Real.norm_of_nonneg two_pi_pos.le] using
      hf.norm_iteratedFDeriv_comp_const_smul_le (fun q hq η ↦ (hCa q hq z η).2) h2π hp ζ
  have h₁ (ν s) : ∑ μ ∈ s, √‖adjoint (pieceOp ha.1.continuous h0 ν) ∘L
      pieceOp ha.1.continuous h0 μ‖ ≤ √(pieceConst n Cχ C' * cellVolume n) * ∑' d, pw d :=
    sum_sqrt_le_mul_tsum_pw hPC (norm_adjoint_pieceOp_comp_pieceOp_le ha.1 h0 hPC hχ
      (fun p hp x ξ ↦ (hCa p hp x ξ).1.trans hCaC') ν) s
  have h₂ (ν s) : ∑ μ ∈ s, √‖pieceOp ha.1.continuous h0 ν ∘L
      adjoint (pieceOp ha.1.continuous h0 μ)‖ ≤ √(pieceConst n Cχ C' * cellVolume n) * ∑' d, pw d :=
    sum_sqrt_le_mul_tsum_pw hPC (norm_pieceOp_comp_adjoint_pieceOp_le ha.1 h0 hPC hχ hξ ν) s
  obtain ⟨S, -, hS⟩ := exists_hasSum_apply_of_almost_orthogonal (pieceOp ha.1.continuous h0)
    (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg pw_nonneg)) h₁ h₂
  exact ⟨⟨Ca, hCa0⟩, h0, S, hS⟩

/-- **Calderón–Vaillancourt theorem (1971) for `S^0_{0,0}`** (proved under standard Lean axioms).
Any smooth
symbol `a ∈ S^0_{0,0}(ℝⁿ; 𝓛(V, W))` between complex Hilbert spaces extends from Schwartz functions
to a bounded linear operator `L²(ℝⁿ; V) →L[ℂ] L²(ℝⁿ; W)`. -/
theorem exists_quantize_S00_Lp {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 0 0 0 a) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V), T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue a u := by
  obtain ⟨C, hC, S, hS⟩ := exists_hasSum_pieceOp ha
  refine ⟨S ∘L ((Lp.fourierTransformₗᵢ (CoordinateSpace n) V).toContinuousLinearEquiv :
    Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] Lp V 2 volume), fun u ↦ ?_⟩
  have hu : (Lp.fourierTransformₗᵢ (CoordinateSpace n) V) (u.toLp 2 volume) = (𝓕 u).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hu]
  refine Lp.ae_eq_of_hasSum_of_ae_hasSum (hS _) ?_
  have h1 : ∀ᵐ x ∂volume, ∀ ν, (pieceOp ha.1.continuous hC ν ((𝓕 u).toLp 2) :
      CoordinateSpace n → W) x = ∫ ζ, pieceKernel a ν x ζ (𝓕 u ζ) := ae_all_iff.2 fun ν ↦ by
    filter_upwards [coeFn_integralOperatorLp (K := pieceKernel a ν) (p := 2)
      (hK := (continuous_pieceKernel ha.1.continuous ν).aestronglyMeasurable) ((𝓕 u).toLp 2)]
      with x hx; rw [pieceOp, hx]
    exact integral_congr_ae (by filter_upwards [(𝓕 u).coeFn_toLp two_ne_zero] with ζ hζ; rw [hζ])
  filter_upwards [h1] with x hx; simp_rw [hx]
  set g : CoordinateSpace n → W := fun ζ ↦ 𝐞 ⟪ζ, x⟫ • a (x, (2 * π) • ζ) (𝓕 u ζ)
  have hg : Integrable g := integrable_quantizeSchwartzValue_integrand (m := 0)
    (ha.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (fun ξ ↦ by simpa using hC (x, ξ)) (𝓕 u)
  have hsum_bump (ζ) : HasSum (fun ν : (Fin n → ℤ) × (Fin n → ℤ) ↦
      latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) 1 := by
    simpa using (hasSum_latticeBump_sub x).mul (hasSum_latticeBump_sub ζ)
      ((hasSum_latticeBump_sub x).summable.mul_of_nonneg (hasSum_latticeBump_sub ζ).summable
        (fun _ ↦ latticeBump_nonneg _) fun _ ↦ latticeBump_nonneg _)
  rw [quantizeSchwartzValue_def]
  simp_rw [show ∀ ν ζ, pieceKernel a ν x ζ (𝓕 u ζ) =
      (latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) • g ζ from
    fun ν ζ ↦ by simp only [pieceKernel, g, Circle.smul_def, smul_apply, smul_comm (_ : ℝ)]]
  exact hasSum_integral_of_dominated_convergence
    (fun ν ζ ↦ latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2) * ‖g ζ‖)
    (fun _ ↦ (continuous_const.mul ((contDiff_latticeBump (k := 0)).continuous.comp
      (continuous_id.sub continuous_const))).aestronglyMeasurable.smul hg.1)
    (fun _ ↦ .of_forall fun _ ↦ by
      simp [norm_smul, abs_of_nonneg (latticeBump_nonneg _)])
    (.of_forall fun ζ ↦ ((hsum_bump ζ).mul_right _).summable)
    (by simpa [((hsum_bump _).mul_right _).tsum_eq] using hg.norm)
    (.of_forall fun ζ ↦ by simpa using (hsum_bump ζ).smul_const (g ζ))

/-- **Constant-coefficient (frequency-only) bounded multiplier base case** ((Lean with standard
axioms) via
Plancherel). Any continuous, uniformly bounded `b : ℝⁿ → (V →L[ℂ] W)` quantizes to a bounded
operator on `L²` with norm at most `M`. -/
theorem exists_quantize_ofFrequency_bounded_Lp {b : CoordinateSpace n → V →L[ℂ] W}
    (hb : Continuous b) {M : ℝ} (hM : ∀ ξ, ‖b ξ‖ ≤ M) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ‖T‖ ≤ M ∧ ∀ u : 𝓢(CoordinateSpace n, V),
        T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue (fun p ↦ b p.2) u := by
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hM 0)
  let F := BoundedContinuousFunction.ofNormedAddCommGroup (fun ζ : CoordinateSpace n ↦
    b ((2 * π) • ζ)) (hb.comp (continuous_const_smul _)) M (fun _ ↦ hM _)
  let FW_inv : Lp W 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] Lp W 2 volume :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) W).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let FV : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] Lp V 2 volume :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) V).toContinuousLinearEquiv.toContinuousLinearMap
  let T := FW_inv ∘L F.mulLp volume 2 ENNReal.ofNat_ne_top ∘L FV
  refine ⟨T, ContinuousLinearMap.opNorm_le_bound T hM0 fun f ↦ ?_, fun u ↦ ?_⟩
  · simp only [T, ContinuousLinearMap.comp_apply, FW_inv, FV, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
    exact ((F.mulLp volume 2 ENNReal.ofNat_ne_top).le_opNorm _).trans (by
      rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_right (F.norm_mulLp_le.trans
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM0 _)) (norm_nonneg f))
  · set g : CoordinateSpace n → W := fun ζ ↦ b ((2 * π) • ζ) (𝓕 u ζ)
    have hgm : AEStronglyMeasurable g volume :=
      ((hb.comp (continuous_const_smul _)).clm_apply (𝓕 u).continuous).aestronglyMeasurable
    have hgb : ∀ᵐ ζ, ‖g ζ‖ ≤ M * ‖𝓕 u ζ‖ := .of_forall fun _ ↦ (b _).le_of_opNorm_le (hM _) _
    have hg_int : Integrable g := ((𝓕 u).integrable.norm.const_mul M).mono' hgm hgb
    have hg_L2 : MemLp g 2 volume := ((𝓕 u).memLp 2 two_ne_zero volume).of_le_mul hgm hgb
    have hmul : F.mulLp volume 2 ENNReal.ofNat_ne_top ((𝓕 u).toLp 2 volume) = hg_L2.toLp g := by
      rw [BoundedContinuousFunction.mulLp_eq_iff]
      filter_upwards [(𝓕 u).coeFn_toLp two_ne_zero volume, hg_L2.coeFn_toLp] with ζ h₁ h₂
      rw [h₁, h₂]; rfl
    rw [show T (u.toLp 2 volume) = 𝓕⁻ (hg_L2.toLp g) by
      simp only [T, ContinuousLinearMap.comp_apply, FW_inv, FV, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [show (Lp.fourierTransformₗᵢ (CoordinateSpace n) V) (u.toLp 2 volume) =
        (𝓕 u).toLp 2 volume from SchwartzMap.toLp_fourier_eq u, hmul]; rfl]
    filter_upwards [Lp.ae_eq_of_toTemperedDistribution_apply_eq _
      hg_int.continuous_fourierInv.locallyIntegrable fun φ ↦ by
        rw [← Lp.fourierInv_toTemperedDistribution_eq]
        exact Lp.fourierInv_toTemperedDistribution_apply _ hg_int hg_L2.coeFn_toLp φ] with x hx
    rw [hx, quantizeSchwartzValue_eq_fourierInv]

end S00Proof

/-- **Spatial-only bounded multiplier base case** (under standard Lean axioms). Any continuous,
uniformly bounded
`f : ℝⁿ → (V →L[ℂ] W)` quantizes to pointwise multiplication on `L²` with norm at most `M`. -/
theorem exists_quantize_ofSpatial_bounded_Lp {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {f : CoordinateSpace n → V →L[ℂ] W} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ‖T‖ ≤ M ∧ ∀ u : 𝓢(CoordinateSpace n, V),
        T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue (fun p ↦ f p.1) u := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  let F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hM
  refine ⟨F.mulLp volume 2 ENNReal.ofNat_ne_top,
    F.norm_mulLp_le.trans (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM0 _),
    fun u ↦ ?_⟩
  filter_upwards [F.coeFn_mulLp ENNReal.ofNat_ne_top (u.toLp 2 volume),
    u.coeFn_toLp two_ne_zero volume] with x h₁ h₂
  rw [h₁, h₂, quantizeSchwartzValue_comp_fst]; rfl

end BaseCases

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section Sharpness

private def unitBump {n : ℕ} (c : CoordinateSpace n) : ContDiffBump c :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def unitBumpSchwartz {n : ℕ} (c : CoordinateSpace n) : 𝓢(CoordinateSpace n, ℂ) :=
  ((unitBump c).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (unitBump c).contDiff)

private lemma norm_toLp_unitBumpSchwartz_pos {n : ℕ} (c : CoordinateSpace n) :
    0 < ‖(unitBumpSchwartz c).toLp 2 volume‖ := norm_pos_iff.mpr fun h0 ↦ by
  have hval : unitBumpSchwartz c c = 0 := congrArg (fun f : 𝓢(CoordinateSpace n, ℂ) ↦ f c)
    (SchwartzMap.injective_toLp two_ne_zero volume
      (h0.trans (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 volume)).symm))
  change ((unitBump c) c : ℂ) = 0 at hval; rw [Complex.ofReal_eq_zero] at hval
  linarith [(unitBump c).one_of_mem_closedBall (mem_closedBall_self (by norm_num [unitBump]))]

private lemma norm_sub_lt_one_of_unitBumpSchwartz_ne_zero {n : ℕ} {c x : CoordinateSpace n}
    (hx : unitBumpSchwartz c x ≠ 0) : ‖x - c‖ < 1 := by
  by_contra hge; apply hx; change ((unitBump c) x : ℂ) = 0; rw [Complex.ofReal_eq_zero]
  exact (unitBump c).zero_of_le_dist (by simpa [unitBump, dist_eq_norm] using not_lt.1 hge)

/-- The Bessel weight `(1 + ‖ξ‖²)^{m/2} • id_ℂ` belongs to `S^m_{1, 0}` for every `m : ℝ`. -/
theorem isUniformSymbol_besselWeight (n : ℕ) (m : ℝ) :
    IsUniformSymbol m 1 0 (fun p : CoordinateSpace n × CoordinateSpace n ↦
      (((1 + ‖p.2‖ ^ 2) ^ (m / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) :=
  isUniformSymbol_ofFrequency (f := fun ξ : CoordinateSpace n ↦
      (((1 + ‖ξ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    ((Complex.ofRealCLM.contDiff.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace n) (m / 2)).1).smul
      contDiff_const) fun k ↦ by
  simpa only [one_mul, sub_div, ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply] using
    ContinuousLinearMap.exists_norm_iteratedFDeriv_comp_left_le
      (Complex.ofRealCLM.smulRight (ContinuousLinearMap.id ℂ ℂ))
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace n) (m / 2)).1.of_le
        (mod_cast le_top)) (exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (m / 2) k)

/-- **Sharpness of order `m = 0`**: in positive dimension `n ≥ 1`, for every `m > 0`, the uniform
symbol `(1 + ‖ξ‖²)^{m/2} • id_ℂ ∈ S^m_{1, 0}` admits no bounded `L²` extension. -/
theorem not_exists_quantizeLp_besselWeight_of_pos {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m) :
    ¬ ∃ T : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, ℂ),
        T (u.toLp 2 volume) =ᵐ[volume]
          quantizeSchwartzValue
            (fun p ↦ (((1 + ‖p.2‖ ^ 2) ^ (m / 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) u := by
  rintro ⟨T, hT⟩
  let ψ := unitBumpSchwartz (n := n) 0; let R : ℝ := max 1 ((‖T‖ + 1) ^ (1 / m))
  have hψ_pos : 0 < ‖ψ.toLp 2 volume‖ ^ 2 := pow_pos (norm_toLp_unitBumpSchwartz_pos 0) 2
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let ξ : CoordinateSpace n := (R + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  let u : 𝓢(CoordinateSpace n, ℂ) := (𝓕⁻ ψ).cutoffExponential 1 ((2 * π) • ξ) 1
  have hu_f (ζ) : 𝓕 u ζ = ψ (ζ - ξ) := by
    have hf := SchwartzMap.fourier_cutoffExponential (𝓕⁻ ψ) one_ne_zero ((2 * π) • ξ) (1 : ℂ) ζ
    rw [inv_smul_smul₀ Real.two_pi_pos.ne', FourierInvPair.fourier_fourierInv_eq ψ] at hf
    simpa [u] using hf
  have hψ_int : ∫ x, ‖(ψ.toLp 2 volume : CoordinateSpace n → ℂ) x‖ ^ 2 = ∫ ζ, ‖ψ (ζ - ξ)‖ ^ 2 := by
    rw [integral_sub_right_eq_self (fun η ↦ ‖ψ η‖ ^ 2) ξ]
    exact integral_congr_ae (by filter_upwards [ψ.coeFn_toLp two_ne_zero volume] with ζ hζ; rw [hζ])
  have hu_norm : ‖u.toLp 2 volume‖ = ‖ψ.toLp 2 volume‖ := by
    rw [← SchwartzMap.norm_fourier_toL2_eq u, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, hψ_int]
    exact integral_congr_ae
      (by filter_upwards [(𝓕 u).coeFn_toLp two_ne_zero volume] with ζ hζ; rw [hζ, hu_f])
  let g : CoordinateSpace n → ℂ := fun ζ ↦ (((1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (2 * π) (m / 2))
  let v := SchwartzMap.fourierMultiplierCLM ℂ g u
  have hv_norm (ζ) : ‖(𝓕 v) ζ‖ ^ 2 = ((1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2)) ^ 2 * ‖ψ (ζ - ξ)‖ ^ 2 := by
    have hvF : 𝓕 v = SchwartzMap.smulLeftCLM ℂ g (𝓕 u) := by
      rw [show v = 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ g (𝓕 u)) from
        SchwartzMap.fourierMultiplierCLM_apply g u, FourierInvPair.fourier_fourierInv_eq]
    simp [hvF, SchwartzMap.smulLeftCLM_apply_apply hg, hu_f, g, mul_pow,
      abs_of_nonneg (rpow_weight_pos _ _).le]
  have hupper : ‖(𝓕 v).toLp 2 volume‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖ψ.toLp 2 volume‖ ^ 2 := by
    have hg₀ : Function.HasTemperateGrowth
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace n) (m / 2))
    have hTv : T (u.toLp 2 volume) = v.toLp 2 volume := Lp.ext ((hT u).trans
      ((funext fun x ↦ quantizeSchwartzValue_eq_fourierMultiplierCLM hg₀ u x : _ = ⇑v) ▸
        (v.coeFn_toLp two_ne_zero volume).symm))
    rw [SchwartzMap.norm_fourier_toL2_eq v, ← hTv, ← mul_pow, ← hu_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  have hlower : (R ^ m) ^ 2 * ‖ψ.toLp 2 volume‖ ^ 2 ≤ ‖(𝓕 v).toLp 2 volume‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, hψ_int,
      ← integral_const_mul]
    conv_rhs => rw [integral_congr_ae (by
      filter_upwards [(𝓕 v).coeFn_toLp two_ne_zero volume] with ζ hζ; rw [hζ, hv_norm])]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      ((((𝓕 v).memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero).congr
        (.of_forall hv_norm))
      (.of_forall fun ζ ↦ ?_)
    by_cases hζ : ψ (ζ - ξ) = 0
    · simp [hζ]
    · have h2πζ : R ≤ ‖(2 * π) • ζ‖ := by
        have hball : ‖ζ - ξ‖ < 1 := by simpa using norm_sub_lt_one_of_unitBumpSchwartz_ne_zero hζ
        have hξ : ‖ξ‖ = R + 1 := by
          simp [ξ, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R + 1)]
        rw [norm_smul, Real.norm_of_nonneg two_pi_pos.le]
        nlinarith [two_le_pi, norm_nonneg ζ, norm_sub_norm_le ξ ζ, norm_sub_rev ξ ζ]
      have hpow : R ^ m ≤ (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) :=
        (by rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]; ring_nf :
            R ^ m = (R ^ 2) ^ (m / 2)).le.trans
          (Real.rpow_le_rpow (sq_nonneg R) (by nlinarith) (by positivity))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2) (sq_nonneg _)
  have hRm : ‖T‖ + 1 ≤ R ^ m :=
    (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm.ne', Real.rpow_one] :
        ‖T‖ + 1 = ((‖T‖ + 1) ^ (1 / m)) ^ m).le.trans
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hm.le)
  have hsq : (R ^ m) ^ 2 ≤ ‖T‖ ^ 2 := by nlinarith [hlower.trans hupper]
  nlinarith [T.opNorm_nonneg]

/-- The coordinate multiplier `a(x, ξ) = x_0 • id_ℂ` fails uniform symbol estimates in
`S^0_{0,0}`. -/
theorem not_isUniformSymbol_coord_mul {n : ℕ} (hn : 0 < n) :
    ¬ IsUniformSymbol 0 0 0 (fun p : CoordinateSpace n × CoordinateSpace n ↦
      (p.1 ⟨0, hn⟩ : ℂ) • ContinuousLinearMap.id ℂ ℂ) := fun ha ↦ by
  obtain ⟨C, hC0, hC⟩ := (isUniformSymbol_zero_zero_zero_iff.1 ha).2 [] []
  have h := hC (EuclideanSpace.single ⟨0, hn⟩ (C + 1)) 0
  simp only [mixedDeriv_nil_nil, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    ContinuousLinearMap.norm_id, mul_one, PiLp.single_apply, ite_true] at h
  rw [abs_of_nonneg (by linarith)] at h; linarith

/-- **Sharpness of spatial uniformity**: in positive dimension `n ≥ 1`, the locally `S^0_{1,0}`
symbol `a(x, ξ) = x_0 • id_ℂ` admits no bounded `L²` extension. -/
theorem not_exists_quantizeLp_coord_mul {n : ℕ} (hn : 0 < n) :
    ¬ ∃ T : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, ℂ),
        T (u.toLp 2 volume) =ᵐ[volume]
          quantizeSchwartzValue (fun p ↦ (p.1 ⟨0, hn⟩ : ℂ) • ContinuousLinearMap.id ℂ ℂ) u := by
  rintro ⟨T, hT⟩
  let R : ℝ := ‖T‖ + 1; let c : CoordinateSpace n := (R + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  let u := unitBumpSchwartz c
  have hu_pos : 0 < ‖u.toLp 2 volume‖ ^ 2 := pow_pos (norm_toLp_unitBumpSchwartz_pos c) 2
  have hlower : R ^ 2 * ‖u.toLp 2 volume‖ ^ 2 ≤ ‖T (u.toLp 2 volume)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      ((Lp.memLp (T (u.toLp 2 volume))).integrable_norm_pow two_ne_zero) ?_
    filter_upwards [hT u, u.coeFn_toLp two_ne_zero volume] with x h₁ h₂
    rw [h₁, h₂, quantizeSchwartzValue_comp_fst
      (fun y : CoordinateSpace n ↦ (y ⟨0, hn⟩ : ℂ) • ContinuousLinearMap.id ℂ ℂ)]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow]
    by_cases hux : u x = 0
    · simp [hux]
    · have hdist := norm_sub_lt_one_of_unitBumpSchwartz_ne_zero hux
      have hcoord : |x ⟨0, hn⟩ - (R + 1)| ≤ ‖x - c‖ := by
        simpa [c] using PiLp.norm_apply_le (x - c) ⟨0, hn⟩
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        ((show R ≤ x ⟨0, hn⟩ by linarith [neg_abs_le (x ⟨0, hn⟩ - (R + 1))]).trans
          (le_abs_self _)) 2) (sq_nonneg _)
  have hupper : ‖T (u.toLp 2 volume)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u.toLp 2 volume‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  nlinarith [hlower.trans hupper, T.opNorm_nonneg]

end Sharpness

/-! ### Calderón–Vaillancourt (1972) theorem and corollaries -/

section RhoDeltaAndCorollaries

/-- **Calderón–Vaillancourt theorem (1972)** (Proc. Nat. Acad. Sci. U.S.A. **69**, 1185–1187).
For complex Hilbert spaces `V` and `W`, any uniform Hörmander symbol
`a ∈ S^0_{ρ, δ}(ℝⁿ; 𝓛(V, W))` with `0 ≤ δ ≤ ρ < 1` extends from Schwartz space to a bounded
linear operator `L²(ℝⁿ; V) →L[ℂ] L²(ℝⁿ; W)`. -/
theorem calderonVaillancourt_rhoDelta_Lp {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ) (hρ1 : ρ < 1)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 0 ρ δ a) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V),
        T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue a u := by
  have ha' := ha.mono le_rfl le_rfl hδρ
  exact exists_quantize_rhoRho_Lp (hδ0.trans hδρ) hρ1 ha'.1 (by simpa only [zero_add] using ha'.2)

section HilbertCorollaries

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Diagonal Calderón–Vaillancourt theorem for `S^0_{ρ, ρ}` (`0 ≤ ρ < 1`). -/
theorem calderonVaillancourt_diagonal_Lp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (ha : IsUniformSymbol 0 ρ ρ a) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V), T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue a u :=
  calderonVaillancourt_rhoDelta_Lp hρ0 le_rfl hρ1 ha

/-- Quantitative `L²` norm bound `∫ ‖Op(a) u‖² ≤ C² ‖u‖_{L²}²` for `a ∈ S^0_{ρ, δ}`
(`0 ≤ δ ≤ ρ < 1`). -/
theorem exists_norm_quantize_le_of_isUniformSymbol {ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ)
    (hρ1 : ρ < 1) {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 0 ρ δ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      ∫ x, ‖quantizeSchwartzValue a u x‖ ^ 2 ≤ C ^ 2 * ‖u.toLp 2 volume‖ ^ 2 := by
  obtain ⟨T, hT⟩ := calderonVaillancourt_rhoDelta_Lp hδ0 hδρ hρ1 ha
  refine ⟨‖T‖, T.opNorm_nonneg, fun u ↦ ?_⟩
  rw [show ∫ x, ‖quantizeSchwartzValue a u x‖ ^ 2 = ‖T (u.toLp 2 volume)‖ ^ 2 by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (by filter_upwards [hT u] with x hx; rw [hx]), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

/-- Quadratic form bound `|Re ∫ ⟪Op(a) u, u⟫| ≤ C ‖u‖_{L²}²` for `a ∈ S^0_{ρ, δ}(ℝⁿ; 𝓛(V))`
(`0 ≤ δ ≤ ρ < 1`). -/
theorem exists_abs_re_integral_inner_quantize_le_of_isUniformSymbol {ρ δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδρ : δ ≤ ρ) (hρ1 : ρ < 1) {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] V}
    (ha : IsUniformSymbol 0 ρ δ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      |(∫ x, ⟪quantizeSchwartzValue a u x, u x⟫_ℂ).re| ≤ C * ‖u.toLp 2 volume‖ ^ 2 := by
  obtain ⟨T, hT⟩ := calderonVaillancourt_rhoDelta_Lp hδ0 hδρ hρ1 ha
  refine ⟨‖T‖, T.opNorm_nonneg, fun u ↦ ?_⟩
  rw [show ∫ x, ⟪quantizeSchwartzValue a u x, u x⟫_ℂ = ⟪T (u.toLp 2 volume), u.toLp 2 volume⟫_ℂ by
    rw [L2.inner_def]; exact integral_congr_ae (by
      filter_upwards [hT u, u.coeFn_toLp two_ne_zero volume] with x h₁ h₂; rw [h₁, h₂])]
  exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))

/-- Every uniform Hörmander symbol `a ∈ S^m_{ρ, δ}(ℝⁿ; 𝓛(V, W))` (`0 ≤ δ ≤ ρ < 1`, `m ∈ ℝ`)
extends to a bounded operator `H^m(ℝⁿ; V) →L[ℂ] L²(ℝⁿ; W)`. -/
theorem exists_quantize_sobolevToLp_of_isUniformSymbol {m ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ)
    (hρ1 : ρ < 1) {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol m ρ δ a) :
    ∃ T : H^{m}(CoordinateSpace n, V) →L[ℂ] Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V),
        T (SchwartzMap.toBesselPotentialSpaceCLM m 2 u) =ᵐ[volume] quantizeSchwartzValue a u := by
  have ha₀ : IsUniformSymbol 0 ρ δ
      (fun p ↦ (a p).comp ((Symbol.besselPotential (n := n) (V := V) (-m)).coefficient p)) := by
    simpa only [add_neg_cancel] using ha.comp
      ((Symbol.isUniform_iff_isUniformSymbol.1 (Symbol.isUniform_besselPotential (-m))).mono
        le_rfl hρ1.le hδ0)
  obtain ⟨T₀, hT₀⟩ := calderonVaillancourt_rhoDelta_Lp hδ0 hδρ hρ1 ha₀
  refine ⟨T₀ ∘L ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V m 2).toContinuousLinearEquiv :
    H^{m}(CoordinateSpace n, V) →L[ℂ] Lp V 2 volume), fun u ↦ ?_⟩
  let w := SchwartzMap.fourierMultiplierCLM V
    (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ)) u
  have htg : Function.HasTemperateGrowth
      (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ ((-m) / 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace n) ((-m) / 2))
  have hq : quantizeSchwartzValue
      (fun p ↦ (a p).comp ((Symbol.besselPotential (n := n) (V := V) (-m)).coefficient p)) w =
      quantizeSchwartzValue a u := funext fun x ↦ by
    conv_rhs => rw [show u = SchwartzMap.fourierMultiplierCLM V
      (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ ((-m) / 2) : ℝ) : ℂ)) w by
      simpa only [w, neg_div, neg_neg] using
        (SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg (-m)
          u).symm]
    rw [quantizeSchwartzValue_fourierMultiplierCLM htg]
    exact quantizeSchwartzValue_congr_left (fun _ ↦ by simp) w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM, ← hq]
  exact hT₀ w

end HilbertCorollaries

/-- Calderón–Vaillancourt extension on `H⁰(ℝⁿ; V) →L[ℂ] H⁰(ℝⁿ; W)` for finite-dimensional
complex normed spaces `V, W` (not assumed to carry inner products) and `a ∈ S^0_{ρ, δ}`
(`0 ≤ δ ≤ ρ < 1`). -/
theorem exists_quantize_H0_of_isUniformSymbol {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
    {ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ) (hρ1 : ρ < 1)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 0 ρ δ a) :
    ∃ T : H^{0}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, W),
      ∀ (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)),
        (T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr φ =
          ∫ x, φ x • quantizeSchwartzValue a u x := by
  set V' := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  set W' := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))
  let e₁ : V ≃L[ℂ] V' := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e₂ : W ≃L[ℂ] W' := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨T₀, hT₀⟩ := calderonVaillancourt_rhoDelta_Lp hδ0 hδρ hρ1
    (ha.map ((e₁.arrowCongr e₂).toContinuousLinearMap.restrictScalars ℝ))
  let T' : H^{0}(CoordinateSpace n, V') →L[ℂ] H^{0}(CoordinateSpace n, W') :=
    ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) W' 0 2).symm.toContinuousLinearEquiv :
      Lp W' 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] H^{0}(CoordinateSpace n, W')) ∘L
    T₀ ∘L ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V' 0 2).toContinuousLinearEquiv :
      H^{0}(CoordinateSpace n, V') →L[ℂ] Lp V' 2 (volume : Measure (CoordinateSpace n)))
  refine ⟨BesselPotentialSpace.postcomp _ 0 2 (e₂.symm : W' →L[ℂ] W) ∘L T' ∘L
    BesselPotentialSpace.postcomp _ 0 2 (e₁ : V →L[ℂ] V'), fun u φ ↦ ?_⟩
  simp only [T', ContinuousLinearMap.comp_apply,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    BesselPotentialSpace.toDistr_postcomp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply, Lp.toTemperedDistribution_apply]
  rw [show ∫ x, φ x • (T₀ ((u.postcompCLM (e₁ : V →L[ℂ] V')).toLp 2 volume) :
      CoordinateSpace n → W') x = ∫ x, φ x • e₂ (quantizeSchwartzValue a u x) from
    integral_congr_ae (by
      filter_upwards [hT₀ (u.postcompCLM (e₁ : V →L[ℂ] V'))] with x hx
      rw [hx]; exact congrArg (φ x • ·) (quantizeSchwartzValue_arrowCongr e₁ e₂ a u x))]
  simp only [← map_smul, ContinuousLinearEquiv.integral_comp_comm,
    ContinuousLinearEquiv.symm_apply_apply]

end RhoDeltaAndCorollaries

end TauCeti
