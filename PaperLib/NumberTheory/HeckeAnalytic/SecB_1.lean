module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1.AnalyticLConvexity
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_1.UnitaryHeckeContinuation
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Basic

import PaperLib.NumberTheory.ClassFieldHecke.DirichletHeckeBridge
import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
import Mathlib.Analysis.Convex.Continuous
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PoleClearedGrowth
import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent

/-!
# Convexity Bounds for Hecke, Ray-Class, Grossencharacter, Dedekind, and Dirichlet L-Functions

This module assembles the Phragmén–Lindelöf convexity theory for finite L-functions over arbitrary
number fields `K : Type*`, combining the general Lindelöf `μ`-function and derivative theory
(`LindelofMu`), the functional-equation convexity framework (`AnalyticLConvexity`), and the global
meromorphic continuation and left-half-plane bounds for arbitrary unitary Hecke characters
(`UnitaryHeckeContinuation`).

## Main declarations

* **Unitary Hecke characters (`χ : HeckeCharacter K`, `χ.shift = 0`, including infinite-order
  Grössencharaktere)**:
  `convexOn_lindelofMu_unitaryHeckeLFunction`, `continuous_lindelofMu_unitaryHeckeLFunction`,
  `lindelofMu_unitaryHeckeLFunction_eq_zero_of_one_le`,
  `lindelofMu_unitaryHeckeLFunction_le_of_nonpos`,
  `lindelofMu_unitaryHeckeLFunction_le_of_mem_Icc`,
  `exists_uniform_strip_bound_unitaryHeckeLFunction`,
  `exists_uniform_convexity_bound_unitaryHeckeLFunction`,
  `exists_uniform_convexity_bound_unitaryHeckeLFunction_half_one`,
  `exists_critical_line_convexity_bound_unitaryHeckeLFunction`,
  `exists_one_line_convexity_bound_unitaryHeckeLFunction`,
  and holomorphic derivative bounds
  `hasVerticalStripGrowth_iteratedDeriv_unitaryHeckeLFunction`,
  `lindelofMu_iteratedDeriv_unitaryHeckeLFunction_le`,
  `exists_uniform_convexity_bound_iteratedDeriv_unitaryHeckeLFunction`,
  `exists_uniform_convexity_bound_iteratedDeriv_unitaryHeckeLFunction_half_one`.
* **Primitive and imprimitive ray class characters (`heckeLFunctionC`)**:
  `rayClassLFunctionData_hasAtMostSimplePoleAtOne`,
  `rayClassLFunctionData_dual_lFunction_eq_heckeLFunctionC_inv`,
  `heckeLFunctionC_eq_feFactor_mul_inv`, `exists_feFactor_strip_bounds_rayClass`,
  `iteratedDeriv_heckeLFunctionC_eq_sum_feFactor`,
  `hasVerticalStripGrowth_iteratedDeriv_feFactor_rayClass`,
  `hasVerticalStripGrowth_heckeLFunctionC`, `convexOn_lindelofMu_heckeLFunctionC`,
  `continuous_lindelofMu_heckeLFunctionC`, `lindelofMu_heckeLFunctionC_eq_zero_of_one_le`,
  `lindelofMu_heckeLFunctionC_le_of_nonpos`, `lindelofMu_heckeLFunctionC_le_of_mem_Icc`,
  `exists_uniform_convexity_bound_heckeLFunctionC`,
  `exists_uniform_convexity_bound_heckeLFunctionC_half_one`,
  `exists_critical_line_convexity_bound_heckeLFunctionC`,
  `exists_one_line_convexity_bound_heckeLFunctionC`,
  `hasVerticalStripGrowth_iteratedDeriv_heckeLFunctionC`,
  `exists_uniform_convexity_bound_iteratedDeriv_heckeLFunctionC`.
* **Algebraic Grössencharaktere (`Grossencharacter.lFunctionC`)**:
  `Grossencharacter.unitaryWeight_eq_restrictAway_unitaryHeckeWeight`,
  `Grossencharacter.lFunctionC_eq_unitaryHeckeLFunction_mul_euler`,
  `Grossencharacter.hasVerticalStripGrowth_lFunctionC`,
  `Grossencharacter.lindelofMu_lFunctionC_le_of_mem_Icc`,
  `Grossencharacter.exists_uniform_convexity_bound_lFunctionC`,
  `Grossencharacter.exists_critical_line_convexity_bound_lFunctionC`,
  `Grossencharacter.exists_one_line_convexity_bound_lFunctionC`,
  `Grossencharacter.exists_uniform_convexity_bound_iteratedDeriv_lFunctionC`.
* **Dedekind zeta, Riemann zeta, Dirichlet L-functions, and concrete non-vacuity witnesses**:
  `hasVerticalStripGrowth_dedekindZetaC`, `lindelofMu_dedekindZetaC_le_of_mem_Icc`,
  `exists_uniform_convexity_bound_dedekindZetaC`,
  `exists_critical_line_convexity_bound_dedekindZetaC`,
  `exists_one_line_convexity_bound_dedekindZetaC`,
  `exists_uniform_convexity_bound_iteratedDeriv_dedekindZetaC`,
  `lindelofMu_riemannZeta_le_of_mem_Icc`, `exists_uniform_convexity_bound_riemannZeta`,
  `exists_critical_line_convexity_bound_riemannZeta`, `exists_one_line_convexity_bound_riemannZeta`,
  `exists_uniform_convexity_bound_iteratedDeriv_riemannZeta`,
  `lindelofMu_dirichletLFunction_le_of_mem_Icc`,
  `exists_uniform_convexity_bound_dirichletLFunction`,
  `exists_critical_line_convexity_bound_dirichletLFunction`,
  `exists_one_line_convexity_bound_dirichletLFunction`,
  `exists_uniform_convexity_bound_iteratedDeriv_dirichletLFunction`,
  and non-vacuity witnesses on `ℚ`, primitive Dirichlet characters mod `4`, and infinite-order
  unitary norm-power Hecke characters.

## References

* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain Lindelof NumberField Set TauCeti
  TauCeti.GlobalNumberFields TauCeti.LFunctions Topology
open PaperLib.LSeries (lFunction)
open scoped BigOperators Real

namespace HeckeAnalytic

/-! ### Section 1: General helper lemmas for vertical-strip growth and finite Euler factors -/

private lemma strip_poly_of_vsg {f : ℂ → ℂ} (hf : TauCeti.HasVerticalStripGrowth f) (a : ℝ) :
    ∀ σ₁ σ₂ : ℝ, a < σ₁ → σ₁ < σ₂ →
      ∃ C : ℝ, 0 < C ∧ ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
        ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
          ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ξ := by
  intro σ₁ σ₂ _ hσ
  obtain ⟨C, hC, A, hA, T₀, _, hbd⟩ := hf.exists_bound (a := σ₁) (b := σ₂) hσ.le
  refine ⟨C * (2 : ℝ) ^ A, by positivity, A, hA, max T₀ 1, le_max_right _ _, fun σ hσm t ht ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have h1 : 1 ≤ |t| := (le_max_right T₀ 1).trans ht
  have hT : T₀ ≤ |s.im| := hsim.symm ▸ (le_max_left T₀ 1).trans ht
  calc ‖f s‖ ≤ C * (1 + |s.im|) ^ A := hbd s (hsre.symm ▸ hσm) hT
    _ = C * (1 + |t|) ^ A := by rw [hsim]
    _ ≤ C * (2 * |t|) ^ A := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hA) hC.le
    _ = C * (2 : ℝ) ^ A * |t| ^ A := by
        rw [Real.mul_rpow zero_le_two (abs_nonneg t), mul_assoc]

private lemma abscissaOfAbsConv_normCoeff_unitary_le_one
    {K : Type*} [Field K] [NumberField K] (w : UnitaryIdealWeight K) :
    LSeries.abscissaOfAbsConv (normCoeff K w.toIdealArithmeticFunction) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦ ?_
  have h1 : LSeriesSummable (normCoeff K (1 : IdealArithmeticFunction K)) (x : ℂ) :=
    (LSeriesSummable_normCoeff_one_iff (K := K)).mpr (by simpa using hx)
  rw [LSeriesSummable] at h1 ⊢
  refine Summable.of_norm_bounded h1.norm fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, norm_div]
    exact div_le_div_of_nonneg_right
      (UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K w n) (norm_nonneg _)

private lemma norm_euler_prod_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) (N : ι → ℕ)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ 1) (hN : ∀ i ∈ S, 1 ≤ N i) {σ₀ : ℝ} :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      ‖∏ i ∈ S, (1 - c i * (N i : ℂ) ^ (-s))‖ ≤ M := by
  refine ⟨∏ i ∈ S, (1 + (N i : ℝ) ^ (-σ₀)),
    Finset.prod_pos fun i hi ↦ by
      have : 0 < (N i : ℝ) ^ (-σ₀) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hN i hi)) _
      linarith,
    fun s hs ↦ ?_⟩
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
  have hNi_pos : 0 < (N i : ℝ) := Nat.cast_pos.mpr (hN i hi)
  have hNi_one : (1 : ℝ) ≤ (N i : ℝ) := Nat.one_le_cast.mpr (hN i hi)
  have hcpow : ‖(N i : ℂ) ^ (-s)‖ = (N i : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNi_pos, Complex.neg_re]
  calc ‖1 - c i * (N i : ℂ) ^ (-s)‖
      ≤ ‖(1 : ℂ)‖ + ‖c i * (N i : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ = 1 + ‖c i‖ * (N i : ℝ) ^ (-s.re) := by rw [norm_one, norm_mul, hcpow]
    _ ≤ 1 + 1 * (N i : ℝ) ^ (-σ₀) := add_le_add_right
        (mul_le_mul (hc i hi) (Real.rpow_le_rpow_of_exponent_le hNi_one (by linarith))
          (Real.rpow_nonneg hNi_pos.le (-s.re)) zero_le_one) 1
    _ = 1 + (N i : ℝ) ^ (-σ₀) := by rw [one_mul]

private lemma hasVerticalStripGrowth_mul_rightBounded {f g : ℂ → ℂ}
    (hf : TauCeti.HasVerticalStripGrowth f)
    (hg : ∀ σ₀ : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖g s‖ ≤ M) :
    TauCeti.HasVerticalStripGrowth (fun s ↦ f s * g s) := by
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b hab
  obtain ⟨C, hC, A, hA, T₀, hT₀, hbd⟩ := hf.exists_bound hab.le
  obtain ⟨M, hM, hg_bd⟩ := hg a
  refine ⟨C * M, mul_pos hC hM, A, hA, T₀, hT₀, fun s hs ht ↦ ?_⟩
  rw [norm_mul]
  exact (mul_le_mul (hbd s hs ht) (hg_bd s hs.1) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma hasVerticalStripGrowth_congr_large_im {f g : ℂ → ℂ}
    (hf : TauCeti.HasVerticalStripGrowth f)
    (heq : ∃ T₁ : ℝ, ∀ s : ℂ, T₁ < |s.im| → g s = f s) :
    TauCeti.HasVerticalStripGrowth g := by
  obtain ⟨T₁, hT₁⟩ := heq
  rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b hab
  obtain ⟨C, hC, A, hA, T₀, hT₀, hbd⟩ := hf.exists_bound hab.le
  refine ⟨C, hC, A, hA, max T₀ (T₁ + 1), le_max_of_le_left hT₀, fun s hs ht ↦ ?_⟩
  rw [hT₁ s (by linarith [(le_max_right T₀ (T₁ + 1)).trans ht])]
  exact hbd s hs ((le_max_left T₀ (T₁ + 1)).trans ht)

private lemma exists_hasVerticalLineOrder_of_vsg {f : ℂ → ℂ}
    (hf : TauCeti.HasVerticalStripGrowth f) (σ : ℝ) :
    ∃ ξ ≥ 0, HasVerticalLineOrder f σ ξ := by
  obtain ⟨C, hC, ξ, hξ, T₀, hT₀, hbd⟩ :=
    strip_poly_of_vsg hf (σ - 2) (σ - 1) (σ + 1) (by linarith) (by linarith)
  exact ⟨ξ, hξ, (hasVerticalLineOrder_def _ _ _).mpr
    ⟨C, hC, T₀, hT₀, fun t ht ↦ hbd σ ⟨by linarith, by linarith⟩ t ht⟩⟩

private lemma lindelofMu_mul_rightBounded_le {f g : ℂ → ℂ} {σ : ℝ}
    (hf : TauCeti.HasVerticalStripGrowth f)
    (hg : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M) :
    lindelofMu (fun s ↦ f s * g s) σ ≤ lindelofMu f σ := by
  obtain ⟨M, hM, hMbd⟩ := hg
  refine lindelofMu_le_of_norm_le ⟨M, hM, 1, le_rfl, fun t _ ↦ ?_⟩
    (exists_hasVerticalLineOrder_of_vsg hf σ)
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  calc ‖f z * g z‖ = ‖g z‖ * ‖f z‖ := by rw [norm_mul, mul_comm]
    _ ≤ M * ‖f z‖ := mul_le_mul_of_nonneg_right (hMbd t) (norm_nonneg (f z))

private lemma critical_line_of_uniform_convexity_bound {f : ℂ → ℂ} {d ε : ℝ}
    (hunif : ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (d * ((1 - σ) / 2) + ε)) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (d / 4 + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := hunif
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  have hstep := hbd (1 / 2) (by constructor <;> norm_num) t ht
  rw [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by push_cast; rfl,
    show d * ((1 - (1 / 2 : ℝ)) / 2) + ε = d / 4 + ε by ring] at hstep
  exact hstep

private lemma ne_one_of_pos_abs_im {z : ℂ} (hz : 0 < |z.im|) : z ≠ 1 := by
  rintro rfl
  simp at hz


/-! ### Section 2: Convexity and derivative bounds for arbitrary unitary Hecke characters -/

section UnitaryHecke

variable {K : Type*} [Field K] [NumberField K]

private lemma differentiableOn_unitaryHeckeLFunction_large_im
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (a : ℝ) :
    ∃ T_p : ℝ, 1 ≤ T_p ∧
      DifferentiableOn ℂ (unitaryHeckeLFunction χ hχ) {z : ℂ | a < z.re ∧ T_p < |z.im|} := by
  refine ⟨|heckeAvgImShift χ| + 1, by linarith [abs_nonneg (heckeAvgImShift χ)], fun z hz ↦ ?_⟩
  refine (analyticAt_unitaryHeckeLFunction χ hχ ?_).differentiableAt.differentiableWithinAt
  intro hEq
  have him := congrArg Complex.im hEq
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im,
    mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add, zero_sub] at him
  have habs : |z.im| = |heckeAvgImShift χ| := by rw [him, abs_neg]
  linarith [hz.2]

/-- The Lindelöf growth exponent `lindelofMu (unitaryHeckeLFunction χ hχ)` is convex on all of `ℝ`
for every unitary Hecke character `χ` (`χ.shift = 0`), including infinite-order Grössencharaktere.
-/
theorem convexOn_lindelofMu_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ConvexOn ℝ Set.univ (lindelofMu (unitaryHeckeLFunction χ hχ)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let σ₀ : ℝ := min x y - 1
  have hconv := convexOn_lindelofMu
    (differentiableOn_unitaryHeckeLFunction_large_im χ hχ σ₀)
    (strip_poly_of_vsg (hasVerticalStripGrowth_unitaryHeckeLFunction χ hχ) σ₀)
  exact hconv.2 (show σ₀ < x by dsimp [σ₀]; linarith [min_le_left x y])
    (show σ₀ < y by dsimp [σ₀]; linarith [min_le_right x y]) ha hb hab

/-- The Lindelöf growth exponent `lindelofMu (unitaryHeckeLFunction χ hχ)` is continuous on all of
`ℝ` for every unitary Hecke character `χ` (`χ.shift = 0`). -/
theorem continuous_lindelofMu_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    Continuous (lindelofMu (unitaryHeckeLFunction χ hχ)) :=
  continuousOn_univ.mp
    ((convexOn_lindelofMu_unitaryHeckeLFunction χ hχ).continuousOn isOpen_univ)

/-- On the closed right half-plane `1 ≤ σ`, `lindelofMu (unitaryHeckeLFunction χ hχ) σ = 0`. -/
theorem lindelofMu_unitaryHeckeLFunction_eq_zero_of_one_le
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (σ : ℝ) (hσ : 1 ≤ σ) :
    lindelofMu (unitaryHeckeLFunction χ hχ) σ = 0 :=
  lindelofMu_eq_zero_of_LSeries_ge
    (continuous_lindelofMu_unitaryHeckeLFunction χ hχ).continuousOn
    zero_lt_one (abscissaOfAbsConv_normCoeff_unitary_le_one (unitaryHeckeWeight χ hχ))
    (fun _ hs ↦ unitaryHeckeLFunction_eq_LSeries χ hχ hs) σ hσ

/-- **Left-half-plane Lindelöf exponent bound** for every unitary Hecke character `χ`
(`χ.shift = 0`): `lindelofMu (unitaryHeckeLFunction χ hχ) σ ≤ [K : ℚ] * (1 / 2 - σ)` for all
`σ ≤ 0`. -/
theorem lindelofMu_unitaryHeckeLFunction_le_of_nonpos
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (σ : ℝ) (hσ : σ ≤ 0) :
    lindelofMu (unitaryHeckeLFunction χ hχ) σ ≤ (Module.finrank ℚ K : ℝ) * (1 / 2 - σ) := by
  have hneg : ∀ τ : ℝ, τ < 0 →
      lindelofMu (unitaryHeckeLFunction χ hχ) τ ≤ (Module.finrank ℚ K : ℝ) * (1 / 2 - τ) := by
    intro τ hτ
    obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
      exists_unitaryHeckeLFunction_left_halfPlane_bound χ hχ le_rfl hτ
    exact lindelofMu_le_of_hasVerticalLineOrder
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      ((hasVerticalLineOrder_def _ _ _).mpr
        ⟨C, hC, T₀, hT₀, fun t ht ↦ hbd τ ⟨le_rfl, le_rfl⟩ t ht⟩)
  rcases eq_or_lt_of_le hσ with rfl | hlt
  · let u : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
    have hu : Tendsto u atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    exact le_of_tendsto_of_tendsto
      (((continuous_lindelofMu_unitaryHeckeLFunction χ hχ).tendsto 0).comp hu)
      ((tendsto_const_nhds.sub hu).const_mul (Module.finrank ℚ K : ℝ))
      (Eventually.of_forall fun n ↦ hneg (u n) (neg_lt_zero.mpr (by positivity)))
  · exact hneg σ hlt

/-- **Critical-strip convexity bound for the Lindelöf exponent** of every unitary Hecke character
`χ` (`χ.shift = 0`): `lindelofMu (unitaryHeckeLFunction χ hχ) σ ≤ [K : ℚ] * ((1 - σ) / 2)` for all
`σ ∈ [0, 1]`. -/
theorem lindelofMu_unitaryHeckeLFunction_le_of_mem_Icc
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu (unitaryHeckeLFunction χ hχ) σ ≤ (Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) := by
  have hconv := (convexOn_lindelofMu_unitaryHeckeLFunction χ hχ).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
  have h0 := lindelofMu_unitaryHeckeLFunction_le_of_nonpos χ hχ 0 le_rfl
  have h1 := lindelofMu_unitaryHeckeLFunction_eq_zero_of_one_le χ hχ 1 le_rfl
  rw [h1, mul_zero, add_zero] at hconv
  calc lindelofMu (unitaryHeckeLFunction χ hχ) σ
      ≤ (1 - σ) * lindelofMu (unitaryHeckeLFunction χ hχ) 0 := hconv
    _ ≤ (1 - σ) * ((Module.finrank ℚ K : ℝ) * (1 / 2 - 0)) :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hσ.2)
    _ = (Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) := by ring

/-- **Uniform vertical-strip bound with Lindelöf exponent `μ(σ) + ε`** on any compact strip
`[σ₁, σ₂]` for every unitary Hecke character `χ` (`χ.shift = 0`). -/
theorem exists_uniform_strip_bound_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {σ₁ σ₂ ε : ℝ} (hσ : σ₁ ≤ σ₂) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖unitaryHeckeLFunction χ hχ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ (lindelofMu (unitaryHeckeLFunction χ hχ) σ + ε) :=
  exists_uniform_strip_bound_lindelofMu
    (differentiableOn_unitaryHeckeLFunction_large_im χ hχ (σ₁ - 1))
    (strip_poly_of_vsg (hasVerticalStripGrowth_unitaryHeckeLFunction χ hχ) (σ₁ - 1))
    (sub_one_lt σ₁) hσ hε

/-- **Uniform critical-strip convexity bound** for every unitary Hecke character `χ`
(`χ.shift = 0`), including infinite-order Grössencharaktere: for every `ε > 0`,
`‖unitaryHeckeLFunction χ hχ (σ + t * I)‖ ≤ C * |t| ^ ([K : ℚ] * ((1 - σ) / 2) + ε)`
uniformly on `σ ∈ [0, 1]` and `T₀ ≤ |t|`. -/
theorem exists_uniform_convexity_bound_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖unitaryHeckeLFunction χ hχ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_strip_bound_unitaryHeckeLFunction χ hχ (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [lindelofMu_unitaryHeckeLFunction_le_of_mem_Icc χ hχ σ hσm]))
    hC.le

/-- **Uniform convexity bound on `[1 / 2, 1]`** for every unitary Hecke character `χ`
(`χ.shift = 0`). -/
theorem exists_uniform_convexity_bound_unitaryHeckeLFunction_half_one
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖unitaryHeckeLFunction χ hχ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_convexity_bound_unitaryHeckeLFunction χ hχ hε
  exact ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ hbd σ ⟨by linarith [hσm.1], hσm.2⟩ t ht⟩

/-- **Critical-line convexity bound** for every unitary Hecke character `χ` (`χ.shift = 0`):
for every `ε > 0`, `‖unitaryHeckeLFunction χ hχ (1 / 2 + t * I)‖ ≤ C * |t| ^ ([K : ℚ] / 4 + ε)`
for sufficiently large `|t|`. -/
theorem exists_critical_line_convexity_bound_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖unitaryHeckeLFunction χ hχ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) / 4 + ε) :=
  critical_line_of_uniform_convexity_bound
    (exists_uniform_convexity_bound_unitaryHeckeLFunction χ hχ hε)

/-- **One-line convexity bound** for every unitary Hecke character `χ` (`χ.shift = 0`):
for every `ε > 0`, `‖unitaryHeckeLFunction χ hχ (1 + t * I)‖ ≤ C * |t| ^ ε` for sufficiently large
`|t|`. -/
theorem exists_one_line_convexity_bound_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖unitaryHeckeLFunction χ hχ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_convexity_bound_unitaryHeckeLFunction χ hχ hε
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  simpa using hbd 1 (by constructor <;> norm_num) t ht

/-- Every iterated complex derivative of `unitaryHeckeLFunction χ hχ` has polynomial vertical-strip
growth on every compact vertical strip. -/
theorem hasVerticalStripGrowth_iteratedDeriv_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (k : ℕ) :
    TauCeti.HasVerticalStripGrowth (iteratedDeriv k (unitaryHeckeLFunction χ hχ)) :=
  hasVerticalStripGrowth_iteratedDeriv (hasVerticalStripGrowth_unitaryHeckeLFunction χ hχ)
    (fun a _ _ ↦ by
      obtain ⟨T_p, hTp, hd⟩ := differentiableOn_unitaryHeckeLFunction_large_im χ hχ a
      exact ⟨T_p, by linarith, hd.mono fun _ hz ↦ ⟨hz.1, hz.2.2⟩⟩) k

/-- Cauchy monotonicity of the Lindelöf exponent for iterated derivatives of
`unitaryHeckeLFunction χ hχ`. -/
theorem lindelofMu_iteratedDeriv_unitaryHeckeLFunction_le
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (k : ℕ) (σ : ℝ) :
    lindelofMu (iteratedDeriv k (unitaryHeckeLFunction χ hχ)) σ ≤
      lindelofMu (unitaryHeckeLFunction χ hχ) σ :=
  lindelofMu_iteratedDeriv_le
    (differentiableOn_unitaryHeckeLFunction_large_im χ hχ (σ - 1))
    (strip_poly_of_vsg (hasVerticalStripGrowth_unitaryHeckeLFunction χ hχ) (σ - 1))
    k (sub_one_lt σ)

/-- Every iterated derivative of `unitaryHeckeLFunction χ hχ` has uniform vertical-strip bounds with
exponent `lindelofMu (unitaryHeckeLFunction χ hχ) σ + ε` on any compact strip `[σ₁, σ₂]`. -/
theorem exists_uniform_strip_bound_iteratedDeriv_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (k : ℕ)
    {σ₁ σ₂ ε : ℝ} (hσ : σ₁ ≤ σ₂) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k (unitaryHeckeLFunction χ hχ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ (lindelofMu (unitaryHeckeLFunction χ hχ) σ + ε) :=
  exists_uniform_strip_bound_iteratedDeriv_lindelofMu
    (differentiableOn_unitaryHeckeLFunction_large_im χ hχ (σ₁ - 1))
    (strip_poly_of_vsg (hasVerticalStripGrowth_unitaryHeckeLFunction χ hχ) (σ₁ - 1))
    k (sub_one_lt σ₁) hσ hε

/-- **Uniform critical-strip convexity bound for holomorphic derivatives** of every unitary Hecke
L-function (`χ.shift = 0`). -/
theorem exists_uniform_convexity_bound_iteratedDeriv_unitaryHeckeLFunction
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k (unitaryHeckeLFunction χ hχ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_strip_bound_iteratedDeriv_unitaryHeckeLFunction χ hχ k (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [lindelofMu_unitaryHeckeLFunction_le_of_mem_Icc χ hχ σ hσm]))
    hC.le

/-- **Uniform convexity bound on `[1 / 2, 1]` for holomorphic derivatives** of every unitary Hecke
L-function (`χ.shift = 0`). -/
theorem exists_uniform_convexity_bound_iteratedDeriv_unitaryHeckeLFunction_half_one
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k (unitaryHeckeLFunction χ hχ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    exists_uniform_convexity_bound_iteratedDeriv_unitaryHeckeLFunction χ hχ k hε
  exact ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ hbd σ ⟨by linarith [hσm.1], hσm.2⟩ t ht⟩

end UnitaryHecke

/-! ### Section 3: Primitive and imprimitive ray class characters (`heckeLFunctionC`) -/

section RayClass

variable {K : Type*} [Field K] [NumberField K]

/-- Every primitive ray class L-function record `rayClassLFunctionData χ` has at most a simple pole
at `s = 1` (and is entire whenever `χ ≠ 1`). -/
theorem rayClassLFunctionData_hasAtMostSimplePoleAtOne (χ : PrimitiveRayClassCharacter K) :
    (rayClassLFunctionData χ).HasAtMostSimplePoleAtOne := by
  rw [AnalyticLFunctionData.hasAtMostSimplePoleAtOne_iff]
  by_cases h1 : χ = 1
  · subst h1
    let d1 := rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)
    refine ⟨fun p hp ↦ analyticAt_rayClassLFunctionData_lFunction_one hp, ?_⟩
    have hM := rayClassLFunctionData_hasMeromorphicContinuation (1 : PrimitiveRayClassCharacter K)
    open PaperLib.LSeries in
    rw [HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero
      hM (by simp)]
    have hp1 : d1.polarOrder 1 = 1 := by simp [d1]
    rw [show (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).polarOrder 1 = 1 from hp1]
    have hle : (-1 : ℤ) ≤ (analyticOrderNatAt d1.invGammaFactor 1 : ℤ) - (1 : ℕ) := by omega
    exact WithTop.coe_le_coe.mpr hle
  · have hd := differentiable_rayClassLFunctionData_lFunction
      ((primitive_character_eq_one_iff χ).not.mpr h1)
    refine ⟨fun p _ ↦ hd.analyticAt p, ?_⟩
    have h0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (lFunction (rayClassLFunctionData χ)) 1 :=
      (hd.analyticAt 1).meromorphicOrderAt_nonneg
    exact le_trans (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ (0 : WithTop ℤ)) h0

/-- The dual uncompleted L-function of `rayClassLFunctionData χ` coincides globally with
`heckeLFunctionC χ.character⁻¹`. -/
theorem rayClassLFunctionData_dual_lFunction_eq_heckeLFunctionC_inv
    (χ : PrimitiveRayClassCharacter K) :
    lFunction (rayClassLFunctionData χ).dual = heckeLFunctionC χ.character⁻¹ := by
  have hD := (rayClassLFunctionData_hasDirichletAgreement χ).dual
  have hM := (rayClassLFunctionData_hasMeromorphicContinuation χ).dual
  rw [heckeLFunctionC_def]
  have hcoeff : (rayClassLFunctionData χ).dual.coeff =
      normCoeff K χ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction := by
    ext n
    rw [AnalyticLFunctionData.dual_coeff, rayClassLFunctionData_coeff,
      RayClassCharacter.toUnitaryIdealWeight_inv]
    change star (normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) = _
    rw [← normCoeff_star_apply]
    congr 2; ext I; simp [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
  rw [← hcoeff]
  refine PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_meromorphicContinuation
    hD hM (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [AnalyticLFunctionData.dual_polarOrder_apply, rayClassLFunctionData_polarOrder]
    by_cases h1 : χ = 1
    · have hs0 : conj s ≠ 0 := fun h ↦ by
        have hre : (conj s).re = 0 := by rw [h]; simp
        simp only [Complex.conj_re] at hre; linarith
      have hs1 : conj s ≠ 1 := fun h ↦ by
        have hre : (conj s).re = 1 := by rw [h]; simp
        simp only [Complex.conj_re] at hre; linarith
      simp [h1, Ne.symm hs0, Ne.symm hs1]
    · simp [h1]
  · rw [AnalyticLFunctionData.gammaFactor_dual]
    have hre : 0 < (conj s).re := by simp; linarith
    exact map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr
      (rayClassLFunctionData_gammaFactor_ne_zero χ hre)

/-- **Functional equation for primitive ray class L-functions**:
`heckeLFunctionC χ.character s` equals `(rayClassLFunctionData χ).feFactor s` times
`heckeLFunctionC χ.character⁻¹ (1 - s)` away from the polar locus of the completed L-function and
poles of the dual Gamma factor. -/
theorem heckeLFunctionC_eq_feFactor_mul_inv (χ : PrimitiveRayClassCharacter K)
    {s : ℂ} (hp : (rayClassLFunctionData χ).polarOrder s = 0)
    (hγ : (rayClassLFunctionData χ).dual.gammaFactor (1 - s) ≠ 0) :
    heckeLFunctionC χ.character s =
      (rayClassLFunctionData χ).feFactor s * heckeLFunctionC χ.character⁻¹ (1 - s) := by
  rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC χ,
    ← rayClassLFunctionData_dual_lFunction_eq_heckeLFunctionC_inv χ]
  exact (rayClassLFunctionData_hasFunctionalEquation χ).lFunction_eq_feFactor_mul_dual
    (rayClassLFunctionData_hasMeromorphicContinuation χ) hp hγ

/-- **Two-sided Stirling comparability** for the functional-equation factor
`(rayClassLFunctionData χ).feFactor` on every compact vertical strip `[σ₁, σ₂]`. -/
theorem exists_feFactor_strip_bounds_rayClass (χ : PrimitiveRayClassCharacter K) (σ₁ σ₂ : ℝ) :
    ∃ c₁ c₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        c₁ * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) ≤
          ‖(rayClassLFunctionData χ).feFactor ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ∧
        ‖(rayClassLFunctionData χ).feFactor ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          c₂ * |t| ^ ((Module.finrank ℚ K : ℝ) * (1 / 2 - σ)) := by
  obtain ⟨c₁, c₂, T₀, hc₁, hc₂, hT₀, hbd⟩ :=
    (rayClassLFunctionData χ).exists_feFactor_strip_bounds
      (rayClassLFunctionData_hasFunctionalEquation χ).norm_rootNumber σ₁ σ₂
  refine ⟨c₁, c₂, T₀, hc₁, hc₂, by linarith, fun σ hσm t ht ↦ ?_⟩
  obtain ⟨_, _, hlo, hhi⟩ := hbd σ hσm t ht
  rw [rayClassLFunctionData_degree] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Signed Leibniz functional equation for holomorphic derivatives** of a primitive ray class
L-function:
`∂_s^k L(s, χ) = ∑_{m=0}^k C(k, m) (-1)^{k - m} ∂_s^m W(s, χ) ∂_s^{k - m} L(1 - s, χ⁻¹)`. -/
theorem iteratedDeriv_heckeLFunctionC_eq_sum_feFactor (χ : PrimitiveRayClassCharacter K)
    {s : ℂ} (hp : (rayClassLFunctionData χ).polarOrder s = 0)
    (hγ : (rayClassLFunctionData χ).dual.gammaFactor (1 - s) ≠ 0) (k : ℕ) :
    iteratedDeriv k (heckeLFunctionC χ.character) s =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℂ) * ((-1 : ℂ) ^ (k - m)) *
        iteratedDeriv m (rayClassLFunctionData χ).feFactor s *
        iteratedDeriv (k - m) (heckeLFunctionC χ.character⁻¹) (1 - s) := by
  rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC χ,
    ← rayClassLFunctionData_dual_lFunction_eq_heckeLFunctionC_inv χ]
  exact AnalyticLFunctionData.iteratedDeriv_lFunction_eq_sum_feFactor
    (rayClassLFunctionData_hasMeromorphicContinuation χ)
    (rayClassLFunctionData_hasFunctionalEquation χ) hp hγ k

/-- Every iterated derivative of the functional-equation factor `(rayClassLFunctionData χ).feFactor`
has polynomial vertical-strip growth. -/
theorem hasVerticalStripGrowth_iteratedDeriv_feFactor_rayClass
    (χ : PrimitiveRayClassCharacter K) (m : ℕ) :
    TauCeti.HasVerticalStripGrowth (iteratedDeriv m (rayClassLFunctionData χ).feFactor) :=
  (rayClassLFunctionData χ).hasVerticalStripGrowth_iteratedDeriv_feFactor
    (rayClassLFunctionData_hasFunctionalEquation χ).norm_rootNumber m

private lemma analyticAt_heckeLFunctionC_of_ne_one {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (heckeLFunctionC χ) s := by
  let ψ := PrimitiveRayClassCharacter.of χ
  have hprim_an : AnalyticAt ℂ (heckeLFunctionC ψ.character) s := by
    rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC ψ]
    exact (rayClassLFunctionData_hasAtMostSimplePoleAtOne ψ).1 s hs
  have hprod_an : AnalyticAt ℂ
      (fun z ↦ heckeLFunctionC ψ.character z * ψ.character.eulerCorrection 𝔪 z) s :=
    hprim_an.mul ((ψ.character.differentiable_eulerCorrection 𝔪).analyticAt s)
  have hev : heckeLFunctionC χ =ᶠ[𝓝 s]
      fun z ↦ heckeLFunctionC ψ.character z * ψ.character.eulerCorrection 𝔪 z :=
    ((meromorphicNFOn_heckeLFunctionC χ (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hprod_an.meromorphicNFAt).mp (heckeLFunctionC_eventuallyEq_primitive χ s)
  exact hprod_an.congr hev.symm

private lemma heckeLFunctionC_eq_primitive_mul_euler_of_ne_one
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {s : ℂ} (hs : s ≠ 1) :
    heckeLFunctionC χ s =
      heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character s *
        (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 s := by
  let ψ := PrimitiveRayClassCharacter.of χ
  have hprim_an : AnalyticAt ℂ (heckeLFunctionC ψ.character) s := by
    rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC ψ]
    exact (rayClassLFunctionData_hasAtMostSimplePoleAtOne ψ).1 s hs
  have hprod_an : AnalyticAt ℂ
      (fun z ↦ heckeLFunctionC ψ.character z * ψ.character.eulerCorrection 𝔪 z) s :=
    hprim_an.mul ((ψ.character.differentiable_eulerCorrection 𝔪).analyticAt s)
  exact (((meromorphicNFOn_heckeLFunctionC χ
      (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hprod_an.meromorphicNFAt).mp (heckeLFunctionC_eventuallyEq_primitive χ s)).eq_of_nhds

private lemma rayClass_eulerCorrection_rightBounded {𝔪 : Modulus K}
    (χ : PrimitiveRayClassCharacter K) (σ₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖χ.character.eulerCorrection 𝔪 s‖ ≤ M := by
  obtain ⟨M, hM, hbd⟩ := norm_euler_prod_le 𝔪.support
    (fun 𝔭 ↦ χ.character.toMultiplicativeIdealWeight 𝔭.asIdeal)
    (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal)
    (fun 𝔭 _ ↦ by
      rw [← RayClassCharacter.val_toUnitaryIdealWeight]
      exact χ.character.toUnitaryIdealWeight.norm_le_one 𝔭.asIdeal)
    (fun 𝔭 _ ↦ Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := 𝔭.asIdeal)).not.mpr 𝔭.ne_bot))
    (σ₀ := σ₀)
  refine ⟨M, hM, fun s hs ↦ ?_⟩
  rw [RayClassCharacter.eulerCorrection_eq_prod_support]
  exact hbd s hs

private lemma differentiableOn_heckeLFunctionC_large_im {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (a : ℝ) :
    ∃ T_p : ℝ, 1 ≤ T_p ∧
      DifferentiableOn ℂ (heckeLFunctionC χ) {z : ℂ | a < z.re ∧ T_p < |z.im|} :=
  ⟨1, le_rfl, fun _ hz ↦
    (analyticAt_heckeLFunctionC_of_ne_one χ
      (ne_one_of_pos_abs_im (zero_lt_one.trans hz.2))).differentiableAt.differentiableWithinAt⟩

/-- Every ray class L-function `heckeLFunctionC χ` (primitive or imprimitive) has polynomial
vertical-strip growth on every compact vertical strip. -/
theorem hasVerticalStripGrowth_heckeLFunctionC {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    TauCeti.HasVerticalStripGrowth (heckeLFunctionC χ) := by
  let ψ := PrimitiveRayClassCharacter.of χ
  have hprim_vsg : TauCeti.HasVerticalStripGrowth (heckeLFunctionC ψ.character) := by
    rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC ψ]
    exact (rayClassLFunctionData_hasAtMostSimplePoleAtOne ψ).hasVerticalStripGrowth_lFunction
      (rayClassLFunctionData_hasAverageCoefficientGrowth ψ)
      (rayClassLFunctionData_hasDirichletAgreement ψ)
      (rayClassLFunctionData_hasMeromorphicContinuation ψ)
      (rayClassLFunctionData_hasFunctionalEquation ψ)
      (rayClassLFunctionData_isFiniteOrder ψ)
  refine hasVerticalStripGrowth_congr_large_im
    (hasVerticalStripGrowth_mul_rightBounded hprim_vsg (rayClass_eulerCorrection_rightBounded ψ))
    ⟨0, fun s hs ↦ heckeLFunctionC_eq_primitive_mul_euler_of_ne_one χ
      (ne_one_of_pos_abs_im hs)⟩

/-- The Lindelöf growth exponent `lindelofMu (heckeLFunctionC χ)` is convex on all of `ℝ` for every
ray class character `χ : RayClassCharacter 𝔪`. -/
theorem convexOn_lindelofMu_heckeLFunctionC {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    ConvexOn ℝ Set.univ (lindelofMu (heckeLFunctionC χ)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let σ₀ : ℝ := min x y - 1
  exact (convexOn_lindelofMu (differentiableOn_heckeLFunctionC_large_im χ σ₀)
    (strip_poly_of_vsg (hasVerticalStripGrowth_heckeLFunctionC χ) σ₀)).2
    (show σ₀ < x by dsimp [σ₀]; linarith [min_le_left x y])
    (show σ₀ < y by dsimp [σ₀]; linarith [min_le_right x y]) ha hb hab

/-- The Lindelöf growth exponent `lindelofMu (heckeLFunctionC χ)` is continuous on all of `ℝ` for
every ray class character `χ : RayClassCharacter 𝔪`. -/
theorem continuous_lindelofMu_heckeLFunctionC {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    Continuous (lindelofMu (heckeLFunctionC χ)) :=
  continuousOn_univ.mp ((convexOn_lindelofMu_heckeLFunctionC χ).continuousOn isOpen_univ)

/-- On `1 ≤ σ`, `lindelofMu (heckeLFunctionC χ) σ = 0` for every ray class character `χ`. -/
theorem lindelofMu_heckeLFunctionC_eq_zero_of_one_le {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (σ : ℝ) (hσ : 1 ≤ σ) : lindelofMu (heckeLFunctionC χ) σ = 0 :=
  lindelofMu_eq_zero_of_LSeries_ge (continuous_lindelofMu_heckeLFunctionC χ).continuousOn
    zero_lt_one (abscissaOfAbsConv_normCoeff_unitary_le_one χ.toUnitaryIdealWeight)
    (fun _ hs ↦ heckeLFunctionC_eq_LSeries χ hs) σ hσ

/-- Left-half-plane Lindelöf exponent bound for every ray class character `χ` (primitive or
imprimitive): `lindelofMu (heckeLFunctionC χ) σ ≤ [K : ℚ] * (1 / 2 - σ)` for all `σ ≤ 0`. -/
theorem lindelofMu_heckeLFunctionC_le_of_nonpos {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (σ : ℝ) (hσ : σ ≤ 0) :
    lindelofMu (heckeLFunctionC χ) σ ≤ (Module.finrank ℚ K : ℝ) * (1 / 2 - σ) := by
  let ψ := PrimitiveRayClassCharacter.of χ
  have hcongr : lindelofMu (heckeLFunctionC χ) σ =
      lindelofMu (fun s ↦ heckeLFunctionC ψ.character s * ψ.character.eulerCorrection 𝔪 s) σ :=
    lindelofMu_congr ⟨1, le_rfl, fun t ht ↦
      heckeLFunctionC_eq_primitive_mul_euler_of_ne_one χ
        (ne_one_of_pos_abs_im (by simpa using zero_lt_one.trans_le ht))⟩
  obtain ⟨M, hM, hMbd⟩ := rayClass_eulerCorrection_rightBounded (𝔪 := 𝔪) ψ σ
  have hle : lindelofMu (heckeLFunctionC χ) σ ≤ lindelofMu (heckeLFunctionC ψ.character) σ := by
    rw [hcongr]
    exact lindelofMu_mul_rightBounded_le (hasVerticalStripGrowth_heckeLFunctionC ψ.character)
      ⟨M, hM, fun t ↦ hMbd _ (by simp)⟩
  refine hle.trans ?_
  rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC ψ, ← rayClassLFunctionData_degree ψ]
  exact AnalyticLFunctionData.lindelofMu_lFunction_le_of_nonpos
    (rayClassLFunctionData_hasAverageCoefficientGrowth ψ)
    (rayClassLFunctionData_hasDirichletAgreement ψ)
    (rayClassLFunctionData_hasMeromorphicContinuation ψ)
    (rayClassLFunctionData_hasFunctionalEquation ψ)
    (rayClassLFunctionData_isFiniteOrder ψ)
    (rayClassLFunctionData_hasAtMostSimplePoleAtOne ψ) σ hσ

/-- **Critical-strip Lindelöf convexity bound** for every ray class character `χ` (primitive or
imprimitive): `lindelofMu (heckeLFunctionC χ) σ ≤ [K : ℚ] * ((1 - σ) / 2)` for `σ ∈ [0, 1]`. -/
theorem lindelofMu_heckeLFunctionC_le_of_mem_Icc {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu (heckeLFunctionC χ) σ ≤ (Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) := by
  have hconv := (convexOn_lindelofMu_heckeLFunctionC χ).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hconv
  have h0 := lindelofMu_heckeLFunctionC_le_of_nonpos χ 0 le_rfl
  have h1 := lindelofMu_heckeLFunctionC_eq_zero_of_one_le χ 1 le_rfl
  rw [h1, mul_zero, add_zero] at hconv
  calc lindelofMu (heckeLFunctionC χ) σ
      ≤ (1 - σ) * lindelofMu (heckeLFunctionC χ) 0 := hconv
    _ ≤ (1 - σ) * ((Module.finrank ℚ K : ℝ) * (1 / 2 - 0)) :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hσ.2)
    _ = (Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) := by ring

/-- **Uniform critical-strip convexity bound** for every ray class character `χ` (primitive or
imprimitive). -/
theorem exists_uniform_convexity_bound_heckeLFunctionC {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖heckeLFunctionC χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_strip_bound_lindelofMu
    (differentiableOn_heckeLFunctionC_large_im χ (-1))
    (strip_poly_of_vsg (hasVerticalStripGrowth_heckeLFunctionC χ) (-1))
    (by norm_num : (-1 : ℝ) < 0) (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [lindelofMu_heckeLFunctionC_le_of_mem_Icc χ σ hσm]))
    hC.le

/-- **Uniform convexity bound on `[1 / 2, 1]`** for every ray class character `χ`. -/
theorem exists_uniform_convexity_bound_heckeLFunctionC_half_one {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖heckeLFunctionC χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_convexity_bound_heckeLFunctionC χ hε
  exact ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ hbd σ ⟨by linarith [hσm.1], hσm.2⟩ t ht⟩

/-- **Critical-line convexity bound** for every ray class character `χ`. -/
theorem exists_critical_line_convexity_bound_heckeLFunctionC {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖heckeLFunctionC χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) / 4 + ε) :=
  critical_line_of_uniform_convexity_bound (exists_uniform_convexity_bound_heckeLFunctionC χ hε)

/-- **One-line convexity bound** for every ray class character `χ`. -/
theorem exists_one_line_convexity_bound_heckeLFunctionC {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖heckeLFunctionC χ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_convexity_bound_heckeLFunctionC χ hε
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  simpa using hbd 1 (by constructor <;> norm_num) t ht

/-- Every iterated derivative of `heckeLFunctionC χ` has polynomial vertical-strip growth. -/
theorem hasVerticalStripGrowth_iteratedDeriv_heckeLFunctionC {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (k : ℕ) :
    TauCeti.HasVerticalStripGrowth (iteratedDeriv k (heckeLFunctionC χ)) :=
  hasVerticalStripGrowth_iteratedDeriv (hasVerticalStripGrowth_heckeLFunctionC χ)
    (fun a _ _ ↦ by
      obtain ⟨T_p, hTp, hd⟩ := differentiableOn_heckeLFunctionC_large_im χ a
      exact ⟨T_p, by linarith, hd.mono fun _ hz ↦ ⟨hz.1, hz.2.2⟩⟩) k

/-- **Uniform critical-strip convexity bound for holomorphic derivatives** of every ray class
L-function `heckeLFunctionC χ` (primitive or imprimitive). -/
theorem exists_uniform_convexity_bound_iteratedDeriv_heckeLFunctionC {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k (heckeLFunctionC χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_strip_bound_iteratedDeriv_lindelofMu
    (differentiableOn_heckeLFunctionC_large_im χ (-1))
    (strip_poly_of_vsg (hasVerticalStripGrowth_heckeLFunctionC χ) (-1))
    k (by norm_num : (-1 : ℝ) < 0) (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [lindelofMu_heckeLFunctionC_le_of_mem_Icc χ σ hσm]))
    hC.le

end RayClass

end HeckeAnalytic

/-! ### Section 4: Algebraic Grössencharaktere (`Grossencharacter.lFunctionC`) -/

namespace TauCeti.LFunctions.Grossencharacter

section GrossencharacterConvexity

open HeckeAnalytic

variable {K : Type*} [Field K] [NumberField K]

/-- For every `χ : Grossencharacter K 𝔪`, its unitary ideal weight is the restriction away from
`𝔪.support` of the canonical unitary Hecke weight of `χ.toHeckeCharacter.unitaryPart`. -/
theorem unitaryWeight_eq_restrictAway_unitaryHeckeWeight
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) :
    χ.unitaryWeight = (unitaryHeckeWeight χ.toHeckeCharacter.unitaryPart
        (HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter)).restrictAway
      𝔪.support 𝔪.support.finite_toSet := by
  set ψ := χ.toHeckeCharacter.unitaryPart
  have hψ : ψ.shift = 0 := HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply]
  by_cases hv : v.asIdeal ∣ 𝔪.finitePart
  · have hmem : v ∈ (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := (𝔪.mem_support_iff v).mpr hv
    have hnot : ¬ Ideal.IsPrimeTo v.asIdeal (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := by
      rw [Ideal.isPrimeTo_asIdeal_iff]; exact not_not.mpr hmem
    simp [hnot, χ.unitaryWeight_apply_of_dvd hv]
  · have hnotmem : v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := by
      simpa [𝔪.mem_support_iff v] using hv
    have hprime : Ideal.IsPrimeTo v.asIdeal (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) :=
      Ideal.isPrimeTo_asIdeal_iff.mpr hnotmem
    simp only [hprime, ite_true, val_unitaryHeckeWeight]
    have hcond : ¬ v.asIdeal ∣ ψ.finiteConductor := by
      rw [HeckeCharacter.dvd_finiteConductor_iff, not_not,
        HeckeCharacter.conductorExponent_eq_zero_iff]
      intro u hu
      have hexp0 : 𝔪.exponent v = 0 := by
        by_contra hne
        exact hv ((𝔪.mem_support_iff v).mp ((𝔪.mem_support_iff_exponent_ne_zero v).mpr hne))
      have hmem : IdeleGroup.ofAdicCompletion (𝓞 K) K v u ∈ ideleCongruenceSubgroup 𝔪 := by
        rw [ofAdicCompletion_mem_ideleCongruenceSubgroup_iff, hexp0]; exact hu
      have hχ1 : χ.toHeckeCharacter.finiteComponent v u = 1 := by
        rw [HeckeCharacter.finiteComponent_apply]
        exact χ.eq_one_of_mem _ hmem fun w ↦ w.ideleInfiniteCoord_ofAdicCompletion v u
      have hnp1 : (HeckeCharacter.normPow K (χ.toHeckeCharacter.shift : ℂ)).finiteComponent v u =
          1 := by
        have hnp_exp : (HeckeCharacter.normPow K
            (χ.toHeckeCharacter.shift : ℂ)).conductorExponent v = 0 :=
          (HeckeCharacter.finiteConductor_eq_top_iff _).mp (finiteConductor_normPow _) v
        exact (HeckeCharacter.conductorExponent_eq_zero_iff _ v).mp hnp_exp u hu
      have hmul := congrArg (fun ξ : HeckeCharacter K ↦ ξ.finiteComponent v u)
        (HeckeCharacter.unitaryPart_mul_normPow_shift χ.toHeckeCharacter)
      rw [HeckeCharacter.finiteComponent_mul, mul_apply, hnp1, mul_one, hχ1] at hmul
      exact hmul
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [χ.unitaryWeight_apply v hv u hu', heckeMultiplicativeWeight_apply_prime ψ hcond u hu']

/-- **Global meromorphic Euler-factor factorization for `Grossencharacter.lFunctionC`**: away from
the possible simple pole at `1 + χ.idealShift - I * heckeAvgImShift χ.toHeckeCharacter.unitaryPart`,
`χ.lFunctionC s` equals the shifted `unitaryHeckeLFunction` of `χ.toHeckeCharacter.unitaryPart`
times a finite Euler correction over `𝔪.support`. -/
theorem lFunctionC_eq_unitaryHeckeLFunction_mul_euler
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) {s : ℂ}
    (hs : s ≠ 1 + (χ.idealShift : ℂ) -
      Complex.I * (heckeAvgImShift χ.toHeckeCharacter.unitaryPart : ℂ)) :
    χ.lFunctionC s =
      unitaryHeckeLFunction χ.toHeckeCharacter.unitaryPart
          (HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter) (s - (χ.idealShift : ℂ)) *
        ∏ 𝔭 ∈ 𝔪.support, (1 - (unitaryHeckeWeight χ.toHeckeCharacter.unitaryPart
            (HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter)).val 𝔭.asIdeal *
          (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - s)) := by
  set ψ := χ.toHeckeCharacter.unitaryPart
  have hψ : ψ.shift = 0 := HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter
  let E : ℂ → ℂ := fun z ↦ ∏ 𝔭 ∈ 𝔪.support,
    (1 - (unitaryHeckeWeight ψ hψ).val 𝔭.asIdeal *
      (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - z))
  have hE_diff : Differentiable ℂ E := Differentiable.fun_finsetProd fun 𝔭 _ ↦ by
    have hne : (Ideal.absNorm 𝔭.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((Ideal.absNorm_eq_zero_iff (I := 𝔭.asIdeal)).not.mpr 𝔭.ne_bot)
    exact (differentiable_const _).sub ((differentiable_const _).mul
      ((differentiable_const _).sub differentiable_id |>.const_cpow (Or.inl hne)))
  let g : ℂ → ℂ := fun z ↦ unitaryHeckeLFunction ψ hψ (z - (χ.idealShift : ℂ)) * E z
  have hg_mero : Meromorphic g := fun z ↦
    ((meromorphic_unitaryHeckeLFunction ψ hψ (z - (χ.idealShift : ℂ))).comp_analyticAt
      (g := fun w : ℂ ↦ w - (χ.idealShift : ℂ))
      (analyticAt_id.sub analyticAt_const)).mul (hE_diff.analyticAt z).meromorphicAt
  have hEq : χ.lFunctionC = toMeromorphicNFOn g Set.univ := by
    rw [Grossencharacter.lFunctionC_def]
    refine meromorphicContinuation_eq (meromorphicNFOn_toMeromorphicNFOn g Set.univ) fun z hz ↦ ?_
    have hz_lt : 1 + χ.idealShift < z.re := hz
    have hz' : 1 < (z - (χ.idealShift : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    have hz_ne : z - (χ.idealShift : ℂ) ≠ 1 - Complex.I * (heckeAvgImShift ψ : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
      linarith [hz_lt]
    have hg_an : AnalyticAt ℂ g z :=
      ((analyticAt_unitaryHeckeLFunction ψ hψ hz_ne).comp_of_eq
        (analyticAt_id.sub analyticAt_const) rfl).mul (hE_diff.analyticAt z)
    rw [TauCeti.toMeromorphicNFOn_apply_of_analyticAt hg_mero hg_an]
    dsimp only [g, E]
    rw [unitaryHeckeLFunction_eq_LSeries ψ hψ hz',
      χ.unitaryWeight_eq_restrictAway_unitaryHeckeWeight,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_restrictAway]
    have hsum := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight ψ hψ) hz'
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
    rw [(unitaryHeckeWeight ψ hψ).val.LSeries_restrictAway 𝔪.support hsum]
    refine congrArg _ (Finset.prod_congr rfl fun 𝔭 _ ↦ ?_)
    rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_sub]
  have hs' : s - (χ.idealShift : ℂ) ≠ 1 - Complex.I * (heckeAvgImShift ψ : ℂ) :=
    fun h ↦ hs (by linear_combination h)
  have hg_an : AnalyticAt ℂ g s :=
    ((analyticAt_unitaryHeckeLFunction ψ hψ hs').comp_of_eq
      (analyticAt_id.sub analyticAt_const) rfl).mul (hE_diff.analyticAt s)
  rw [hEq, TauCeti.toMeromorphicNFOn_apply_of_analyticAt hg_mero hg_an]

private lemma grossencharacter_euler_rightBounded {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪)
    (σ₀ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      ‖∏ 𝔭 ∈ 𝔪.support, (1 - (unitaryHeckeWeight χ.toHeckeCharacter.unitaryPart
          (HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter)).val 𝔭.asIdeal *
        (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - s))‖ ≤ M := by
  obtain ⟨M, hM, hbd⟩ := norm_euler_prod_le 𝔪.support
    (fun 𝔭 ↦ (unitaryHeckeWeight χ.toHeckeCharacter.unitaryPart
        (HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter)).val 𝔭.asIdeal)
    (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal)
    (fun 𝔭 _ ↦ (unitaryHeckeWeight _ _).norm_le_one 𝔭.asIdeal)
    (fun 𝔭 _ ↦ Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := 𝔭.asIdeal)).not.mpr 𝔭.ne_bot))
    (σ₀ := σ₀ - χ.idealShift)
  refine ⟨M, hM, fun s hs ↦ ?_⟩
  have h := hbd (s - (χ.idealShift : ℂ)) (by simp; linarith)
  simpa only [neg_sub] using h

private lemma differentiableOn_grossencharacter_large_im {𝔪 : Modulus K}
    (χ : Grossencharacter K 𝔪) (a : ℝ) :
    ∃ T_p : ℝ, 1 ≤ T_p ∧
      DifferentiableOn ℂ χ.lFunctionC {z : ℂ | a < z.re ∧ T_p < |z.im|} := by
  set ψ := χ.toHeckeCharacter.unitaryPart
  have hψ : ψ.shift = 0 := HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter
  let E : ℂ → ℂ := fun w ↦ ∏ 𝔭 ∈ 𝔪.support,
    (1 - (unitaryHeckeWeight ψ hψ).val 𝔭.asIdeal *
      (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - w))
  have hE_diff : Differentiable ℂ E := Differentiable.fun_finsetProd fun 𝔭 _ ↦ by
    have hne : (Ideal.absNorm 𝔭.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((Ideal.absNorm_eq_zero_iff (I := 𝔭.asIdeal)).not.mpr 𝔭.ne_bot)
    exact (differentiable_const _).sub ((differentiable_const _).mul
      ((differentiable_const _).sub differentiable_id |>.const_cpow (Or.inl hne)))
  refine ⟨|heckeAvgImShift ψ| + 1, by linarith [abs_nonneg (heckeAvgImShift ψ)], fun z hz ↦ ?_⟩
  have hzne : z ≠ 1 + (χ.idealShift : ℂ) - Complex.I * (heckeAvgImShift ψ : ℂ) := by
    intro hEq
    have him := congrArg Complex.im hEq
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero,
      Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add, zero_sub] at him
    have habs : |z.im| = |heckeAvgImShift ψ| := by rw [him, abs_neg]
    linarith [hz.2]
  have hopen : IsOpen {w : ℂ | w ≠ 1 + (χ.idealShift : ℂ) - Complex.I * (heckeAvgImShift ψ : ℂ)} :=
    isOpen_ne
  have hev : χ.lFunctionC =ᶠ[𝓝 z]
      fun w ↦ unitaryHeckeLFunction ψ hψ (w - (χ.idealShift : ℂ)) * E w := by
    filter_upwards [hopen.mem_nhds hzne] with w hw
    exact χ.lFunctionC_eq_unitaryHeckeLFunction_mul_euler hw
  have hz_ne_shift : z - (χ.idealShift : ℂ) ≠ 1 - Complex.I * (heckeAvgImShift ψ : ℂ) :=
    fun h ↦ hzne (by linear_combination h)
  have hprod_an : AnalyticAt ℂ
      (fun w ↦ unitaryHeckeLFunction ψ hψ (w - (χ.idealShift : ℂ)) * E w) z :=
    ((analyticAt_unitaryHeckeLFunction ψ hψ hz_ne_shift).comp_of_eq
      (analyticAt_id.sub analyticAt_const) rfl).mul (hE_diff.analyticAt z)
  exact (hprod_an.congr hev.symm).differentiableAt.differentiableWithinAt

/-- Every algebraic Grössencharacter L-function `χ.lFunctionC` has polynomial vertical-strip growth
on every compact vertical strip. -/
theorem hasVerticalStripGrowth_lFunctionC
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) :
    TauCeti.HasVerticalStripGrowth χ.lFunctionC := by
  set ψ := χ.toHeckeCharacter.unitaryPart
  have hψ : ψ.shift = 0 := HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter
  have hshift_vsg : TauCeti.HasVerticalStripGrowth
      (fun s : ℂ ↦ unitaryHeckeLFunction ψ hψ (s - (χ.idealShift : ℂ))) := by
    rw [TauCeti.hasVerticalStripGrowth_iff]; intro a b hab
    obtain ⟨C, hC, A, hA, T₀, hT₀, hbd⟩ :=
      (hasVerticalStripGrowth_unitaryHeckeLFunction ψ hψ).exists_bound
        (a := a - χ.idealShift) (b := b - χ.idealShift) (by linarith)
    refine ⟨C, hC, A, hA, T₀, hT₀, fun s hs ht ↦ ?_⟩
    have him : (s - (χ.idealShift : ℂ)).im = s.im := by simp
    have hstep := hbd (s - (χ.idealShift : ℂ)) (by simp [hs.1, hs.2]) (by rwa [him])
    rwa [him] at hstep
  refine hasVerticalStripGrowth_congr_large_im
    (hasVerticalStripGrowth_mul_rightBounded hshift_vsg (grossencharacter_euler_rightBounded χ))
    ⟨|heckeAvgImShift ψ|, fun s hs ↦ χ.lFunctionC_eq_unitaryHeckeLFunction_mul_euler fun hEq ↦ by
      have him := congrArg Complex.im hEq
      simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero,
        Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, Complex.ofReal_re, one_mul,
        zero_add, zero_sub] at him
      have habs : |s.im| = |heckeAvgImShift ψ| := by rw [him, abs_neg]
      linarith⟩

/-- **Critical-strip Lindelöf convexity bound** for every unitary algebraic Grössencharacter
(`χ.idealShift = 0`): `lindelofMu χ.lFunctionC σ ≤ [K : ℚ] * ((1 - σ) / 2)` on `σ ∈ [0, 1]`. -/
theorem lindelofMu_lFunctionC_le_of_mem_Icc
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) (hχ : χ.idealShift = 0)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu χ.lFunctionC σ ≤ (Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) := by
  set ψ := χ.toHeckeCharacter.unitaryPart
  have hψ : ψ.shift = 0 := HeckeCharacter.shift_unitaryPart χ.toHeckeCharacter
  have hcongr : lindelofMu χ.lFunctionC σ =
      lindelofMu (fun s ↦ unitaryHeckeLFunction ψ hψ s *
        ∏ 𝔭 ∈ 𝔪.support, (1 - (unitaryHeckeWeight ψ hψ).val 𝔭.asIdeal *
          (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - s))) σ :=
    lindelofMu_congr ⟨|heckeAvgImShift ψ| + 1, by linarith [abs_nonneg (heckeAvgImShift ψ)],
      fun t ht ↦ by
        have h := χ.lFunctionC_eq_unitaryHeckeLFunction_mul_euler
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) fun hEq ↦ by
            have him := congrArg Complex.im hEq
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
              Complex.I_im, Complex.ofReal_re, mul_one, zero_add, Complex.sub_im, Complex.one_im,
              add_zero, one_mul, zero_sub] at him
            have habs : |t| = |heckeAvgImShift ψ| := by rw [him, abs_neg]
            linarith
        simpa [hχ] using h⟩
  obtain ⟨M, hM, hMbd⟩ := grossencharacter_euler_rightBounded χ σ
  rw [hcongr]
  exact (lindelofMu_mul_rightBounded_le (hasVerticalStripGrowth_unitaryHeckeLFunction ψ hψ)
      ⟨M, hM, fun t ↦ hMbd _ (by simp)⟩).trans
    (lindelofMu_unitaryHeckeLFunction_le_of_mem_Icc ψ hψ σ hσ)

/-- **Uniform critical-strip convexity bound** for every unitary algebraic Grössencharacter
(`χ.idealShift = 0`). -/
theorem exists_uniform_convexity_bound_lFunctionC
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) (hχ : χ.idealShift = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖χ.lFunctionC ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_strip_bound_lindelofMu
    (differentiableOn_grossencharacter_large_im χ (-1))
    (strip_poly_of_vsg χ.hasVerticalStripGrowth_lFunctionC (-1))
    (by norm_num : (-1 : ℝ) < 0) (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [χ.lindelofMu_lFunctionC_le_of_mem_Icc hχ σ hσm]))
    hC.le

/-- **Critical-line convexity bound** for every unitary algebraic Grössencharacter
(`χ.idealShift = 0`). -/
theorem exists_critical_line_convexity_bound_lFunctionC
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) (hχ : χ.idealShift = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖χ.lFunctionC ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) / 4 + ε) :=
  critical_line_of_uniform_convexity_bound (χ.exists_uniform_convexity_bound_lFunctionC hχ hε)

/-- **One-line convexity bound** for every unitary algebraic Grössencharacter (`χ.idealShift = 0`).
-/
theorem exists_one_line_convexity_bound_lFunctionC
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) (hχ : χ.idealShift = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖χ.lFunctionC ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := χ.exists_uniform_convexity_bound_lFunctionC hχ hε
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  simpa using hbd 1 (by constructor <;> norm_num) t ht

/-- **Uniform critical-strip convexity bound for holomorphic derivatives** of every unitary
algebraic Grössencharacter (`χ.idealShift = 0`). -/
theorem exists_uniform_convexity_bound_iteratedDeriv_lFunctionC
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) (hχ : χ.idealShift = 0)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k χ.lFunctionC ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_strip_bound_iteratedDeriv_lindelofMu
    (differentiableOn_grossencharacter_large_im χ (-1))
    (strip_poly_of_vsg χ.hasVerticalStripGrowth_lFunctionC (-1))
    k (by norm_num : (-1 : ℝ) < 0) (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [χ.lindelofMu_lFunctionC_le_of_mem_Icc hχ σ hσm]))
    hC.le

end GrossencharacterConvexity

end TauCeti.LFunctions.Grossencharacter

namespace HeckeAnalytic

/-! ### Section 5: Dedekind zeta, Riemann zeta, Dirichlet L-functions, and non-vacuity witnesses -/

section Specializations

variable {K : Type*} [Field K] [NumberField K]

/-- `dedekindZetaC K` has polynomial vertical-strip growth on every compact vertical strip. -/
theorem hasVerticalStripGrowth_dedekindZetaC :
    TauCeti.HasVerticalStripGrowth (dedekindZetaC K) := by
  rw [← unitaryHeckeLFunction_one_eq_dedekindZetaC]
  exact hasVerticalStripGrowth_unitaryHeckeLFunction (1 : HeckeCharacter K) HeckeCharacter.shift_one

/-- Critical-strip Lindelöf convexity bound for `dedekindZetaC K`. -/
theorem lindelofMu_dedekindZetaC_le_of_mem_Icc (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu (dedekindZetaC K) σ ≤ (Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) := by
  rw [← unitaryHeckeLFunction_one_eq_dedekindZetaC]
  exact lindelofMu_unitaryHeckeLFunction_le_of_mem_Icc
    (1 : HeckeCharacter K) HeckeCharacter.shift_one σ hσ

/-- Uniform critical-strip convexity bound for `dedekindZetaC K`. -/
theorem exists_uniform_convexity_bound_dedekindZetaC {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖dedekindZetaC K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  rw [← unitaryHeckeLFunction_one_eq_dedekindZetaC]
  exact exists_uniform_convexity_bound_unitaryHeckeLFunction
    (1 : HeckeCharacter K) HeckeCharacter.shift_one hε

/-- Critical-line convexity bound for `dedekindZetaC K`. -/
theorem exists_critical_line_convexity_bound_dedekindZetaC {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖dedekindZetaC K ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) / 4 + ε) := by
  rw [← unitaryHeckeLFunction_one_eq_dedekindZetaC]
  exact exists_critical_line_convexity_bound_unitaryHeckeLFunction
    (1 : HeckeCharacter K) HeckeCharacter.shift_one hε

/-- One-line convexity bound for `dedekindZetaC K`. -/
theorem exists_one_line_convexity_bound_dedekindZetaC {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖dedekindZetaC K ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  rw [← unitaryHeckeLFunction_one_eq_dedekindZetaC]
  exact exists_one_line_convexity_bound_unitaryHeckeLFunction
    (1 : HeckeCharacter K) HeckeCharacter.shift_one hε

/-- Uniform critical-strip convexity bound for all holomorphic derivatives of `dedekindZetaC K`. -/
theorem exists_uniform_convexity_bound_iteratedDeriv_dedekindZetaC (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k (dedekindZetaC K) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((Module.finrank ℚ K : ℝ) * ((1 - σ) / 2) + ε) := by
  rw [← unitaryHeckeLFunction_one_eq_dedekindZetaC]
  exact exists_uniform_convexity_bound_iteratedDeriv_unitaryHeckeLFunction
    (1 : HeckeCharacter K) HeckeCharacter.shift_one k hε

/-- Critical-strip Lindelöf convexity bound for `riemannZeta`:
`lindelofMu riemannZeta σ ≤ (1 - σ) / 2` for `σ ∈ [0, 1]`. -/
theorem lindelofMu_riemannZeta_le_of_mem_Icc (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu riemannZeta σ ≤ (1 - σ) / 2 := by
  have hcongr : lindelofMu riemannZeta σ = lindelofMu (lFunction riemannZetaData) σ :=
    lindelofMu_congr ⟨1, le_rfl, fun t ht ↦
      (PaperLib.LSeries.riemannZetaData_lFunction_eq_of_ne_one
        (ne_one_of_pos_abs_im (by simpa using zero_lt_one.trans_le ht))).symm⟩
  rw [hcongr]
  simpa only [riemannZetaData_degree, Nat.cast_one, one_mul] using
    AnalyticLFunctionData.lindelofMu_lFunction_le_of_mem_Icc
      riemannZetaData_hasAverageCoefficientGrowth riemannZetaData_hasDirichletAgreement
      riemannZetaData_hasMeromorphicContinuation riemannZetaData_hasFunctionalEquation
      riemannZetaData_isFiniteOrder riemannZetaData_hasAtMostSimplePoleAtOne σ hσ

/-- Uniform critical-strip convexity bound for `riemannZeta`:
`‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ ((1 - σ) / 2 + ε)` on `σ ∈ [0, 1]`. -/
theorem exists_uniform_convexity_bound_riemannZeta {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ((1 - σ) / 2 + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := AnalyticLFunctionData.exists_uniform_convexity_bound_lFunction
    riemannZetaData_hasAverageCoefficientGrowth riemannZetaData_hasDirichletAgreement
    riemannZetaData_hasMeromorphicContinuation riemannZetaData_hasFunctionalEquation
    riemannZetaData_isFiniteOrder riemannZetaData_hasAtMostSimplePoleAtOne hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ ?_⟩
  rw [← PaperLib.LSeries.riemannZetaData_lFunction_eq_of_ne_one
    (ne_one_of_pos_abs_im (by simpa using zero_lt_one.trans_le (hT₀.trans ht)))]
  simpa only [riemannZetaData_degree, Nat.cast_one, one_mul] using hbd σ hσm t ht

/-- Critical-line convexity bound for `riemannZeta`:
`‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / 4 + ε)`. -/
theorem exists_critical_line_convexity_bound_riemannZeta {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ((1 / 4 : ℝ) + ε) := by
  simpa only [one_mul, one_div] using critical_line_of_uniform_convexity_bound (d := 1)
    (by simpa only [one_mul] using exists_uniform_convexity_bound_riemannZeta hε)

/-- One-line convexity bound for `riemannZeta`:
`‖riemannZeta (1 + t * I)‖ ≤ C * |t| ^ ε`. -/
theorem exists_one_line_convexity_bound_riemannZeta {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖riemannZeta ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_convexity_bound_riemannZeta hε
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  simpa using hbd 1 (by constructor <;> norm_num) t ht

/-- Uniform critical-strip convexity bound for all holomorphic derivatives of `riemannZeta`. -/
theorem exists_uniform_convexity_bound_iteratedDeriv_riemannZeta (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((1 - σ) / 2 + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ :=
    AnalyticLFunctionData.exists_uniform_convexity_bound_iteratedDeriv_lFunction
      riemannZetaData_hasAverageCoefficientGrowth riemannZetaData_hasDirichletAgreement
      riemannZetaData_hasMeromorphicContinuation riemannZetaData_hasFunctionalEquation
      riemannZetaData_isFiniteOrder riemannZetaData_hasAtMostSimplePoleAtOne k hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ ?_⟩
  have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 :=
    ne_one_of_pos_abs_im (by simpa using zero_lt_one.trans_le (hT₀.trans ht))
  have hev : riemannZeta =ᶠ[𝓝 ((σ : ℂ) + (t : ℂ) * Complex.I)] lFunction riemannZetaData := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    exact (PaperLib.LSeries.riemannZetaData_lFunction_eq_of_ne_one hz).symm
  rw [hev.iteratedDeriv_eq k]
  simpa only [riemannZetaData_degree, Nat.cast_one, one_mul] using hbd σ hσm t ht

private lemma dirichlet_euler_rightBounded {M N : ℕ} (χ : DirichletCharacter ℂ M)
    (σ₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      ‖∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))‖ ≤ C :=
  norm_euler_prod_le N.primeFactors (fun p ↦ χ p) (fun p ↦ p)
    (fun p _ ↦ DirichletCharacter.norm_le_one χ p)
    (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).one_lt.le) (σ₀ := σ₀)

private lemma lindelofMu_dirichlet_primitive_le_of_mem_Icc {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu χ.LFunction σ ≤ (1 - σ) / 2 := by
  by_cases hq : q = 1
  · subst hq
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact lindelofMu_riemannZeta_le_of_mem_Icc σ hσ
  · have hq2 : 2 ≤ q := by have := NeZero.pos q; omega
    have heq : χ.LFunction = heckeLFunctionC χ.toPrimitiveRayClassRat.character :=
      funext fun s ↦ (DirichletCharacter.heckeLFunctionC_toPrimitiveRayClassRat hq2 hprim s).symm
    rw [heq]
    simpa only [Module.finrank_self, Nat.cast_one, one_mul] using
      lindelofMu_heckeLFunctionC_le_of_mem_Icc χ.toPrimitiveRayClassRat.character σ hσ

private lemma differentiableOn_dirichletLFunction_large_im {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℝ) :
    ∃ T_p : ℝ, 1 ≤ T_p ∧
      DifferentiableOn ℂ χ.LFunction {z : ℂ | a < z.re ∧ T_p < |z.im|} :=
  ⟨1, le_rfl, fun z hz ↦
    (DirichletCharacter.differentiableAt_LFunction χ z
      (Or.inl (ne_one_of_pos_abs_im (zero_lt_one.trans hz.2)))).differentiableWithinAt⟩

/-- **Critical-strip Lindelöf convexity bound** for every Dirichlet L-function `χ.LFunction`
(primitive or imprimitive, even or odd): `lindelofMu χ.LFunction σ ≤ (1 - σ) / 2` on `[0, 1]`. -/
theorem lindelofMu_dirichletLFunction_le_of_mem_Icc {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    lindelofMu χ.LFunction σ ≤ (1 - σ) / 2 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcongr : lindelofMu χ.LFunction σ =
      lindelofMu (fun s ↦ χ.primitiveCharacter.LFunction s *
        ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) σ :=
    lindelofMu_congr ⟨1, le_rfl, fun t ht ↦ by
      have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 :=
        ne_one_of_pos_abs_im (by simpa using zero_lt_one.trans_le ht)
      simpa only [DirichletCharacter.changeLevel_primitiveCharacter] using
        DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
          (Or.inr hs1)⟩
  obtain ⟨M, hM, hMbd⟩ := dirichlet_euler_rightBounded (N := N) χ.primitiveCharacter σ
  rw [hcongr]
  exact (lindelofMu_mul_rightBounded_le
      (DirichletCharacter.hasVerticalStripGrowth_LFunction χ.primitiveCharacter)
      ⟨M, hM, fun t ↦ hMbd _ (by simp)⟩).trans
    (lindelofMu_dirichlet_primitive_le_of_mem_Icc χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive σ hσ)

/-- **Uniform critical-strip convexity bound** for every Dirichlet L-function `χ.LFunction`
(primitive or imprimitive). -/
theorem exists_uniform_convexity_bound_dirichletLFunction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ((1 - σ) / 2 + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_strip_bound_lindelofMu
    (differentiableOn_dirichletLFunction_large_im χ (-1))
    (strip_poly_of_vsg (DirichletCharacter.hasVerticalStripGrowth_LFunction χ) (-1))
    (by norm_num : (-1 : ℝ) < 0) (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [lindelofMu_dirichletLFunction_le_of_mem_Icc χ σ hσm]))
    hC.le

/-- **Critical-line convexity bound** for every Dirichlet L-function `χ.LFunction`:
`‖χ.LFunction (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / 4 + ε)`. -/
theorem exists_critical_line_convexity_bound_dirichletLFunction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ((1 / 4 : ℝ) + ε) := by
  simpa only [one_mul, one_div] using critical_line_of_uniform_convexity_bound (d := 1)
    (by simpa only [one_mul] using exists_uniform_convexity_bound_dirichletLFunction χ hε)

/-- **One-line convexity bound** for every Dirichlet L-function `χ.LFunction`:
`‖χ.LFunction (1 + t * I)‖ ≤ C * |t| ^ ε`. -/
theorem exists_one_line_convexity_bound_dirichletLFunction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ t : ℝ, T₀ ≤ |t| →
        ‖χ.LFunction ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_convexity_bound_dirichletLFunction χ hε
  refine ⟨C, hC, T₀, hT₀, fun t ht ↦ ?_⟩
  simpa using hbd 1 (by constructor <;> norm_num) t ht

/-- **Uniform critical-strip convexity bound for holomorphic derivatives** of every Dirichlet
L-function `χ.LFunction`. -/
theorem exists_uniform_convexity_bound_iteratedDeriv_dirichletLFunction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖iteratedDeriv k χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * |t| ^ ((1 - σ) / 2 + ε) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_uniform_strip_bound_iteratedDeriv_lindelofMu
    (differentiableOn_dirichletLFunction_large_im χ (-1))
    (strip_poly_of_vsg (DirichletCharacter.hasVerticalStripGrowth_LFunction χ) (-1))
    k (by norm_num : (-1 : ℝ) < 0) (zero_le_one' ℝ) hε
  refine ⟨C, hC, T₀, hT₀, fun σ hσm t ht ↦ (hbd σ hσm t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht)
      (by linarith [lindelofMu_dirichletLFunction_le_of_mem_Icc χ σ hσm]))
    hC.le

/-! ### Section 6: Concrete non-vacuity witnesses -/

/-- Non-vacuity witness: there exists a nontrivial odd primitive Dirichlet character modulo `4`
satisfying the critical-line (`1 / 4 + ε`) and one-line (`ε`) convexity bounds for all `ε > 0`. -/
theorem exists_primitive_mod_four_convexity_witness :
    ∃ χ : DirichletCharacter ℂ 4, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.Odd ∧
      (∀ ε : ℝ, 0 < ε → ∃ C > 0, ∃ T₀ ≥ 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ((1 / 4 : ℝ) + ε)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C > 0, ∃ T₀ ≥ 1, ∀ t : ℝ, T₀ ≤ |t| →
        ‖χ.LFunction ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε) := by
  obtain ⟨χ, hprim, hne, hodd, _, _⟩ :=
    PaperLib.DirichletCharacter.exists_primitive_mod_four_LFunction_zero_ne_zero
  exact ⟨χ, hprim, hne, hodd,
    fun _ hε ↦ exists_critical_line_convexity_bound_dirichletLFunction χ hε,
    fun _ hε ↦ exists_one_line_convexity_bound_dirichletLFunction χ hε⟩

/-- Non-vacuity witness: the unitary norm-power Hecke character `HeckeCharacter.normPow ℚ (I * t₀)`
for any `t₀ : ℝ` satisfies `shift = 0` and the uniform critical-strip convexity bound
`‖unitaryHeckeLFunction _ _ (σ + t * I)‖ ≤ C * |t| ^ ((1 - σ) / 2 + ε)`. -/
theorem normPow_rat_convexity_witness (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ T₀ ≥ 1, ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, T₀ ≤ |t| →
      ‖unitaryHeckeLFunction (HeckeCharacter.normPow ℚ (Complex.I * (t₀ : ℂ)))
          (by rw [HeckeCharacter.shift_normPow]; simp)
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ((1 - σ) / 2 + ε) := by
  have hshift : (HeckeCharacter.normPow ℚ (Complex.I * (t₀ : ℂ))).shift = 0 := by
    rw [HeckeCharacter.shift_normPow]; simp
  simpa only [Module.finrank_self, Nat.cast_one, one_mul] using
    exists_uniform_convexity_bound_unitaryHeckeLFunction
      (HeckeCharacter.normPow ℚ (Complex.I * (t₀ : ℂ))) hshift hε

end Specializations

end HeckeAnalytic
