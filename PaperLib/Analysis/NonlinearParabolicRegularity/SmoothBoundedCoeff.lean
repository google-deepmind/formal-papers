module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceSeeley
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
public import TauCeti.Analysis.PDE.Regularity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.W1p.TangentialDerivative
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-!
# Smooth Bounded-Derivative Multipliers and Half-Space Difference Quotients

This module provides reusable analytic primitives for higher-order elliptic boundary regularity,
built over `TauCeti.smoothBoundedDerivatives`:

1. **Smooth globally bounded-derivative functions** (`TauCeti.smoothBoundedDerivatives`): bridges
   to `BddDerivOn`, compactly supported functions, `L∞`, Lipschitz bounds, positive reciprocals,
   composition with bounded-derivative maps, and uniform difference-quotient error bounds.
2. **Smooth uniformly elliptic coefficient fields** (`IsSmoothEllipticCoeff`): global Lipschitz
   bound, `L∞` energy integrand, and bounded-derivative reciprocal diagonal entries.
3. **Half-space tangential difference quotients**: the general `H¹(H)` difference-quotient norm
   bound without zero boundary values (`norm_value_differenceQuotient_halfSpaceN_le`), weak `L²(H)`
   convergence `D^t_τ u ⇀ ∂_τ u`, `H¹₀(H)` preservation under tangential differentiation, and the
   general interior normal-direction second-derivative lemma.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace BigOperators

namespace TauCeti.PDE

/-! ### Section 1: Additional properties of `TauCeti.smoothBoundedDerivatives` -/

theorem bddDerivOn_of_mem_smoothBoundedDerivatives {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {g : E → F}
    (hg : g ∈ smoothBoundedDerivatives 𝕜 E F) (k : ℕ) (s : Set E) :
    BddDerivOn 𝕜 k g s := by
  rw [mem_smoothBoundedDerivatives] at hg
  rw [bddDerivOn_iff]
  refine ⟨(hg.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn, ?_⟩
  choose M hM using hg.2
  refine ⟨∑ i ∈ Finset.range (k + 1), max (M i) 0, fun i hi x _ ↦ ?_⟩
  calc ‖iteratedFDeriv 𝕜 i g x‖
      ≤ max (M i) 0 := (hM i x).trans (le_max_left _ _)
    _ ≤ ∑ j ∈ Finset.range (k + 1), max (M j) 0 :=
        Finset.single_le_sum (fun j _ ↦ le_max_right _ _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem mem_smoothBoundedDerivatives_of_hasCompactSupport {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {g : E → F}
    (hg : ContDiff 𝕜 ∞ g) (hcs : HasCompactSupport g) :
    g ∈ smoothBoundedDerivatives 𝕜 E F := by
  rw [mem_smoothBoundedDerivatives]
  refine ⟨hg, fun r ↦ ?_⟩
  have hcont : Continuous (iteratedFDeriv 𝕜 r g) :=
    hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hM x hx).trans (le_max_left _ _)
  · have h0 : iteratedFDeriv 𝕜 r g x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_iteratedFDeriv_subset r h)
    rw [h0, norm_zero]
    exact le_max_right _ _

theorem memLp_top_of_mem_smoothBoundedDerivatives {E F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopologyEither E F]
    {g : E → F} (hg : g ∈ smoothBoundedDerivatives ℝ E F) (μ : Measure E) :
    MemLp g ⊤ μ := by
  rw [mem_smoothBoundedDerivatives] at hg
  obtain ⟨M, hM⟩ := hg.2 0
  exact memLp_top_of_bound hg.1.continuous.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [norm_iteratedFDeriv_zero] using hM x)

theorem exists_lipschitzWith_of_mem_smoothBoundedDerivatives {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : g ∈ smoothBoundedDerivatives ℝ E F) :
    ∃ K : ℝ≥0, LipschitzWith K g := by
  rw [mem_smoothBoundedDerivatives] at hg
  obtain ⟨M, hM⟩ := hg.2 1
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨K, lipschitzWith_of_nnNorm_fderiv_le (hg.1.differentiable (by simp)) fun x ↦ ?_⟩
  change (‖fderiv ℝ g x‖₊ : ℝ) ≤ (K : ℝ)
  rw [coe_nnNorm, ← norm_iteratedFDeriv_one]
  exact (hM x).trans (le_max_left _ _)

theorem inv_mem_smoothBoundedDerivatives_of_pos_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {c : ℝ} (hc : 0 < c) (hge : ∀ x, c ≤ g x) (hg : g ∈ smoothBoundedDerivatives ℝ E ℝ) :
    (fun x ↦ (g x)⁻¹) ∈ smoothBoundedDerivatives ℝ E ℝ := by
  rw [mem_smoothBoundedDerivatives] at hg ⊢
  have hne : ∀ x, g x ≠ 0 := fun x ↦ (hc.trans_le (hge x)).ne'
  have hcd : ContDiff ℝ ∞ (fun x ↦ (g x)⁻¹) := hg.1.inv hne
  have hfg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.1.fderiv_right (by simp)
  have hfd_inv : fderiv ℝ (fun y ↦ (g y)⁻¹) =
      fun y ↦ (-((g y)⁻¹ * (g y)⁻¹)) • fderiv ℝ g y := by
    funext y
    have hd : HasFDerivAt (fun z ↦ (g z)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(g y ^ 2)⁻¹)).comp (fderiv ℝ g y)) y :=
      (hasFDerivAt_inv (hne y)).comp y (hg.1.differentiable (by simp) y).hasFDerivAt
    rw [hd.fderiv]
    ext v
    simp [sq, mul_comm]
  have hg_nn : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ r g x‖ ≤ M := fun r ↦ by
    obtain ⟨M, hM⟩ := hg.2 r
    exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩
  have hmain : ∀ m : ℕ, ∀ r ≤ m,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ r (fun y ↦ (g y)⁻¹) x‖ ≤ M := by
    intro m
    induction m with
    | zero =>
      intro r hr
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun x ↦ ?_⟩
      have hpos : 0 < (g x)⁻¹ := inv_pos.mpr (hc.trans_le (hge x))
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hpos]
      exact inv_anti₀ hc (hge x)
    | succ m ih =>
      intro r hr
      cases r with
      | zero => exact ih 0 (Nat.zero_le m)
      | succ r =>
        have hrm : r ≤ m := Nat.le_of_succ_le_succ hr
        choose Mi hMi0 hMi using fun i (hi : i ≤ r) ↦ ih i (hi.trans hrm)
        have hsq_bd : ∀ j ≤ r, ∃ B : ℝ, 0 ≤ B ∧
            ∀ x, ‖iteratedFDeriv ℝ j (fun y ↦ -((g y)⁻¹ * (g y)⁻¹)) x‖ ≤ B := by
          intro j hj
          refine ⟨∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (if hi : i ≤ r then Mi i hi else 0) *
                (if hji : j - i ≤ r then Mi (j - i) hji else 0),
              Finset.sum_nonneg fun i _ ↦ ?_, fun x ↦ ?_⟩
          · have h1 : 0 ≤ if hi : i ≤ r then Mi i hi else 0 := by
              split_ifs with hi
              · exact hMi0 i hi
              · exact le_rfl
            have h2 : 0 ≤ if hji : j - i ≤ r then Mi (j - i) hji else 0 := by
              split_ifs with hji
              · exact hMi0 (j - i) hji
              · exact le_rfl
            positivity
          · rw [show (fun y ↦ -((g y)⁻¹ * (g y)⁻¹)) = -(fun y ↦ (g y)⁻¹ * (g y)⁻¹) from rfl,
              iteratedFDeriv_neg_apply, norm_neg]
            refine (norm_iteratedFDeriv_mul_le hcd hcd x (WithTop.coe_le_coe.mpr le_top)).trans ?_
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hir : i ≤ r := hij.trans hj
            have hjir : j - i ≤ r := (Nat.sub_le j i).trans hj
            simp only [hir, hjir, ↓reduceDIte]
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hMi i hir x) (hMi (j - i) hjir x) (norm_nonneg _) (hMi0 i hir))
              (Nat.cast_nonneg _)
        choose B hB0 hB using hsq_bd
        choose Mg hMg0 hMg using fun j ↦ hg_nn (j + 1)
        refine ⟨∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * (if hi : i ≤ r then B i hi else 0) * Mg (r - i),
            Finset.sum_nonneg fun i _ ↦ ?_, fun x ↦ ?_⟩
        · have h1 : 0 ≤ if hi : i ≤ r then B i hi else 0 := by
            split_ifs with hi
            · exact hB0 i hi
            · exact le_rfl
          have h2 := hMg0 (r - i)
          positivity
        · rw [← norm_iteratedFDeriv_fderiv, hfd_inv]
          have hsq_cd : ContDiff ℝ ∞ (fun y ↦ -((g y)⁻¹ * (g y)⁻¹)) := (hcd.mul hcd).neg
          refine (norm_iteratedFDeriv_smul_le hsq_cd hfg x
            (WithTop.coe_le_coe.mpr le_top)).trans ?_
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp only [hir, ↓reduceDIte]
          rw [norm_iteratedFDeriv_fderiv, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hB i hir x) (hMg (r - i) x) (norm_nonneg _) (hB0 i hir))
            (Nat.cast_nonneg _)
  exact ⟨hcd, fun r ↦ let ⟨M, _, hM⟩ := hmain r r le_rfl; ⟨M, hM⟩⟩

/-- Coordinate entries of `fderiv ℝ Φ` lie in `smoothBoundedDerivatives` when all derivatives of `Φ`
of order `≥ 1` are globally bounded. -/
theorem inner_fderiv_mem_smoothBoundedDerivatives_of_bounded_derivs {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bd : ∀ i : ℕ, 1 ≤ i → ∃ L : ℝ, ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (v w : EuclideanSpace ℝ (Fin n)) :
    (fun x ↦ ⟪w, fderiv ℝ Φ x v⟫_ℝ) ∈
      smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ := by
  rw [mem_smoothBoundedDerivatives]
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ_cd.fderiv_right (by simp)
  have hcomp : (fun x ↦ ⟪w, fderiv ℝ Φ x v⟫_ℝ) = ev ∘ fderiv ℝ Φ := rfl
  refine ⟨hcomp ▸ ev.contDiff.comp hfd, fun r ↦ ?_⟩
  obtain ⟨L, hL⟩ := hΦ_bd (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
  refine ⟨‖ev‖ * max L 0, fun x ↦ ?_⟩
  rw [hcomp]
  calc ‖iteratedFDeriv ℝ r (ev ∘ fderiv ℝ Φ) x‖
      ≤ ‖ev‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ Φ) x‖ :=
        ev.norm_iteratedFDeriv_comp_left hfd.contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _ = ‖ev‖ * ‖iteratedFDeriv ℝ (r + 1) Φ x‖ := by rw [norm_iteratedFDeriv_fderiv]
    _ ≤ ‖ev‖ * max L 0 :=
        mul_le_mul_of_nonneg_left ((hL x).trans (le_max_left _ _)) (norm_nonneg _)

/-- Closure of `smoothBoundedDerivatives` under composition with a globally smooth map whose
derivatives of all orders `≥ 1` are globally bounded. -/
theorem comp_mem_smoothBoundedDerivatives_of_bounded_derivs {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bd : ∀ i : ℕ, 1 ≤ i → ∃ L : ℝ, ∀ x, ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : h ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ) :
    (fun x ↦ h (Φ x)) ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hmain : ∀ m : ℕ, ∀ r ≤ m, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      g ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ r (fun y ↦ g (Φ y)) x‖ ≤ M := by
    intro m
    induction m with
    | zero =>
      intro r hr g hg
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      rw [mem_smoothBoundedDerivatives] at hg
      obtain ⟨M, hM⟩ := hg.2 0
      refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h0 : |g (Φ x)| ≤ M := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM (Φ x)
      exact h0.trans (le_max_left _ _)
    | succ m ih =>
      intro r hr g hg
      cases r with
      | zero => exact ih 0 (Nat.zero_le m) g hg
      | succ r =>
        have hrm : r ≤ m := Nat.le_of_succ_le_succ hr
        have hg_cd : ContDiff ℝ ∞ g := ((mem_smoothBoundedDerivatives _ _ _).mp hg).1
        have hgΦ_cd : ContDiff ℝ ∞ (fun y ↦ g (Φ y)) := hg_cd.comp hΦ_cd
        have hcomp_bd : ∀ s : Fin n, ∃ Bs : ℝ, 0 ≤ Bs ∧
            ∀ x, ‖iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) x‖ ≤ Bs := by
          intro s
          have hrew : (fun y ↦ fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) =
              fun y ↦ ∑ p : Fin n, ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p) := by
            funext y
            have h1 : HasFDerivAt (fun z ↦ g (Φ z)) ((fderiv ℝ g (Φ y)).comp (fderiv ℝ Φ y)) y :=
              ((hg_cd.differentiable (by simp) (Φ y)).hasFDerivAt).comp y
                (hΦ_cd.differentiable (by simp) y).hasFDerivAt
            rw [h1.fderiv, ContinuousLinearMap.comp_apply]
            have hvec : fderiv ℝ Φ y (b s) =
                ∑ p : Fin n, ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ • b p := (b.sum_repr' _).symm
            conv_lhs => rw [hvec]
            rw [map_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          have hterm_bd : ∀ p : Fin n, ∃ Bp : ℝ, 0 ≤ Bp ∧
              ∀ x, ‖iteratedFDeriv ℝ r
                (fun y ↦ ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p)) x‖ ≤ Bp := by
            intro p
            have hA := inner_fderiv_mem_smoothBoundedDerivatives_of_bounded_derivs
              hΦ_cd hΦ_bd (b s) (b p)
            have hB := fderiv_apply_mem_smoothBoundedDerivatives hg (b p)
            have hA_nn : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧
                ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ) x‖ ≤ M := fun i ↦ by
              obtain ⟨M, hM⟩ := ((mem_smoothBoundedDerivatives _ _ _).mp hA).2 i
              exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩
            choose MA hMA0 hMA using hA_nn
            choose MB hMB0 hMB using fun i (hi : i ≤ r) ↦
              ih i (hi.trans hrm) (fun z ↦ fderiv ℝ g z (b p)) hB
            refine ⟨∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * MA i *
                (if hri : r - i ≤ r then MB (r - i) hri else 0),
              Finset.sum_nonneg fun i _ ↦ ?_, fun x ↦ ?_⟩
            · have h2 : 0 ≤ if hri : r - i ≤ r then MB (r - i) hri else 0 := by
                split_ifs with hri
                · exact hMB0 (r - i) hri
                · exact le_rfl
              have h1 := hMA0 i
              positivity
            · refine (norm_iteratedFDeriv_mul_le
                ((mem_smoothBoundedDerivatives _ _ _).mp hA).1
                (((mem_smoothBoundedDerivatives _ _ _).mp hB).1.comp hΦ_cd) x
                (WithTop.coe_le_coe.mpr le_top)).trans ?_
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hri : r - i ≤ r := Nat.sub_le r i
              simp only [hri, ↓reduceDIte]
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (hMA i x) (hMB (r - i) hri x) (norm_nonneg _) (hMA0 i))
                (Nat.cast_nonneg _)
          choose Bp hBp0 hBp using hterm_bd
          refine ⟨∑ p : Fin n, Bp p, Finset.sum_nonneg fun p _ ↦ hBp0 p, fun x ↦ ?_⟩
          rw [hrew]
          have hcd_p : ∀ p ∈ (Finset.univ : Finset (Fin n)), ContDiffAt ℝ r
              (fun y ↦ ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p)) x := fun p _ ↦ by
            have h1 := ((mem_smoothBoundedDerivatives _ _ _).mp
              (inner_fderiv_mem_smoothBoundedDerivatives_of_bounded_derivs
                hΦ_cd hΦ_bd (b s) (b p))).1
            have h2 := ((mem_smoothBoundedDerivatives _ _ _).mp
              (fderiv_apply_mem_smoothBoundedDerivatives hg (b p))).1.comp hΦ_cd
            exact ((h1.mul h2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          have hsum_fn : (fun y ↦ ∑ p : Fin n,
              ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p)) =
              ∑ p : Fin n, fun y ↦ ⟪b p, fderiv ℝ Φ y (b s)⟫_ℝ * fderiv ℝ g (Φ y) (b p) := by
            funext y; simp
          rw [hsum_fn, iteratedFDeriv_sum_apply hcd_p]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ hBp p x)
        choose Bs hBs0 hBs using hcomp_bd
        let toCLM : Fin n → (ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
          fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (b s))
        have hfd_decomp : fderiv ℝ (fun z ↦ g (Φ z)) =
            ∑ s : Fin n, fun y ↦ toCLM s (fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) := by
          funext y
          ext v
          rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
          have hv : v = ∑ s : Fin n, ⟪b s, v⟫_ℝ • b s := (b.sum_repr' v).symm
          conv_lhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [toCLM, smul_eq_mul, mul_comm]
        refine ⟨∑ s : Fin n, ‖toCLM s‖ * Bs s,
          Finset.sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _) (hBs0 s), fun x ↦ ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, hfd_decomp]
        have hcd_s : ∀ s ∈ (Finset.univ : Finset (Fin n)), ContDiffAt ℝ r
            (fun y ↦ toCLM s (fderiv ℝ (fun z ↦ g (Φ z)) y (b s))) x := fun s _ ↦ by
          have h1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) :=
            (ContinuousLinearMap.apply ℝ ℝ (b s)).contDiff.comp (hgΦ_cd.fderiv_right (by simp))
          exact (((toCLM s).contDiff.comp h1).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        rw [iteratedFDeriv_sum_apply hcd_s]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        have hcd_inner : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ g (Φ z)) y (b s)) x :=
          ((ContinuousLinearMap.apply ℝ ℝ (b s)).contDiff.comp
            (hgΦ_cd.fderiv_right (by simp))).contDiffAt
        exact ((toCLM s).norm_iteratedFDeriv_comp_left hcd_inner
          (WithTop.coe_le_coe.mpr le_top)).trans
          (mul_le_mul_of_nonneg_left (hBs s x) (norm_nonneg _))
  rw [mem_smoothBoundedDerivatives]
  exact ⟨((mem_smoothBoundedDerivatives _ _ _).mp hh).1.comp hΦ_cd,
    fun r ↦ let ⟨M, _, hM⟩ := hmain r r le_rfl h hh; ⟨M, hM⟩⟩

theorem exists_diffQuot_sub_fderiv_le_of_mem_smoothBoundedDerivatives {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : g ∈ smoothBoundedDerivatives ℝ E ℝ) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → ∀ x,
      |t⁻¹ * (g (x + t • v) - g x) - fderiv ℝ g x v| ≤ C * |t| := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_mem_smoothBoundedDerivatives
    (fderiv_apply_mem_smoothBoundedDerivatives hg v)
  have hg_cd : ContDiff ℝ ∞ g := ((mem_smoothBoundedDerivatives _ _ _).mp hg).1
  refine ⟨(L : ℝ) * ‖v‖, by positivity, fun t ht x ↦ ?_⟩
  let φ : ℝ → ℝ := fun s ↦ g (x + s • v) - s * fderiv ℝ g x v
  have hderiv : ∀ s : ℝ, HasDerivAt φ (fderiv ℝ g (x + s • v) v - fderiv ℝ g x v) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have h2 : HasDerivAt (fun r : ℝ ↦ g (x + r • v)) (fderiv ℝ g (x + s • v) v) s :=
      ((hg_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun r : ℝ ↦ r * fderiv ℝ g x v) (fderiv ℝ g x v) s := by
      simpa using (hasDerivAt_id s).mul_const (fderiv ℝ g x v)
    exact h2.sub h3
  have hbound : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|,
      ‖fderiv ℝ g (x + s • v) v - fderiv ℝ g x v‖ ≤ (L : ℝ) * ‖v‖ * |t| := fun s hs ↦ by
    have hs' : |s| ≤ |t| := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
    have h1 : ‖fderiv ℝ g (x + s • v) v - fderiv ℝ g x v‖ ≤ (L : ℝ) * ‖(x + s • v) - x‖ := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using hL.dist_le_mul (x + s • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h1
    calc ‖fderiv ℝ g (x + s • v) v - fderiv ℝ g x v‖
        ≤ (L : ℝ) * (|s| * ‖v‖) := h1
      _ ≤ (L : ℝ) * (|t| * ‖v‖) := by gcongr
      _ = (L : ℝ) * ‖v‖ * |t| := by ring
  have hconv : Convex ℝ (Metric.closedBall (0 : ℝ) |t|) := convex_closedBall 0 |t|
  have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (x := (0 : ℝ)) (y := t)
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound
    (Metric.mem_closedBall_self (abs_nonneg t))
    (by simp [Metric.mem_closedBall, dist_zero_right])
  have hphi0 : φ 0 = g x := by simp [φ]
  rw [hphi0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmv
  have hrew : t⁻¹ * (g (x + t • v) - g x) - fderiv ℝ g x v = t⁻¹ * (φ t - g x) := by
    simp only [φ]
    field_simp [ht]
    ring
  rw [hrew, abs_mul, abs_inv]
  calc |t|⁻¹ * |φ t - g x|
      ≤ |t|⁻¹ * ((L : ℝ) * ‖v‖ * |t| * |t|) := by gcongr
    _ = (L : ℝ) * ‖v‖ * |t| := by field_simp [abs_ne_zero.mpr ht]

/-! ### Section 2: Smooth elliptic coefficient fields -/

/-- A globally smooth, uniformly elliptic matrix coefficient field on `ℝⁿ` whose entries lie in
`TauCeti.smoothBoundedDerivatives`. -/
structure IsSmoothEllipticCoeff {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (lam Lam : ℝ) : Prop where
  elliptic : UniformlyEllipticOn Set.univ a lam Lam
  entry_bounded : ∀ i j,
    (fun x ↦ a x i j) ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ

theorem IsSmoothEllipticCoeff.elliptic_on {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) (s : Set (EuclideanSpace ℝ (Fin n))) :
    UniformlyEllipticOn s a lam Lam :=
  ha.elliptic.mono_set (subset_univ s)

theorem IsSmoothEllipticCoeff.exists_lipschitzWith {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ matrixBilinearForm (a x)) := by
  choose Kij hKij using fun i j ↦
    exists_lipschitzWith_of_mem_smoothBoundedDerivatives (ha.entry_bounded i j)
  exact ⟨∑ i, ∑ j, Kij i j, lipschitzWith_matrixBilinearForm_of_forall hKij⟩

theorem IsSmoothEllipticCoeff.memLp_energyIntegrand {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨K, hK⟩ := ha.exists_lipschitzWith
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))
  have hcont_a : ContinuousOn a (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    continuousOn_of_continuousOn_matrixBilinearForm hK.continuous.continuousOn
  have hmeas : AEStronglyMeasurable a (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hcont_a.aestronglyMeasurable Ω.isOpen.measurableSet
  exact memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) ha.elliptic.upper_nonneg hmeas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x _ ↦ ha.elliptic.upper_bound (mem_univ x))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

theorem IsSmoothEllipticCoeff.inv_diag_mem_smoothBoundedDerivatives {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha : IsSmoothEllipticCoeff a lam Lam) (i : Fin n) :
    (fun x ↦ (a x i i)⁻¹) ∈ smoothBoundedDerivatives ℝ (EuclideanSpace ℝ (Fin n)) ℝ := by
  refine inv_mem_smoothBoundedDerivatives_of_pos_le ha.elliptic.pos (fun x ↦ ?_)
    (ha.entry_bounded i i)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hlb := ha.elliptic.lower_bound (mem_univ x) (b i)
  have hbn : ‖b i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
  have hq : (a x).toQuadraticForm' (b i) = a x i i := by
    rw [Matrix.toQuadraticForm'_apply]
    simp [b, dotProduct, Matrix.mulVec]
  rw [hbn, one_pow, mul_one, hq] at hlb
  exact hlb

/-! ### Section 3: Half-space tangential difference quotients and weak `L²` convergence -/

theorem mapsTo_halfSpaceN_of_coord0_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ) :
    MapsTo (· + t • τ) (halfSpaceN hn) (halfSpaceN hn) := by
  intro x hx
  have h1 : 0 < coord0 hn x := (mem_halfSpaceN_iff hn).mp hx
  refine (mem_halfSpaceN_iff hn).mpr ?_
  rw [map_add, map_smul, hτ, smul_zero, add_zero]
  exact h1

theorem preimage_halfSpaceN_of_coord0_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ) :
    (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))) = (· + t • τ) ⁻¹' (halfSpaceN hn) := by
  ext x
  simp only [SetLike.mem_coe, mem_preimage, mem_halfSpaceN_iff, map_add, map_smul, hτ,
    smul_zero, add_zero]

private theorem convex_halfSpaceN {n : ℕ} (hn : 2 ≤ n) :
    Convex ℝ (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx y hy a b ha hb hab
  rw [SetLike.mem_coe, mem_halfSpaceN_iff] at hx hy ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · nlinarith

/-- General `H¹(H)` tangential difference-quotient bound on the upper half-space `H`, valid
WITHOUT zero boundary values (so applicable to both Dirichlet and Neumann solutions and data). -/
theorem norm_value_differenceQuotient_halfSpaceN_le {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ)
    (u : W1p volume (halfSpaceN hn) 2) :
    ‖W1p.value (W1p.differenceQuotient le_rfl τ t
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u)‖ ≤ ‖τ‖ * ‖W1p.gradient u‖ := by
  let H := halfSpaceN hn
  let q := W1p.differenceQuotient le_rfl τ t (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u
  have hB_inner : eLpNorm (fun x ↦ ⟪τ, W1p.gradient u x⟫_ℝ) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ‖τ‖ₑ * eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪τ, W1p.gradient u x⟫_ℝ)
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
      aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable (W1p.gradient u))
    calc eLpNorm (fun x ↦ ⟪τ, W1p.gradient u x⟫_ℝ) 2
          (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))
        ≤ eLpNorm (‖τ‖ • (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
            2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
          eLpNorm_mono_ae hmeas (Eventually.of_forall fun x ↦ by
            rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
            exact abs_real_inner_le_norm τ _)
      _ = ‖τ‖ₑ * eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
          rw [eLpNorm_const_smul, eNorm_norm]
  have hquot : eLpNorm (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ‖τ‖ₑ * eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [eLpNorm_congr_ae (W1p.value_differenceQuotient_ae le_rfl τ t
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) u)]
    exact (W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le_of_mapsTo ENNReal.ofNat_ne_top
      (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ) u t).trans hB_inner
  have hfin : ‖τ‖ₑ * eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top _)
  calc ‖W1p.value q‖ = (eLpNorm (W1p.value q : EuclideanSpace ℝ (Fin n) → ℝ) 2
          (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))).toReal := Lp.norm_def _
    _ ≤ (‖τ‖ₑ * eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n))))).toReal :=
        ENNReal.toReal_mono hfin hquot
    _ = ‖τ‖ * ‖W1p.gradient u‖ := by rw [ENNReal.toReal_mul, ← Lp.norm_def]; simp

/-- Weak `L²(H)` convergence of tangential difference quotients `D^t_τ g ⇀ ∂_τ g` as `t → 0`. -/
theorem tendsto_inner_value_differenceQuotient_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    (g : W1p volume (halfSpaceN hn) 2)
    {d : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))}
    (hd : HasWeakLineDerivOn volume (halfSpaceN hn) (W1p.value g) d τ)
    (v : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun t : ℝ ↦
      ⟪W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g), v⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪d, v⟫_ℝ) := by
  let H := halfSpaceN hn
  have hd_ae : (d : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (H : Set _)]
      fun x ↦ ⟪τ, W1p.gradient g x⟫_ℝ := by
    have h1 := (W1p.hasWeakFDerivOn g).hasWeakLineDerivOn τ
    refine (hd.ae_eq h1).mono fun x hx ↦ ?_
    simpa [innerSL_apply_apply, real_inner_comm] using hx
  have hstrong : Tendsto (fun t : ℝ ↦
      W1p.value (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g))
      (𝓝[≠] 0) (𝓝 d) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := W1p.tendsto_eLpNorm_inv_mul_value_comp_add_smul_sub_sub_inner_gradient
      ENNReal.ofNat_ne_top (convex_halfSpaceN hn) (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ) g
    have htoReal : Tendsto (fun t : ℝ ↦
        (eLpNorm (fun x ↦ t⁻¹ * (W1p.value g (x + t • τ) - W1p.value g x) -
          ⟪τ, W1p.gradient g x⟫_ℝ) 2 (volume.restrict (H : Set _))).toReal)
        (𝓝[≠] 0) (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    rw [ENNReal.toReal_zero] at htoReal
    refine htoReal.congr fun t ↦ ?_
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (W1p.value (W1p.differenceQuotient le_rfl τ t
          (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g)) d,
      W1p.value_differenceQuotient_ae le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) g, hd_ae] with x hsub hq hda
    rw [hsub, Pi.sub_apply, hq, hda]
  exact hstrong.inner tendsto_const_nhds

theorem tendsto_inner_gradient_differenceQuotient_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    (U : Wkp volume (halfSpaceN hn) 2 2)
    {d : W1p volume (halfSpaceN hn) 2}
    (hd : HasWeakLineDerivOn volume (halfSpaceN hn) (Wkp.value 2 U) (W1p.value d) τ)
    (V : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun t : ℝ ↦
      ⟪W1p.gradient (W1p.differenceQuotient le_rfl τ t
        (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ t) (Wkp.lowerOrder 1 U)), V⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪W1p.gradient d, V⟫_ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  choose D hD _ using fun j : Fin n ↦
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (b j)
  have hdiff := W1p.tendsto_differenceQuotient ENNReal.ofNat_ne_top (convex_halfSpaceN hn)
    (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ) b
    (u := Wkp.lowerOrder 1 U) (d := d) (D := D)
    (fun j ↦ by simpa [Wkp.value_lowerOrder_one] using hD j)
    (by simpa [Wkp.value_lowerOrder_one] using hd)
  exact (((W1p.gradient (mu := volume) (Omega := halfSpaceN hn) (p := 2)).continuous.tendsto
    d).comp hdiff).inner tendsto_const_nhds

/-- Tangential derivatives of a `W^{2,2}(H) ∩ H¹₀(H)` function remain in `H¹₀(H)`. -/
theorem mem_w1p0Submodule_of_hasWeakLineDerivOn_tangential {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0)
    (U : Wkp volume (halfSpaceN hn) 2 2)
    (hU0 : Wkp.lowerOrder 1 U ∈ w1p0Submodule volume (halfSpaceN hn) 2)
    {d : W1p volume (halfSpaceN hn) 2}
    (hd : HasWeakLineDerivOn volume (halfSpaceN hn) (Wkp.value 2 U) (W1p.value d) τ) :
    d ∈ w1p0Submodule volume (halfSpaceN hn) 2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  choose D hD _ using fun j : Fin n ↦
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (b j)
  exact W1p.mem_w1p0Submodule_of_hasWeakLineDerivOn ENNReal.ofNat_ne_top (convex_halfSpaceN hn)
    (mapsTo_halfSpaceN_of_coord0_eq_zero hn hτ) b hU0
    (fun j ↦ by simpa [Wkp.value_lowerOrder_one] using hD j)
    (by simpa [Wkp.value_lowerOrder_one] using hd)

theorem measurePreserving_add_smul_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ) :
    MeasurePreserving (· + t • τ)
      (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))) := by
  let H := halfSpaceN hn
  have hpre := preimage_halfSpaceN_of_coord0_eq_zero hn hτ t
  have hm := (measurePreserving_add_right volume (t • τ)).restrict_preimage H.isOpen.measurableSet
  rwa [← hpre] at hm

theorem norm_innerSL_basisFun_compLp_le {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (i : Fin n)
    (W : Lp (EuclideanSpace ℝ (Fin n)) 2 μ) :
    ‖(innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).compLp W‖ ≤ ‖W‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hbn : ‖b i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
  calc ‖(innerSL ℝ (b i)).compLp W‖ ≤ ‖innerSL ℝ (b i)‖ * ‖W‖ :=
        ContinuousLinearMap.norm_compLp_le _ _
    _ ≤ ‖b i‖ * ‖W‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
          simpa [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm (b i) y
    _ = ‖W‖ := by rw [hbn, one_mul]

/-- Discrete integration by parts on the upper half-space `H` for `L²(H)` functions along a
tangential vector `τ`. -/
theorem setIntegral_mul_diffQuot_neg_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : coord0 hn τ = 0) (t : ℝ)
    (p q : Lp ℝ 2 (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
      p x * ((-t)⁻¹ * (q (x + (-t) • τ) - q x)) =
    -∫ x in (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
      (t⁻¹ * (p (x + t • τ) - p x)) * q x := by
  let H := halfSpaceN hn
  have hmp_p := measurePreserving_add_smul_halfSpaceN hn hτ t
  have hmp_m := measurePreserving_add_smul_halfSpaceN hn hτ (-t)
  have hmem_p : MemLp (fun x ↦ p (x + t • τ)) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp p).comp_measurePreserving hmp_p
  have hmem_q : MemLp (fun x ↦ q (x + (-t) • τ)) 2
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp q).comp_measurePreserving hmp_m
  have hint1 : Integrable (fun x ↦ p x * q (x + (-t) • τ))
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp p).integrable_mul hmem_q
  have hint2 : Integrable (fun x ↦ p x * q x)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp p).integrable_mul (Lp.memLp q)
  have hint3 : Integrable (fun x ↦ p (x + t • τ) * q x)
      (volume.restrict (H : Set (EuclideanSpace ℝ (Fin n)))) :=
    hmem_p.integrable_mul (Lp.memLp q)
  have hshift : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p (x + t • τ) * q x =
      ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * q (x + (-t) • τ) := by
    have h := hmp_p.integral_comp (Homeomorph.addRight (t • τ)).measurableEmbedding
      (fun y ↦ p y * q (y + (-t) • τ))
    have hc : ∀ x : EuclideanSpace ℝ (Fin n), x + t • τ + (-t) • τ = x := fun x ↦ by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    simpa [hc] using h
  have hL : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        p x * ((-t)⁻¹ * (q (x + (-t) • τ) - q x)) =
      (-t)⁻¹ * ((∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * q (x + (-t) • τ)) -
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * q x) := by
    rw [← integral_sub hint1 hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hR : ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))),
        (t⁻¹ * (p (x + t • τ) - p x)) * q x =
      t⁻¹ * ((∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p (x + t • τ) * q x) -
        ∫ x in (H : Set (EuclideanSpace ℝ (Fin n))), p x * q x) := by
    rw [← integral_sub hint3 hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hL, hR, hshift, inv_neg]
  ring

/-- Normal-direction weak second derivative from the interior weak equation on an open set `Ω`,
without requiring zero Dirichlet boundary values. -/
theorem exists_hasWeakLineDerivOn_inner_gradient_normal' {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} {U : W1p volume Ω 2}
    (hU : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume)
    (htan : ∀ y τ, ⟪τ, ν⟫_ℝ = 0 →
      ∃ G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient U x, y⟫_ℝ) G τ) :
    ∃ G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient U x, ν⟫_ℝ) G ν := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ν' : EuclideanSpace ℝ (Fin n) := (‖ν‖ ^ 2)⁻¹ • ν
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (ℝ ∙ ν)ᗮ.starProjection z
  have hN : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.mpr hν) 2
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measurableSet
  have hP : ∀ z, ⟪P z, ν⟫_ℝ = 0 := fun z ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (Submodule.starProjection_apply_mem _ z)
  have hswap : ∀ τ, ⟪τ, ν⟫_ℝ = 0 →
      ∃ G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient U x, τ⟫_ℝ) G ν := fun τ hτ ↦ by
    obtain ⟨G, hG⟩ := htan ν τ hτ
    exact ⟨G, W1p.hasWeakLineDerivOn_inner_gradient_comm hG⟩
  let β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p q x ↦ matrixBilinearForm (a x) p q
  have hβL := lipschitzOnWith_matrixBilinearForm_apply_apply hK
  have hgrad : ∀ z, MemLp (fun x ↦ ⟪W1p.gradient U x, z⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun z ↦
    (Lp.memLp (W1p.gradient U)).inner_const z
  have hprod : ∀ p q z v,
      (∃ G₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume Ω (fun x ↦ ⟪W1p.gradient U x, z⟫_ℝ) G₀ v) →
      ∃ G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        HasWeakLineDerivOn volume Ω (fun x ↦ β p q x • ⟪W1p.gradient U x, z⟫_ℝ) G v := by
    rintro p q z v ⟨G₀, hG₀⟩
    obtain ⟨G, -, hG⟩ := hG₀.exists_norm_le_lipschitzOnWith_smul (hβL p q)
      (fun _ hx ↦ ha.norm_point_matrixBilinearForm_le hx p q) (hgrad z) (Lp.memLp G₀)
    exact ⟨G, hG⟩
  choose G hG using fun i j ↦ hprod (b i) (b j) (b j) (P (b i)) (htan (b j) (P (b i)) (hP (b i)))
  have hloc : ∀ p j, LocallyIntegrableOn
      (fun x ↦ β p (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) Ω volume := fun p j ↦ by
    have h := ((W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv
    simp only [innerSL_apply_apply] at h
    exact h.continuousOn_smul Ω.isOpen.isLocallyClosed (hβL p (b j)).continuousOn
  have hW_loc := locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ hloc ν' j
  have hG_loc : LocallyIntegrableOn (fun x ↦ ∑ i, ∑ j, G i j x) Ω volume :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦
      locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ (hG i j).locallyIntegrableOn_deriv
  have hf_loc : LocallyIntegrableOn (f : EuclideanSpace ℝ (Fin n) → ℝ) Ω volume :=
    Lp.locallyIntegrableOn f (by norm_num)
  have hW : HasWeakLineDerivOn volume Ω
      (fun x ↦ ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ)
      (fun x ↦ -(f x + ∑ i, ∑ j, G i j x)) ν := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hW_loc, (hf_loc.add hG_loc).neg,
      fun φ ↦ ?_⟩
    have hφ : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      φ.contDiff.differentiable (by simp)
    have hI : ∀ (v p : EuclideanSpace ℝ (Fin n)) j, Integrable (fun x ↦
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v •
          (β p (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ)) volume :=
      fun v p j ↦ integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc p j) φ v
    have hIW : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ν •
        ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) volume :=
      integrable_lineDeriv_smul_of_locallyIntegrableOn hW_loc φ ν
    have hsplit : ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ν •
          ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ ∂volume +
        ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (P (b i)) •
          (β (b i) (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) ∂volume =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume := by
      have hpt : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), matrixBilinearForm (a x)
            (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient U x) ∂volume =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ν •
              ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ +
            ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (P (b i)) •
              (β (b i) (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ)) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        have hbil := b.bilin_eq_inner_mul_sum_add_sum_sum_inner_starProjection b
          ((ContinuousLinearMap.coeLM ℝ).comp (matrixBilinearForm (a x)).toLinearMap) ν
          (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) (W1p.gradient U x)
        rw [W1p.gradient_ofTestFunctionₗ, hx]
        change ((ContinuousLinearMap.coeLM ℝ).comp (matrixBilinearForm (a x)).toLinearMap)
          (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) (W1p.gradient U x) = _
        rw [hbil]
        simp only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe,
          LinearMap.comp_apply, RCLike.ofReal_real_eq_id, id_eq, real_inner_comm (b _),
          real_inner_comm (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x), inner_gradient_left,
          (hφ x).lineDeriv_eq_fderiv, smul_eq_mul, P, ν', β]
      rw [← hU φ, energyFormH1_zero_zero_eq_setIntegral, hpt,
        integral_add hIW.integrableOn (integrable_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ (hI (P (b i)) (b i) j).integrableOn),
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hI (P (b i)) (b i) j).integrableOn,
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ ν]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hI (P (b i)) (b i) j).integrableOn]
      exact Finset.sum_congr rfl fun j _ ↦
        (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (P (b i))).symm
    have htan_eq : ∀ i j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (P (b i)) •
        (β (b i) (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) ∂volume =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • G i j x ∂volume := fun i j ↦
      (hG i j).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hIG : ∀ i j,
        Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • G i j x) volume :=
      fun i j ↦ φ.integrable_smul (hG i j).locallyIntegrableOn_deriv
    have hIf : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • f x) volume :=
      φ.integrable_smul hf_loc
    have hR : -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • -(f x + ∑ i, ∑ j, G i j x) ∂volume =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume) +
          ∑ i, ∑ j, ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • G i j x ∂volume := by
      simp only [smul_neg, integral_neg, neg_neg, smul_add, Finset.smul_sum]
      rw [integral_add hIf
            (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hIG i j),
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hIG i j]
      congr 1
      · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set _)) fun x hx ↦ by
          have h0 : φ x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
          simp [h0]]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [smul_eq_mul, mul_comm])
      · exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hIG i j
    rw [hR, ← hsplit]
    simp only [htan_eq, Finset.sum_neg_distrib]
    ring
  choose T hT using fun j ↦ hprod ν' (b j) (P (b j)) ν (hswap (P (b j)) (hP (b j)))
  have hR := hW.sub (HasWeakLineDerivOn.sum Finset.univ fun j _ ↦ hT j)
  have hRc : ∀ x, (∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) -
      ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, P (b j)⟫_ℝ =
        β ν' ν' x * ⟪W1p.gradient U x, ν⟫_ℝ := fun x ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul,
      real_inner_comm (W1p.gradient U x), β, ν', P] using
      b.sum_apply_mul_inner_sub_sum_apply_mul_inner_starProjection
        (matrixBilinearForm (a x) ν') ν (W1p.gradient U x)
  have hν' : ν' ≠ 0 := smul_ne_zero (inv_ne_zero hN.ne') hν
  have hrL := lipschitzOnWith_inv_matrixBilinearForm_self ha hK hν'
  have hrb : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖(β ν' ν' x)⁻¹‖ ≤ (lam * ‖ν'‖ ^ 2)⁻¹ :=
    fun _ hx ↦ norm_inv_matrixBilinearForm_self_le ha hx ν'
  have hne : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), β ν' ν' x ≠ 0 := fun x hx ↦ by
    have hm : 0 < lam * ‖ν'‖ ^ 2 := mul_pos ha.pos (pow_pos (norm_pos_iff.mpr hν') 2)
    have hlb : lam * ‖ν'‖ ^ 2 ≤ β ν' ν' x := by
      simpa only [β, matrixBilinearForm_self] using ha.lower_bound hx ν'
    exact (hm.trans_le hlb).ne'
  have hRm : MemLp (fun x ↦ (∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) -
      ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, P (b j)⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    simp only [hRc]
    exact (memLp_top_of_bound ((hβL ν' ν').continuousOn.aestronglyMeasurable hΩm)
      (Lam * ‖ν'‖ * ‖ν'‖) ((ae_restrict_mem hΩm).mono fun x hx ↦
        ha.norm_point_matrixBilinearForm_le hx ν' ν')).mul (hgrad ν)
  have hR'm : MemLp (fun x ↦ -(f x + ∑ i, ∑ j, G i j x) - ∑ j, T j x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((Lp.memLp f).add (memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
      Lp.memLp (G i j))).neg.sub (memLp_finsetSum _ fun j _ ↦ Lp.memLp (T j))
  obtain ⟨G', -, hG'⟩ := hR.exists_norm_le_lipschitzOnWith_smul hrL hrb hRm hR'm
  refine ⟨G', hG'.congr_ae ?_⟩
  filter_upwards [ae_restrict_mem hΩm] with x hx
  refine (congrArg (fun t ↦ (β ν' ν' x)⁻¹ • t) (hRc x)).trans ?_
  rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hne x hx), one_mul]

end TauCeti.PDE
