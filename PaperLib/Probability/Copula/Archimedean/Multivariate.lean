module

public import PaperLib.NumericalAnalysis.FiniteDifference.IteratedForwardDiff
public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Probability.Copula.Archimedean.StrictLaplace
public import PaperLib.Probability.Copula.Multivariate.Calculus
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# `d`-Monotone Generators, Multivariate Archimedean Copulas, and Concordance Ordering

This module develops `d`-monotone functions and `d`-dimensional Archimedean copulas (McNeil &
Nešlehová 2009; Li & Fang 2015) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
`IsDMonotoneOn` regularity, order monotonicity, complete-monotonicity bridges, and signed iterated
forward-difference inequalities; `IsArchimedeanGenerator` calculus and strict decrease on the
positive support; the generalized inverse `archimedeanInv` with continuity, supremum representation,
and inverse-function derivative for `3 ≤ d`; McNeil–Nešlehová sufficiency constructing
`MultivariateCopula.ofArchimedean`; and `IsSuperadditiveOnIci` with Li–Fang Lemma A.1 concordance
ordering plus exponential, Clayton, and non-strict hinge witnesses.

## Main declarations

* `ProbabilityTheory.IsDMonotoneOn`, `ProbabilityTheory.isDMonotoneOn_iff`,
  `ProbabilityTheory.isDMonotoneOn_def`, `ProbabilityTheory.IsDMonotoneOn.contDiffOn`,
  `ProbabilityTheory.IsDMonotoneOn.mono_order`,
  `ProbabilityTheory.IsDMonotoneOn.neg_one_pow_mul_iterForwardDiff_nonneg`,
  `ProbabilityTheory.isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi`,
  `ProbabilityTheory.IsDMonotoneOn.neg_one_pow_mul_finsetForwardDiff_deriv_nonneg`,
  `ProbabilityTheory.IsDMonotoneOn.neg_one_pow_mul_finsetForwardDiff_deriv_pos`.
* `ProbabilityTheory.IsArchimedeanGenerator`, `ProbabilityTheory.isArchimedeanGenerator_iff`,
  `ProbabilityTheory.isArchimedeanGenerator_def`,
  `ProbabilityTheory.IsArchimedeanGenerator.antitoneOn_Ici`,
  `ProbabilityTheory.IsArchimedeanGenerator.convexOn_Ici`,
  `ProbabilityTheory.IsArchimedeanGenerator.lt_of_lt_of_pos`,
  `ProbabilityTheory.IsArchimedeanGenerator.deriv_lt_zero_of_pos`,
  `ProbabilityTheory.isArchimedeanGenerator_of_isContinuousCompletelyMonotoneOnIoi`.
* `ProbabilityTheory.archimedeanInv`, `ProbabilityTheory.archimedeanInv_eq_strictLaplaceInv`,
  `ProbabilityTheory.apply_archimedeanInv`, `ProbabilityTheory.archimedeanInv_apply_self`,
  `ProbabilityTheory.strictAntiOn_archimedeanInv`, `ProbabilityTheory.continuousOn_archimedeanInv`,
  `ProbabilityTheory.archimedeanInv_eq_sSup_gt`, `ProbabilityTheory.hasDerivAt_archimedeanInv`.
* `ProbabilityTheory.archimedeanCopulaFun`,
  `ProbabilityTheory.isMultivariateCopula_archimedeanCopulaFun`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_subset_apply`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_perm`.
* `ProbabilityTheory.IsSuperadditiveOnIci`, `ProbabilityTheory.isSuperadditiveOnIci_of_convexOn`,
  `ProbabilityTheory.IsSuperadditiveOnIci.sum_le`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_le_of_superadditive`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_expLaplaceGen`,
  `ProbabilityTheory.MultivariateCopula.indep_lt_ofArchimedean_claytonGen`,
  `ProbabilityTheory.isArchimedeanGenerator_hinge_two`,
  `ProbabilityTheory.not_isDMonotoneOn_hinge_three`.

## References

* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic Ordering of Dependent
  Systems under Transformation Models and Archimedean Copulas*, arXiv:2604.26026 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped ContDiff

namespace ProbabilityTheory

/-! ### 1. `d`-Monotone Functions and Iterated Forward Differences -/

/-- A function `f : ℝ → ℝ` is **`d`-monotone** on `I : Set ℝ` (in the sense of McNeil & Nešlehová)
if `2 ≤ d`, `f` is `(d - 2)`-times differentiable on `I`, its derivatives satisfy
`0 ≤ (-1) ^ i * f⁽ⁱ⁾(x)` for all `i ≤ d - 2` and `x ∈ I`, and `x ↦ (-1) ^ (d - 2) * f⁽ᵈ⁻²⁾(x)` is
antitone and convex on `I`. -/
def IsDMonotoneOn (d : ℕ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  2 ≤ d ∧
    (∀ i < d - 2, DifferentiableOn ℝ (iteratedDeriv i f) I) ∧
    (∀ i ≤ d - 2, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ i * iteratedDeriv i f x) ∧
    AntitoneOn (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x) I ∧
    ConvexOn ℝ I (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x)

/-- Defining equivalence for `IsDMonotoneOn`. -/
@[simp, grind =]
theorem isDMonotoneOn_iff {d : ℕ} {I : Set ℝ} {f : ℝ → ℝ} :
    IsDMonotoneOn d I f ↔
      2 ≤ d ∧
        (∀ i < d - 2, DifferentiableOn ℝ (iteratedDeriv i f) I) ∧
        (∀ i ≤ d - 2, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ i * iteratedDeriv i f x) ∧
        AntitoneOn (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x) I ∧
        ConvexOn ℝ I (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x) := Iff.rfl

/-- Definitional unfolding of `IsDMonotoneOn`. -/
theorem isDMonotoneOn_def (d : ℕ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsDMonotoneOn d I f =
      (2 ≤ d ∧
        (∀ i < d - 2, DifferentiableOn ℝ (iteratedDeriv i f) I) ∧
        (∀ i ≤ d - 2, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ i * iteratedDeriv i f x) ∧
        AntitoneOn (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x) I ∧
        ConvexOn ℝ I (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x)) := (rfl)

private lemma contDiffOn_of_differentiableOn_iteratedDeriv {m : ℕ} {I : Set ℝ} {g : ℝ → ℝ}
    (hI : IsOpen I) (hdiff : ∀ i < m, DifferentiableOn ℝ (iteratedDeriv i g) I)
    (hcont : ContinuousOn (iteratedDeriv m g) I) :
    ContDiffOn ℝ m g I := by
  induction m generalizing g with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    simpa [iteratedDeriv_zero] using hcont
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨by simpa [iteratedDeriv_zero] using hdiff 0 (Nat.zero_lt_succ m),
      fun h ↦ by simp at h, ih (fun i hi ↦ ?_) ?_⟩
    · simpa [iteratedDeriv_succ'] using hdiff (i + 1) (Nat.succ_lt_succ hi)
    · simpa [iteratedDeriv_succ'] using hcont

private lemma convex_four_point_nonneg_on {I : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ I φ)
    {y c₁ c₂ : ℝ} (hy : y ∈ I) (hyc : y + c₁ + c₂ ∈ I) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    0 ≤ φ (y + c₁ + c₂) - φ (y + c₁) - φ (y + c₂) + φ y := by
  rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
  · ring_nf; exact le_rfl
  rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
  · ring_nf; exact le_rfl
  have h1 := hφ.secant_mono_aux1 hy hyc (by linarith : y < y + c₁) (by linarith)
  have h2 := hφ.secant_mono_aux1 hy hyc (by linarith : y < y + c₂) (by linarith)
  nlinarith

namespace IsDMonotoneOn

variable {d : ℕ} {I : Set ℝ} {f : ℝ → ℝ}

/-- Every `d`-monotone function has order `2 ≤ d`. -/
theorem two_le (hf : IsDMonotoneOn d I f) : 2 ≤ d := hf.1

/-- Differentiability of `iteratedDeriv i f` on `I` for all `i < d - 2`. -/
theorem differentiableOn_iteratedDeriv (hf : IsDMonotoneOn d I f) {i : ℕ} (hi : i < d - 2) :
    DifferentiableOn ℝ (iteratedDeriv i f) I := hf.2.1 i hi

/-- Alternating derivative signs `0 ≤ (-1) ^ i * f⁽ⁱ⁾(x)` for `i ≤ d - 2` and `x ∈ I`. -/
theorem neg_one_pow_mul_iteratedDeriv_nonneg (hf : IsDMonotoneOn d I f) {i : ℕ} (hi : i ≤ d - 2)
    {x : ℝ} (hx : x ∈ I) : 0 ≤ (-1 : ℝ) ^ i * iteratedDeriv i f x := hf.2.2.1 i hi x hx

/-- Antitonicity of the top signed derivative `x ↦ (-1) ^ (d - 2) * f⁽ᵈ⁻²⁾(x)` on `I`. -/
theorem antitoneOn_top (hf : IsDMonotoneOn d I f) :
    AntitoneOn (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x) I := hf.2.2.2.1

/-- Convexity of the top signed derivative `x ↦ (-1) ^ (d - 2) * f⁽ᵈ⁻²⁾(x)` on `I`. -/
theorem convexOn_top (hf : IsDMonotoneOn d I f) :
    ConvexOn ℝ I (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x) := hf.2.2.2.2

/-- The domain `I` of a `d`-monotone function is convex. -/
theorem convex (hf : IsDMonotoneOn d I f) : Convex ℝ I := hf.convexOn_top.1

/-- Every `d`-monotone function is nonnegative on `I`. -/
theorem nonneg (hf : IsDMonotoneOn d I f) {x : ℝ} (hx : x ∈ I) : 0 ≤ f x := by
  simpa [iteratedDeriv_zero] using hf.neg_one_pow_mul_iteratedDeriv_nonneg (Nat.zero_le _) hx

/-- On an open set `I`, every `d`-monotone function is `C^{d - 2}` on `I` (automatic continuity of
the convex top derivative promotes `(d - 2)`-fold differentiability to `ContDiffOn ℝ (d - 2)`). -/
theorem contDiffOn (hf : IsDMonotoneOn d I f) (hI : IsOpen I) :
    ContDiffOn ℝ (d - 2 : ℕ) f I := by
  have htop_cont : ContinuousOn (fun x ↦ (-1 : ℝ) ^ (d - 2) * iteratedDeriv (d - 2) f x) I := by
    simpa [hI.interior_eq] using hf.convexOn_top.continuousOn_interior
  have hderiv_cont : ContinuousOn (iteratedDeriv (d - 2) f) I :=
    ((continuousOn_const (c := (-1 : ℝ) ^ (d - 2))).mul htop_cont).congr fun x _ ↦ by
      simp only [Pi.mul_apply]; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  exact contDiffOn_of_differentiableOn_iteratedDeriv hI
    (fun i hi ↦ hf.differentiableOn_iteratedDeriv hi) hderiv_cont

private theorem pred_order {m : ℕ} (hm : 2 ≤ m) (hI : IsOpen I) (hf : IsDMonotoneOn (m + 1) I f) :
    IsDMonotoneOn m I f := by
  have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
  let k : ℕ := m - 2
  let g : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ k * iteratedDeriv k f x
  have hdiff_k : DifferentiableOn ℝ (iteratedDeriv k f) I :=
    hf.differentiableOn_iteratedDeriv (by omega)
  have hg_diff : DifferentiableOn ℝ g I := hdiff_k.const_mul ((-1 : ℝ) ^ k)
  have hg_deriv : ∀ x ∈ I,
      deriv g x = -((-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) f x) := fun x hx ↦ by
    have hda : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hdiff_k x hx).differentiableAt (hI.mem_nhds hx)
    rw [(hda.hasDerivAt.const_mul ((-1 : ℝ) ^ k)).deriv, ← iteratedDeriv_succ, pow_succ]; ring
  have hg_anti : AntitoneOn g I :=
    antitoneOn_of_deriv_nonpos hf.convex hg_diff.continuousOn (by rwa [hI.interior_eq])
      fun x hx ↦ by
        rw [hI.interior_eq] at hx
        rw [hg_deriv x hx]
        linarith [hf.neg_one_pow_mul_iteratedDeriv_nonneg (i := k + 1) (by omega) hx]
  have hg_conv : ConvexOn ℝ I g :=
    MonotoneOn.convexOn_of_deriv hf.convex hg_diff.continuousOn (by rwa [hI.interior_eq]) fun x hx
      y hy hxy ↦ by
        rw [hI.interior_eq] at hx hy
        rw [hg_deriv x hx, hg_deriv y hy]
        have htop := hf.antitoneOn_top hx hy hxy
        rw [hsub] at htop; linarith
  exact ⟨hm, fun i hi ↦ hf.differentiableOn_iteratedDeriv (by omega),
    fun i hi x hx ↦ hf.neg_one_pow_mul_iteratedDeriv_nonneg (by omega) hx, hg_anti, hg_conv⟩

/-- **Order monotonicity**: on an open set `I`, `d`-monotonicity implies `d'`-monotonicity for all
`2 ≤ d' ≤ d`. -/
theorem mono_order (hf : IsDMonotoneOn d I f) (hI : IsOpen I) {d' : ℕ} (hd' : 2 ≤ d')
    (hle : d' ≤ d) : IsDMonotoneOn d' I f := by
  induction hle with
  | refl => exact hf
  | @step m hm ih => exact ih (pred_order (hd'.trans hm) hI hf)

/-- On an open set `I`, every `d`-monotone function is antitone on `I`. -/
theorem antitoneOn (hf : IsDMonotoneOn d I f) (hI : IsOpen I) : AntitoneOn f I := by
  simpa [iteratedDeriv_zero] using (hf.mono_order hI le_rfl hf.two_le).antitoneOn_top

/-- On an open set `I`, every `d`-monotone function is convex on `I`. -/
theorem convexOn (hf : IsDMonotoneOn d I f) (hI : IsOpen I) : ConvexOn ℝ I f := by
  simpa [iteratedDeriv_zero] using (hf.mono_order hI le_rfl hf.two_le).convexOn_top

/-- For `3 ≤ d`, a `d`-monotone function has nonpositive derivative on `I`. -/
theorem deriv_nonpos (hf : IsDMonotoneOn d I f) (hd : 3 ≤ d) {x : ℝ} (hx : x ∈ I) :
    deriv f x ≤ 0 := by
  have h := hf.neg_one_pow_mul_iteratedDeriv_nonneg (i := 1) (by omega) hx
  rw [pow_one, iteratedDeriv_one] at h; linarith

/-- On an open set `I`, for `3 ≤ d`, `deriv f` is monotone nondecreasing on `I`. -/
theorem deriv_monotoneOn (hf : IsDMonotoneOn d I f) (hI : IsOpen I) (hd : 3 ≤ d) :
    MonotoneOn (deriv f) I := fun x hx y hy hxy ↦ by
  have hanti := (hf.mono_order hI (by norm_num) hd).antitoneOn_top hx hy hxy
  simp only [show 3 - 2 = 1 by rfl, pow_one, iteratedDeriv_one] at hanti; linarith

/-- On an open set `I`, for `3 ≤ d`, `deriv f` is concave on `I`. -/
theorem deriv_concaveOn (hf : IsDMonotoneOn d I f) (hI : IsOpen I) (hd : 3 ≤ d) :
    ConcaveOn ℝ I (deriv f) := by
  have hneg : ConvexOn ℝ I (fun x ↦ -deriv f x) := by
    simpa [show 3 - 2 = 1 by rfl, iteratedDeriv_one] using
      (hf.mono_order hI (by norm_num) hd).convexOn_top
  refine ⟨hneg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hneg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢; linarith

/-- **McNeil–Nešlehová alternating-sign forward difference inequality** on an arbitrary open set
`I`: if `f` is `d`-monotone on open `I`, `[a, a + ∑ i, h i] ⊆ I`, and `h i ≥ 0`, then
`0 ≤ (-1) ^ d * iterForwardDiff h f a`. -/
theorem neg_one_pow_mul_iterForwardDiff_nonneg_on (hf : IsDMonotoneOn d I f) (hI : IsOpen I)
    {a : ℝ} {h : Fin d → ℝ} (hsub : Set.Icc a (a + ∑ i, h i) ⊆ I) (hh : ∀ i, 0 ≤ h i) :
    0 ≤ (-1 : ℝ) ^ d * FiniteDifference.iterForwardDiff h f a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf.two_le
  have hcd : ContDiffOn ℝ (k : ℕ) f I := by
    simpa [Nat.add_sub_cancel] using hf.contDiffOn hI
  let c₁ : ℝ := h (Fin.last (k + 1))
  let h1 : Fin (k + 1) → ℝ := Fin.init h
  let c₂ : ℝ := h1 (Fin.last k)
  let h0 : Fin k → ℝ := Fin.init h1
  have hc₁ : 0 ≤ c₁ := hh (Fin.last (k + 1))
  have hc₂ : 0 ≤ c₂ := hh (Fin.last k).castSucc
  have hh0 : ∀ j : Fin k, 0 ≤ h0 j := fun j ↦ hh j.castSucc.castSucc
  have hsum_eq : ∑ i : Fin (k + 2), h i = (∑ j : Fin k, h0 j) + c₂ + c₁ := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
  let g₂ : ℝ → ℝ := FiniteDifference.forwardDiffStep c₂ (FiniteDifference.forwardDiffStep c₁ f)
  have hiter : FiniteDifference.iterForwardDiff h f a =
      FiniteDifference.iterForwardDiff h0 g₂ a := by
    rw [FiniteDifference.iterForwardDiff_succ, FiniteDifference.forwardDiffStep_iterForwardDiff,
      FiniteDifference.iterForwardDiff_succ, FiniteDifference.forwardDiffStep_iterForwardDiff]
  let s' : Set ℝ :=
    I ∩ ((fun x ↦ x + c₁) ⁻¹' I) ∩ ((fun x ↦ x + c₂) ⁻¹' I) ∩ ((fun x ↦ x + c₁ + c₂) ⁻¹' I)
  have hs'_open : IsOpen s' :=
    ((hI.inter (hI.preimage (by fun_prop))).inter (hI.preimage (by fun_prop))).inter
      (hI.preimage (by fun_prop))
  have hsub' : Set.Icc a (a + ∑ j : Fin k, h0 j) ⊆ s' := fun y hy ↦
    ⟨⟨⟨hsub ⟨hy.1, by linarith [hy.2, hsum_eq]⟩,
      hsub ⟨by linarith [hy.1], by linarith [hy.2, hsum_eq]⟩⟩,
      hsub ⟨by linarith [hy.1], by linarith [hy.2, hsum_eq]⟩⟩,
      hsub ⟨by linarith [hy.1], by linarith [hy.2, hsum_eq]⟩⟩
  have hg₂_eq : g₂ = fun x ↦ f (x + c₁ + c₂) - f (x + c₁) - f (x + c₂) + f x := by
    ext x
    simp only [g₂, FiniteDifference.forwardDiffStep_apply, add_right_comm x c₂ c₁]
    ring
  have hcd_g₂ : ContDiffOn ℝ k g₂ s' := by
    rw [hg₂_eq]
    have h1' : ContDiffOn ℝ k (fun x ↦ f (x + c₁ + c₂)) s' :=
      hcd.comp ((contDiffOn_id.add contDiffOn_const).add contDiffOn_const) fun _ hx ↦ hx.2
    have h2' : ContDiffOn ℝ k (fun x ↦ f (x + c₁)) s' :=
      hcd.comp (contDiffOn_id.add contDiffOn_const) fun _ hx ↦ hx.1.1.2
    have h3' : ContDiffOn ℝ k (fun x ↦ f (x + c₂)) s' :=
      hcd.comp (contDiffOn_id.add contDiffOn_const) fun _ hx ↦ hx.1.2
    exact ((h1'.sub h2').sub h3').add (hcd.mono fun _ hx ↦ hx.1.1.1)
  have hderiv_g₂ : ∀ y ∈ s',
      iteratedDeriv k g₂ y =
        iteratedDeriv k f (y + c₁ + c₂) - iteratedDeriv k f (y + c₁) -
          iteratedDeriv k f (y + c₂) + iteratedDeriv k f y := fun y hy ↦ by
    rw [hg₂_eq]
    have hc12 : ContDiffAt ℝ k (fun z ↦ f (z + (c₁ + c₂))) y :=
      (hcd.contDiffAt (hI.mem_nhds (by simpa [add_assoc] using hy.2))).comp y
        (contDiffAt_id.add contDiffAt_const)
    have hc1 : ContDiffAt ℝ k (fun z ↦ f (z + c₁)) y :=
      (hcd.contDiffAt (hI.mem_nhds hy.1.1.2)).comp y (contDiffAt_id.add contDiffAt_const)
    have hc2 : ContDiffAt ℝ k (fun z ↦ f (z + c₂)) y :=
      (hcd.contDiffAt (hI.mem_nhds hy.1.2)).comp y (contDiffAt_id.add contDiffAt_const)
    have hc0 : ContDiffAt ℝ k f y := hcd.contDiffAt (hI.mem_nhds hy.1.1.1)
    have hrew : (fun z ↦ f (z + c₁ + c₂) - f (z + c₁) - f (z + c₂) + f z) =
        fun z ↦ ((f (z + (c₁ + c₂)) - f (z + c₁)) - f (z + c₂)) + f z := by
      ext z; rw [add_assoc]
    rw [hrew, iteratedDeriv_fun_add ((hc12.sub hc1).sub hc2) hc0,
      iteratedDeriv_fun_sub (hc12.sub hc1) hc2, iteratedDeriv_fun_sub hc12 hc1,
      iteratedDeriv_comp_add_const, iteratedDeriv_comp_add_const, iteratedDeriv_comp_add_const]
    simp only [← add_assoc]
  rw [hiter]
  refine FiniteDifference.mul_iterForwardDiff_nonneg hs'_open hsub' hh0 hcd_g₂ fun y hy ↦ ?_
  have hys' := hsub' hy
  rw [hderiv_g₂ y hys', show (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k by rw [pow_add]; norm_num]
  have hconv : ConvexOn ℝ I (fun x ↦ (-1 : ℝ) ^ k * iteratedDeriv k f x) := by
    simpa [Nat.add_sub_cancel] using hf.convexOn_top
  linarith [convex_four_point_nonneg_on hconv hys'.1.1.1 hys'.2 hc₁ hc₂]

/-- On `(0, ∞)`, every `d`-monotone function satisfies `0 ≤ (-1) ^ d * iterForwardDiff h f a` for
every `a > 0` and every nonnegative step tuple `h : Fin d → ℝ`. -/
theorem neg_one_pow_mul_iterForwardDiff_nonneg (hf : IsDMonotoneOn d (Set.Ioi 0) f)
    {a : ℝ} (ha : 0 < a) {h : Fin d → ℝ} (hh : ∀ i, 0 ≤ h i) :
    0 ≤ (-1 : ℝ) ^ d * FiniteDifference.iterForwardDiff h f a :=
  hf.neg_one_pow_mul_iterForwardDiff_nonneg_on isOpen_Ioi (fun _ hy ↦ ha.trans_le hy.1) hh

/-- Signed `Finset`-indexed forward difference of `deriv f` for a `d`-monotone function on `(0, ∞)`
with `S.card + 3 ≤ d`. -/
theorem neg_one_pow_mul_finsetForwardDiff_deriv_nonneg {ι : Type*}
    (hf : IsDMonotoneOn d (Set.Ioi 0) f) {S : Finset ι} (hk : S.card + 3 ≤ d)
    {a : ℝ} (ha : 0 < a) {t : ι → ℝ} (ht : ∀ i ∈ S, 0 ≤ t i) :
    0 ≤ (-1 : ℝ) ^ (S.card + 1) * FiniteDifference.finsetForwardDiff S t (deriv f) a := by
  have hcd : ContDiffOn ℝ (S.card : ℕ) (deriv f) (Set.Ioi 0) :=
    (hf.contDiffOn isOpen_Ioi).deriv_of_isOpen isOpen_Ioi
      (by exact_mod_cast (by omega : S.card + 1 ≤ d - 2))
  refine FiniteDifference.mul_finsetForwardDiff_nonneg S isOpen_Ioi (fun _ hy ↦ ha.trans_le hy.1)
    ht hcd fun y hy ↦ ?_
  rw [← iteratedDeriv_succ']
  exact hf.neg_one_pow_mul_iteratedDeriv_nonneg (by omega) (ha.trans_le hy.1)

/-- Sharp boundary-order signed `Finset` forward difference of `deriv f`: for nonempty `S` with
`S.card + 2 ≤ d`, `0 ≤ (-1) ^ (S.card + 1) * finsetForwardDiff S t (deriv f) a` without requiring
existence of `f^{(S.card + 1)}`. -/
theorem neg_one_pow_mul_finsetForwardDiff_deriv_nonneg_of_nonempty {ι : Type*}
    (hf : IsDMonotoneOn d (Set.Ioi 0) f) {S : Finset ι} (hS : S.Nonempty) (hk : S.card + 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {t : ι → ℝ} (ht : ∀ i ∈ S, 0 ≤ t i) :
    0 ≤ (-1 : ℝ) ^ (S.card + 1) * FiniteDifference.finsetForwardDiff S t (deriv f) a := by
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hf' : IsDMonotoneOn (S.card + 2) (Set.Ioi 0) f :=
    hf.mono_order isOpen_Ioi (by omega) hk
  have hcd_f : ContDiffOn ℝ (S.card : ℕ) f (Set.Ioi 0) := by
    simpa [Nat.add_sub_cancel] using hf'.contDiffOn isOpen_Ioi
  have hcd_neg : ContDiffOn ℝ (S.card - 1 : ℕ) (fun x ↦ -deriv f x) (Set.Ioi 0) :=
    (hcd_f.deriv_of_isOpen isOpen_Ioi (by exact_mod_cast (by omega : S.card - 1 + 1 ≤ S.card))).neg
  have hanti : AntitoneOn
      (fun y ↦ (-1 : ℝ) ^ (S.card - 1) * iteratedDeriv (S.card - 1) (fun x ↦ -deriv f x) y)
      (Set.Ioi 0) := by
    have heq : (fun y ↦ (-1 : ℝ) ^ (S.card - 1) *
        iteratedDeriv (S.card - 1) (fun x ↦ -deriv f x) y) =
        fun y ↦ (-1 : ℝ) ^ S.card * iteratedDeriv S.card f y := by
      ext y
      rw [iteratedDeriv_fun_neg, ← iteratedDeriv_succ', show S.card - 1 + 1 = S.card by omega]
      have hpow : (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ (S.card - 1) * (-1 : ℝ) := by
        rw [← pow_succ, show S.card - 1 + 1 = S.card by omega]
      rw [hpow]; ring
    rw [heq]; simpa [Nat.add_sub_cancel] using hf'.antitoneOn_top
  have hres := FiniteDifference.neg_one_pow_mul_finsetForwardDiff_nonneg_of_antitoneOn hS
    isOpen_Ioi (fun _ hy ↦ ha.trans_le hy.1) ht hcd_neg hanti
  rw [FiniteDifference.finsetForwardDiff_neg] at hres
  rw [pow_succ]; linarith

/-- Strict positivity of the signed `Finset`-indexed forward difference of `deriv f` for a
`d`-monotone function on `(0, ∞)` with `S.card + 3 ≤ d`, positive steps `t i > 0`, and strictly
positive signed `(S.card + 1)`-th derivative on `[a, a + ∑ i ∈ S, t i]`. -/
theorem neg_one_pow_mul_finsetForwardDiff_deriv_pos {ι : Type*}
    (hf : IsDMonotoneOn d (Set.Ioi 0) f) {S : Finset ι} (hk : S.card + 3 ≤ d)
    {a : ℝ} (ha : 0 < a) {t : ι → ℝ} (ht : ∀ i ∈ S, 0 < t i)
    (hpos : ∀ y ∈ Set.Icc a (a + ∑ i ∈ S, t i),
      0 < (-1 : ℝ) ^ (S.card + 1) * iteratedDeriv (S.card + 1) f y) :
    0 < (-1 : ℝ) ^ (S.card + 1) * FiniteDifference.finsetForwardDiff S t (deriv f) a := by
  have hcd : ContDiffOn ℝ (S.card : ℕ) (deriv f) (Set.Ioi 0) :=
    (hf.contDiffOn isOpen_Ioi).deriv_of_isOpen isOpen_Ioi
      (by exact_mod_cast (by omega : S.card + 1 ≤ d - 2))
  have ha_mem : a ∈ Set.Icc a (a + ∑ i ∈ S, t i) :=
    ⟨le_rfl, le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ (ht i hi).le)⟩
  refine FiniteDifference.mul_finsetForwardDiff_pos_of_exists S isOpen_Ioi
    (fun _ hy ↦ ha.trans_le hy.1) ht hcd
    (fun y hy ↦ by rw [← iteratedDeriv_succ']; exact (hpos y hy).le)
    ⟨a, ha_mem, by rw [← iteratedDeriv_succ']; exact hpos a ha_mem⟩

end IsDMonotoneOn

private lemma iteratedDeriv_add_eq (n m : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv n (iteratedDeriv m f) = iteratedDeriv (n + m) f := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma contDiffOn_iteratedDeriv_of_infty {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ ∞ f I) (m : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv m f) I := by
  induction m generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih => simpa [iteratedDeriv_succ'] using ih (hf.deriv_of_isOpen hI (by simp))

/-- Every function completely monotone on `(0, ∞)` is `d`-monotone on `(0, ∞)` for all `2 ≤ d`. -/
theorem isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi {d : ℕ} {f : ℝ → ℝ} (hd : 2 ≤ d)
    (hf : TauCeti.IsCompletelyMonotoneOnIoi f) : IsDMonotoneOn d (Set.Ioi 0) f := by
  let m : ℕ := d - 2
  have hcm_m : TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ (-1 : ℝ) ^ m * iteratedDeriv m f x) := by
    refine ⟨(contDiffOn_iteratedDeriv_of_infty isOpen_Ioi hf.contDiffOn m).const_smul
        ((-1 : ℝ) ^ m), fun n t ht ↦ ?_⟩
    rw [show (fun x ↦ (-1 : ℝ) ^ m * iteratedDeriv m f x) =
        ((-1 : ℝ) ^ m) • iteratedDeriv m f from rfl,
      iteratedDeriv_const_smul_field, iteratedDeriv_add_eq, smul_eq_mul, ← mul_assoc, ← pow_add]
    exact hf.neg_one_pow_mul_iteratedDeriv_nonneg (n + m) ht
  refine ⟨hd, fun i _ ↦
      (contDiffOn_iteratedDeriv_of_infty isOpen_Ioi hf.contDiffOn i).differentiableOn (by simp),
    fun i _ x hx ↦ hf.neg_one_pow_mul_iteratedDeriv_nonneg i hx, ?_, hcm_m.convexOn⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcm_m.contDiffOn.continuousOn
    (by simpa [interior_Ioi] using hcm_m.contDiffOn.differentiableOn (by simp)) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact hcm_m.deriv_nonpos hx

/-! ### 2. `d`-Dimensional Archimedean Generators -/

/-- A function `ψ : ℝ → ℝ` is a **`d`-dimensional Archimedean generator** if it is continuous on
`[0, ∞)`, satisfies `ψ 0 = 1` and `ψ(t) → 0` as `t → ∞`, and is `d`-monotone on `(0, ∞)`. -/
def IsArchimedeanGenerator (d : ℕ) (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧ ψ 0 = 1 ∧ Tendsto ψ atTop (𝓝 0) ∧ IsDMonotoneOn d (Set.Ioi 0) ψ

/-- Defining equivalence for `IsArchimedeanGenerator`. -/
@[simp, grind =]
theorem isArchimedeanGenerator_iff {d : ℕ} {ψ : ℝ → ℝ} :
    IsArchimedeanGenerator d ψ ↔
      ContinuousOn ψ (Set.Ici 0) ∧ ψ 0 = 1 ∧ Tendsto ψ atTop (𝓝 0) ∧
        IsDMonotoneOn d (Set.Ioi 0) ψ := Iff.rfl

/-- Definitional unfolding of `IsArchimedeanGenerator`. -/
theorem isArchimedeanGenerator_def (d : ℕ) (ψ : ℝ → ℝ) :
    IsArchimedeanGenerator d ψ =
      (ContinuousOn ψ (Set.Ici 0) ∧ ψ 0 = 1 ∧ Tendsto ψ atTop (𝓝 0) ∧
        IsDMonotoneOn d (Set.Ioi 0) ψ) := (rfl)

namespace IsArchimedeanGenerator

variable {d : ℕ} {ψ : ℝ → ℝ}

/-- Continuity of an Archimedean generator on `[0, ∞)`. -/
theorem continuousOn (hψ : IsArchimedeanGenerator d ψ) : ContinuousOn ψ (Set.Ici 0) := hψ.1

/-- Boundary normalization `ψ 0 = 1`. -/
theorem map_zero (hψ : IsArchimedeanGenerator d ψ) : ψ 0 = 1 := hψ.2.1

/-- Decay `ψ(t) → 0` as `t → ∞`. -/
theorem tendsto_atTop (hψ : IsArchimedeanGenerator d ψ) : Tendsto ψ atTop (𝓝 0) := hψ.2.2.1

/-- `d`-monotonicity of `ψ` on `(0, ∞)`. -/
theorem isDMonotoneOn (hψ : IsArchimedeanGenerator d ψ) : IsDMonotoneOn d (Set.Ioi 0) ψ :=
  hψ.2.2.2

/-- Every `d`-dimensional Archimedean generator has order `2 ≤ d`. -/
theorem two_le (hψ : IsArchimedeanGenerator d ψ) : 2 ≤ d := hψ.isDMonotoneOn.two_le

/-- Order monotonicity for Archimedean generators: `2 ≤ d' ≤ d`. -/
theorem mono_order (hψ : IsArchimedeanGenerator d ψ) {d' : ℕ} (hd' : 2 ≤ d') (hle : d' ≤ d) :
    IsArchimedeanGenerator d' ψ :=
  ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ.isDMonotoneOn.mono_order isOpen_Ioi hd' hle⟩

/-- Every Archimedean generator is antitone on `[0, ∞)`. -/
theorem antitoneOn_Ici (hψ : IsArchimedeanGenerator d ψ) : AntitoneOn ψ (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with hx0 | hx_pos
  · subst hx0
    rcases eq_or_lt_of_le (mem_Ici.mp hy) with hy0 | hy_pos
    · subst hy0; exact le_rfl
    · have htend : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (ψ 0)) :=
        (hψ.continuousOn 0 le_rfl).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ y ≤ ψ t :=
        ((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hy_pos)).and
          (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ ht)).mono fun t ⟨hty, ht0⟩ ↦
            hψ.isDMonotoneOn.antitoneOn isOpen_Ioi ht0 hy_pos hty.le
      exact ge_of_tendsto htend hev
  · exact hψ.isDMonotoneOn.antitoneOn isOpen_Ioi hx_pos (hx_pos.trans_le hxy) hxy

/-- Every Archimedean generator is convex on `[0, ∞)`. -/
theorem convexOn_Ici (hψ : IsArchimedeanGenerator d ψ) : ConvexOn ℝ (Set.Ici 0) ψ := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconv := hψ.isDMonotoneOn.convexOn isOpen_Ioi
  have hxy_mem : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have htend_shift (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun ε : ℝ ↦ ψ (z + ε)) (𝓝[>] 0) (𝓝 (ψ z)) := by
    have hlim : Tendsto (fun ε : ℝ ↦ z + ε) (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous (fun ε : ℝ ↦ z + ε) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hadd : Tendsto (fun ε : ℝ ↦ z + ε) (𝓝[>] 0) (𝓝[Set.Ici 0] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
          change 0 ≤ z + ε; linarith [mem_Ioi.mp hε])
    exact (hψ.continuousOn z hz).tendsto.comp hadd
  refine le_of_tendsto_of_tendsto (htend_shift (a * x + b * y) hxy_mem)
    (((htend_shift x hx).const_mul a).add ((htend_shift y hy).const_mul b))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_)
  have hε_pos : 0 < ε := hε
  have hcomb : a * (x + ε) + b * (y + ε) = (a * x + b * y) + ε := by
    calc a * (x + ε) + b * (y + ε) = a * x + b * y + (a + b) * ε := by ring
      _ = (a * x + b * y) + ε := by rw [hab, one_mul]
  simpa [smul_eq_mul, hcomb] using hconv.2 (show 0 < x + ε by linarith [mem_Ici.mp hx])
    (show 0 < y + ε by linarith [mem_Ici.mp hy]) ha hb hab

/-- Nonnegativity `0 ≤ ψ t` on `[0, ∞)`. -/
theorem apply_nonneg (hψ : IsArchimedeanGenerator d ψ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hψ.map_zero]; exact zero_le_one
  · exact hψ.isDMonotoneOn.nonneg ht_pos

/-- Upper bound `ψ t ≤ 1` on `[0, ∞)`. -/
theorem apply_le_one (hψ : IsArchimedeanGenerator d ψ) {t : ℝ} (ht : 0 ≤ t) : ψ t ≤ 1 :=
  hψ.map_zero ▸ hψ.antitoneOn_Ici le_rfl ht ht

/-- Range inclusion `ψ t ∈ [0, 1]` for every `t ≥ 0`. -/
theorem apply_mem_Icc (hψ : IsArchimedeanGenerator d ψ) {t : ℝ} (ht : 0 ≤ t) :
    ψ t ∈ Set.Icc (0 : ℝ) 1 := ⟨hψ.apply_nonneg ht, hψ.apply_le_one ht⟩

/-- Surjectivity onto `(0, 1]`: every `v ∈ (0, 1]` is attained by `ψ` on `[0, ∞)`. -/
theorem Ioc_subset_image_Ici (hψ : IsArchimedeanGenerator d ψ) :
    Set.Ioc (0 : ℝ) 1 ⊆ ψ '' Set.Ici 0 := by
  have hsub := isPreconnected_Ici.intermediate_value_Ioc (self_mem_Ici (a := (0 : ℝ)))
    (le_principal_iff.mpr (Ici_mem_atTop 0)) hψ.continuousOn hψ.tendsto_atTop
  rwa [hψ.map_zero] at hsub

/-- **Strict decrease on the positive support**: if `0 ≤ s < t` and `0 < ψ s`, then `ψ t < ψ s`. -/
theorem lt_of_lt_of_pos (hψ : IsArchimedeanGenerator d ψ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hpos : 0 < ψ s) : ψ t < ψ s := by
  by_contra hge
  push Not at hge
  have heq : ψ t = ψ s := le_antisymm (hψ.antitoneOn_Ici hs (hs.trans hst.le) hst.le) hge
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hψ.tendsto_atTop).2 (ψ s) hpos)
  set u : ℝ := max M (t + 1)
  have htu : t < u := lt_of_lt_of_le (by linarith) (le_max_right M (t + 1))
  have hsu : 0 < u - s := by linarith
  have hψu : ψ u < ψ s := hM u (le_max_left M (t + 1))
  have hconv := hψ.convexOn_Ici.2 hs (hs.trans (hst.trans htu).le)
    (div_nonneg (sub_nonneg.mpr htu.le) hsu.le) (div_nonneg (sub_nonneg.mpr hst.le) hsu.le)
    (by rw [← add_div]; field_simp [hsu.ne']; ring)
  simp only [smul_eq_mul] at hconv
  have hcomb : (u - t) / (u - s) * s + (t - s) / (u - s) * u = t := by
    field_simp [hsu.ne']; ring
  rw [hcomb, heq] at hconv
  have h1 : (t - s) / (u - s) * ψ u < (t - s) / (u - s) * ψ s :=
    mul_lt_mul_of_pos_left hψu (div_pos (sub_pos.mpr hst) hsu)
  have h2 : (u - t) / (u - s) * ψ s + (t - s) / (u - s) * ψ s = ψ s := by
    field_simp [hsu.ne']; ring
  linarith

/-- For `3 ≤ d`, `deriv ψ t < 0` at every `t > 0` where `ψ t > 0`. -/
theorem deriv_lt_zero_of_pos (hψ : IsArchimedeanGenerator d ψ) (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t)
    (hpos : 0 < ψ t) : deriv ψ t < 0 := by
  refine lt_of_le_of_ne (hψ.isDMonotoneOn.deriv_nonpos hd ht) fun hzero ↦ ?_
  have hderiv_zero : ∀ u : ℝ, t ≤ u → deriv ψ u = 0 := fun u htu ↦ by
    have hu_pos : 0 < u := ht.trans_le htu
    exact le_antisymm (hψ.isDMonotoneOn.deriv_nonpos hd hu_pos)
      (hzero ▸ hψ.isDMonotoneOn.deriv_monotoneOn isOpen_Ioi hd ht hu_pos htu)
  have hconst : ∀ u : ℝ, t < u → ψ u = ψ t := fun u htu ↦ by
    have hdiff : DifferentiableOn ℝ ψ (Set.Ioo t u) :=
      (hψ.isDMonotoneOn.differentiableOn_iteratedDeriv (i := 0) (by omega)).mono fun x hx ↦
        ht.trans hx.1
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope ψ htu
      (hψ.continuousOn.mono fun x hx ↦ ht.le.trans hx.1) hdiff
    rw [hderiv_zero c hc.1.le, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with hsub | hden <;> linarith
  have hlim : Tendsto ψ atTop (𝓝 (ψ t)) :=
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨t + 1, fun u hu ↦ (hconst u (by linarith)).symm⟩)
  linarith [tendsto_nhds_unique hlim hψ.tendsto_atTop]

end IsArchimedeanGenerator

/-- Every normalized closed-half-line completely monotone function decaying to `0` at infinity is a
`d`-dimensional Archimedean generator for all `2 ≤ d`. -/
theorem isArchimedeanGenerator_of_isContinuousCompletelyMonotoneOnIoi {d : ℕ} {ψ : ℝ → ℝ}
    (hd : 2 ≤ d) (h0 : ψ 0 = 1) (hlim : Tendsto ψ atTop (𝓝 0))
    (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi ψ) : IsArchimedeanGenerator d ψ :=
  ⟨hcm.continuousOn, h0, hlim,
    isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi hd hcm.isCompletelyMonotoneOnIoi⟩

/-- Every strict Laplace-type generator is a `2`-dimensional Archimedean generator. -/
theorem IsStrictLaplaceGenerator.isArchimedeanGenerator_two {ψ : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) : IsArchimedeanGenerator 2 ψ := by
  refine ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, le_rfl, fun _ hi ↦ by omega,
    fun i hi x hx ↦ ?_, ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    simpa [iteratedDeriv_zero] using (hψ.apply_pos (mem_Ioi.mp hx).le).le
  · simpa [iteratedDeriv_zero] using hψ.antitoneOn.mono Ioi_subset_Ici_self
  · simpa [iteratedDeriv_zero] using hψ.convexOn.subset Ioi_subset_Ici_self (convex_Ioi 0)

/-! ### 3. Generalized Inverse of a `d`-Dimensional Archimedean Generator -/

/-- The **generalized inverse** `ψ⁻¹(v) = inf {x ∈ [0, ∞) | ψ(x) ≤ v}` of an Archimedean
generator `ψ`. -/
def archimedeanInv (ψ : ℝ → ℝ) (v : ℝ) : ℝ := sInf {x ∈ Set.Ici (0 : ℝ) | ψ x ≤ v}

/-- Definitional unfolding of `archimedeanInv`. -/
theorem archimedeanInv_def (ψ : ℝ → ℝ) (v : ℝ) :
    archimedeanInv ψ v = sInf {x ∈ Set.Ici (0 : ℝ) | ψ x ≤ v} := (rfl)

/-- `archimedeanInv` coincides with `strictLaplaceInv`. -/
theorem archimedeanInv_eq_strictLaplaceInv (ψ : ℝ → ℝ) (v : ℝ) :
    archimedeanInv ψ v = strictLaplaceInv ψ v := by
  rw [archimedeanInv_def, strictLaplaceInv_def]

private lemma archimedeanSublevel_bddBelow (ψ : ℝ → ℝ) (v : ℝ) :
    BddBelow {x ∈ Set.Ici (0 : ℝ) | ψ x ≤ v} := ⟨0, fun _ hx ↦ hx.1⟩

private lemma archimedeanSublevel_nonempty {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    {v : ℝ} (hv : 0 < v) : Set.Nonempty {x ∈ Set.Ici (0 : ℝ) | ψ x ≤ v} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hψ.tendsto_atTop).2 v hv)
  exact ⟨max M 0, le_max_right M 0, (hM (max M 0) (le_max_left M 0)).le⟩

/-- Nonnegativity `0 ≤ archimedeanInv ψ v` for every `v > 0`. -/
theorem archimedeanInv_nonneg {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ) {v : ℝ}
    (hv : 0 < v) : 0 ≤ archimedeanInv ψ v :=
  le_csInf (archimedeanSublevel_nonempty hψ hv) fun _ hx ↦ hx.1

/-- Left-inversion `archimedeanInv ψ (ψ t) = t` at every `t ≥ 0` where `ψ t > 0`. -/
theorem archimedeanInv_apply_self {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ) {t : ℝ}
    (ht : 0 ≤ t) (hpos : 0 < ψ t) : archimedeanInv ψ (ψ t) = t := by
  rw [archimedeanInv_def]
  refine le_antisymm (csInf_le (archimedeanSublevel_bddBelow ψ (ψ t)) ⟨ht, le_rfl⟩)
    (le_csInf ⟨t, ht, le_rfl⟩ fun x ⟨hx, hle⟩ ↦ ?_)
  by_contra hlt; push Not at hlt
  have hpos_x : 0 < ψ x := hpos.trans_le (hψ.antitoneOn_Ici hx ht hlt.le)
  exact (hψ.lt_of_lt_of_pos hx hlt hpos_x).not_ge hle

/-- Boundary value `archimedeanInv ψ 1 = 0`. -/
theorem archimedeanInv_one {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ) :
    archimedeanInv ψ 1 = 0 := by
  simpa [hψ.map_zero] using archimedeanInv_apply_self hψ le_rfl (by rw [hψ.map_zero]; norm_num)

/-- Right-inversion `ψ (archimedeanInv ψ v) = v` on `(0, 1]`. -/
theorem apply_archimedeanInv {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ) {v : ℝ}
    (hv : v ∈ Set.Ioc (0 : ℝ) 1) : ψ (archimedeanInv ψ v) = v := by
  obtain ⟨t, ht, rfl⟩ := hψ.Ioc_subset_image_Ici hv
  rw [archimedeanInv_apply_self hψ ht hv.1]

/-- Strict positivity `0 < archimedeanInv ψ v` on `(0, 1)`. -/
theorem archimedeanInv_pos {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ) {v : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) : 0 < archimedeanInv ψ v := by
  refine lt_of_le_of_ne' (archimedeanInv_nonneg hψ hv.1) fun h0 ↦ hv.2.ne ?_
  have := congrArg ψ h0
  rwa [apply_archimedeanInv hψ ⟨hv.1, hv.2.le⟩, hψ.map_zero] at this

/-- Strict decrease of `archimedeanInv ψ` on `(0, 1]`. -/
theorem strictAntiOn_archimedeanInv {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ) :
    StrictAntiOn (archimedeanInv ψ) (Set.Ioc 0 1) := fun _ hv₁ _ hv₂ hlt ↦ by
  by_contra hge; push Not at hge
  have hanti := hψ.antitoneOn_Ici (archimedeanInv_nonneg hψ hv₁.1)
    (archimedeanInv_nonneg hψ hv₂.1) hge
  rw [apply_archimedeanInv hψ hv₁, apply_archimedeanInv hψ hv₂] at hanti; linarith

/-- Continuity of `archimedeanInv ψ` on `(0, 1]`. -/
theorem continuousOn_archimedeanInv {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ) :
    ContinuousOn (archimedeanInv ψ) (Set.Ioc 0 1) := by
  intro v hv
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set t : ℝ := archimedeanInv ψ v
  have ht0 : 0 ≤ t := archimedeanInv_nonneg hψ hv.1
  have hψt : ψ t = v := apply_archimedeanInv hψ hv
  set t₂ : ℝ := t + ε / 2 with ht₂
  have hψt₂_lt : ψ t₂ < v := hψt ▸ hψ.lt_of_lt_of_pos ht0 (by linarith) (hψt.symm ▸ hv.1)
  have hupper : ∀ w ∈ Set.Ioc (0 : ℝ) 1, ψ t₂ < w → archimedeanInv ψ w < t + ε := fun w _ hlt ↦ by
    have hle : archimedeanInv ψ w ≤ t₂ :=
      csInf_le (archimedeanSublevel_bddBelow ψ w) ⟨Set.mem_Ici.mpr (by linarith), hlt.le⟩
    linarith
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · refine ⟨v - ψ t₂, sub_pos.mpr hψt₂_lt, fun w hw hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt := hupper w hw (by linarith [(abs_lt.mp hdist).1])
    have hnn := archimedeanInv_nonneg hψ hw.1
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  · set t₁ : ℝ := max 0 (t - ε / 2)
    have ht₁_nn : 0 ≤ t₁ := le_max_left 0 _
    have ht₁_lt : t₁ < t := max_lt ht_pos (by linarith)
    have hψt₁_pos : 0 < ψ t₁ :=
      hv.1.trans_le (hψt ▸ hψ.antitoneOn_Ici ht₁_nn ht0 ht₁_lt.le)
    have hv_lt_ψt₁ : v < ψ t₁ := hψt ▸ hψ.lt_of_lt_of_pos ht₁_nn ht₁_lt hψt₁_pos
    have hψt₁_mem : ψ t₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hψt₁_pos, hψ.apply_le_one ht₁_nn⟩
    refine ⟨min (v - ψ t₂) (ψ t₁ - v), lt_min (sub_pos.mpr hψt₂_lt) (sub_pos.mpr hv_lt_ψt₁),
      fun w hw hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hd1 : w - v < ψ t₁ - v := (abs_lt.mp hdist).2.trans_le (min_le_right _ _)
    have hd2 : -(v - ψ t₂) < w - v := (neg_le_neg (min_le_left _ _)).trans_lt (abs_lt.mp hdist).1
    have hlt_hi := hupper w hw (by linarith)
    have hlt_lo : t₁ < archimedeanInv ψ w := by
      have hinv := strictAntiOn_archimedeanInv hψ hw hψt₁_mem (by linarith)
      rwa [archimedeanInv_apply_self hψ ht₁_nn hψt₁_pos] at hinv
    have ht_sub : t - ε / 2 ≤ t₁ := le_max_right 0 _
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Supremum characterization `archimedeanInv ψ v = sSup {x ∈ [0, ∞) | v < ψ x}` on `(0, 1)`. -/
theorem archimedeanInv_eq_sSup_gt {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ) {v : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    archimedeanInv ψ v = sSup {x ∈ Set.Ici (0 : ℝ) | v < ψ x} := by
  set S : Set ℝ := {x ∈ Set.Ici (0 : ℝ) | v < ψ x}
  set t : ℝ := archimedeanInv ψ v
  have ht_pos : 0 < t := archimedeanInv_pos hψ hv
  have hψt : ψ t = v := apply_archimedeanInv hψ ⟨hv.1, hv.2.le⟩
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa [hψ.map_zero] using hv.2⟩
  have hS_ub : ∀ x ∈ S, x ≤ t := fun x ⟨hx, hlt⟩ ↦ by
    by_contra hgt; push Not at hgt
    linarith [hψ.antitoneOn_Ici ht_pos.le hx hgt.le]
  have hS_bdd : BddAbove S := ⟨t, hS_ub⟩
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  by_contra hlt; push Not at hlt
  have h0_le : 0 ≤ sSup S := le_csSup hS_bdd ⟨le_rfl, by simpa [hψ.map_zero] using hv.2⟩
  set m : ℝ := (sSup S + t) / 2 with hm
  have hm_nn : 0 ≤ m := by linarith
  have hm_lt : m < t := by linarith
  have hψm_pos : 0 < ψ m := hv.1.trans_le (hψt ▸ hψ.antitoneOn_Ici hm_nn ht_pos.le hm_lt.le)
  have hm_le : m ≤ sSup S := le_csSup hS_bdd ⟨hm_nn, hψt ▸ hψ.lt_of_lt_of_pos hm_nn hm_lt hψm_pos⟩
  linarith

/-- Inverse-function derivative of `archimedeanInv ψ` on `(0, 1)` when `3 ≤ d`. -/
theorem hasDerivAt_archimedeanInv {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    (hd : 3 ≤ d) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (archimedeanInv ψ) (deriv ψ (archimedeanInv ψ u))⁻¹ u := by
  have hcont_at : ContinuousAt (archimedeanInv ψ) u :=
    ((continuousOn_archimedeanInv hψ).mono Ioo_subset_Ioc_self).continuousAt
      (isOpen_Ioo.mem_nhds hu)
  have hpos : 0 < archimedeanInv ψ u := archimedeanInv_pos hψ hu
  have hdiff_ψ : DifferentiableAt ℝ ψ (archimedeanInv ψ u) :=
    ((hψ.isDMonotoneOn.differentiableOn_iteratedDeriv (i := 0) (by omega))
      (archimedeanInv ψ u) hpos).differentiableAt (isOpen_Ioi.mem_nhds hpos)
  have hderiv_neg : deriv ψ (archimedeanInv ψ u) < 0 :=
    hψ.deriv_lt_zero_of_pos hd hpos (by rw [apply_archimedeanInv hψ ⟨hu.1, hu.2.le⟩]; exact hu.1)
  have hev : ∀ᶠ y in 𝓝 u, ψ (archimedeanInv ψ y) = y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun y hy ↦
      apply_archimedeanInv hψ ⟨hy.1, hy.2.le⟩
  exact hdiff_ψ.hasDerivAt.of_local_left_inverse hcont_at hderiv_neg.ne hev

/-- Derivative formula `deriv (archimedeanInv ψ) u = (deriv ψ (archimedeanInv ψ u))⁻¹` on `(0, 1)`
when `3 ≤ d`. -/
theorem deriv_archimedeanInv {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    (hd : 3 ≤ d) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (archimedeanInv ψ) u = (deriv ψ (archimedeanInv ψ u))⁻¹ :=
  (hasDerivAt_archimedeanInv hψ hd hu).deriv

/-- Strict negativity `deriv (archimedeanInv ψ) u < 0` on `(0, 1)` when `3 ≤ d`. -/
theorem deriv_archimedeanInv_lt_zero {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    (hd : 3 ≤ d) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (archimedeanInv ψ) u < 0 := by
  rw [deriv_archimedeanInv hψ hd hu]
  exact inv_lt_zero.mpr (hψ.deriv_lt_zero_of_pos hd (archimedeanInv_pos hψ hu)
    (by rw [apply_archimedeanInv hψ ⟨hu.1, hu.2.le⟩]; exact hu.1))

/-! ### 4. Multivariate Archimedean Copulas (McNeil & Nešlehová Sufficiency) -/

/-- The **`d`-dimensional Archimedean copula function** generated by `ψ`: `0` if any coordinate
vanishes, and `ψ (∑ i, archimedeanInv ψ (u i))` otherwise. -/
def archimedeanCopulaFun (d : ℕ) (ψ : ℝ → ℝ) (u : Fin d → unitInterval) : ℝ :=
  if ∃ i : Fin d, (u i : ℝ) = 0 then 0 else ψ (∑ i : Fin d, archimedeanInv ψ (u i : ℝ))

/-- Definitional unfolding of `archimedeanCopulaFun`. -/
theorem archimedeanCopulaFun_def (d : ℕ) (ψ : ℝ → ℝ) (u : Fin d → unitInterval) :
    archimedeanCopulaFun d ψ u =
      if ∃ i : Fin d, (u i : ℝ) = 0 then 0 else ψ (∑ i : Fin d, archimedeanInv ψ (u i : ℝ)) :=
  (rfl)

/-- Evaluation of `archimedeanCopulaFun` when every coordinate is strictly positive. -/
theorem archimedeanCopulaFun_of_pos (d : ℕ) (ψ : ℝ → ℝ) {u : Fin d → unitInterval}
    (hu : ∀ i : Fin d, 0 < (u i : ℝ)) :
    archimedeanCopulaFun d ψ u = ψ (∑ i : Fin d, archimedeanInv ψ (u i : ℝ)) := by
  rw [archimedeanCopulaFun_def]
  split_ifs with h
  · rcases h with ⟨i, hi⟩; exact ((hu i).ne' hi).elim
  · rfl

/-- Groundedness of `archimedeanCopulaFun` whenever a coordinate vanishes. -/
theorem archimedeanCopulaFun_eq_zero_of_apply_eq_zero (d : ℕ) (ψ : ℝ → ℝ)
    {u : Fin d → unitInterval} {i : Fin d} (hi : u i = 0) :
    archimedeanCopulaFun d ψ u = 0 := by
  rw [archimedeanCopulaFun_def]
  split_ifs with h
  · rfl
  · exact (h ⟨i, by simp [hi]⟩).elim

private lemma hyperrectVol_archimedeanCopulaFun_pos {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator d ψ) {a b : Fin d → unitInterval} (hab : a ≤ b)
    (ha : ∀ i : Fin d, 0 < (a i : ℝ)) :
    0 ≤ hyperrectVol (archimedeanCopulaFun d ψ) a b := by
  let t : Fin d → ℝ := fun i ↦ archimedeanInv ψ (b i : ℝ)
  let h : Fin d → ℝ := fun i ↦ archimedeanInv ψ (a i : ℝ) - archimedeanInv ψ (b i : ℝ)
  have hb_pos : ∀ i : Fin d, 0 < (b i : ℝ) := fun i ↦ (ha i).trans_le (hab i)
  have ht_nn : ∀ i : Fin d, 0 ≤ t i := fun i ↦ archimedeanInv_nonneg hψ (hb_pos i)
  have hh_nn : ∀ i : Fin d, 0 ≤ h i := fun i ↦ sub_nonneg.mpr <|
    (strictAntiOn_archimedeanInv hψ).antitoneOn ⟨ha i, (a i).property.2⟩ ⟨hb_pos i,
        (b i).property.2⟩ (hab i)
  let x₀ : ℝ := ∑ i : Fin d, t i
  have hx₀_nn : 0 ≤ x₀ := Finset.sum_nonneg fun i _ ↦ ht_nn i
  have hvol_eq : hyperrectVol (archimedeanCopulaFun d ψ) a b =
      (-1 : ℝ) ^ d * FiniteDifference.iterForwardDiff h ψ x₀ := by
    rw [hyperrectVol_def, FiniteDifference.iterForwardDiff_eq_sum_powerset_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hv_pos : ∀ i : Fin d, 0 < (boxVertex a b S i : ℝ) := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [boxVertex_apply, hi, ha i, hb_pos i]
    rw [archimedeanCopulaFun_of_pos d ψ hv_pos, ← mul_assoc]
    have hcard_le : S.card ≤ d := by simpa using Finset.card_le_univ S
    have hsign : (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - S.card) := by
      have hexp : d + (d - S.card) = 2 * (d - S.card) + S.card := by omega
      rw [← pow_add, hexp, pow_add, pow_mul]; norm_num
    have hsum : ∑ i : Fin d, archimedeanInv ψ (boxVertex a b S i : ℝ) = x₀ + ∑ r ∈ S, h r := by
      have h1 : ∀ i : Fin d, archimedeanInv ψ (boxVertex a b S i : ℝ) =
          t i + if i ∈ S then h i else 0 := fun i ↦ by
        by_cases hi : i ∈ S <;> simp [boxVertex_apply, hi, t, h]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]; rfl
    rw [hsign, hsum]
  rw [hvol_eq]
  have htend : Tendsto (fun δ : ℝ ↦ (-1 : ℝ) ^ d * FiniteDifference.iterForwardDiff h ψ (x₀ + δ))
      (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ d * FiniteDifference.iterForwardDiff h ψ x₀)) := by
    simp_rw [FiniteDifference.iterForwardDiff_eq_sum_powerset_real]
    refine Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun L _ ↦ Tendsto.const_mul _ ?_)
    have hz_nn : 0 ≤ x₀ + ∑ r ∈ L, h r := add_nonneg hx₀_nn (Finset.sum_nonneg fun r _ ↦ hh_nn r)
    have hlim : Tendsto (fun δ : ℝ ↦ x₀ + δ + ∑ r ∈ L, h r) (𝓝[>] 0) (𝓝 (x₀ + ∑ r ∈ L, h r)) := by
      have hc : Continuous (fun δ : ℝ ↦ x₀ + δ + ∑ r ∈ L, h r) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun δ : ℝ ↦ x₀ + δ + ∑ r ∈ L, h r) (𝓝[>] 0)
        (𝓝[Set.Ici 0] (x₀ + ∑ r ∈ L, h r)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ by
          change 0 ≤ x₀ + δ + ∑ r ∈ L, h r; linarith [mem_Ioi.mp hδ])
    exact (hψ.continuousOn (x₀ + ∑ r ∈ L, h r) hz_nn).tendsto.comp harg
  exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
    hψ.isDMonotoneOn.neg_one_pow_mul_iterForwardDiff_nonneg (by linarith [mem_Ioi.mp hδ]) hh_nn)

/-- **McNeil–Nešlehová (2009) Theorem 2.2 (sufficiency)**: every `d`-dimensional Archimedean
generator `ψ` produces a valid `d`-copula `archimedeanCopulaFun d ψ`. -/
theorem isMultivariateCopula_archimedeanCopulaFun {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator d ψ) : IsMultivariateCopula d (archimedeanCopulaFun d ψ) := by
  rw [isMultivariateCopula_iff]
  refine ⟨fun u ⟨i, hi⟩ ↦ archimedeanCopulaFun_eq_zero_of_apply_eq_zero d ψ hi, fun i t ↦ ?_,
    fun a b hab ↦ ?_⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht0 | ht_pos
    · have ht_eq : t = 0 := Subtype.ext ht0.symm; subst ht_eq
      exact archimedeanCopulaFun_eq_zero_of_apply_eq_zero d ψ (Function.update_self i 0 1)
    · have hpos : ∀ j : Fin d, 0 < ((Function.update (1 : Fin d → unitInterval) i t j :
          unitInterval) : ℝ) := fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simpa using ht_pos
        · simp [hji]
      rw [archimedeanCopulaFun_of_pos d ψ hpos]
      have hsum : ∑ j : Fin d, archimedeanInv ψ
          ((Function.update (1 : Fin d → unitInterval) i t j : unitInterval) : ℝ) =
          archimedeanInv ψ (t : ℝ) :=
        (Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji, archimedeanInv_one hψ])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans (by simp)
      rw [hsum, apply_archimedeanInv hψ ⟨ht_pos, t.property.2⟩]
  · by_cases hdeg : ∃ i : Fin d, a i = b i
    · rcases hdeg with ⟨i, hi⟩; rw [hyperrectVol_eq_zero_of_eq _ hi]
    · push Not at hdeg
      have hb_pos : ∀ i : Fin d, 0 < (b i : ℝ) := fun i ↦
        (unitInterval.nonneg (a i)).trans_lt (lt_of_le_of_ne (hab i) fun h ↦ hdeg i (Subtype.ext h))
      let a' (ε : ℝ) (i : Fin d) : unitInterval :=
        if (a i : ℝ) = 0 then
          ⟨min (max ε 0) 1 * (b i : ℝ),
            mul_nonneg (le_min (le_max_right _ _) zero_le_one) (unitInterval.nonneg (b i)),
            by nlinarith [min_le_right (max ε 0) (1 : ℝ), unitInterval.nonneg (b i),
              unitInterval.le_one (b i)]⟩
        else a i
      have ha'_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin d, 0 < (a' ε i : ℝ) := fun ε hε i ↦ by
        dsimp only [a']; split_ifs with h0
        · simp only [max_eq_left hε.1.le, min_eq_left hε.2.le]; exact mul_pos hε.1 (hb_pos i)
        · exact lt_of_le_of_ne' (unitInterval.nonneg (a i)) h0
      have ha'_le : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, a' ε ≤ b := fun ε hε i ↦ by
        dsimp only [a']; split_ifs with h0
        · change min (max ε 0) 1 * (b i : ℝ) ≤ (b i : ℝ)
          rw [max_eq_left hε.1.le, min_eq_left hε.2.le]; nlinarith [hb_pos i, hε.2]
        · exact hab i
      have hterm : ∀ S : Finset (Fin d),
          Tendsto (fun ε : ℝ ↦ archimedeanCopulaFun d ψ (boxVertex (a' ε) b S)) (𝓝[>] 0)
            (𝓝 (archimedeanCopulaFun d ψ (boxVertex a b S))) := fun S ↦ by
        by_cases hzero : ∃ i ∈ S, (a i : ℝ) = 0
        · rcases hzero with ⟨i₀, hi₀S, hi₀0⟩
          have hai₀ : a i₀ = 0 := Subtype.ext (hi₀0.trans Set.Icc.coe_zero.symm)
          have htarget : archimedeanCopulaFun d ψ (boxVertex a b S) = 0 :=
            archimedeanCopulaFun_eq_zero_of_apply_eq_zero d ψ (i := i₀)
              (by simp [boxVertex_apply, hi₀S, hai₀])
          rw [htarget]
          have hlim0 : Tendsto (fun ε : ℝ ↦ ε * (b i₀ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous (fun ε : ℝ ↦ ε * (b i₀ : ℝ)) := by fun_prop
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          refine squeeze_zero' ?_ ?_ hlim0
          · exact Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ by
              have hpos_v : ∀ i : Fin d, 0 < (boxVertex (a' ε) b S i : ℝ) := fun i ↦ by
                by_cases hi : i ∈ S <;> simp [boxVertex_apply, hi, ha'_pos ε hε i, hb_pos i]
              rw [archimedeanCopulaFun_of_pos d ψ hpos_v]
              exact hψ.apply_nonneg (Finset.sum_nonneg fun i _ ↦
                archimedeanInv_nonneg hψ (hpos_v i))
          · exact Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ by
              have hpos_v : ∀ i : Fin d, 0 < (boxVertex (a' ε) b S i : ℝ) := fun i ↦ by
                by_cases hi : i ∈ S <;> simp [boxVertex_apply, hi, ha'_pos ε hε i, hb_pos i]
              rw [archimedeanCopulaFun_of_pos d ψ hpos_v]
              have hval_i₀ : (boxVertex (a' ε) b S i₀ : ℝ) = ε * (b i₀ : ℝ) := by
                simp [boxVertex_apply, hi₀S, a', hai₀, max_eq_left hε.1.le, min_eq_left hε.2.le]
              have hεb_mem : ε * (b i₀ : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
                ⟨mul_pos hε.1 (hb_pos i₀), by nlinarith [hε.2, hb_pos i₀, (b i₀).property.2]⟩
              have hsingle : archimedeanInv ψ (ε * (b i₀ : ℝ)) ≤
                  ∑ i : Fin d, archimedeanInv ψ (boxVertex (a' ε) b S i : ℝ) := by
                rw [← hval_i₀]
                exact Finset.single_le_sum (fun i _ ↦ archimedeanInv_nonneg hψ (hpos_v i))
                  (Finset.mem_univ i₀)
              exact (hψ.antitoneOn_Ici (archimedeanInv_nonneg hψ hεb_mem.1)
                (Finset.sum_nonneg fun i _ ↦ archimedeanInv_nonneg hψ (hpos_v i)) hsingle).trans_eq
                (apply_archimedeanInv hψ hεb_mem)
        · push Not at hzero
          have hconst : ∀ ε : ℝ, boxVertex (a' ε) b S = boxVertex a b S := fun ε ↦ by
            ext i; by_cases hi : i ∈ S
            · have hne : a i ≠ 0 := fun h ↦ hzero i hi (by simp [h])
              simp [boxVertex_apply, hi, a', hne]
            · simp [boxVertex_apply, hi]
          simp_rw [hconst]; exact tendsto_const_nhds
      have hvol_tend : Tendsto (fun ε : ℝ ↦ hyperrectVol (archimedeanCopulaFun d ψ) (a' ε) b)
          (𝓝[>] 0) (𝓝 (hyperrectVol (archimedeanCopulaFun d ψ) a b)) := by
        simp_rw [hyperrectVol_def]
        exact tendsto_finsetSum Finset.univ fun S _ ↦ (hterm S).const_mul _
      exact ge_of_tendsto hvol_tend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun ε hε ↦ hyperrectVol_archimedeanCopulaFun_pos hψ (ha'_le ε hε) (ha'_pos ε hε))

namespace MultivariateCopula

/-- Bundled **`d`-dimensional Archimedean copula** generated by a `d`-monotone generator `ψ`. -/
def ofArchimedean (d : ℕ) (ψ : ℝ → ℝ) (hψ : IsArchimedeanGenerator d ψ) : MultivariateCopula d :=
  ofIsMultivariateCopula (archimedeanCopulaFun d ψ) (isMultivariateCopula_archimedeanCopulaFun hψ)

/-- Pointwise evaluation of `MultivariateCopula.ofArchimedean`. -/
@[simp, grind =]
theorem ofArchimedean_apply (d : ℕ) (ψ : ℝ → ℝ) (hψ : IsArchimedeanGenerator d ψ)
    (u : Fin d → unitInterval) :
    ofArchimedean d ψ hψ u = archimedeanCopulaFun d ψ u := by
  simp [ofArchimedean]

/-- Evaluation of `MultivariateCopula.ofArchimedean` on strictly positive coordinates. -/
theorem ofArchimedean_apply_of_pos {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    {u : Fin d → unitInterval} (hu : ∀ i : Fin d, 0 < (u i : ℝ)) :
    ofArchimedean d ψ hψ u = ψ (∑ i : Fin d, archimedeanInv ψ (u i : ℝ)) := by
  rw [ofArchimedean_apply, archimedeanCopulaFun_of_pos d ψ hu]

/-- Subset-marginal evaluation of `MultivariateCopula.ofArchimedean` obtained by setting
coordinates outside `S` to `1`. -/
theorem ofArchimedean_subset_apply {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    (S : Finset (Fin d)) (u : Fin d → unitInterval) :
    ofArchimedean d ψ hψ (fun i ↦ if i ∈ S then u i else 1) =
      if ∃ i ∈ S, (u i : ℝ) = 0 then 0 else ψ (∑ i ∈ S, archimedeanInv ψ (u i : ℝ)) := by
  rw [ofArchimedean_apply, archimedeanCopulaFun_def]
  have hex : (∃ i : Fin d, ((if i ∈ S then u i else 1 : unitInterval) : ℝ) = 0) ↔
      (∃ i ∈ S, (u i : ℝ) = 0) :=
    ⟨fun ⟨i, hi⟩ ↦ by
      by_cases hiS : i ∈ S
      · exact ⟨i, hiS, by simpa [hiS] using hi⟩
      · simp [hiS] at hi,
     fun ⟨i, hiS, hi⟩ ↦ ⟨i, by simp [hiS, hi]⟩⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hex.mp h1)).elim
  · exact (h1 (hex.mpr h2)).elim
  · congr 1
    have hite : ∀ i : Fin d,
        archimedeanInv ψ ((if i ∈ S then u i else 1 : unitInterval) : ℝ) =
          if i ∈ S then archimedeanInv ψ (u i : ℝ) else 0 := fun i ↦ by
      by_cases hiS : i ∈ S <;> simp [hiS, archimedeanInv_one hψ]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]

/-- Subset-marginal evaluation of `MultivariateCopula.ofArchimedean` when every coordinate in `S`
is strictly positive. -/
theorem ofArchimedean_subset_apply_of_pos {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    {S : Finset (Fin d)} {u : Fin d → unitInterval} (hu : ∀ i ∈ S, 0 < (u i : ℝ)) :
    ofArchimedean d ψ hψ (fun i ↦ if i ∈ S then u i else 1) =
      ψ (∑ i ∈ S, archimedeanInv ψ (u i : ℝ)) := by
  rw [ofArchimedean_subset_apply hψ S u]
  split_ifs with h
  · rcases h with ⟨i, hiS, hi⟩; exact ((hu i hiS).ne' hi).elim
  · rfl

/-- Every multivariate Archimedean copula is exchangeable (invariant under all coordinate
permutations). -/
@[simp]
theorem ofArchimedean_perm {d : ℕ} (ψ : ℝ → ℝ) (hψ : IsArchimedeanGenerator d ψ)
    (σ : Equiv.Perm (Fin d)) :
    (ofArchimedean d ψ hψ).perm σ = ofArchimedean d ψ hψ := by
  ext u
  simp only [perm_apply, ofArchimedean_apply, archimedeanCopulaFun_def, Function.comp_apply]
  have hex : (∃ i : Fin d, (u (σ i) : ℝ) = 0) ↔ (∃ i : Fin d, (u i : ℝ) = 0) :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hex.mp h1)).elim
  · exact (h1 (hex.mpr h2)).elim
  · congr 1; exact Equiv.sum_comp σ fun i ↦ archimedeanInv ψ (u i : ℝ)

end MultivariateCopula

/-! ### 5. Super-Additivity, Li–Fang Concordance Ordering, and Witnesses -/

/-- A function `g : ℝ → ℝ` is **super-additive on `[0, ∞)`** if `g x + g y ≤ g (x + y)` for all
`x, y ≥ 0`. -/
def IsSuperadditiveOnIci (g : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → g x + g y ≤ g (x + y)

/-- Defining equivalence for `IsSuperadditiveOnIci`. -/
@[simp, grind =]
theorem isSuperadditiveOnIci_iff {g : ℝ → ℝ} :
    IsSuperadditiveOnIci g ↔ ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → g x + g y ≤ g (x + y) := Iff.rfl

/-- Definitional unfolding of `IsSuperadditiveOnIci`. -/
theorem isSuperadditiveOnIci_def (g : ℝ → ℝ) :
    IsSuperadditiveOnIci g = (∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → g x + g y ≤ g (x + y)) := (rfl)

/-- Every convex function `g` on `[0, ∞)` satisfying `g 0 ≤ 0` is super-additive on `[0, ∞)`. -/
theorem isSuperadditiveOnIci_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) g)
    (h0 : g 0 ≤ 0) : IsSuperadditiveOnIci g := fun x y hx hy ↦ by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hxy0 | hxy_pos
  · rw [show x = 0 by linarith, show y = 0 by linarith, add_zero]; linarith
  · have h1 := hg.2 (hxy_pos.le : x + y ∈ Set.Ici 0) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (div_nonneg hx hxy_pos.le) (div_nonneg hy hxy_pos.le)
      (by rw [← add_div, div_self hxy_pos.ne'])
    have h2 := hg.2 (hxy_pos.le : x + y ∈ Set.Ici 0) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (div_nonneg hy hxy_pos.le) (div_nonneg hx hxy_pos.le)
      (by rw [← add_div, add_comm y x, div_self hxy_pos.ne'])
    simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hxy_pos.ne'] at h1 h2
    have hsum1 : x / (x + y) * g (x + y) + y / (x + y) * g (x + y) = g (x + y) := by
      rw [← add_mul, ← add_div, div_self hxy_pos.ne', one_mul]
    have hsum2 : y / (x + y) * g 0 + x / (x + y) * g 0 = g 0 := by
      rw [← add_mul, ← add_div, add_comm y x, div_self hxy_pos.ne', one_mul]
    linarith

/-- Finite-sum super-additivity on nonempty finite index sets. -/
theorem IsSuperadditiveOnIci.sum_le {ι : Type*} {g : ℝ → ℝ} (hg : IsSuperadditiveOnIci g)
    {s : Finset ι} (hs : s.Nonempty) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, g (x i) ≤ g (∑ i ∈ s, x i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha : 0 ≤ x a := hx a (Finset.mem_cons_self a t)
    have hxt : ∀ i ∈ t, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_cons_of_mem hi)
    exact (add_le_add_right (ih hxt) (g (x a))).trans (hg ha (Finset.sum_nonneg hxt))

private lemma sum_le_of_superadditive_on_pos {ι : Type*} {ψ₁ g : ℝ → ℝ}
    (hanti : AntitoneOn ψ₁ (Set.Ici 0))
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < ψ₁ (x + y) → g x + g y ≤ g (x + y))
    {s : Finset ι} (hs : s.Nonempty) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (hpos : 0 < ψ₁ (∑ i ∈ s, x i)) :
    ∑ i ∈ s, g (x i) ≤ g (∑ i ∈ s, x i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sum_cons] at hpos ⊢; rw [Finset.sum_cons]
    have ha : 0 ≤ x a := hx a (Finset.mem_cons_self a t)
    have hxt : ∀ i ∈ t, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_cons_of_mem hi)
    have hst : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg hxt
    have hpos_t : 0 < ψ₁ (∑ i ∈ t, x i) :=
      hpos.trans_le (hanti hst (add_nonneg ha hst) (le_add_of_nonneg_left ha))
    exact (add_le_add_right (ih hxt hpos_t) (g (x a))).trans (hsup ha hst hpos)

/-- Domain-guarded Li–Fang concordance comparison: super-additivity of `ψ₂⁻¹ ∘ ψ₁` on the positive
support `{x, y ≥ 0 | ψ₁(x + y) > 0}` implies `ofArchimedean d ψ₁ hψ₁ ≤ ofArchimedean d ψ₂ hψ₂`,
accommodating non-strict `ψ₁` compared against strict `ψ₂`. -/
theorem MultivariateCopula.ofArchimedean_le_of_superadditive_on_pos {d : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator d ψ₁) (hψ₂ : IsArchimedeanGenerator d ψ₂)
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < ψ₁ (x + y) →
      archimedeanInv ψ₂ (ψ₁ x) + archimedeanInv ψ₂ (ψ₁ y) ≤ archimedeanInv ψ₂ (ψ₁ (x + y))) :
    MultivariateCopula.ofArchimedean d ψ₁ hψ₁ ≤ MultivariateCopula.ofArchimedean d ψ₂ hψ₂ := by
  rw [MultivariateCopula.le_def]; intro u
  by_cases h0 : ∃ i : Fin d, (u i : ℝ) = 0
  · rcases h0 with ⟨i, hi⟩
    have hui : u i = 0 := Subtype.ext (hi.trans Set.Icc.coe_zero.symm)
    simp [MultivariateCopula.ofArchimedean_apply,
      archimedeanCopulaFun_eq_zero_of_apply_eq_zero d _ hui]
  · push Not at h0
    have hu_pos : ∀ i : Fin d, 0 < (u i : ℝ) := fun i ↦
      lt_of_le_of_ne' (unitInterval.nonneg (u i)) (h0 i)
    rw [MultivariateCopula.ofArchimedean_apply_of_pos hψ₁ hu_pos,
      MultivariateCopula.ofArchimedean_apply_of_pos hψ₂ hu_pos]
    let x : Fin d → ℝ := fun i ↦ archimedeanInv ψ₁ (u i : ℝ)
    have hx_nn : ∀ i : Fin d, 0 ≤ x i := fun i ↦ archimedeanInv_nonneg hψ₁ (hu_pos i)
    have hsum1_nn : 0 ≤ ∑ i : Fin d, x i := Finset.sum_nonneg fun i _ ↦ hx_nn i
    have hsum2_nn : 0 ≤ ∑ i : Fin d, archimedeanInv ψ₂ (u i : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ archimedeanInv_nonneg hψ₂ (hu_pos i)
    rcases eq_or_lt_of_le (hψ₁.apply_nonneg hsum1_nn) with hzero | hpos
    · rw [← hzero]; exact hψ₂.apply_nonneg hsum2_nn
    · have huniv : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, by have := hψ₁.two_le; omega⟩, Finset.mem_univ _⟩
      have hle := sum_le_of_superadditive_on_pos (g := archimedeanInv ψ₂ ∘ ψ₁)
        hψ₁.antitoneOn_Ici hsup huniv (fun i _ ↦ hx_nn i) hpos
      have hlhs : ∑ i : Fin d, (archimedeanInv ψ₂ ∘ ψ₁) (x i) =
          ∑ i : Fin d, archimedeanInv ψ₂ (u i : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [Function.comp_apply, x, apply_archimedeanInv hψ₁ ⟨hu_pos i, (u i).property.2⟩]
      rw [hlhs, Function.comp_apply] at hle
      exact (apply_archimedeanInv hψ₂ ⟨hpos, hψ₁.apply_le_one hsum1_nn⟩).symm.trans_le
        (hψ₂.antitoneOn_Ici hsum2_nn (archimedeanInv_nonneg hψ₂ hpos) hle)

/-- **Li–Fang (2015) Lemma A.1 concordance ordering**: if `archimedeanInv ψ₂ ∘ ψ₁` is
super-additive on `[0, ∞)`, then
`MultivariateCopula.ofArchimedean d ψ₁ hψ₁ ≤ MultivariateCopula.ofArchimedean d ψ₂ hψ₂`. -/
theorem MultivariateCopula.ofArchimedean_le_of_superadditive {d : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator d ψ₁) (hψ₂ : IsArchimedeanGenerator d ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁)) :
    MultivariateCopula.ofArchimedean d ψ₁ hψ₁ ≤ MultivariateCopula.ofArchimedean d ψ₂ hψ₂ :=
  MultivariateCopula.ofArchimedean_le_of_superadditive_on_pos hψ₁ hψ₂ fun _ _ hx hy _ ↦ hsup hx hy

/-! ### 6. Canonical Witnesses: Exponential, Clayton, and Non-Strict Hinge Generators -/

/-- For every `d ≥ 2`, the exponential Laplace generator `expLaplaceGen` is a `d`-dimensional
Archimedean generator. -/
theorem isArchimedeanGenerator_expLaplaceGen {d : ℕ} (hd : 2 ≤ d) :
    IsArchimedeanGenerator d expLaplaceGen := by
  have hcm : TauCeti.IsCompletelyMonotone expLaplaceGen :=
    (TauCeti.isCompletelyMonotone_exp_neg_mul zero_le_one).congr fun t _ ↦ by
      simp [expLaplaceGen_apply]
  exact isArchimedeanGenerator_of_isContinuousCompletelyMonotoneOnIoi hd
    (by simp [expLaplaceGen_apply]) isStrictLaplaceGenerator_expLaplaceGen.tendsto_atTop
    (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone hcm)

/-- The `d`-dimensional Archimedean copula generated by `expLaplaceGen` is the independence copula
`MultivariateCopula.indep d`. -/
@[simp, grind =]
theorem MultivariateCopula.ofArchimedean_expLaplaceGen {d : ℕ} (hd : 2 ≤ d) :
    MultivariateCopula.ofArchimedean d expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hd) =
      MultivariateCopula.indep d := by
  ext u; rw [MultivariateCopula.indep_apply]
  by_cases h0 : ∃ i : Fin d, (u i : ℝ) = 0
  · rcases h0 with ⟨i, hi⟩
    have hui : u i = 0 := Subtype.ext (hi.trans Set.Icc.coe_zero.symm)
    rw [MultivariateCopula.ofArchimedean_apply,
      archimedeanCopulaFun_eq_zero_of_apply_eq_zero d _ hui,
      (Finset.prod_eq_zero (f := fun j : Fin d ↦ (u j : ℝ)) (Finset.mem_univ i) hi).symm]
  · push Not at h0
    have hu_pos : ∀ i : Fin d, 0 < (u i : ℝ) := fun i ↦
      lt_of_le_of_ne' (unitInterval.nonneg (u i)) (h0 i)
    have hgen := isArchimedeanGenerator_expLaplaceGen hd
    rw [MultivariateCopula.ofArchimedean_apply_of_pos hgen hu_pos, expLaplaceGen_apply,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simpa [expLaplaceGen_apply] using apply_archimedeanInv hgen ⟨hu_pos i, (u i).property.2⟩

private lemma iteratedDeriv_affine_rpow {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∀ α : ℝ, ∀ s : ℝ, 0 < s →
      iteratedDeriv n (fun t : ℝ ↦ (1 + θ * t) ^ α) s =
        (∏ k ∈ Finset.range n, (α - (k : ℝ)) * θ) * (1 + θ * s) ^ (α - (n : ℝ)) := by
  induction n with
  | zero => intro α s _; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro α s hs
    have hderiv_eq : ∀ᶠ t in 𝓝 s,
        deriv (fun x : ℝ ↦ (1 + θ * x) ^ α) t = (α * θ) * (1 + θ * t) ^ (α - 1) := by
      refine Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ ?_
      have hpos : 0 < 1 + θ * t := by nlinarith [mem_Ioi.mp ht]
      have haff : HasDerivAt (fun x : ℝ ↦ 1 + θ * x) θ t := by
        simpa using ((hasDerivAt_id t).const_mul θ).const_add (1 : ℝ)
      rw [(haff.rpow_const (Or.inl hpos.ne')).deriv]; ring
    rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq n hderiv_eq,
      show (fun t : ℝ ↦ (α * θ) * (1 + θ * t) ^ (α - 1)) =
        (α * θ) • (fun t : ℝ ↦ (1 + θ * t) ^ (α - 1)) from rfl,
      iteratedDeriv_const_smul_field, smul_eq_mul, ih (α - 1) s hs, ← mul_assoc]
    have hprod : (α * θ) * ∏ k ∈ Finset.range n, (α - 1 - (k : ℝ)) * θ =
        ∏ k ∈ Finset.range (n + 1), (α - (k : ℝ)) * θ := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hprod, show α - 1 - (n : ℝ) = α - ((n + 1 : ℕ) : ℝ) by push_cast; ring]

/-- For every `θ > 0`, the Clayton Laplace generator `claytonGen θ` is continuous on `[0, ∞)` and
completely monotone on `(0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_claytonGen {θ : ℝ} (hθ : 0 < θ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (claytonGen θ) := by
  rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff]
  refine ⟨(isStrictLaplaceGenerator_claytonGen hθ).continuousOn, ?_, fun n t ht ↦ ?_⟩
  · have haff : ContDiffOn ℝ ∞ (fun s : ℝ ↦ 1 + θ * s) (Set.Ioi 0) :=
      contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
    have hcd := haff.rpow_const_of_ne (p := -1 / θ) fun s hs ↦
      (by nlinarith [mem_Ioi.mp hs] : 0 < 1 + θ * s).ne'
    exact hcd.congr fun s _ ↦ claytonGen_apply θ s
  · have heq : claytonGen θ = fun s : ℝ ↦ (1 + θ * s) ^ (-1 / θ) := funext (claytonGen_apply θ)
    rw [heq, iteratedDeriv_affine_rpow hθ n (-1 / θ) t ht, ← mul_assoc]
    have hcoeff : 0 ≤ (-1 : ℝ) ^ n * ∏ k ∈ Finset.range n, (-1 / θ - (k : ℝ)) * θ := by
      rw [show (-1 : ℝ) ^ n = ∏ _k ∈ Finset.range n, (-1 : ℝ) by simp [Finset.prod_const],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_nonneg fun k _ ↦ ?_
      rw [show (-1 : ℝ) * ((-1 / θ - (k : ℝ)) * θ) = 1 + (k : ℝ) * θ by
        field_simp [hθ.ne']; ring]
      positivity
    exact mul_nonneg hcoeff (Real.rpow_nonneg (by nlinarith : 0 ≤ 1 + θ * t) _)

/-- For every `d ≥ 2` and `θ > 0`, `claytonGen θ` is a `d`-dimensional Archimedean generator. -/
theorem isArchimedeanGenerator_claytonGen {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) :
    IsArchimedeanGenerator d (claytonGen θ) :=
  isArchimedeanGenerator_of_isContinuousCompletelyMonotoneOnIoi hd (by simp [claytonGen_apply])
    (isStrictLaplaceGenerator_claytonGen hθ).tendsto_atTop
    (isContinuousCompletelyMonotoneOnIoi_claytonGen hθ)

private lemma add_one_lt_two_pow {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) + 1 < (2 : ℝ) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast [pow_succ]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith

/-- Strict multivariate concordance witness via Li–Fang ordering: for every `d ≥ 2` and `θ > 0`,
`indep d < ofArchimedean d (claytonGen θ) _`. -/
theorem MultivariateCopula.indep_lt_ofArchimedean_claytonGen {d : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) :
    MultivariateCopula.indep d <
      MultivariateCopula.ofArchimedean d (claytonGen θ)
        (isArchimedeanGenerator_claytonGen hd hθ) := by
  have hle : MultivariateCopula.indep d ≤
      MultivariateCopula.ofArchimedean d (claytonGen θ)
        (isArchimedeanGenerator_claytonGen hd hθ) := by
    rw [← MultivariateCopula.ofArchimedean_expLaplaceGen hd]
    refine MultivariateCopula.ofArchimedean_le_of_superadditive
      (isArchimedeanGenerator_expLaplaceGen hd) (isArchimedeanGenerator_claytonGen hd hθ) ?_
    let g : ℝ → ℝ := fun s ↦ (Real.exp (θ * s) - 1) / θ
    have hg_eq : ∀ s : ℝ, 0 ≤ s →
        (archimedeanInv (claytonGen θ) ∘ expLaplaceGen) s = g s := fun s hs ↦ by
      rw [Function.comp_apply, archimedeanInv_eq_strictLaplaceInv,
        strictLaplaceInv_claytonGen hθ
          (isStrictLaplaceGenerator_expLaplaceGen.apply_mem_Ioc hs),
        expLaplaceGen_apply, ← Real.exp_mul]
      dsimp only [g]
      rw [show -s * -θ = θ * s by ring]
    have hg_conv : ConvexOn ℝ (Set.Ici 0) g := by
      have hexp : ConvexOn ℝ (Set.Ici 0) (fun s : ℝ ↦ Real.exp (θ * s)) :=
        (convexOn_exp.comp_linearMap (θ • LinearMap.id)).subset (subset_univ _) (convex_Ici 0)
      have hsub : ConvexOn ℝ (Set.Ici 0) (fun s : ℝ ↦ Real.exp (θ * s) - 1) :=
        hexp.add (convexOn_const (-1) (convex_Ici 0))
      simpa [g, div_eq_inv_mul] using hsub.smul (inv_nonneg.mpr hθ.le)
    have hsup_g := isSuperadditiveOnIci_of_convexOn hg_conv (by simp [g])
    intro x y hx hy
    rw [hg_eq x hx, hg_eq y hy, hg_eq (x + y) (add_nonneg hx hy)]
    exact hsup_g hx hy
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hinv_pos : 0 < 1 / θ := one_div_pos.mpr hθ
  let u₀_val : ℝ := (2 : ℝ) ^ (-1 / θ)
  have hu₀_pos : 0 < u₀_val := Real.rpow_pos_of_pos two_pos _
  have hu₀_lt1 : u₀_val < 1 := by
    simpa using Real.rpow_lt_rpow_of_neg one_pos one_lt_two
      (by simpa [neg_div] using neg_lt_zero.mpr hinv_pos)
  let u₀ : unitInterval := ⟨u₀_val, hu₀_pos.le, hu₀_lt1.le⟩
  have hval := congrArg (fun C : MultivariateCopula d ↦ C (fun _ ↦ u₀)) heq
  rw [MultivariateCopula.indep_apply,
    MultivariateCopula.ofArchimedean_apply_of_pos (isArchimedeanGenerator_claytonGen hd hθ)
      (fun _ ↦ hu₀_pos)] at hval
  have hinv_u₀ : archimedeanInv (claytonGen θ) u₀_val = 1 / θ := by
    rw [archimedeanInv_eq_strictLaplaceInv,
      strictLaplaceInv_claytonGen hθ ⟨hu₀_pos, hu₀_lt1.le⟩]
    have h2 : u₀_val ^ (-θ) = 2 := by
      dsimp only [u₀_val]
      rw [← Real.rpow_mul two_pos.le, show (-1 / θ) * (-θ) = 1 by field_simp [hθ.ne'],
        Real.rpow_one]
    rw [h2]; norm_num
  have hlhs : (∏ _i : Fin d, u₀_val) = ((2 : ℝ) ^ d) ^ (-1 / θ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; dsimp only [u₀_val]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / θ)) d, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul two_pos.le, mul_comm]
  have hrhs : claytonGen θ (∑ _i : Fin d, archimedeanInv (claytonGen θ) u₀_val) =
      ((d : ℝ) + 1) ^ (-1 / θ) := by
    simp only [hinv_u₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      claytonGen_apply]
    congr 1; field_simp [hθ.ne']; ring
  change (∏ _i : Fin d, u₀_val) = claytonGen θ (∑ _i : Fin d, archimedeanInv (claytonGen θ) u₀_val)
    at hval
  rw [hlhs, hrhs] at hval
  exact (Real.rpow_lt_rpow_of_neg (by positivity) (add_one_lt_two_pow hd)
    (by simpa [neg_div] using neg_lt_zero.mpr hinv_pos)).ne hval

/-- Non-strict generator witness: the piecewise-linear hinge `t ↦ max 0 (1 - t)` is a
`2`-dimensional Archimedean generator that vanishes identically on `[1, ∞)`. -/
theorem isArchimedeanGenerator_hinge_two :
    IsArchimedeanGenerator 2 (fun t : ℝ ↦ max 0 (1 - t)) := by
  refine ⟨(continuous_const.max (continuous_const.sub continuous_id)).continuousOn,
    by norm_num, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ by
      simp [max_eq_left (by linarith : 1 - t ≤ 0)]⟩)
  · refine ⟨le_rfl, fun i hi ↦ by omega, fun i hi x _ ↦ ?_, fun x _ y _ hxy ↦ ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [iteratedDeriv_zero]
    · simp only [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero]
      exact max_le_max_left 0 (by linarith)
    · have hconv : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ max (0 : ℝ) (1 - t)) :=
        (convexOn_const 0 (convex_Ioi 0)).sup
          ((convexOn_const 1 (convex_Ioi 0)).sub (concaveOn_id (convex_Ioi 0)))
      simpa [Nat.sub_self, iteratedDeriv_zero] using hconv

/-- Sharpness witness for `d`-monotonicity order: `t ↦ max 0 (1 - t)` is `2`-monotone on `(0, ∞)`
but fails `IsDMonotoneOn 3 (Set.Ioi 0)` because it is not differentiable at `t = 1`. -/
theorem not_isDMonotoneOn_hinge_three :
    ¬ IsDMonotoneOn 3 (Set.Ioi 0) (fun t : ℝ ↦ max 0 (1 - t)) := fun h ↦ by
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ max (0 : ℝ) (1 - t)) 1 :=
    ((h.differentiableOn_iteratedDeriv (i := 0) (by omega)) 1 zero_lt_one).differentiableAt
      (isOpen_Ioi.mem_nhds zero_lt_one)
  have hright : HasDerivWithinAt (fun t : ℝ ↦ max (0 : ℝ) (1 - t)) 0 (Set.Ici 1) 1 :=
    (hasDerivWithinAt_const 1 (Set.Ici (1 : ℝ)) (0 : ℝ)).congr
      (fun x hx ↦ max_eq_left (by linarith [mem_Ici.mp hx])) (by norm_num)
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ max (0 : ℝ) (1 - t)) (-1) (Set.Iic 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)).hasDerivWithinAt.congr
      (fun x hx ↦ max_eq_right (by linarith [mem_Iic.mp hx])) (by norm_num)
  have h0 : deriv (fun t : ℝ ↦ max (0 : ℝ) (1 - t)) 1 = 0 := by
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)]
    exact hright.derivWithin (uniqueDiffWithinAt_Ici 1)
  have h1 : deriv (fun t : ℝ ↦ max (0 : ℝ) (1 - t)) 1 = -1 := by
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)]
    exact hleft.derivWithin (uniqueDiffWithinAt_Iic 1)
  linarith

end ProbabilityTheory
