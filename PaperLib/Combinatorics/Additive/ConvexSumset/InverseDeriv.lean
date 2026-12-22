module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Shift Differences, Inverse Derivative Calculus, and Zero-Free Subintervals

This module develops real-analytic infrastructure for forward shift differences
`f_d(x) = f(x + d) - f(x)` on shifted domains `I_d = {x ∈ I | x + d ∈ I}`, strict monotonicity and
antitonicity of `f_d` for strictly convex and strictly concave functions, open-interval image
preservation, finite-set extremum splitting, inverse-function `C^4` regularity and explicit
first-through-fourth derivative formulas, local agreement of within-set and ambient iterated
derivatives, and pigeonhole extraction of derivative-zero-free open subintervals.

## Main declarations

* `Set.shiftDomain`, `Set.shiftDomain_def`, `Set.mem_shiftDomain_iff`, `Set.shiftDomain_subset`,
  `Set.add_mem_of_mem_shiftDomain`, `Set.OrdConnected.shiftDomain`, `Convex.shiftDomain`,
  `IsOpen.shiftDomain`, `Set.shiftDomain_mono`, `Set.shiftDomain_univ`, `Set.shiftDomain_zero`,
  `Set.shiftDomain_Ioi`, `Set.interior_shiftDomain_eq`: shifted domains `I_d` and their
  order-topological properties.
* `Real.shiftDiff`, `Real.shiftDiff_def`, `Real.shiftDiff_apply`, `Real.shiftDiff_neg`,
  `Real.shiftDiff_comp_neg`, `Real.continuousOn_shiftDiff`, `Real.contDiffOn_shiftDiff`,
  `Real.iteratedDeriv_shiftDiff_of_differentiableOn`, `Real.iteratedDeriv_shiftDiff`: forward shift
  differences and iterated-derivative identities.
* `StrictConvexOn.strictMonoOn_shiftDiff`, `StrictConcaveOn.strictAntiOn_shiftDiff`,
  `StrictConvexOn.injOn_shiftDiff`, `StrictConcaveOn.injOn_shiftDiff`,
  `Set.OrdConnected.image_of_continuousOn`, `IsOpen.image_of_continuousOn_strictMonoOn`,
  `IsOpen.image_of_continuousOn_strictAntiOn`, `IsOpen.image_and_ordConnected_of_mono_or_anti`,
  `StrictConvexOn.exists_open_mono_or_anti_subset`,
  `StrictConcaveOn.exists_open_mono_or_anti_subset`: shift-difference monotonicity, open
  order-connected images, and finite-set extremum splitting.
* `IsOpen.image_of_contDiffOn_deriv_ne_zero`, `ContDiffOn.invFunOn_of_deriv_ne_zero`,
  `Real.isOpen_and_contDiffOn_four_invFunOn`, `Real.iteratedDeriv_one_invFunOn`,
  `Real.iteratedDeriv_two_invFunOn`, `Real.iteratedDeriv_three_invFunOn`,
  `Real.iteratedDeriv_four_invFunOn`: `C^4` inverse regularity and first four inverse derivatives.
* `Real.iteratedDerivWithin_eq_iteratedDeriv_of_isOpen_subset`,
  `Real.differentiableOn_iteratedDeriv_of_isOpen_subset`,
  `Real.exists_open_ordConnected_subset_deriv_ne_zero`,
  `Real.exp_shiftDiff_invFunOn_deriv_zero_encard`,
  `Real.sq_shiftDiff_invFunOn_deriv_zero_encard_eq_top`: local derivative agreement, zero-free
  subinterval pigeonhole extraction, and exponential versus quadratic benchmarks.

## References

* Michalis Kokkinos, Oliver Roche-Newton, *Growth beyond exponent $3/2$ for convexity and
  iterated sum sets*, arXiv:2609.15265 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped ContDiff Finset Topology

/-! ### Shifted Domains and Forward Shift Differences -/

namespace Set

/-- The `d`-shifted domain `{x ∈ I | x + d ∈ I}` of a subset `I ⊆ ℝ`. -/
def shiftDomain (I : Set ℝ) (d : ℝ) : Set ℝ :=
  {x ∈ I | x + d ∈ I}

/-- Explicit set-comprehension characterization of `Set.shiftDomain`. -/
theorem shiftDomain_def (I : Set ℝ) (d : ℝ) :
    I.shiftDomain d = {x ∈ I | x + d ∈ I} :=
  rfl

@[simp, grind =]
theorem mem_shiftDomain_iff {I : Set ℝ} {d x : ℝ} :
    x ∈ I.shiftDomain d ↔ x ∈ I ∧ x + d ∈ I :=
  Iff.rfl

/-- Every element of `I.shiftDomain d` lies in `I`. -/
theorem shiftDomain_subset (I : Set ℝ) (d : ℝ) : I.shiftDomain d ⊆ I :=
  fun _ hx ↦ hx.1

/-- Adding `d` sends `I.shiftDomain d` into `I`. -/
theorem add_mem_of_mem_shiftDomain {I : Set ℝ} {d x : ℝ} (hx : x ∈ I.shiftDomain d) :
    x + d ∈ I :=
  hx.2

/-- Order-connectedness of `I ⊆ ℝ` is preserved under `Set.shiftDomain`. -/
theorem OrdConnected.shiftDomain {I : Set ℝ} (hI : I.OrdConnected) (d : ℝ) :
    (I.shiftDomain d).OrdConnected := by
  refine ordConnected_iff.2 fun x hx y hy _ z hz ↦ ?_
  exact ⟨hI.out hx.1 hy.1 hz, hI.out hx.2 hy.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

/-- `Set.shiftDomain` is monotone in the ambient set `I`. -/
theorem shiftDomain_mono {I J : Set ℝ} (hIJ : I ⊆ J) (d : ℝ) :
    I.shiftDomain d ⊆ J.shiftDomain d :=
  fun _ hx ↦ ⟨hIJ hx.1, hIJ hx.2⟩

@[simp]
theorem shiftDomain_univ (d : ℝ) : (Set.univ : Set ℝ).shiftDomain d = Set.univ := by
  ext x
  simp

@[simp]
theorem shiftDomain_zero (I : Set ℝ) : I.shiftDomain 0 = I := by
  ext x
  simp

/-- Shifting an upper open ray `Set.Ioi a` by a nonnegative step `d ≥ 0` leaves it unchanged. -/
theorem shiftDomain_Ioi {a d : ℝ} (hd : 0 ≤ d) :
    (Set.Ioi a).shiftDomain d = Set.Ioi a := by
  ext x
  simp only [mem_shiftDomain_iff, mem_Ioi, and_iff_left_iff_imp]
  intro hx
  linarith

/-- The `d`-shifted domain commutes with topological interior on `ℝ`. -/
theorem interior_shiftDomain_eq (I : Set ℝ) (d : ℝ) :
    (interior I).shiftDomain d = interior (I.shiftDomain d) := by
  have heq : I.shiftDomain d = I ∩ Homeomorph.addRight d ⁻¹' I := rfl
  rw [heq, interior_inter, ← (Homeomorph.addRight d).preimage_interior]
  rfl

end Set

/-- Convexity of `I ⊆ ℝ` is preserved under `Set.shiftDomain`. -/
theorem Convex.shiftDomain {I : Set ℝ} (hI : Convex ℝ I) (d : ℝ) :
    Convex ℝ (I.shiftDomain d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hI hx.1 hy.1 ha hb hab, ?_⟩
  have hlin : a • x + b • y + d = a • (x + d) + b • (y + d) := by
    simp only [smul_eq_mul]
    linear_combination -d * hab
  rw [hlin]
  exact hI hx.2 hy.2 ha hb hab

/-- Openness of `I ⊆ ℝ` is preserved under `Set.shiftDomain`. -/
theorem IsOpen.shiftDomain {I : Set ℝ} (hI : IsOpen I) (d : ℝ) :
    IsOpen (I.shiftDomain d) :=
  hI.inter (hI.preimage (continuous_id.add continuous_const))

namespace Real

/-- The forward shift difference `f_d(x) = f(x + d) - f(x)` of `f : ℝ → ℝ` with step `d : ℝ`. -/
def shiftDiff (f : ℝ → ℝ) (d x : ℝ) : ℝ :=
  f (x + d) - f x

/-- Function-level unfolding of `Real.shiftDiff`. -/
theorem shiftDiff_def (f : ℝ → ℝ) (d : ℝ) :
    Real.shiftDiff f d = fun x ↦ f (x + d) - f x :=
  rfl

@[simp, grind =]
theorem shiftDiff_apply (f : ℝ → ℝ) (d x : ℝ) :
    Real.shiftDiff f d x = f (x + d) - f x :=
  rfl

/-- Negating `f` negates its forward shift difference. -/
@[simp]
theorem shiftDiff_neg (f : ℝ → ℝ) (d : ℝ) :
    Real.shiftDiff (-f) d = -Real.shiftDiff f d := by
  ext x
  simp only [shiftDiff_apply, Pi.neg_apply]
  ring

/-- Reflecting the argument of `f` reflects and shifts its forward shift difference. -/
theorem shiftDiff_comp_neg (f : ℝ → ℝ) (d x : ℝ) :
    Real.shiftDiff (fun y ↦ f (-y)) d x = -Real.shiftDiff f d (-x - d) := by
  simp only [shiftDiff_apply]
  have h1 : -(x + d) = -x - d := by ring
  have h2 : -x - d + d = -x := by ring
  rw [h1, h2]
  ring

/-- Continuity of `f` on `I` implies continuity of `Real.shiftDiff f d` on `I.shiftDomain d`. -/
theorem continuousOn_shiftDiff {I : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f I) (d : ℝ) :
    ContinuousOn (Real.shiftDiff f d) (I.shiftDomain d) :=
  (hf.comp (continuous_id.add continuous_const).continuousOn
    (fun _ (hx : _ ∈ I.shiftDomain d) ↦ hx.2)).sub (hf.mono (I.shiftDomain_subset d))

/-- `C^n` regularity of `f` on `I` implies `C^n` regularity of `Real.shiftDiff f d` on
`I.shiftDomain d`. -/
theorem contDiffOn_shiftDiff {I : Set ℝ} {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f I) (d : ℝ) :
    ContDiffOn ℝ n (Real.shiftDiff f d) (I.shiftDomain d) :=
  (hf.comp (contDiff_id.add contDiff_const).contDiffOn
    (fun _ (hx : _ ∈ I.shiftDomain d) ↦ hx.2)).sub (hf.mono (I.shiftDomain_subset d))

/-- On an open set `I ⊆ ℝ`, if the iterated derivatives of `f` of order `< k` are differentiable on
`I`, then the `k`-th iterated derivative of `Real.shiftDiff f d` on `I.shiftDomain d` is the forward
shift difference of the `k`-th iterated derivative of `f`. -/
theorem iteratedDeriv_shiftDiff_of_differentiableOn {I : Set ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hI : IsOpen I) (hf : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) I) (d : ℝ)
    {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    iteratedDeriv k (Real.shiftDiff f d) x = Real.shiftDiff (iteratedDeriv k f) d x := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    have hmem : I.shiftDomain d ∈ 𝓝 x := (hI.shiftDomain d).mem_nhds hx
    have hev : iteratedDeriv m (Real.shiftDiff f d) =ᶠ[𝓝 x]
        fun z ↦ iteratedDeriv m f (z + d) - iteratedDeriv m f z :=
      eventually_of_mem hmem fun z hz ↦ ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)) hz
    have hdm : DifferentiableOn ℝ (iteratedDeriv m f) I := hf m (Nat.lt_succ_self m)
    have hd1 : DifferentiableAt ℝ (fun z ↦ iteratedDeriv m f (z + d)) x :=
      differentiableAt_comp_add_const.2 (hdm.differentiableAt (hI.mem_nhds hx.2))
    have hd2 : DifferentiableAt ℝ (iteratedDeriv m f) x :=
      hdm.differentiableAt (hI.mem_nhds hx.1)
    have hsub : deriv (fun z ↦ iteratedDeriv m f (z + d) - iteratedDeriv m f z) x =
        deriv (fun z ↦ iteratedDeriv m f (z + d)) x - deriv (iteratedDeriv m f) x :=
      (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
    rw [iteratedDeriv_succ, hev.deriv_eq, hsub, deriv_comp_add_const, shiftDiff_apply,
      ← iteratedDeriv_succ]

/-- On an open set `I ⊆ ℝ`, if `f` is `C^n` on `I` and `(k : WithTop ℕ∞) ≤ n`, then the `k`-th
iterated derivative of `Real.shiftDiff f d` at `x ∈ I.shiftDomain d` equals
`Real.shiftDiff (iteratedDeriv k f) d x`. -/
theorem iteratedDeriv_shiftDiff {I : Set ℝ} {f : ℝ → ℝ} {n : WithTop ℕ∞} {k : ℕ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ n f I) (hk : (k : WithTop ℕ∞) ≤ n) (d : ℝ)
    {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    iteratedDeriv k (Real.shiftDiff f d) x = Real.shiftDiff (iteratedDeriv k f) d x := by
  refine iteratedDeriv_shiftDiff_of_differentiableOn hI (fun j hj ↦ ?_) d hx
  have hjn : (j : WithTop ℕ∞) < n := lt_of_lt_of_le (by exact_mod_cast hj) hk
  exact (hf.differentiableOn_iteratedDerivWithin hjn hI.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen hI).symm

end Real

/-! ### Convexity Monotonicity, Open Images, and Finite-Set Extremum Splitting -/

/-- If `f : ℝ → ℝ` is strictly convex on `I` and `0 < d`, then `Real.shiftDiff f d` is strictly
increasing on `I.shiftDomain d`. -/
theorem StrictConvexOn.strictMonoOn_shiftDiff {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (Real.shiftDiff f d) (I.shiftDomain d) := by
  intro x hx y hy hxy
  have hden : 0 < y - x + d := by linarith
  set t : ℝ := d / (y - x + d)
  have ht0 : 0 < t := div_pos hd hden
  have h1t : 0 < 1 - t := by
    have : 1 - t = (y - x) / (y - x + d) := by grind
    rw [this]
    exact div_pos (sub_pos.2 hxy) hden
  have hxd : (1 - t) • x + t • (y + d) = x + d := by
    simp only [smul_eq_mul, t]; field_simp; ring
  have hy_eq : t • x + (1 - t) • (y + d) = y := by
    simp only [smul_eq_mul, t]; field_simp; ring
  have hne : x ≠ y + d := by linarith
  have h1 := hf.2 hx.1 hy.2 hne h1t ht0 (by ring)
  have h2 := hf.2 hx.1 hy.2 hne ht0 h1t (by ring)
  rw [hxd] at h1
  rw [hy_eq] at h2
  simp only [smul_eq_mul, Real.shiftDiff_apply] at h1 h2 ⊢
  linarith

/-- If `f : ℝ → ℝ` is strictly concave on `I` and `0 < d`, then `Real.shiftDiff f d` is strictly
decreasing on `I.shiftDomain d`. -/
theorem StrictConcaveOn.strictAntiOn_shiftDiff {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (Real.shiftDiff f d) (I.shiftDomain d) := by
  intro x hx y hy hxy
  have h := hf.neg.strictMonoOn_shiftDiff hd hx hy hxy
  simp only [Real.shiftDiff_neg, Pi.neg_apply, neg_lt_neg_iff] at h
  exact h

/-- If `f : ℝ → ℝ` is strictly convex on `I` and `0 < d`, then `Real.shiftDiff f d` is injective on
`I.shiftDomain d`. -/
theorem StrictConvexOn.injOn_shiftDiff {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {d : ℝ} (hd : 0 < d) :
    Set.InjOn (Real.shiftDiff f d) (I.shiftDomain d) :=
  (hf.strictMonoOn_shiftDiff hd).injOn

/-- If `f : ℝ → ℝ` is strictly concave on `I` and `0 < d`, then `Real.shiftDiff f d` is injective on
`I.shiftDomain d`. -/
theorem StrictConcaveOn.injOn_shiftDiff {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d) :
    Set.InjOn (Real.shiftDiff f d) (I.shiftDomain d) :=
  (hf.strictAntiOn_shiftDiff hd).injOn

/-- The image of an order-connected set `U ⊆ ℝ` under a continuous map `h` on `U` is
order-connected. -/
theorem Set.OrdConnected.image_of_continuousOn {U : Set ℝ} {h : ℝ → ℝ}
    (hU : U.OrdConnected) (hh : ContinuousOn h U) :
    (h '' U).OrdConnected :=
  (hU.isPreconnected.image h hh).ordConnected

/-- The image of an open set `U ⊆ ℝ` under a continuous strictly increasing map on `U` is open. -/
theorem IsOpen.image_of_continuousOn_strictMonoOn {U : Set ℝ} {h : ℝ → ℝ}
    (hU : IsOpen U) (hh : ContinuousOn h U) (hmono : StrictMonoOn h U) :
    IsOpen (h '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hIcc : Set.Icc (x - ε / 2) (x + ε / 2) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hIoo_eq : h '' Set.Ioo (x - ε / 2) (x + ε / 2) =
      Set.Ioo (h (x - ε / 2)) (h (x + ε / 2)) :=
    (hh.mono hIcc).image_Ioo_of_strictMonoOn (by linarith) (hmono.mono hIcc)
  have hx_mem : h x ∈ Set.Ioo (h (x - ε / 2)) (h (x + ε / 2)) :=
    ⟨hmono (hIcc ⟨by linarith, by linarith⟩) hx (by linarith),
      hmono hx (hIcc ⟨by linarith, by linarith⟩) (by linarith)⟩
  exact mem_of_superset (isOpen_Ioo.mem_nhds hx_mem)
    (hIoo_eq ▸ Set.image_mono (Set.Ioo_subset_Icc_self.trans hIcc))

/-- The image of an open set `U ⊆ ℝ` under a continuous strictly decreasing map on `U` is open. -/
theorem IsOpen.image_of_continuousOn_strictAntiOn {U : Set ℝ} {h : ℝ → ℝ}
    (hU : IsOpen U) (hh : ContinuousOn h U) (hanti : StrictAntiOn h U) :
    IsOpen (h '' U) := by
  have hopen : IsOpen ((-h) '' U) := hU.image_of_continuousOn_strictMonoOn hh.neg hanti.neg
  have heq : h '' U = Neg.neg ⁻¹' ((-h) '' U) := by
    ext y
    simp [neg_eq_iff_eq_neg]
  rw [heq]
  exact hopen.preimage continuous_neg

/-- If `U ⊆ ℝ` is open and order-connected and `h` is continuous and either strictly monotone or
strictly antitone on `U`, then `h '' U` is open and order-connected. -/
theorem IsOpen.image_and_ordConnected_of_mono_or_anti {U : Set ℝ} {h : ℝ → ℝ}
    (hU : IsOpen U) (hUord : U.OrdConnected) (hh : ContinuousOn h U)
    (hm : StrictMonoOn h U ∨ StrictAntiOn h U) :
    IsOpen (h '' U) ∧ (h '' U).OrdConnected :=
  ⟨hm.elim (hU.image_of_continuousOn_strictMonoOn hh) (hU.image_of_continuousOn_strictAntiOn hh),
    hUord.image_of_continuousOn hh⟩

/-- Extremum splitting for a strictly convex function on a finite set: given an open
order-connected `I ⊆ ℝ`, a strictly convex `f` on `I`, and a finite subset `A ⊆ I` with `6 ≤ #A`,
there exist an open order-connected subinterval `I' ⊆ I` and a subset `A' ⊆ A` inside `I'` with
`#A ≤ 4 * #A'` on which `f` is strictly convex and either strictly increasing or strictly
decreasing. -/
theorem StrictConvexOn.exists_open_mono_or_anti_subset {I : Set ℝ} {f : ℝ → ℝ} {A : Finset ℝ}
    (hI : IsOpen I) (hIord : I.OrdConnected) (hf : StrictConvexOn ℝ I f)
    (hAI : (↑A : Set ℝ) ⊆ I) (hA : 6 ≤ #A) :
    ∃ (I' : Set ℝ) (A' : Finset ℝ),
      IsOpen I' ∧ I'.OrdConnected ∧ I' ⊆ I ∧ A' ⊆ A ∧ (↑A' : Set ℝ) ⊆ I' ∧
        #A ≤ 4 * #A' ∧ StrictConvexOn ℝ I' f ∧ (StrictMonoOn f I' ∨ StrictAntiOn f I') := by
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image f hAne
  set A_lt : Finset ℝ := {a ∈ A | a < a₀}
  set A_gt : Finset ℝ := {a ∈ A | a₀ < a}
  have hpart : #A_lt + #A_gt = #A - 1 := by
    have hdisj : Disjoint A_lt A_gt :=
      Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
        simp only [A_lt, A_gt, Finset.mem_filter] at hx1 hx2
        linarith
    have hunion : A_lt ∪ A_gt = A.erase a₀ := by
      ext x
      simp only [A_lt, A_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      exact ⟨by rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩) <;> exact ⟨by linarith, hx⟩,
        fun ⟨hne, hx⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem ha₀]
  rcases le_total #A_lt #A_gt with hle | hle
  · have hgt3 : 3 ≤ #A_gt := by omega
    have hgt_ne : A_gt.Nonempty := Finset.card_pos.1 (by omega)
    set a₁ : ℝ := A_gt.min' hgt_ne
    have ha₁_mem : a₁ ∈ A_gt := A_gt.min'_mem hgt_ne
    simp only [A_gt, Finset.mem_filter] at ha₁_mem
    set I' : Set ℝ := I ∩ Set.Ioi a₁
    set A' : Finset ℝ := A_gt.erase a₁
    have hA'_sub : A' ⊆ A := (A_gt.erase_subset a₁).trans (Finset.filter_subset _ _)
    have hA'_I' : (↑A' : Set ℝ) ⊆ I' := by
      intro x hx
      simp only [Finset.mem_coe, A', Finset.mem_erase, A_gt, Finset.mem_filter] at hx
      exact ⟨hAI hx.2.1, lt_of_le_of_ne (A_gt.min'_le x (Finset.mem_filter.2 hx.2)) hx.1.symm⟩
    have hcard : #A ≤ 4 * #A' := by
      have : #A' = #A_gt - 1 := A_gt.card_erase_of_mem (A_gt.min'_mem hgt_ne)
      omega
    refine ⟨I', A', hI.inter isOpen_Ioi, hIord.inter Set.ordConnected_Ioi,
      Set.inter_subset_left, hA'_sub, hA'_I', hcard,
      hf.subset Set.inter_subset_left ((hIord.inter Set.ordConnected_Ioi).convex), Or.inl ?_⟩
    intro x hx y hy hxy
    have hsl1 := hf.slope_strict_mono_adjacent (hAI ha₀) hx.1 ha₁_mem.2 hx.2
    have hsl2 := hf.slope_strict_mono_adjacent (hAI ha₁_mem.1) hy.1 hx.2 hxy
    have h0 : 0 ≤ (f a₁ - f a₀) / (a₁ - a₀) :=
      div_nonneg (sub_nonneg.2 (hmin a₁ ha₁_mem.1)) (sub_nonneg.2 ha₁_mem.2.le)
    have hpos : 0 < (f y - f x) / (y - x) := (h0.trans_lt hsl1).trans hsl2
    have hsub : 0 < f y - f x := (div_pos_iff_of_pos_right (sub_pos.2 hxy)).1 hpos
    linarith
  · have hlt3 : 3 ≤ #A_lt := by omega
    have hlt_ne : A_lt.Nonempty := Finset.card_pos.1 (by omega)
    set a₁ : ℝ := A_lt.max' hlt_ne
    have ha₁_mem : a₁ ∈ A_lt := A_lt.max'_mem hlt_ne
    simp only [A_lt, Finset.mem_filter] at ha₁_mem
    set I' : Set ℝ := I ∩ Set.Iio a₁
    set A' : Finset ℝ := A_lt.erase a₁
    have hA'_sub : A' ⊆ A := (A_lt.erase_subset a₁).trans (Finset.filter_subset _ _)
    have hA'_I' : (↑A' : Set ℝ) ⊆ I' := by
      intro x hx
      simp only [Finset.mem_coe, A', Finset.mem_erase, A_lt, Finset.mem_filter] at hx
      exact ⟨hAI hx.2.1, lt_of_le_of_ne (A_lt.le_max' x (Finset.mem_filter.2 hx.2)) hx.1⟩
    have hcard : #A ≤ 4 * #A' := by
      have : #A' = #A_lt - 1 := A_lt.card_erase_of_mem (A_lt.max'_mem hlt_ne)
      omega
    refine ⟨I', A', hI.inter isOpen_Iio, hIord.inter Set.ordConnected_Iio,
      Set.inter_subset_left, hA'_sub, hA'_I', hcard,
      hf.subset Set.inter_subset_left ((hIord.inter Set.ordConnected_Iio).convex), Or.inr ?_⟩
    intro x hx y hy hxy
    have hsl1 := hf.slope_strict_mono_adjacent hx.1 (hAI ha₁_mem.1) hxy hy.2
    have hsl2 := hf.slope_strict_mono_adjacent hy.1 (hAI ha₀) hy.2 ha₁_mem.2
    have h0 : (f a₀ - f a₁) / (a₀ - a₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmin a₁ ha₁_mem.1))
        (sub_nonneg.2 ha₁_mem.2.le)
    have hneg : (f y - f x) / (y - x) < 0 := (hsl1.trans hsl2).trans_le h0
    have hsub : f y - f x < 0 := by
      by_contra hge
      have hnn : 0 ≤ (f y - f x) / (y - x) :=
        div_nonneg (not_lt.1 hge) (sub_nonneg.2 hxy.le)
      linarith
    linarith

/-- Symmetric extremum splitting for a strictly concave function on a finite set. -/
theorem StrictConcaveOn.exists_open_mono_or_anti_subset {I : Set ℝ} {f : ℝ → ℝ} {A : Finset ℝ}
    (hI : IsOpen I) (hIord : I.OrdConnected) (hf : StrictConcaveOn ℝ I f)
    (hAI : (↑A : Set ℝ) ⊆ I) (hA : 6 ≤ #A) :
    ∃ (I' : Set ℝ) (A' : Finset ℝ),
      IsOpen I' ∧ I'.OrdConnected ∧ I' ⊆ I ∧ A' ⊆ A ∧ (↑A' : Set ℝ) ⊆ I' ∧
        #A ≤ 4 * #A' ∧ StrictConcaveOn ℝ I' f ∧ (StrictMonoOn f I' ∨ StrictAntiOn f I') := by
  obtain ⟨I', A', hI'open, hI'ord, hI'sub, hA'sub, hA'I', hcard, hcvx, hm⟩ :=
    hf.neg.exists_open_mono_or_anti_subset hI hIord hAI hA
  refine ⟨I', A', hI'open, hI'ord, hI'sub, hA'sub, hA'I', hcard, ?_, ?_⟩
  · simpa using hcvx.neg
  · rcases hm with hmono | hanti
    · exact Or.inr (by simpa using hmono.neg)
    · exact Or.inl (by simpa using hanti.neg)

/-! ### Inverse Function Theorem and First Four Inverse Derivatives -/

/-- If `V ⊆ ℝ` is open and `h : ℝ → ℝ` is `C^n` (`n ≠ 0`) on `V` with `deriv h x ≠ 0` on `V`, then
the image `h '' V` is open in `ℝ`. -/
theorem IsOpen.image_of_contDiffOn_deriv_ne_zero {V : Set ℝ} {h : ℝ → ℝ} {n : WithTop ℕ∞}
    (hV : IsOpen V) (hh : ContDiffOn ℝ n h V) (hn : n ≠ 0) (hderiv : ∀ x ∈ V, deriv h x ≠ 0) :
    IsOpen (h '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hhx : ContDiffAt ℝ n h x := hh.contDiffAt (hV.mem_nhds hx)
  have hsdx : HasStrictDerivAt h (deriv h x) x := hhx.hasStrictDerivAt_deriv hn
  rw [← hsdx.map_nhds_eq (hderiv x hx)]
  exact image_mem_map (hV.mem_nhds hx)

/-- If `V ⊆ ℝ` is open and `h : ℝ → ℝ` is `C^n` (`n ≠ 0`) and injective on `V` with `deriv h x ≠ 0`
on `V`, then `Function.invFunOn h V` is `C^n` on `h '' V`. -/
theorem ContDiffOn.invFunOn_of_deriv_ne_zero {V : Set ℝ} {h : ℝ → ℝ} {n : WithTop ℕ∞}
    (hV : IsOpen V) (hh : ContDiffOn ℝ n h V) (hn : n ≠ 0) (hinj : Set.InjOn h V)
    (hderiv : ∀ x ∈ V, deriv h x ≠ 0) :
    ContDiffOn ℝ n (Function.invFunOn h V) (h '' V) := by
  have hU : IsOpen (h '' V) := hV.image_of_contDiffOn_deriv_ne_zero hh hn hderiv
  rintro _ ⟨x, hx, rfl⟩
  have hhx : ContDiffAt ℝ n h x := hh.contDiffAt (hV.mem_nhds hx)
  have hsdx : HasStrictDerivAt h (deriv h x) x := hhx.hasStrictDerivAt_deriv hn
  have hf' := (hsdx.hasStrictFDerivAt_equiv (hderiv x hx)).hasFDerivAt
  have hloc : ContDiffAt ℝ n (hhx.localInverse hf' hn) (h x) := hhx.to_localInverse hf' hn
  have heq : hhx.localInverse hf' hn =ᶠ[𝓝 (h x)] Function.invFunOn h V := by
    have h1 : ∀ᶠ w in 𝓝 (h x), hhx.localInverse hf' hn w ∈ V :=
      hloc.continuousAt.preimage_mem_nhds
        (by rw [hhx.localInverse_apply_image hf' hn]; exact hV.mem_nhds hx)
    have h2 : ∀ᶠ w in 𝓝 (h x), h (hhx.localInverse hf' hn w) = w :=
      (hhx.hasStrictFDerivAt hf' hn).eventually_right_inverse
    have h3 : ∀ᶠ w in 𝓝 (h x), w ∈ h '' V := hU.mem_nhds ⟨x, hx, rfl⟩
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    exact hinj hw1 (Function.invFunOn_mem hw3) (by rw [hw2, Function.invFunOn_eq hw3])
  exact (hloc.congr_of_eventuallyEq heq.symm).contDiffWithinAt

namespace Real

/-- Combined openness of `h '' V` and `C^4` regularity of `Function.invFunOn h V` on `h '' V` for an
injective `C^4` map `h` on an open set `V ⊆ ℝ` with nonvanishing derivative. -/
theorem isOpen_and_contDiffOn_four_invFunOn {V : Set ℝ} {h : ℝ → ℝ}
    (hV : IsOpen V) (hh : ContDiffOn ℝ 4 h V) (hinj : Set.InjOn h V)
    (hderiv : ∀ x ∈ V, deriv h x ≠ 0) :
    IsOpen (h '' V) ∧ ContDiffOn ℝ 4 (Function.invFunOn h V) (h '' V) :=
  ⟨hV.image_of_contDiffOn_deriv_ne_zero hh (by decide) hderiv,
    ContDiffOn.invFunOn_of_deriv_ne_zero hV hh (by decide) hinj hderiv⟩

/-- Helper giving `HasDerivAt` of `iteratedDeriv k f` at a point of an open set on which `f` is
`C^4` (`k < 4`). -/
private lemma hasDerivAt_iteratedDeriv_of_contDiffOn_four {S : Set ℝ} {f : ℝ → ℝ}
    (hS : IsOpen S) (hf : ContDiffOn ℝ 4 f S) {k : ℕ} (hk : k < 4) {z : ℝ} (hz : z ∈ S) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f z) z := by
  have hk4 : (k : WithTop ℕ∞) < 4 := by exact_mod_cast hk
  have hd : DifferentiableOn ℝ (iteratedDeriv k f) S :=
    (hf.differentiableOn_iteratedDerivWithin hk4 hS.uniqueDiffOn).congr
      (iteratedDerivWithin_of_isOpen hS).symm
  rw [iteratedDeriv_succ]
  exact (hd.differentiableAt (hS.mem_nhds hz)).hasDerivAt

/-- Chain-rule step expressing `HasDerivAt (fun z ↦ iteratedDeriv k g (h z))` at `x ∈ V`. -/
private lemma hasDerivAt_comp_iteratedDeriv_invFunOn {V : Set ℝ} {h : ℝ → ℝ}
    (hV : IsOpen V) (hh : ContDiffOn ℝ 4 h V) (hinj : Set.InjOn h V)
    (hderiv : ∀ z ∈ V, deriv h z ≠ 0) {k : ℕ} (hk : k < 4) {x : ℝ} (hx : x ∈ V) :
    HasDerivAt (fun z ↦ iteratedDeriv k (Function.invFunOn h V) (h z))
      (iteratedDeriv (k + 1) (Function.invFunOn h V) (h x) * iteratedDeriv 1 h x) x := by
  obtain ⟨hU, hg4⟩ := isOpen_and_contDiffOn_four_invFunOn hV hh hinj hderiv
  have hdg := hasDerivAt_iteratedDeriv_of_contDiffOn_four hU hg4 hk ⟨x, hx, rfl⟩
  have hdh : HasDerivAt h (iteratedDeriv 1 h x) x := by
    simpa [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_of_contDiffOn_four hV hh (by omega : 0 < 4) hx
  exact HasDerivAt.comp x hdg hdh

/-- First derivative formula for `Function.invFunOn h V` at `h x` (`x ∈ V`). -/
theorem iteratedDeriv_one_invFunOn {V : Set ℝ} {h : ℝ → ℝ}
    (hV : IsOpen V) (hh : ContDiffOn ℝ 4 h V) (hinj : Set.InjOn h V)
    (hderiv : ∀ z ∈ V, deriv h z ≠ 0) {x : ℝ} (hx : x ∈ V) :
    iteratedDeriv 1 (Function.invFunOn h V) (h x) = 1 / iteratedDeriv 1 h x := by
  have hhx : ContDiffAt ℝ 4 h x := hh.contDiffAt (hV.mem_nhds hx)
  have hsdx : HasStrictDerivAt h (deriv h x) x := hhx.hasStrictDerivAt_deriv (by decide)
  have hleft : ∀ᶠ z in 𝓝 x, Function.invFunOn h V (h z) = z :=
    eventually_of_mem (hV.mem_nhds hx) fun z hz ↦ hinj.leftInvOn_invFunOn hz
  have hd := (hsdx.to_local_left_inverse (hderiv x hx) hleft).hasDerivAt.deriv
  rw [iteratedDeriv_one, iteratedDeriv_one, hd, one_div]

/-- Second derivative formula for `Function.invFunOn h V` at `h x` (`x ∈ V`). -/
theorem iteratedDeriv_two_invFunOn {V : Set ℝ} {h : ℝ → ℝ}
    (hV : IsOpen V) (hh : ContDiffOn ℝ 4 h V) (hinj : Set.InjOn h V)
    (hderiv : ∀ z ∈ V, deriv h z ≠ 0) {x : ℝ} (hx : x ∈ V) :
    iteratedDeriv 2 (Function.invFunOn h V) (h x) =
      -iteratedDeriv 2 h x / (iteratedDeriv 1 h x) ^ 3 := by
  have h1ne : iteratedDeriv 1 h x ≠ 0 := by simpa [iteratedDeriv_one] using hderiv x hx
  have hlhs := hasDerivAt_comp_iteratedDeriv_invFunOn hV hh hinj hderiv (by omega : 1 < 4) hx
  have hev : (fun z ↦ iteratedDeriv 1 (Function.invFunOn h V) (h z)) =ᶠ[𝓝 x]
      fun z ↦ (iteratedDeriv 1 h z)⁻¹ :=
    eventually_of_mem (hV.mem_nhds hx) fun z hz ↦ by
      dsimp only
      rw [iteratedDeriv_one_invFunOn hV hh hinj hderiv hz, one_div]
  have hd1 := hasDerivAt_iteratedDeriv_of_contDiffOn_four hV hh (by omega : 1 < 4) hx
  have hrhs := hd1.inv h1ne
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  apply mul_right_cancel₀ h1ne
  rw [heq]
  field_simp

/-- Third derivative formula for `Function.invFunOn h V` at `h x` (`x ∈ V`). -/
theorem iteratedDeriv_three_invFunOn {V : Set ℝ} {h : ℝ → ℝ}
    (hV : IsOpen V) (hh : ContDiffOn ℝ 4 h V) (hinj : Set.InjOn h V)
    (hderiv : ∀ z ∈ V, deriv h z ≠ 0) {x : ℝ} (hx : x ∈ V) :
    iteratedDeriv 3 (Function.invFunOn h V) (h x) =
      (-iteratedDeriv 3 h x * iteratedDeriv 1 h x + 3 * (iteratedDeriv 2 h x) ^ 2) /
        (iteratedDeriv 1 h x) ^ 5 := by
  have h1ne : iteratedDeriv 1 h x ≠ 0 := by simpa [iteratedDeriv_one] using hderiv x hx
  have hlhs := hasDerivAt_comp_iteratedDeriv_invFunOn hV hh hinj hderiv (by omega : 2 < 4) hx
  have hev : (fun z ↦ iteratedDeriv 2 (Function.invFunOn h V) (h z)) =ᶠ[𝓝 x]
      fun z ↦ -iteratedDeriv 2 h z / (iteratedDeriv 1 h z) ^ 3 :=
    eventually_of_mem (hV.mem_nhds hx) fun z hz ↦
      iteratedDeriv_two_invFunOn hV hh hinj hderiv hz
  have hd1 := hasDerivAt_iteratedDeriv_of_contDiffOn_four hV hh (by omega : 1 < 4) hx
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiffOn_four hV hh (by omega : 2 < 4) hx
  have hrhs := hd2.neg.div (hd1.pow 3) (pow_ne_zero 3 h1ne)
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  simp only [Pi.pow_apply, Pi.neg_apply] at heq
  apply mul_right_cancel₀ h1ne
  rw [heq]
  field_simp
  ring

/-- Fourth derivative formula for `Function.invFunOn h V` at `h x` (`x ∈ V`). -/
theorem iteratedDeriv_four_invFunOn {V : Set ℝ} {h : ℝ → ℝ}
    (hV : IsOpen V) (hh : ContDiffOn ℝ 4 h V) (hinj : Set.InjOn h V)
    (hderiv : ∀ z ∈ V, deriv h z ≠ 0) {x : ℝ} (hx : x ∈ V) :
    iteratedDeriv 4 (Function.invFunOn h V) (h x) =
      (10 * iteratedDeriv 1 h x * iteratedDeriv 2 h x * iteratedDeriv 3 h x -
          (iteratedDeriv 1 h x) ^ 2 * iteratedDeriv 4 h x -
          15 * (iteratedDeriv 2 h x) ^ 3) /
        (iteratedDeriv 1 h x) ^ 7 := by
  have h1ne : iteratedDeriv 1 h x ≠ 0 := by simpa [iteratedDeriv_one] using hderiv x hx
  have hlhs := hasDerivAt_comp_iteratedDeriv_invFunOn hV hh hinj hderiv (by omega : 3 < 4) hx
  have hev : (fun z ↦ iteratedDeriv 3 (Function.invFunOn h V) (h z)) =ᶠ[𝓝 x]
      fun z ↦ (-iteratedDeriv 3 h z * iteratedDeriv 1 h z + 3 * (iteratedDeriv 2 h z) ^ 2) /
        (iteratedDeriv 1 h z) ^ 5 :=
    eventually_of_mem (hV.mem_nhds hx) fun z hz ↦
      iteratedDeriv_three_invFunOn hV hh hinj hderiv hz
  have hd1 := hasDerivAt_iteratedDeriv_of_contDiffOn_four hV hh (by omega : 1 < 4) hx
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiffOn_four hV hh (by omega : 2 < 4) hx
  have hd3 := hasDerivAt_iteratedDeriv_of_contDiffOn_four hV hh (by omega : 3 < 4) hx
  have hnum := (hd3.neg.mul hd1).add ((hd2.pow 2).const_mul 3)
  have hrhs := hnum.div (hd1.pow 5) (pow_ne_zero 5 h1ne)
  have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply] at heq
  apply mul_right_cancel₀ h1ne
  rw [heq]
  field_simp
  ring

/-! ### Local Agreement of Iterated Derivatives and Zero-Free Subinterval Pigeonhole -/

/-- On an open subset `U ⊆ R` of `ℝ`, the `k`-th iterated derivative within `R` agrees with the
ambient `k`-th iterated derivative on `U`. -/
theorem iteratedDerivWithin_eq_iteratedDeriv_of_isOpen_subset {U R : Set ℝ}
    (hUR : U ⊆ R) (hU : IsOpen U) (g : ℝ → ℝ) (k : ℕ) {y : ℝ} (hy : y ∈ U) :
    iteratedDerivWithin k g R y = iteratedDeriv k g y := by
  induction k generalizing y with
  | zero => simp
  | succ m ih =>
    have hnhds : R ∈ 𝓝 y := mem_of_superset (hU.mem_nhds hy) hUR
    have hev : iteratedDerivWithin m g R =ᶠ[𝓝 y] iteratedDeriv m g :=
      eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ ih hz
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ, derivWithin_of_mem_nhds hnhds, hev.deriv_eq]

/-- If `U ⊆ R` with `U` open and `iteratedDerivWithin k g R` is differentiable within `R` for every
`k < m`, then the ambient `iteratedDeriv k g` is differentiable on `U` for every `k < m`. -/
theorem differentiableOn_iteratedDeriv_of_isOpen_subset {U R : Set ℝ} {g : ℝ → ℝ} {m : ℕ}
    (hUR : U ⊆ R) (hU : IsOpen U)
    (hd : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k g R) R) :
    ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k g) U := by
  intro k hk y hy
  have hnhds : R ∈ 𝓝 y := mem_of_superset (hU.mem_nhds hy) hUR
  have hdat : DifferentiableAt ℝ (iteratedDerivWithin k g R) y :=
    (hd k hk y (hUR hy)).differentiableAt hnhds
  have hev : iteratedDerivWithin k g R =ᶠ[𝓝 y] iteratedDeriv k g :=
    eventually_of_mem (hU.mem_nhds hy) fun z hz ↦
      iteratedDerivWithin_eq_iteratedDeriv_of_isOpen_subset hUR hU g k hz
  exact (hdat.congr_of_eventuallyEq hev.symm).differentiableWithinAt

/-- Inductive pigeonhole extraction of an open order-connected subinterval of `U \ F` capturing at
least `1 / (#F + 1)` of a finite set `Y₀ ⊆ U \ F`. -/
private lemma exists_open_ordConnected_disjoint_finset :
    ∀ (n : ℕ) {U : Set ℝ} {F Y₀ : Finset ℝ},
      #F = n → IsOpen U → U.OrdConnected → (↑Y₀ : Set ℝ) ⊆ U \ (↑F : Set ℝ) →
      ∃ (J : Set ℝ) (Y' : Finset ℝ),
        IsOpen J ∧ J.OrdConnected ∧ J ⊆ U \ (↑F : Set ℝ) ∧
          Y' ⊆ Y₀ ∧ (↑Y' : Set ℝ) ⊆ J ∧ #Y₀ ≤ (n + 1) * #Y'
  | 0, U, F, Y₀, hF, hU, hUord, hY₀ => by
    obtain rfl : F = ∅ := Finset.card_eq_zero.1 hF
    simp only [Finset.coe_empty, Set.sdiff_empty] at hY₀ ⊢
    exact ⟨U, Y₀, hU, hUord, Set.Subset.rfl, Finset.Subset.rfl, hY₀, by omega⟩
  | n + 1, U, F, Y₀, hF, hU, hUord, hY₀ => by
    have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
    let z : ℝ := F.min' hFne
    have hzF : z ∈ F := F.min'_mem hFne
    let F' : Finset ℝ := F.erase z
    have hF'card : #F' = n := by
      rw [show F' = F.erase z from rfl, F.card_erase_of_mem hzF]
      omega
    let Y₁ : Finset ℝ := {y ∈ Y₀ | y < z}
    let Y₂ : Finset ℝ := {y ∈ Y₀ | z < y}
    have hz_notMem : z ∉ Y₀ := fun hzY ↦ (hY₀ hzY).2 hzF
    have hpart : #Y₁ + #Y₂ = #Y₀ := by
      have hdisj : Disjoint Y₁ Y₂ :=
        Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
          simp only [Y₁, Y₂, Finset.mem_filter] at hx1 hx2
          linarith
      have hunion : Y₁ ∪ Y₂ = Y₀ := by
        ext x
        simp only [Y₁, Y₂, Finset.mem_union, Finset.mem_filter]
        refine ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx ↦ ?_⟩
        have hne : x ≠ z := fun h ↦ hz_notMem (h ▸ hx)
        exact (lt_or_gt_of_ne hne).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases hcase : #Y₀ ≤ (n + 2) * #Y₁
    · refine ⟨U ∩ Set.Iio z, Y₁, hU.inter isOpen_Iio, hUord.inter Set.ordConnected_Iio,
        ?_, Finset.filter_subset _ _, ?_, hcase⟩
      · intro x hx
        refine ⟨hx.1, fun hxF ↦ ?_⟩
        have hle : z ≤ x := F.min'_le x hxF
        have hlt : x < z := hx.2
        linarith
      · intro x hx
        simp only [Finset.mem_coe, Y₁, Finset.mem_filter] at hx
        exact ⟨(hY₀ hx.1).1, hx.2⟩
    · have hmul : (n + 1) * #Y₀ < (n + 2) * #Y₂ := by
        have hlt : (n + 2) * #Y₁ < #Y₀ := not_le.1 hcase
        nlinarith
      have hY₂_sub : (↑Y₂ : Set ℝ) ⊆ (U ∩ Set.Ioi z) \ (↑F' : Set ℝ) := by
        intro x hx
        simp only [Finset.mem_coe, Y₂, Finset.mem_filter] at hx
        exact ⟨⟨(hY₀ hx.1).1, hx.2⟩, fun hxF' ↦ (hY₀ hx.1).2 (F.erase_subset z hxF')⟩
      obtain ⟨J, Y', hJopen, hJord, hJsub, hY'sub, hY'J, hY'card⟩ :=
        exists_open_ordConnected_disjoint_finset n hF'card
          (hU.inter isOpen_Ioi) (hUord.inter Set.ordConnected_Ioi) hY₂_sub
      refine ⟨J, Y', hJopen, hJord, ?_, hY'sub.trans (Finset.filter_subset _ _), hY'J, ?_⟩
      · intro x hx
        obtain ⟨⟨hxU, hxz⟩, hxF'⟩ := hJsub hx
        refine ⟨hxU, fun hxF ↦ ?_⟩
        rcases eq_or_ne x z with rfl | hne
        · exact lt_irrefl _ hxz
        · exact hxF' (Finset.mem_erase.2 ⟨hne, hxF⟩)
      · have hprod : (n + 1) * #Y₀ ≤ (n + 1) * ((n + 2) * #Y') := by nlinarith
        exact Nat.le_of_mul_le_mul_left hprod (by omega)

/-- Subadditivity of `Set.encard` across a finite union indexed by a `Finset`. -/
private lemma encard_biUnion_finset_le {α β : Type*} (s : Finset α)
    (t : α → Set β) : (⋃ i ∈ s, t i).encard ≤ ∑ i ∈ s, (t i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu : (⋃ i ∈ insert a s, t i) = t a ∪ ⋃ i ∈ s, t i := by
      ext x
      simp
    rw [hu, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add_right ih _)

/-- Zero-free open-subinterval pigeonhole: if `U ⊆ ℝ` is open and order-connected,
`iteratedDeriv k g` is differentiable on `U` for `k < 4`, the combined zero count of
`iteratedDeriv 1 g` through `iteratedDeriv 4 g` on `U` is at most `M`, and `Y ⊆ U` satisfies
`2 * (M + 1) ≤ #Y`, then there exist an open order-connected subinterval `J ⊆ U` and `Y' ⊆ Y` in
`J` with `#Y ≤ 2 * (M + 1) * #Y'` on which `iteratedDeriv 1 g` through `iteratedDeriv 4 g` never
vanish. -/
theorem exists_open_ordConnected_subset_deriv_ne_zero
    {U : Set ℝ} {M : ℕ} {g : ℝ → ℝ} {Y : Finset ℝ}
    (hU : IsOpen U) (hUord : U.OrdConnected)
    (hg : ∀ k < 4, DifferentiableOn ℝ (iteratedDeriv k g) U)
    (hzero : ∑ k ∈ Finset.Icc 1 4, {y ∈ U | iteratedDeriv k g y = 0}.encard ≤ (M : ℕ∞))
    (hYU : (↑Y : Set ℝ) ⊆ U) (hY : 2 * (M + 1) ≤ #Y) :
    ∃ (J : Set ℝ) (Y' : Finset ℝ),
      IsOpen J ∧ J.OrdConnected ∧ J ⊆ U ∧ Y' ⊆ Y ∧ (↑Y' : Set ℝ) ⊆ J ∧
        #Y ≤ 2 * (M + 1) * #Y' ∧
        (∀ k < 4, DifferentiableOn ℝ (iteratedDeriv k g) J) ∧
        (∀ k ∈ Finset.Icc 1 4, ∀ y ∈ J, iteratedDeriv k g y ≠ 0) := by
  classical
  let Z : Set ℝ := ⋃ k ∈ Finset.Icc 1 4, {y ∈ U | iteratedDeriv k g y = 0}
  have hZ_encard : Z.encard ≤ (M : ℕ∞) :=
    (encard_biUnion_finset_le (Finset.Icc 1 4)
      (fun k ↦ {y ∈ U | iteratedDeriv k g y = 0})).trans hzero
  have hZ_fin : Z.Finite :=
    Set.encard_lt_top_iff.1 (lt_of_le_of_lt hZ_encard (WithTop.coe_lt_top M))
  let F : Finset ℝ := hZ_fin.toFinset
  have hF_coe : (↑F : Set ℝ) = Z := hZ_fin.coe_toFinset
  have hF_le : #F ≤ M := by
    have : (#F : ℕ∞) = Z.encard := by rw [← Set.encard_coe_eq_coe_finsetCard, hF_coe]
    exact_mod_cast this.le.trans hZ_encard
  let Y₀ : Finset ℝ := Y \ F
  have hY₀_card : #Y ≤ #Y₀ + M := by
    have hsub := Finset.le_card_sdiff F Y
    rw [show Y₀ = Y \ F from rfl]
    omega
  have hY₀_sub : (↑Y₀ : Set ℝ) ⊆ U \ (↑F : Set ℝ) := by
    rw [Finset.coe_sdiff]
    exact fun x hx ↦ ⟨hYU hx.1, hx.2⟩
  obtain ⟨J, Y', hJopen, hJord, hJsub, hY'sub, hY'J, hY'card⟩ :=
    exists_open_ordConnected_disjoint_finset #F rfl hU hUord hY₀_sub
  refine ⟨J, Y', hJopen, hJord, hJsub.trans Set.sdiff_subset,
    hY'sub.trans Finset.sdiff_subset, hY'J, ?_,
    fun k hk ↦ (hg k hk).mono (hJsub.trans Set.sdiff_subset), ?_⟩
  · have h1 : #Y₀ ≤ (M + 1) * #Y' :=
      hY'card.trans (Nat.mul_le_mul_right #Y' (by omega))
    nlinarith
  · intro k hk y hy hzero_y
    have hyZ : y ∈ Z := Set.mem_biUnion hk ⟨(hJsub hy).1, hzero_y⟩
    exact (hJsub hy).2 (hF_coe.symm ▸ hyZ)

/-! ### Concrete Benchmarks: Smooth Exponential Witness and Quadratic Counterexample -/

/-- Smooth exponential non-vacuity witness (`M = 0`): for `f = Real.exp` on `ℝ` and any step
`0 < d`, `Real.exp` is smooth and strictly convex on `ℝ`, `Real.shiftDiff Real.exp d` maps `ℝ`
onto `(0, ∞)` with strictly positive derivative, and the first four derivatives of its inverse
`Function.invFunOn (Real.shiftDiff Real.exp d) Set.univ` have `0` zeroes on `(0, ∞)`. -/
theorem exp_shiftDiff_invFunOn_deriv_zero_encard {d : ℝ} (hd : 0 < d) :
    StrictConvexOn ℝ Set.univ Real.exp ∧
      Real.shiftDiff Real.exp d '' Set.univ = Set.Ioi 0 ∧
      (∀ x : ℝ, deriv (Real.shiftDiff Real.exp d) x ≠ 0) ∧
      ∑ k ∈ Finset.Icc 1 4,
        {y ∈ Set.Ioi (0 : ℝ) |
          iteratedDeriv k (Function.invFunOn (Real.shiftDiff Real.exp d) Set.univ) y = 0}.encard =
        0 := by
  set h : ℝ → ℝ := Real.shiftDiff Real.exp d
  set c : ℝ := Real.exp d - 1
  have hc : 0 < c := sub_pos.2 (Real.one_lt_exp_iff.2 hd)
  have hh_eq : ∀ x, h x = c * Real.exp x := fun x ↦ by
    simp only [h, shiftDiff_apply, Real.exp_add, c]
    ring
  have hh_fun : h = fun x ↦ c * Real.exp x := funext hh_eq
  have hh_img : h '' Set.univ = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, hh_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ mul_pos hc (Real.exp_pos x), fun hy ↦ ?_⟩
    refine ⟨Real.log (y / c), ?_⟩
    rw [Real.exp_log (div_pos hy hc), mul_div_cancel₀ _ hc.ne']
  have hh_iter : ∀ k : ℕ, iteratedDeriv k h = h := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      ext x
      rw [iteratedDeriv_succ, ih, hh_fun, deriv_const_mul _ (Real.differentiableAt_exp),
        Real.deriv_exp]
  have hh_deriv_ne : ∀ x : ℝ, deriv h x ≠ 0 := by
    intro x
    have := hh_iter 1
    rw [iteratedDeriv_one] at this
    rw [this, hh_eq]
    exact (mul_pos hc (Real.exp_pos x)).ne'
  have hh_inj : Set.InjOn h Set.univ := by
    simpa [h] using strictConvexOn_exp.injOn_shiftDiff hd
  have hh_cd : ContDiffOn ℝ 4 h Set.univ :=
    hh_fun ▸ (contDiff_const.mul Real.contDiff_exp).contDiffOn
  refine ⟨strictConvexOn_exp, hh_img, hh_deriv_ne, ?_⟩
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro y ⟨hy, hy0⟩
  have hy_img : y ∈ h '' Set.univ := hh_img.symm ▸ hy
  rcases hy_img with ⟨x, -, rfl⟩
  have hxpos : 0 < h x := by rw [hh_eq]; exact mul_pos hc (Real.exp_pos x)
  simp only [Finset.mem_Icc] at hk
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
  · rw [iteratedDeriv_one_invFunOn isOpen_univ hh_cd hh_inj (fun z _ ↦ hh_deriv_ne z) trivial,
      hh_iter 1] at hy0
    exact (one_div_pos.2 hxpos).ne' hy0
  · rw [iteratedDeriv_two_invFunOn isOpen_univ hh_cd hh_inj (fun z _ ↦ hh_deriv_ne z) trivial,
      hh_iter 1, hh_iter 2] at hy0
    have hne : -h x / h x ^ 3 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 hxpos.ne') (pow_ne_zero 3 hxpos.ne')
    exact hne hy0
  · rw [iteratedDeriv_three_invFunOn isOpen_univ hh_cd hh_inj (fun z _ ↦ hh_deriv_ne z) trivial,
      hh_iter 1, hh_iter 2, hh_iter 3] at hy0
    have hnum : -h x * h x + 3 * h x ^ 2 = 2 * h x ^ 2 := by ring
    rw [hnum] at hy0
    exact (div_pos (by positivity) (pow_pos hxpos 5)).ne' hy0
  · rw [iteratedDeriv_four_invFunOn isOpen_univ hh_cd hh_inj (fun z _ ↦ hh_deriv_ne z) trivial,
      hh_iter 1, hh_iter 2, hh_iter 3, hh_iter 4] at hy0
    have hnum : 10 * h x * h x * h x - h x ^ 2 * h x - 15 * h x ^ 3 = -6 * h x ^ 3 := by ring
    rw [hnum] at hy0
    have hne : -6 * h x ^ 3 / h x ^ 7 ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hxpos.ne')) (pow_ne_zero 7 hxpos.ne')
    exact hne hy0

/-- Quadratic infinite-zero sharpness counterexample: for the strictly convex quadratic
`q(x) = x ^ 2` on `ℝ` and any step `0 < d`, `Real.shiftDiff q d` maps `ℝ` onto `ℝ`, and the inverse
`Function.invFunOn (Real.shiftDiff q d) Set.univ` has identically vanishing second, third, and
fourth derivatives, so its combined derivative-zero count on `ℝ` is `⊤`. -/
theorem sq_shiftDiff_invFunOn_deriv_zero_encard_eq_top {d : ℝ} (hd : 0 < d) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) ∧
      Real.shiftDiff (fun x : ℝ ↦ x ^ 2) d '' Set.univ = Set.univ ∧
      ∑ k ∈ Finset.Icc 1 4,
        {y ∈ (Set.univ : Set ℝ) |
          iteratedDeriv k (Function.invFunOn (Real.shiftDiff (fun x : ℝ ↦ x ^ 2) d) Set.univ) y =
            0}.encard = ⊤ := by
  have hconv : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
    Even.strictConvexOn_pow ⟨1, rfl⟩ (by decide)
  set h : ℝ → ℝ := Real.shiftDiff (fun x : ℝ ↦ x ^ 2) d
  have hh_eq : ∀ x, h x = 2 * d * x + d ^ 2 := fun x ↦ by
    simp only [h, shiftDiff_apply]
    ring
  have hh_img : h '' Set.univ = Set.univ := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true, hh_eq]
    refine ⟨(y - d ^ 2) / (2 * d), ?_⟩
    field_simp [hd.ne']
    ring
  have hinv_eq : Function.invFunOn h Set.univ = fun y ↦ (y - d ^ 2) / (2 * d) := by
    ext y
    have hy : y ∈ h '' Set.univ := hh_img.symm ▸ Set.mem_univ y
    have h1 := Function.invFunOn_eq hy
    rw [hh_eq] at h1
    have hd2 : 2 * d ≠ 0 := by positivity
    apply mul_left_cancel₀ hd2
    field_simp [hd.ne']
    linarith
  have hd1_inv : deriv (Function.invFunOn h Set.univ) = fun _ ↦ (2 * d)⁻¹ := by
    ext y
    rw [hinv_eq]
    have hfun : (fun z : ℝ ↦ (z - d ^ 2) / (2 * d)) = fun z ↦ (2 * d)⁻¹ * z - d / 2 := by
      ext z; field_simp [hd.ne']
    rw [hfun, deriv_sub_const, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  have hd2_inv : iteratedDeriv 2 (Function.invFunOn h Set.univ) = 0 := by
    ext y
    simp [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hd1_inv]
  have hset2 : {y ∈ (Set.univ : Set ℝ) |
      iteratedDeriv 2 (Function.invFunOn h Set.univ) y = 0} = Set.univ := by
    ext y
    simp [hd2_inv]
  refine ⟨hconv, hh_img, ?_⟩
  have hle : (Set.univ : Set ℝ).encard ≤ ∑ k ∈ Finset.Icc 1 4,
      {y ∈ (Set.univ : Set ℝ) |
        iteratedDeriv k (Function.invFunOn h Set.univ) y = 0}.encard := by
    calc (Set.univ : Set ℝ).encard
      _ = {y ∈ (Set.univ : Set ℝ) |
            iteratedDeriv 2 (Function.invFunOn h Set.univ) y = 0}.encard := by rw [hset2]
      _ ≤ ∑ k ∈ Finset.Icc 1 4,
            {y ∈ (Set.univ : Set ℝ) |
              iteratedDeriv k (Function.invFunOn h Set.univ) y = 0}.encard :=
        Finset.single_le_sum
          (f := fun k ↦
            {y ∈ (Set.univ : Set ℝ) |
              iteratedDeriv k (Function.invFunOn h Set.univ) y = 0}.encard)
          (fun _ _ ↦ zero_le) (by decide : 2 ∈ Finset.Icc 1 4)
  rw [Set.encard_univ, ENat.card_eq_top_of_infinite] at hle
  exact top_unique hle

end Real
