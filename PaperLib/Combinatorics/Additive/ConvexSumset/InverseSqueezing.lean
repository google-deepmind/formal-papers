module

public import PaperLib.Combinatorics.Additive.ConvexSumset.InverseDeriv
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.Additive.ConvexSumset.HigherSqueezing
import PaperLib.Combinatorics.Additive.DyadicPigeonhole
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Shift-Difference Nonvanishing and the Roche-Newton Inverse-Shift Sum-Difference Bound

Establishes nonvanishing of `deriv (Real.shiftDiff f d)` under strict convexity or concavity,
`C^4` inverse-shift derivative regularity, and Roche-Newton's super-`3/2` sum-difference bound
`(#A)^41 ≤ C₄ * (log(2 * #A))^{D₄} * #(8 • A - 7 • A)^16 * #(5 • f(A) - 4 • f(A))^11`
when positive-step shift-difference inverses have bounded derivative-zero counts (`≤ M`).

## Main declarations

* `StrictConvexOn.deriv_shiftDiff_pos`, `StrictConcaveOn.deriv_shiftDiff_neg`,
  `Real.deriv_shiftDiff_ne_zero_of_strictConvexOn_or_strictConcaveOn`: sign and nonvanishing of
  `deriv (Real.shiftDiff f d)` on `I.shiftDomain d` for `0 < d`.
* `Real.differentiableOn_iteratedDeriv_invFunOn_shiftDiff`: `C^4` regularity of strictly convex or
  concave `f` on open `I` yields differentiability of the first four inverse derivatives.
* `Finset.exists_const_card_eight_sub_seven_pow_mul_five_sub_four_pow_ge`: Roche-Newton
  inverse-shift sum-difference bound under bounded inverse derivative zeroes (`≤ M`).
* `Finset.exists_const_card_eight_sub_seven_pow_mul_five_sub_four_exp_pow_ge`: `M = 0`
  specialization to `f = Real.exp` on `ℝ`.

## References

* Michalis Kokkinos, Oliver Roche-Newton, *Growth beyond exponent $3/2$ for convexity and
  iterated sum sets*, arXiv:2609.15265 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped BigOperators ContDiff Finset Pointwise Topology

/-! ### 1. Shift-Difference Derivative Nonvanishing and `C^4` Inverse Regularity -/

section ShiftDiffDeriv

/-- If `f : ℝ → ℝ` is differentiable on an open set `U ⊇ I` and strictly convex on `I`, then for
every `d > 0` and `x ∈ I.shiftDomain d`, `0 < deriv (Real.shiftDiff f d) x`. -/
theorem StrictConvexOn.deriv_shiftDiff_pos {U I : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hIU : I ⊆ U) (hdiff : DifferentiableOn ℝ f U)
    (hf : StrictConvexOn ℝ I f) {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    0 < deriv (Real.shiftDiff f d) x := by
  have hmono : StrictMonoOn (deriv f) I :=
    hf.strictMonoOn_deriv fun z hz ↦ hdiff.differentiableAt (hU.mem_nhds (hIU hz))
  have hlt : deriv f x < deriv f (x + d) :=
    hmono (I.shiftDomain_subset d hx) (Set.add_mem_of_mem_shiftDomain hx) (by linarith)
  have h0 : ∀ j < 1, DifferentiableOn ℝ (iteratedDeriv j f) U := fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    simpa using hdiff
  have hshift := Real.iteratedDeriv_shiftDiff_of_differentiableOn hU h0 d
    (Set.shiftDomain_mono hIU d hx)
  simp only [iteratedDeriv_one, Real.shiftDiff_apply] at hshift
  linarith

/-- If `f : ℝ → ℝ` is differentiable on an open set `U ⊇ I` and strictly concave on `I`, then for
every `d > 0` and `x ∈ I.shiftDomain d`, `deriv (Real.shiftDiff f d) x < 0`. -/
theorem StrictConcaveOn.deriv_shiftDiff_neg {U I : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hIU : I ⊆ U) (hdiff : DifferentiableOn ℝ f U)
    (hf : StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    deriv (Real.shiftDiff f d) x < 0 := by
  have hpos := hf.neg.deriv_shiftDiff_pos hU hIU hdiff.neg hd hx
  rw [Real.shiftDiff_neg, deriv.neg] at hpos; linarith

/-- If `f : ℝ → ℝ` is differentiable on an open set `U ⊇ I` and either strictly convex or strictly
concave on `I`, then `deriv (Real.shiftDiff f d) x ≠ 0` for every `d > 0` and
`x ∈ I.shiftDomain d`. -/
theorem Real.deriv_shiftDiff_ne_zero_of_strictConvexOn_or_strictConcaveOn
    {U I : Set ℝ} {f : ℝ → ℝ} (hU : IsOpen U) (hIU : I ⊆ U) (hdiff : DifferentiableOn ℝ f U)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : x ∈ I.shiftDomain d) :
    deriv (Real.shiftDiff f d) x ≠ 0 :=
  hf.elim (fun hc ↦ (hc.deriv_shiftDiff_pos hU hIU hdiff hd hx).ne')
    (fun hc ↦ (hc.deriv_shiftDiff_neg hU hIU hdiff hd hx).ne)

/-- If `I ⊆ ℝ` is open and `f : ℝ → ℝ` is `C^4` on `I` and strictly convex or strictly concave on
`I`, then for every `d > 0` and `k < 4`, the `k`-th iterated derivative of
`Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)` is differentiable on
`Real.shiftDiff f d '' I.shiftDomain d`. -/
theorem Real.differentiableOn_iteratedDeriv_invFunOn_shiftDiff
    {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ 4 f I)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) {d : ℝ} (hd : 0 < d)
    {k : ℕ} (hk : k < 4) :
    DifferentiableOn ℝ
      (iteratedDeriv k (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)))
      (Real.shiftDiff f d '' I.shiftDomain d) := by
  have hinj : Set.InjOn (Real.shiftDiff f d) (I.shiftDomain d) :=
    hf.elim (fun hc ↦ hc.injOn_shiftDiff hd) (fun hc ↦ hc.injOn_shiftDiff hd)
  have hderiv : ∀ x ∈ I.shiftDomain d, deriv (Real.shiftDiff f d) x ≠ 0 := fun x hx ↦
    Real.deriv_shiftDiff_ne_zero_of_strictConvexOn_or_strictConcaveOn hI Set.Subset.rfl
      (hf_cd.differentiableOn (by decide)) hf hd hx
  obtain ⟨hU, hg4⟩ := Real.isOpen_and_contDiffOn_four_invFunOn (hI.shiftDomain d)
    (Real.contDiffOn_shiftDiff hf_cd d) hinj hderiv
  exact (hg4.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hU.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen hU).symm

end ShiftDiffDeriv

namespace Finset

/-! ### 2. Pointwise Iterated Sum-Difference Helpers and Positive-Interval Partitioning -/

section PointwisePartition

private lemma image_neg_fun (A : Finset ℝ) (f : ℝ → ℝ) : A.image (-f) = -(A.image f) := by
  ext y; simp [mem_image, neg_eq_iff_eq_neg]

private lemma neg_image_comp_neg (A : Finset ℝ) (f : ℝ → ℝ) :
    (-A).image (fun x ↦ f (-x)) = A.image f := by
  ext y; simp only [mem_image, mem_neg']
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-x, hx, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨-a, by simpa using ha, by simpa using h⟩⟩

private lemma nsmul_neg_finset (k : ℕ) (S : Finset ℝ) : k • (-S) = -(k • S) := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul]; ext x; simp
  | succ m ih => rw [succ_nsmul, succ_nsmul, ih, ← neg_add]

private lemma nsmul_sub_nsmul_neg (p q : ℕ) (S : Finset ℝ) :
    p • (-S) - q • (-S) = -(p • S - q • S) := by
  rw [nsmul_neg_finset, nsmul_neg_finset, sub_eq_add_neg (-(p • S)), neg_neg,
    sub_eq_add_neg (p • S), neg_add, neg_neg]

private lemma subset_nsmul_sub_pred (S : Finset ℝ) (k : ℕ) : S ⊆ (k + 1) • S - k • S :=
    fun y hy ↦ by
  have hmem := sub_mem_sub (nsmul_mem_nsmul (n := k + 1) hy) (nsmul_mem_nsmul (n := k) hy)
  rwa [succ_nsmul y k, add_sub_cancel_left] at hmem

private lemma nsmul_sub_nsmul_subset {S : Finset ℝ} (hS : S.Nonempty) (p q k : ℕ) :
    p • S - q • S ⊆ (p + k) • S - (q + k) • S := by
  rcases hS with ⟨s₀, hs₀⟩; intro x hx; rcases mem_sub.mp hx with ⟨u, hu, v, hv, rfl⟩
  have hmem := sub_mem_sub (add_nsmul S p k ▸ add_mem_add hu (nsmul_mem_nsmul (n := k) hs₀))
    (add_nsmul S q k ▸ add_mem_add hv (nsmul_mem_nsmul (n := k) hs₀))
  rwa [show (u + k • s₀) - (v + k • s₀) = u - v by ring] at hmem

private lemma add_mem_five_sub_four {G : Finset ℝ} {g₀ z : ℝ}
    (hg₀ : g₀ ∈ G) (hz : z ∈ (4 : ℕ) • G - (4 : ℕ) • G) : g₀ + z ∈ (5 : ℕ) • G - (4 : ℕ) • G := by
  rcases mem_sub.mp hz with ⟨u, hu, v, hv, rfl⟩
  rw [show g₀ + (u - v) = (g₀ + u) - v by ring, show (5 : ℕ) = 1 + 4 from rfl, add_nsmul, one_nsmul]
  exact sub_mem_sub (add_mem_add hg₀ hu) hv

private lemma two_sub_one_mem_three_sub_three {G Y' : Finset ℝ} (hY' : Y' ⊆ G - G)
    {w : ℝ} (hw : w ∈ (2 : ℕ) • Y' - Y') :
    w ∈ (3 : ℕ) • G - (3 : ℕ) • G ∧ -w ∈ (3 : ℕ) • G - (3 : ℕ) • G := by
  rcases mem_sub.mp hw with ⟨u, hu, y₃, hy₃, rfl⟩
  rw [two_nsmul] at hu; rcases mem_add.mp hu with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rcases mem_sub.mp (hY' hy₁) with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_sub.mp (hY' hy₂) with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rcases mem_sub.mp (hY' hy₃) with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
  have h3 : ∀ {x y z : ℝ}, x ∈ G → y ∈ G → z ∈ G → x + y + z ∈ (3 : ℕ) • G := fun hx hy hz ↦ by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul]
    exact add_mem_add (add_mem_add hx hy) hz
  exact ⟨by rw [show (a₁ - b₁ + (a₂ - b₂)) - (a₃ - b₃) = (a₁ + a₂ + b₃) - (b₁ + b₂ + a₃) by ring]
            exact sub_mem_sub (h3 ha₁ ha₂ hb₃) (h3 hb₁ hb₂ ha₃),
    by rw [show -((a₁ - b₁ + (a₂ - b₂)) - (a₃ - b₃)) = (b₁ + b₂ + a₃) - (a₁ + a₂ + b₃) by ring]
       exact sub_mem_sub (h3 hb₁ hb₂ ha₃) (h3 ha₁ ha₂ hb₃)⟩

private lemma exists_pos_le_max_four_sub_four_subset {G Y' : Finset ℝ} (hG_ne : G.Nonempty)
    (hY'_ne : Y'.Nonempty) (hY'_pos : ∀ y ∈ Y', 0 < y) (hY'_sub : Y' ⊆ G - G) :
    ∃ W : Finset ℝ, W ⊆ (4 : ℕ) • G - (4 : ℕ) • G ∧
      (∀ z ∈ W, 0 < z ∧ z ≤ Y'.max' hY'_ne) ∧ #((2 : ℕ) • Y' - Y') ≤ 4 * #W := by
  set y₀ : ℝ := Y'.max' hY'_ne; have hy₀_mem : y₀ ∈ Y' := Y'.max'_mem hY'_ne
  set V : Finset ℝ := (2 : ℕ) • Y' - Y'
  have hV_bounds : ∀ w ∈ V, -y₀ < w ∧ w < 2 * y₀ := fun w hw ↦ by
    rcases mem_sub.mp hw with ⟨u, hu, y₃, hy₃, rfl⟩
    rw [two_nsmul] at hu; rcases mem_add.mp hu with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact ⟨by linarith [hY'_pos y₁ hy₁, hY'_pos y₂ hy₂, Y'.le_max' y₃ hy₃],
      by linarith [Y'.le_max' y₁ hy₁, Y'.le_max' y₂ hy₂, hY'_pos y₃ hy₃]⟩
  let V₀ := V.filter (· = 0); let V₁ := V.filter (· < 0)
  let V₂ := V.filter fun w ↦ 0 < w ∧ w ≤ y₀; let V₃ := V.filter (y₀ < ·)
  have hV₀_le : #V₀ ≤ 1 := (card_le_card (s := V₀) (t := {0})
    fun _ hw ↦ mem_singleton.mpr (mem_filter.mp hw).2).trans (by simp)
  have hV₂_pos : 1 ≤ #V₂ := card_pos.mpr ⟨y₀, mem_filter.mpr ⟨by
    have hmem : y₀ + y₀ - y₀ ∈ V := by
      rw [show V = (2 : ℕ) • Y' - Y' from rfl, two_nsmul]
      exact sub_mem_sub (add_mem_add hy₀_mem hy₀_mem) hy₀_mem
    rwa [add_sub_cancel_right] at hmem, hY'_pos y₀ hy₀_mem, le_rfl⟩⟩
  have hV_cover : V ⊆ V₀ ∪ (V₁ ∪ (V₂ ∪ V₃)) := fun w hw ↦ by
    simp only [V₀, V₁, V₂, V₃, mem_union, mem_filter]
    rcases lt_trichotomy w 0 with hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨hw, hlt⟩)
    · exact Or.inl ⟨hw, heq⟩
    · exact (le_or_gt w y₀).elim (fun hle ↦ Or.inr (Or.inr (Or.inl ⟨hw, hgt, hle⟩)))
        (fun hgt' ↦ Or.inr (Or.inr (Or.inr ⟨hw, hgt'⟩)))
  have hV_card : #V ≤ #V₁ + 2 * #V₂ + #V₃ := by
    have h1 := (card_le_card hV_cover).trans (card_union_le _ _)
    have h2 := card_union_le V₁ (V₂ ∪ V₃); have h3 := card_union_le V₂ V₃; omega
  have h34 := nsmul_sub_nsmul_subset hG_ne 3 3 1
  by_cases hc1 : #V ≤ 4 * #V₁
  · refine ⟨V₁.image Neg.neg, fun _ hz ↦ ?_, fun _ hz ↦ ?_,
      by rwa [card_image_of_injective _ neg_injective]⟩
    · rcases mem_image.mp hz with ⟨w, hw, rfl⟩
      exact h34 (two_sub_one_mem_three_sub_three hY'_sub (mem_filter.mp hw).1).2
    · rcases mem_image.mp hz with ⟨w, hw, rfl⟩; obtain ⟨hwV, hw_neg⟩ := mem_filter.mp hw
      exact ⟨by linarith, by linarith [(hV_bounds w hwV).1]⟩
  · by_cases hc2 : #V ≤ 4 * #V₂
    · exact ⟨V₂, fun _ hw ↦ h34 (two_sub_one_mem_three_sub_three hY'_sub (mem_filter.mp hw).1).1,
        fun _ hw ↦ (mem_filter.mp hw).2, hc2⟩
    · refine ⟨V₃.image (· - y₀), fun _ hz ↦ ?_, fun _ hz ↦ ?_,
        by rw [card_image_of_injective _ (fun _ _ h ↦ by linarith)]; omega⟩
      · rcases mem_image.mp hz with ⟨w, hw, rfl⟩
        rcases mem_sub.mp (two_sub_one_mem_three_sub_three hY'_sub (mem_filter.mp hw).1).1 with
          ⟨u, hu, v, hv, rfl⟩
        rcases mem_sub.mp (hY'_sub hy₀_mem) with ⟨a₄, ha₄, b₄, hb₄, hy₀_eq⟩
        rw [← hy₀_eq, show (u - v) - (a₄ - b₄) = (u + b₄) - (v + a₄) by ring,
          show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul]
        exact sub_mem_sub (add_mem_add hu hb₄) (add_mem_add hv ha₄)
      · rcases mem_image.mp hz with ⟨w, hw, rfl⟩; obtain ⟨hwV, hw_gt⟩ := mem_filter.mp hw
        exact ⟨by linarith, by linarith [(hV_bounds w hwV).2]⟩

end PointwisePartition

/-! ### 3. Symmetry and Subinterval Transfers for Inverse-Shift Derivative Zero Bounds -/

section InverseShiftTransfers

private def InvShiftZeroBound (M : ℕ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ ⦃d : ℝ⦄, 0 < d → ∀ k < 4,
    DifferentiableOn ℝ
      (iteratedDeriv k (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)))
      (Real.shiftDiff f d '' I.shiftDomain d)) ∧
  (∀ ⦃d : ℝ⦄, 0 < d →
    ∑ k ∈ Finset.Icc 1 4,
      {y ∈ Real.shiftDiff f d '' I.shiftDomain d |
        iteratedDeriv k
          (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)) y = 0}.encard ≤ (M : ℕ∞))

private lemma eqOn_iteratedDeriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {g₁ g₂ : ℝ → ℝ}
    (heq : Set.EqOn g₁ g₂ U) (k : ℕ) : Set.EqOn (iteratedDeriv k g₁) (iteratedDeriv k g₂) U :=
  fun _ hy ↦ (Filter.EventuallyEq.iteratedDeriv
    (eventually_of_mem (hU.mem_nhds hy) fun _ hz ↦ heq hz) k).eq_of_nhds

private lemma isOpen_and_ordConnected_shiftDiff_image {I : Set ℝ} (hI_open : IsOpen I)
    (hI_ord : I.OrdConnected) {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    {d : ℝ} (hd : 0 < d) : IsOpen (Real.shiftDiff f d '' I.shiftDomain d) ∧
      (Real.shiftDiff f d '' I.shiftDomain d).OrdConnected :=
  IsOpen.image_and_ordConnected_of_mono_or_anti (hI_open.shiftDomain d) (hI_ord.shiftDomain d)
    (Real.continuousOn_shiftDiff (hf.elim (fun hc ↦ hc.convexOn.continuousOn hI_open)
      (fun hc ↦ hc.concaveOn.continuousOn hI_open)) d)
    (hf.imp (fun hc ↦ hc.strictMonoOn_shiftDiff hd) (fun hc ↦ hc.strictAntiOn_shiftDiff hd))

private lemma strictConvexOn_comp_neg {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f) :
    StrictConvexOn ℝ (-I) (fun x ↦ f (-x)) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  · rw [Set.mem_neg, show -(a • x + b • y) = a • (-x) + b • (-y) by simp [smul_eq_mul]; ring]
    exact hf.1 (Set.mem_neg.mp hx) (Set.mem_neg.mp hy) ha hb hab
  · dsimp only; rw [show -(a • x + b • y) = a • (-x) + b • (-y) by simp [smul_eq_mul]; ring]
    exact hf.2 (Set.mem_neg.mp hx) (Set.mem_neg.mp hy) (mt neg_inj.mp hxy) ha hb hab

private lemma invShiftZeroBound_mono {M : ℕ} {I I' : Set ℝ} {f : ℝ → ℝ}
    (hI'_open : IsOpen I') (hI'_ord : I'.OrdConnected) (hI'sub : I' ⊆ I)
    (hf : StrictConvexOn ℝ I f) (hinv : InvShiftZeroBound M I f) : InvShiftZeroBound M I' f := by
  have haux : ∀ {d : ℝ} (hd : 0 < d), IsOpen (Real.shiftDiff f d '' I'.shiftDomain d) ∧
      Real.shiftDiff f d '' I'.shiftDomain d ⊆ Real.shiftDiff f d '' I.shiftDomain d ∧
      Set.EqOn (Function.invFunOn (Real.shiftDiff f d) (I'.shiftDomain d))
        (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
        (Real.shiftDiff f d '' I'.shiftDomain d) := fun {d} hd ↦ by
    refine ⟨(isOpen_and_ordConnected_shiftDiff_image hI'_open hI'_ord
        (Or.inl (hf.subset hI'sub hI'_ord.convex)) hd).1,
      Set.image_mono (Set.shiftDomain_mono hI'sub d), fun _ ⟨x, hx', hy⟩ ↦ ?_⟩
    have hinj := hf.injOn_shiftDiff hd
    rw [← hy, (hinj.mono (Set.shiftDomain_mono hI'sub d)).leftInvOn_invFunOn hx',
      hinj.leftInvOn_invFunOn (Set.shiftDomain_mono hI'sub d hx')]
  refine ⟨fun d hd k hk ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨hU'_open, hU'_sub, heq⟩ := haux hd
    exact ((hinv.1 hd k hk).mono hU'_sub).congr (eqOn_iteratedDeriv_of_isOpen hU'_open heq k)
  · obtain ⟨hU'_open, hU'_sub, heq⟩ := haux hd
    refine (sum_le_sum fun k _ ↦ Set.encard_le_encard fun y hy ↦ ?_).trans (hinv.2 hd)
    exact ⟨hU'_sub hy.1, (eqOn_iteratedDeriv_of_isOpen hU'_open heq k hy.1).symm.trans hy.2⟩

private lemma invShiftZeroBound_of_affine_comp_neg {M : ℕ} {I J : Set ℝ} {f h : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (hh : StrictConvexOn ℝ J h)
    (c s : ℝ → ℝ) (hs : ∀ d, s d ≠ 0)
    (hmem : ∀ {d y : ℝ}, y ∈ Real.shiftDiff h d '' J.shiftDomain d ↔
      -y ∈ Real.shiftDiff f d '' I.shiftDomain d)
    (heq : ∀ {d : ℝ}, 0 < d → Set.EqOn (Function.invFunOn (Real.shiftDiff h d) (J.shiftDomain d))
      (fun y ↦ c d + s d * Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d) (-y))
      (Real.shiftDiff h d '' J.shiftDomain d))
    (hinv : InvShiftZeroBound M I f) : InvShiftZeroBound M J h := by
  have hiter : ∀ (d : ℝ) (g : ℝ → ℝ) {k : ℕ}, 0 < k →
      iteratedDeriv k (fun y ↦ c d + s d * g (-y)) =
        fun y ↦ s d * ((-1 : ℝ) ^ k * iteratedDeriv k g (-y)) := fun d g {k} hk ↦ by
    ext y; rw [iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg,
      smul_eq_mul]
  refine ⟨fun d hd k hk ↦ ?_, fun d hd ↦ ?_⟩
  · have hU_open := (isOpen_and_ordConnected_shiftDiff_image hI_open hI_ord hf hd).1
    have hU'_open := (isOpen_and_ordConnected_shiftDiff_image hJ_open hJ_ord (Or.inl hh) hd).1
    let g := Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)
    refine DifferentiableOn.congr (fun y hy ↦ ?_) (eqOn_iteratedDeriv_of_isOpen hU'_open (heq hd) k)
    have hdat := (hinv.1 hd k hk (-y) (hmem.mp hy)).differentiableAt (hU_open.mem_nhds (hmem.mp hy))
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [iteratedDeriv_zero] at hdat ⊢
      exact ((differentiableAt_const (c d)).add
        ((hdat.comp y differentiableAt_id.neg).const_mul (s d))).differentiableWithinAt
    · rw [hiter d g hk_pos]
      exact (((hdat.comp y differentiableAt_id.neg).const_mul
        ((-1 : ℝ) ^ k)).const_mul (s d)).differentiableWithinAt
  · have hU'_open := (isOpen_and_ordConnected_shiftDiff_image hJ_open hJ_ord (Or.inl hh) hd).1
    refine (sum_le_sum fun k hk ↦ ?_).trans (hinv.2 hd)
    have hk_pos : 0 < k := by have := (mem_Icc.mp hk).1; omega
    rw [← neg_injective.encard_image]
    refine Set.encard_le_encard fun _ ⟨y, ⟨hyU', hy0⟩, hy⟩ ↦ ⟨hy ▸ hmem.mp hyU', ?_⟩
    rw [eqOn_iteratedDeriv_of_isOpen hU'_open (heq hd) k hyU', hiter d _ hk_pos] at hy0
    exact hy ▸ ((mul_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left (hs d))).resolve_left
      (pow_ne_zero k (by norm_num)))

private lemma invShiftZeroBound_neg {M : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    (hf : StrictConcaveOn ℝ I f) (hinv : InvShiftZeroBound M I f) : InvShiftZeroBound M I (-f) :=
  invShiftZeroBound_of_affine_comp_neg hI_open hI_ord (Or.inr hf) hI_open hI_ord hf.neg
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun {d y} ↦ by simp only [Real.shiftDiff_neg, Set.mem_image, Pi.neg_apply]; exact
      ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩)
    (fun hd _ ⟨x, hx, hy⟩ ↦ by
      dsimp only; rw [← hy, (hf.neg.injOn_shiftDiff hd).leftInvOn_invFunOn hx, Real.shiftDiff_neg,
        Pi.neg_apply, neg_neg, (hf.injOn_shiftDiff hd).leftInvOn_invFunOn hx]; ring) hinv

private lemma invShiftZeroBound_comp_neg {M : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    (hf : StrictConvexOn ℝ I f) (hinv : InvShiftZeroBound M I f) :
    InvShiftZeroBound M (-I) (fun x ↦ f (-x)) := by
  have hdom_iff : ∀ {d x : ℝ}, x ∈ (-I).shiftDomain d ↔ -x - d ∈ I.shiftDomain d := fun {d x} ↦ by
    simp only [Set.mem_shiftDomain_iff, Set.mem_neg]
    rw [show -(x + d) = -x - d by ring, show -x - d + d = -x by ring, and_comm]
  refine invShiftZeroBound_of_affine_comp_neg hI_open hI_ord (Or.inl hf)
    (hI_open.preimage continuous_neg) ⟨fun _ hx _ hy _ hz ↦ Set.mem_neg.mpr
      (hI_ord.out (Set.mem_neg.mp hy) (Set.mem_neg.mp hx) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩)⟩
    (strictConvexOn_comp_neg hf) (fun d ↦ -d) (fun _ ↦ -1) (fun _ ↦ by norm_num)
    (fun {d y} ↦ ?_) (fun {d} hd _ ⟨x, hx, hy⟩ ↦ ?_) hinv
  · simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-x - d, hdom_iff.mp hx,
        by rw [Real.shiftDiff_comp_neg] at h; linarith⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨-u - d, hdom_iff.mpr (by rwa [show -(-u - d) - d = u by ring]),
        by rw [Real.shiftDiff_comp_neg, show -(-u - d) - d = u by ring]; linarith⟩⟩
  · dsimp only; rw [← hy, ((strictConvexOn_comp_neg hf).injOn_shiftDiff hd).leftInvOn_invFunOn hx,
      Real.shiftDiff_comp_neg, neg_neg,
      (hf.injOn_shiftDiff hd).leftInvOn_invFunOn (hdom_iff.mp hx)]; ring

end InverseShiftTransfers

/-! ### 4. Consecutive-Gap Infrastructure and Large-Shell Inverse Squeezing -/

section GapAndLargeShell

private noncomputable def gapFun (A : Finset ℝ) (i : Fin (#A - 1)) : ℝ :=
  A.orderEmbOfFin rfl ⟨i.val + 1, by omega⟩ - A.orderEmbOfFin rfl ⟨i.val, by omega⟩

private noncomputable def distinctGaps (A : Finset ℝ) : Finset ℝ :=
  (Finset.univ : Finset (Fin (#A - 1))).image (gapFun A)

private noncomputable def gapIndices (A : Finset ℝ) (r : Fin #(distinctGaps A)) :
    Finset (Fin (#A - 1)) :=
  Finset.univ.filter fun i ↦ gapFun A i = (distinctGaps A).orderEmbOfFin rfl r

private noncomputable def gapMult (A : Finset ℝ) (r : Fin #(distinctGaps A)) : ℕ :=
  #(gapIndices A r)

private noncomputable def gapElemIdx (A : Finset ℝ) (r : Fin #(distinctGaps A))
    (u : Fin (gapMult A r)) : Fin (#A - 1) := (gapIndices A r).orderEmbOfFin rfl u

private noncomputable def firstHalfSet (A : Finset ℝ) (r : Fin #(distinctGaps A)) : Finset ℝ :=
  (Finset.univ.filter fun u : Fin (gapMult A r) ↦ u.val < gapMult A r / 2).image
    fun u ↦ A.orderEmbOfFin rfl ⟨(gapElemIdx A r u).val, by omega⟩

private lemma distinctGap_pos (A : Finset ℝ) (r : Fin #(distinctGaps A)) :
    0 < (distinctGaps A).orderEmbOfFin rfl r := by
  rcases mem_image.mp (orderEmbOfFin_mem (distinctGaps A) rfl r) with ⟨i, _, hi⟩
  exact hi ▸ sub_pos.mpr ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))

private lemma gapElemIdx_gap (A : Finset ℝ) (r : Fin #(distinctGaps A)) (u : Fin (gapMult A r)) :
    gapFun A (gapElemIdx A r u) = (distinctGaps A).orderEmbOfFin rfl r :=
  (mem_filter.mp (orderEmbOfFin_mem (gapIndices A r) rfl u)).2

private lemma gapElemIdx_step_eq (A : Finset ℝ) (r : Fin #(distinctGaps A))
    (u : Fin (gapMult A r)) : A.orderEmbOfFin rfl ⟨(gapElemIdx A r u).val + 1, by omega⟩ =
      A.orderEmbOfFin rfl ⟨(gapElemIdx A r u).val, by omega⟩ +
        (distinctGaps A).orderEmbOfFin rfl r := by
  have h := gapElemIdx_gap A r u; dsimp [gapFun] at h; linarith

private lemma firstHalfSet_subset (A : Finset ℝ) (r : Fin #(distinctGaps A)) :
    firstHalfSet A r ⊆ A := fun _ hx ↦ by
  rcases mem_image.mp hx with ⟨_, _, rfl⟩; exact orderEmbOfFin_mem A rfl _

private lemma card_filter_val_lt {K k : ℕ} (hk : k ≤ K) :
    #(Finset.univ.filter fun u : Fin K ↦ u.val < k) = k :=
  (card_bij (fun u _ ↦ u.val) (fun _ hu ↦ mem_range.mpr (mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, (mem_range.mp hm).trans_le hk⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩).trans (card_range k)

private lemma card_firstHalfSet (A : Finset ℝ) (r : Fin #(distinctGaps A)) :
    #(firstHalfSet A r) = gapMult A r / 2 := by
  dsimp [firstHalfSet]; rw [card_image_of_injective]
  · exact card_filter_val_lt (Nat.div_le_self _ 2)
  · exact fun _ _ heq ↦ ((gapIndices A r).orderEmbOfFin rfl).injective
      (Fin.ext (Fin.mk.inj ((A.orderEmbOfFin rfl).injective heq)))

private lemma firstHalfSet_subset_shiftDomain {I : Set ℝ} {A : Finset ℝ}
    (hAI : (↑A : Set ℝ) ⊆ I) (r : Fin #(distinctGaps A)) :
    (↑(firstHalfSet A r) : Set ℝ) ⊆ I.shiftDomain ((distinctGaps A).orderEmbOfFin rfl r) := by
  intro x hx; rcases mem_image.mp (mem_coe.mp hx) with ⟨u, _, rfl⟩
  exact Set.mem_shiftDomain_iff.mpr ⟨hAI (orderEmbOfFin_mem A rfl _),
    (gapElemIdx_step_eq A r u) ▸ hAI (orderEmbOfFin_mem A rfl _)⟩

private lemma sum_gapMult_eq (A : Finset ℝ) :
    ∑ r : Fin #(distinctGaps A), gapMult A r = #A - 1 := by
  dsimp [gapMult]; rw [← card_biUnion]
  · rw [show (Finset.univ : Finset (Fin #(distinctGaps A))).biUnion (gapIndices A) = Finset.univ by
      ext i; simp only [mem_biUnion, mem_univ, true_and, iff_true, gapIndices, mem_filter]
      have himg : gapFun A i ∈ Finset.univ.image ((distinctGaps A).orderEmbOfFin rfl) := by
        rw [image_orderEmbOfFin_univ]; exact mem_image_of_mem _ (mem_univ i)
      rcases mem_image.mp himg with ⟨r, _, hr⟩; exact ⟨r, hr.symm⟩, card_fin]
  · intro r₁ _ r₂ _ hr
    exact disjoint_left.mpr fun _ hi₁ hi₂ ↦ hr (((distinctGaps A).orderEmbOfFin rfl).injective
      (((mem_filter.mp hi₁).2).symm.trans (mem_filter.mp hi₂).2))

private lemma sum_gapMult_mul_rank_le_card_two_sub_one (A : Finset ℝ) :
    ∑ r : Fin #(distinctGaps A), gapMult A r * (r.val + 1) ≤ #((2 : ℕ) • A - A) := by
  let a := A.orderEmbOfFin rfl; let d := (distinctGaps A).orderEmbOfFin rfl
  let Dom : Finset ((_ : Fin #(distinctGaps A)) × (Fin (#A - 1) × Fin #(distinctGaps A))) :=
    Finset.univ.sigma fun r ↦ gapIndices A r ×ˢ (Finset.univ.filter fun s ↦ s ≤ r)
  have hflt : ∀ {K : ℕ} (r : Fin K), #(Finset.univ.filter fun s : Fin K ↦ s ≤ r) = r.val + 1 := by
    intro K r
    rw [show (Finset.univ.filter fun s : Fin K ↦ s ≤ r) =
      Finset.univ.filter fun s : Fin K ↦ s.val < r.val + 1 by
        ext s; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega]
    exact card_filter_val_lt r.isLt
  rw [show ∑ r : Fin #(distinctGaps A), gapMult A r * (r.val + 1) = #Dom by
    simp [Dom, card_sigma, card_product, hflt, gapMult]]
  refine card_le_card_of_injOn (fun x ↦ a ⟨x.2.1.val, by omega⟩ + d x.2.2) (fun x _ ↦ ?_)
    fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
  · dsimp only
    rcases mem_image.mp (orderEmbOfFin_mem (distinctGaps A) rfl x.2.2) with ⟨j, _, hj⟩
    rw [mem_coe, show a ⟨x.2.1.val, by omega⟩ + d x.2.2 =
      (a ⟨x.2.1.val, by omega⟩ + a ⟨j.val + 1, by omega⟩) - a ⟨j.val, by omega⟩ by
        dsimp [d]; rw [← hj]; dsimp [gapFun, a]; ring, two_nsmul]
    exact sub_mem_sub (add_mem_add (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem A rfl _))
      (orderEmbOfFin_mem A rfl _)
  · rw [mem_coe] at hx₁ hx₂
    have hnot_lt : ∀ {p q}, p ∈ Dom → q ∈ Dom →
        a ⟨p.2.1.val, by omega⟩ + d p.2.2 = a ⟨q.2.1.val, by omega⟩ + d q.2.2 →
          ¬ p.2.1 < q.2.1 := by
      intro p q hp hq heqp hlt
      simp only [Dom, mem_sigma, mem_univ, true_and, mem_product, mem_filter] at hp hq
      have hgap : gapFun A p.2.1 = d p.1 := (mem_filter.mp hp.1).2
      have hm := d.monotone hp.2
      have hle : d p.2.2 ≤ a ⟨p.2.1.val + 1, by omega⟩ - a ⟨p.2.1.val, by omega⟩ := by
        dsimp [gapFun, a, d] at hgap hm ⊢; linarith
      have hidx : p.2.1.val + 1 ≤ q.2.1.val := by have := Fin.lt_def.mp hlt; omega
      have hstep : a ⟨p.2.1.val + 1, by omega⟩ ≤ a ⟨q.2.1.val, by omega⟩ :=
        a.monotone (Fin.mk_le_mk.mpr hidx)
      linarith [distinctGap_pos A q.2.2]
    have hi_eq : x₁.2.1 = x₂.2.1 :=
      le_antisymm (not_lt.mp (hnot_lt hx₂ hx₁ heq.symm)) (not_lt.mp (hnot_lt hx₁ hx₂ heq))
    simp only [Dom, mem_sigma, mem_univ, true_and, mem_product, mem_filter] at hx₁ hx₂
    have hr_eq : x₁.1 = x₂.1 := d.injective (((mem_filter.mp hx₁.1).2).symm.trans
      ((congrArg (gapFun A) hi_eq).trans (mem_filter.mp hx₂.1).2))
    dsimp only at heq
    have ha_eq : a ⟨x₁.2.1.val, by omega⟩ = a ⟨x₂.2.1.val, by omega⟩ := by simp [hi_eq]
    have hs_eq : x₁.2.2 = x₂.2.2 := d.injective (by linarith)
    rcases x₁ with ⟨r₁, i₁, s₁⟩; rcases x₂ with ⟨r₂, i₂, s₂⟩
    dsimp at hr_eq hi_eq hs_eq; subst hr_eq hi_eq hs_eq; rfl

private lemma mul_sq_le_two_mul_card_two_sub_one (A : Finset ℝ)
    {S : Finset (Fin #(distinctGaps A))} {μ : ℝ} (hμ : 0 ≤ μ)
    (hge : ∀ r ∈ S, μ ≤ (gapMult A r : ℝ)) :
    μ * (#S : ℝ) ^ 2 ≤ 2 * (#((2 : ℕ) • A - A) : ℝ) := by
  let eS := S.orderEmbOfFin rfl
  have hsq : (#S : ℝ) ^ 2 ≤ 2 * ∑ r ∈ S, (r.val + 1 : ℝ) := by
    have hsum_eq : ∑ r ∈ S, (r.val + 1 : ℝ) = ∑ j : Fin #S, ((eS j).val + 1 : ℝ) := by
      conv_lhs => rw [← map_orderEmbOfFin_univ S rfl, sum_map]
      rfl
    rw [hsum_eq]
    have hid_nat : ∀ (m : ℕ) (hm : m < #S), m ≤ (eS ⟨m, hm⟩).val := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ Nat.zero_le _
      | succ m ih =>
        intro hm; have h1 := ih (Nat.lt_of_succ_lt hm)
        have hlt_fin : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin #S) < ⟨m + 1, hm⟩ :=
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
        have h2 := Fin.lt_def.mp (eS.strictMono hlt_fin); omega
    have hstep1 : ∑ j : Fin #S, (j.val + 1 : ℝ) ≤ ∑ j : Fin #S, ((eS j).val + 1 : ℝ) :=
      sum_le_sum fun j _ ↦ by exact_mod_cast Nat.add_le_add_right (hid_nat j.val j.isLt) 1
    have hstep2 : (#S : ℝ) ^ 2 ≤ 2 * ∑ j : Fin #S, (j.val + 1 : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range fun m ↦ (m + 1 : ℝ)]
      generalize #S = L; induction L with
      | zero => simp
      | succ L ih => rw [sum_range_succ]; push_cast; nlinarith
    linarith
  have h1 : μ * ∑ r ∈ S, (r.val + 1 : ℝ) ≤ ∑ r ∈ S, (gapMult A r : ℝ) * (r.val + 1 : ℝ) := by
    rw [mul_sum]; exact sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (hge r hr) (by positivity)
  have h2 : ∑ r ∈ S, (gapMult A r : ℝ) * (r.val + 1 : ℝ) ≤
      ∑ r : Fin #(distinctGaps A), (gapMult A r : ℝ) * (r.val + 1 : ℝ) :=
    sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  have h3 : (∑ r : Fin #(distinctGaps A), (gapMult A r : ℝ) * (r.val + 1 : ℝ)) ≤
      (#((2 : ℕ) • A - A) : ℝ) := by exact_mod_cast sum_gapMult_mul_rank_le_card_two_sub_one A
  linarith [mul_le_mul_of_nonneg_left hsq hμ]

private lemma open_consecutive_intervals_disjoint {T : ℕ} {y : Fin T → ℝ} (hy : StrictMono y)
    {i₁ i₂ : Fin (T - 1)} {z : ℝ}
    (hz₁ : y ⟨i₁.val, by omega⟩ < z ∧ z < y ⟨i₁.val + 1, by omega⟩)
    (hz₂ : y ⟨i₂.val, by omega⟩ < z ∧ z < y ⟨i₂.val + 1, by omega⟩) : i₁ = i₂ := by
  have hnot_lt : ∀ {a b : Fin (T - 1)}, z < y ⟨a.val + 1, by omega⟩ → y ⟨b.val, by omega⟩ < z →
      ¬ a < b := fun {a b} ha hb hlt ↦ by
    have hidx : a.val + 1 ≤ b.val := by have := Fin.lt_def.mp hlt; omega
    have hle : y ⟨a.val + 1, by omega⟩ ≤ y ⟨b.val, by omega⟩ := hy.monotone (Fin.mk_le_mk.mpr hidx)
    linarith
  exact le_antisymm (not_lt.mp (hnot_lt hz₂.2 hz₁.1)) (not_lt.mp (hnot_lt hz₁.2 hz₂.1))

private def StageThreeBound (C₃ : ℝ) (D₃ : ℕ) : Prop :=
  ∀ {J : Set ℝ}, IsOpen J → J.OrdConnected →
    ∀ {g : ℝ → ℝ}, (∀ k < 4, DifferentiableOn ℝ (iteratedDeriv k g) J) →
      (∀ k ∈ Finset.Icc 1 4, ∀ x ∈ J, iteratedDeriv k g x ≠ 0) →
      ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J → B.Nonempty →
        (#B : ℝ) ^ 15 ≤ C₃ * (Real.log (2 * (#B : ℝ))) ^ D₃ * (#((2 : ℕ) • B - B) : ℝ) ^ 11 *
          (#((8 : ℕ) • B.image g - (7 : ℕ) • B.image g) : ℝ)

private def IsSqueezedGapSet (A : Finset ℝ) (f : ℝ → ℝ)
    (r : Fin #(distinctGaps A)) (W : Finset ℝ) : Prop :=
  W ⊆ (4 : ℕ) • A.image f - (4 : ℕ) • A.image f ∧
  ∀ z ∈ W, ∀ q : Fin (gapMult A r), gapMult A r / 2 ≤ q.val →
    0 < z ∧ z < f (A.orderEmbOfFin rfl ⟨(gapElemIdx A r q).val + 1, by omega⟩) -
      f (A.orderEmbOfFin rfl ⟨(gapElemIdx A r q).val, by omega⟩)

private lemma exists_squeezed_four_sub_four_of_large_gap
    {M D₃ : ℕ} {C₃ : ℝ} (hC₃ : 0 < C₃) (hstage3 : StageThreeBound C₃ D₃)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    {f : ℝ → ℝ} (hf_mono : StrictMonoOn f I) (hf_conv : StrictConvexOn ℝ I f)
    (hinv : InvShiftZeroBound M I f)
    {A : Finset ℝ} (hAI : (↑A : Set ℝ) ⊆ I) (hA_ne : A.Nonempty)
    (r : Fin #(distinctGaps A)) (hmult : 4 * (M + 1) ≤ gapMult A r) :
    ∃ W : Finset ℝ, IsSqueezedGapSet A f r W ∧
      ((gapMult A r / 2 : ℕ) : ℝ) ^ 15 ≤
        (C₃ * 4 ^ 11 * (2 * ((M : ℝ) + 1)) ^ 15) * (Real.log (2 * (#A : ℝ))) ^ D₃ *
          (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) * (#W : ℝ) ^ 11 := by
  set d : ℝ := (distinctGaps A).orderEmbOfFin rfl r
  have hd : 0 < d := distinctGap_pos A r
  obtain ⟨hU_open, hU_ord⟩ :=
    isOpen_and_ordConnected_shiftDiff_image hI_open hI_ord (Or.inl hf_conv) hd
  set Y : Finset ℝ := (firstHalfSet A r).image (Real.shiftDiff f d)
  have hA₁_dom := firstHalfSet_subset_shiftDomain hAI r
  have hinj_d := hf_conv.injOn_shiftDiff hd
  have hY_card : #Y = gapMult A r / 2 := by
    rw [card_image_of_injOn (hinj_d.mono hA₁_dom), card_firstHalfSet]
  have hY_ge : 2 * (M + 1) ≤ #Y := by rw [hY_card]; omega
  have hYU : (↑Y : Set ℝ) ⊆ Real.shiftDiff f d '' I.shiftDomain d := by
    rw [coe_image]; exact Set.image_mono hA₁_dom
  let g_d := Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)
  obtain ⟨J, Y', hJ_open, hJ_ord, _, hY'Y, hY'J, hY_le_Y', hJ_diff, hJ_nz⟩ :=
    Real.exists_open_ordConnected_subset_deriv_ne_zero hU_open hU_ord (hinv.1 hd) (hinv.2 hd)
      hYU hY_ge
  have hY'_ne : Y'.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) (hY_ge.trans hY_le_Y')))
  have hY'_le_A : #Y' ≤ #A :=
    (card_le_card hY'Y).trans (card_image_le.trans (card_le_card (firstHalfSet_subset A r)))
  have hY'_mem : ∀ y ∈ Y', 0 < y ∧ y ∈ A.image f - A.image f := fun y hy ↦ by
    rcases mem_image.mp (hY'Y hy) with ⟨x, hx₁, rfl⟩
    rcases mem_image.mp hx₁ with ⟨u, _, rfl⟩
    rw [Real.shiftDiff_apply, ← gapElemIdx_step_eq A r u]
    exact ⟨sub_pos.mpr (hf_mono (hAI (orderEmbOfFin_mem A rfl _)) (hAI (orderEmbOfFin_mem A rfl _))
        ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))),
      sub_mem_sub (mem_image_of_mem f (orderEmbOfFin_mem A rfl _))
        (mem_image_of_mem f (orderEmbOfFin_mem A rfl _))⟩
  obtain ⟨W, hW_sub, hW_bounds, hW_card⟩ := exists_pos_le_max_four_sub_four_subset (hA_ne.image f)
    hY'_ne (fun y hy ↦ (hY'_mem y hy).1) (fun y hy ↦ (hY'_mem y hy).2)
  refine ⟨W, ⟨hW_sub, fun z hz q hq ↦ ?_⟩, ?_⟩
  · obtain ⟨hz_pos, hz_le⟩ := hW_bounds z hz
    rcases mem_image.mp (hY'Y (Y'.max'_mem hY'_ne)) with ⟨x_m, hxm₁, hy_max_eq⟩
    rcases mem_image.mp hxm₁ with ⟨u_m, hum_flt, rfl⟩
    have hum_lt_q : (gapElemIdx A r u_m).val < (gapElemIdx A r q).val :=
      Fin.lt_def.mp (((gapIndices A r).orderEmbOfFin rfl).strictMono
        (Fin.mk_lt_mk.mpr (lt_of_lt_of_le (mem_filter.mp hum_flt).2 hq)))
    refine ⟨hz_pos, hz_le.trans_lt ?_⟩
    rw [← hy_max_eq, gapElemIdx_step_eq A r q, ← Real.shiftDiff_apply]
    exact hf_conv.strictMonoOn_shiftDiff hd (hA₁_dom (mem_coe.mpr (mem_image_of_mem _ hum_flt)))
      (Set.mem_shiftDomain_iff.mpr ⟨hAI (orderEmbOfFin_mem A rfl _),
        (gapElemIdx_step_eq A r q) ▸ hAI (orderEmbOfFin_mem A rfl _)⟩)
      ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hum_lt_q))
  · have hg_img : Y'.image g_d ⊆ A := fun a ha ↦ by
      rcases mem_image.mp ha with ⟨y, hy', rfl⟩
      rcases mem_image.mp (hY'Y hy') with ⟨x, hx₁, rfl⟩
      dsimp only [g_d]; rw [hinj_d.leftInvOn_invFunOn (hA₁_dom hx₁)]
      exact firstHalfSet_subset A r hx₁
    have hX_le : (#((8 : ℕ) • Y'.image g_d - (7 : ℕ) • Y'.image g_d) : ℝ) ≤
        (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) := Nat.cast_le.mpr (card_le_card (sub_subset_sub
      (nsmul_subset_nsmul_left (n := 8) hg_img) (nsmul_subset_nsmul_left (n := 7) hg_img)))
    have hlog_nn : 0 ≤ Real.log (2 * (#Y' : ℝ)) := by
      have : (1 : ℝ) ≤ (#Y' : ℝ) := by exact_mod_cast hY'_ne.card_pos
      exact (Real.log_pos one_lt_two).le.trans (Real.log_le_log zero_lt_two (by linarith))
    have hlog_le : Real.log (2 * (#Y' : ℝ)) ≤ Real.log (2 * (#A : ℝ)) :=
      Real.log_le_log (by have := hY'_ne.card_pos; positivity)
        (by have : (#Y' : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr hY'_le_A; linarith)
    have hD_nn : 0 ≤ Real.log (2 * (#A : ℝ)) := hlog_nn.trans hlog_le
    have h2Y_le : (#((2 : ℕ) • Y' - Y') : ℝ) ≤ 4 * (#W : ℝ) := by exact_mod_cast hW_card
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le D₃) hC₃.le)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h2Y_le 11)
      (pow_nonneg (Nat.cast_nonneg _) 11) (mul_nonneg hC₃.le (pow_nonneg hD_nn D₃))
    have hY'_pow := (hstage3 hJ_open hJ_ord hJ_diff hJ_nz hY'J hY'_ne).trans
      (mul_le_mul h1 hX_le (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg hC₃.le (pow_nonneg hD_nn D₃)) (pow_nonneg (by positivity) 11)))
    have hmult_r : ((gapMult A r / 2 : ℕ) : ℝ) ≤ 2 * ((M : ℝ) + 1) * (#Y' : ℝ) := by
      rw [← hY_card]; exact_mod_cast hY_le_Y'
    calc ((gapMult A r / 2 : ℕ) : ℝ) ^ 15
        ≤ (2 * ((M : ℝ) + 1) * (#Y' : ℝ)) ^ 15 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmult_r 15
      _ = (2 * ((M : ℝ) + 1)) ^ 15 * (#Y' : ℝ) ^ 15 := mul_pow _ _ 15
      _ ≤ (2 * ((M : ℝ) + 1)) ^ 15 * (C₃ * (Real.log (2 * (#A : ℝ))) ^ D₃ *
            (4 * (#W : ℝ)) ^ 11 * (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ)) :=
          mul_le_mul_of_nonneg_left hY'_pow (pow_nonneg (by positivity) 15)
      _ = (C₃ * 4 ^ 11 * (2 * ((M : ℝ) + 1)) ^ 15) * (Real.log (2 * (#A : ℝ))) ^ D₃ *
            (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) * (#W : ℝ) ^ 11 := by
          rw [mul_pow 4 (#W : ℝ) 11]; ring

private lemma card_five_sub_four_ge_of_squeezed_family
    {I : Set ℝ} {f : ℝ → ℝ} (hf_mono : StrictMonoOn f I) {A : Finset ℝ} (hAI : (↑A : Set ℝ) ⊆ I)
    {S : Finset (Fin #(distinctGaps A))} {τ : ℝ} (hτ4 : 4 ≤ τ)
    (hS_lo : ∀ r ∈ S, τ ≤ (gapMult A r : ℝ)) {W : Fin #(distinctGaps A) → Finset ℝ}
    (hW : ∀ r ∈ S, IsSqueezedGapSet A f r (W r))
    {r₀ : Fin #(distinctGaps A)} (hr₀_min : ∀ r ∈ S, #(W r₀) ≤ #(W r)) :
    τ * (#S : ℝ) * (#(W r₀) : ℝ) ≤ 4 * (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ) := by
  let a := A.orderEmbOfFin rfl
  have hy_mono : StrictMono (fun j : Fin #A ↦ f (a j)) := fun j₁ j₂ h ↦
    hf_mono (hAI (orderEmbOfFin_mem A rfl j₁)) (hAI (orderEmbOfFin_mem A rfl j₂)) (a.strictMono h)
  let Q_set := fun r : Fin #(distinctGaps A) ↦ Finset.univ.filter fun q : Fin (gapMult A r) ↦
    gapMult A r / 2 ≤ q.val
  let DomS : Finset ((r : Fin #(distinctGaps A)) × (Fin (gapMult A r) × ℝ)) :=
    S.sigma fun r ↦ Q_set r ×ˢ W r
  let Φ : ((r : Fin #(distinctGaps A)) × (Fin (gapMult A r) × ℝ)) → ℝ :=
    fun ⟨r, qz⟩ ↦ f (a ⟨(gapElemIdx A r qz.1).val, by omega⟩) + qz.2
  have hΦ_open : ∀ p ∈ DomS, f (a ⟨(gapElemIdx A p.1 p.2.1).val, by omega⟩) < Φ p ∧
      Φ p < f (a ⟨(gapElemIdx A p.1 p.2.1).val + 1, by omega⟩) := by
    rintro ⟨r, q, z⟩ hp
    simp only [DomS, mem_sigma, mem_product, Q_set, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hz_pos, hz_lt⟩ := (hW r hp.1).2 z hp.2.2 q hp.2.1
    dsimp [Φ, a] at hz_lt ⊢; exact ⟨by linarith, by linarith⟩
  have hΦ_mem : ∀ p ∈ DomS, Φ p ∈ (5 : ℕ) • A.image f - (4 : ℕ) • A.image f := by
    rintro ⟨r, q, z⟩ hp; simp only [DomS, mem_sigma, mem_product] at hp
    exact add_mem_five_sub_four (mem_image_of_mem f (orderEmbOfFin_mem A rfl _))
      ((hW r hp.1).1 hp.2.2)
  have hΦ_inj : Set.InjOn Φ DomS := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have ho₁ := hΦ_open p₁ (mem_coe.mp hp₁); have ho₂ := hΦ_open p₂ (mem_coe.mp hp₂)
    rw [heq] at ho₁; have hidx_eq := open_consecutive_intervals_disjoint hy_mono ho₁ ho₂
    have hr_eq : p₁.1 = p₂.1 := ((distinctGaps A).orderEmbOfFin rfl).injective
      ((gapElemIdx_gap A p₁.1 p₁.2.1).symm.trans
        ((congrArg (gapFun A) hidx_eq).trans (gapElemIdx_gap A p₂.1 p₂.2.1)))
    rcases p₁ with ⟨r₁, q₁, z₁⟩; rcases p₂ with ⟨r₂, q₂, z₂⟩
    dsimp at hr_eq hidx_eq heq; subst hr_eq
    have hq_eq : q₁ = q₂ := ((gapIndices A r₁).orderEmbOfFin rfl).injective hidx_eq
    subst hq_eq; dsimp [Φ] at heq; have hz_eq : z₁ = z₂ := by linarith
    subst hz_eq; rfl
  have hDomS_le : (#DomS : ℝ) ≤ (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ) :=
    Nat.cast_le.mpr ((card_image_of_injOn hΦ_inj).symm ▸
      card_le_card (image_subset_iff.mpr hΦ_mem))
  have hQ_ge : ∀ r ∈ S, τ ≤ 4 * (#(Q_set r) : ℝ) := fun r hr ↦ by
    have hpart := card_filter_add_card_filter_not
      (p := fun q : Fin (gapMult A r) ↦ gapMult A r / 2 ≤ q.val) (s := Finset.univ)
    rw [card_fin] at hpart
    have hlt_c : #(Finset.univ.filter fun q : Fin (gapMult A r) ↦ ¬ gapMult A r / 2 ≤ q.val) =
        gapMult A r / 2 := by simp only [not_le]; exact card_filter_val_lt (Nat.div_le_self _ 2)
    have hm_ge4 : 4 ≤ gapMult A r := by exact_mod_cast hτ4.trans (hS_lo r hr)
    exact (hS_lo r hr).trans (by exact_mod_cast (show gapMult A r ≤ 4 * #(Q_set r) by
      dsimp [Q_set]; omega))
  have hsum_le : τ * (#S : ℝ) * (#(W r₀) : ℝ) ≤ 4 * (#DomS : ℝ) := by
    simp only [DomS, card_sigma, card_product, Nat.cast_sum, Nat.cast_mul, mul_sum]
    calc τ * (#S : ℝ) * (#(W r₀) : ℝ)
        = ∑ _r ∈ S, τ * (#(W r₀) : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ S, 4 * ((#(Q_set r) : ℝ) * (#(W r) : ℝ)) := sum_le_sum fun r hr ↦ by
          have := mul_le_mul (hQ_ge r hr) (Nat.cast_le.mpr (hr₀_min r hr))
            (Nat.cast_nonneg _) (by positivity)
          linarith
  linarith

private def RocheNewtonBound (C : ℝ) (D : ℕ) (f : ℝ → ℝ) (A : Finset ℝ) : Prop :=
  (#A : ℝ) ^ 41 ≤ C * (Real.log (2 * (#A : ℝ))) ^ D *
    (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) ^ 16 *
    (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ) ^ 11

private lemma roche_newton_large_shell
    {M D₃ : ℕ} {C₃ : ℝ} (hC₃ : 0 < C₃) (hstage3 : StageThreeBound C₃ D₃)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    {f : ℝ → ℝ} (hf_mono : StrictMonoOn f I) (hf_conv : StrictConvexOn ℝ I f)
    (hinv : InvShiftZeroBound M I f) {A : Finset ℝ} (hAI : (↑A : Set ℝ) ⊆ I) (hA_ne : A.Nonempty)
    {S : Finset (Fin #(distinctGaps A))} (hS_ne : S.Nonempty)
    {τ : ℝ} (hτ_ge : 4 * ((M : ℝ) + 1) ≤ τ) (hS_lo : ∀ r ∈ S, τ ≤ (gapMult A r : ℝ))
    (hA_le_τS : (#A : ℝ) ≤ 24 * Real.log (2 * (#A : ℝ)) * (τ * (#S : ℝ)))
    (hD_log_pos : 0 < Real.log (2 * (#A : ℝ))) :
    RocheNewtonBound
      ((24 : ℝ) ^ 41 * (C₃ * 4 ^ 11 * 4 ^ 15 * (2 * ((M : ℝ) + 1)) ^ 15) * 4 ^ 11 * 2 ^ 15)
      (41 + D₃) f A := by
  classical
  have hmult_S : ∀ r ∈ S, 4 * (M + 1) ≤ gapMult A r := fun r hr ↦ by
    have : ((4 * (M + 1) : ℕ) : ℝ) ≤ (gapMult A r : ℝ) := by push_cast; linarith [hS_lo r hr]
    exact_mod_cast this
  let hEx := fun r (hr : r ∈ S) ↦ exists_squeezed_four_sub_four_of_large_gap hC₃ hstage3 hI_open
    hI_ord hf_mono hf_conv hinv hAI hA_ne r (hmult_S r hr)
  let W : Fin #(distinctGaps A) → Finset ℝ := fun r ↦ if hr : r ∈ S then (hEx r hr).choose else ∅
  obtain ⟨r₀, hr₀S, hr₀_min⟩ := S.exists_min_image (fun r ↦ #(W r)) hS_ne
  let D_log := Real.log (2 * (#A : ℝ)); let X := (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ)
  let Z := (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ); let W₀ := (#(W r₀) : ℝ)
  let K₁ : ℝ := C₃ * 4 ^ 11 * 4 ^ 15 * (2 * ((M : ℝ) + 1)) ^ 15
  have h4_15_pos : (0 : ℝ) < 4 ^ 15 := pow_pos (by norm_num) 15
  have hK₁_nn : 0 ≤ K₁ := mul_nonneg (mul_nonneg (mul_nonneg hC₃.le
    (pow_nonneg (by norm_num) 11)) h4_15_pos.le) (pow_nonneg (by positivity) 15)
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge
  have hτ_le_div : τ ≤ 4 * ((gapMult A r₀ / 2 : ℕ) : ℝ) := (hS_lo r₀ hr₀S).trans
    (by exact_mod_cast (show gapMult A r₀ ≤ 4 * (gapMult A r₀ / 2) by
      have := hmult_S r₀ hr₀S; omega))
  have hr₀_spec : ((gapMult A r₀ / 2 : ℕ) : ℝ) ^ 15 ≤
      (C₃ * 4 ^ 11 * (2 * ((M : ℝ) + 1)) ^ 15) * D_log ^ D₃ * X * W₀ ^ 11 := by
    simpa only [W₀, W, hr₀S, ↓reduceDIte] using (hEx r₀ hr₀S).choose_spec.2
  have hK₀ : τ ^ 15 ≤ K₁ * D_log ^ D₃ * X * W₀ ^ 11 := by
    rw [show K₁ * D_log ^ D₃ * X * W₀ ^ 11 =
      4 ^ 15 * ((C₃ * 4 ^ 11 * (2 * ((M : ℝ) + 1)) ^ 15) * D_log ^ D₃ * X * W₀ ^ 11) by
        dsimp [K₁]; ring]
    exact (pow_le_pow_left₀ hτ_pos.le hτ_le_div 15).trans
      ((mul_pow 4 _ 15).trans_le (mul_le_mul_of_nonneg_left hr₀_spec h4_15_pos.le))
  have hZ_lo : τ * (#S : ℝ) * W₀ ≤ 4 * Z := card_five_sub_four_ge_of_squeezed_family hf_mono hAI
    (by linarith [Nat.cast_nonneg (α := ℝ) M] : 4 ≤ τ) hS_lo
    (fun r hr ↦ by simpa only [W, hr, ↓reduceDIte] using (hEx r hr).choose_spec.1) hr₀_min
  have h28 : (#((2 : ℕ) • A - A) : ℝ) ≤ X := by
    have hsub := nsmul_sub_nsmul_subset hA_ne 2 1 6
    rw [one_nsmul] at hsub; exact Nat.cast_le.mpr (card_le_card hsub)
  have hX_quad : τ * (#S : ℝ) ^ 2 ≤ 2 * X :=
    (mul_sq_le_two_mul_card_two_sub_one A hτ_pos.le hS_lo).trans (by linarith)
  have hZ11 : (τ * (#S : ℝ)) ^ 11 * τ ^ 15 ≤ (K₁ * 4 ^ 11) * D_log ^ D₃ * X * Z ^ 11 := by
    calc (τ * (#S : ℝ)) ^ 11 * τ ^ 15
        ≤ (τ * (#S : ℝ)) ^ 11 * (K₁ * D_log ^ D₃ * X * W₀ ^ 11) :=
          mul_le_mul_of_nonneg_left hK₀ (pow_nonneg (mul_nonneg hτ_pos.le (Nat.cast_nonneg _)) 11)
      _ = K₁ * D_log ^ D₃ * X * (τ * (#S : ℝ) * W₀) ^ 11 := by
          rw [mul_pow (τ * (#S : ℝ)) W₀ 11]; ring
      _ ≤ K₁ * D_log ^ D₃ * X * (4 * Z) ^ 11 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hτ_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hZ_lo 11)
          (mul_nonneg (mul_nonneg hK₁_nn (pow_nonneg hD_log_pos.le D₃)) (Nat.cast_nonneg _))
      _ = (K₁ * 4 ^ 11) * D_log ^ D₃ * X * Z ^ 11 := by rw [mul_pow 4 Z 11]; ring
  have hX15 : (τ * (#S : ℝ) ^ 2) ^ 15 ≤ 2 ^ 15 * X ^ 15 := by
    rw [← mul_pow 2 X 15]; exact pow_le_pow_left₀ (mul_nonneg hτ_pos.le (sq_nonneg _)) hX_quad 15
  have hZ11_nn : 0 ≤ (K₁ * 4 ^ 11) * D_log ^ D₃ * X * Z ^ 11 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK₁_nn (pow_nonneg (by norm_num) 11))
      (pow_nonneg hD_log_pos.le D₃)) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 11)
  have hτS41 : (τ * (#S : ℝ)) ^ 41 ≤ (K₁ * 4 ^ 11 * 2 ^ 15) * D_log ^ D₃ * X ^ 16 * Z ^ 11 := by
    rw [show (τ * (#S : ℝ)) ^ 41 = ((τ * (#S : ℝ)) ^ 11 * τ ^ 15) * (τ * (#S : ℝ) ^ 2) ^ 15 by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring,
      show (K₁ * 4 ^ 11 * 2 ^ 15) * D_log ^ D₃ * X ^ 16 * Z ^ 11 =
        ((K₁ * 4 ^ 11) * D_log ^ D₃ * X * Z ^ 11) * (2 ^ 15 * X ^ 15) by
        rw [show X ^ 16 = X * X ^ 15 by ring]; ring]
    exact mul_le_mul hZ11 hX15 (pow_nonneg (mul_nonneg hτ_pos.le (sq_nonneg _)) 15) hZ11_nn
  dsimp [RocheNewtonBound]
  calc (#A : ℝ) ^ 41 ≤ (24 * D_log * (τ * (#S : ℝ))) ^ 41 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_τS 41
    _ = (24 : ℝ) ^ 41 * D_log ^ 41 * (τ * (#S : ℝ)) ^ 41 := by rw [mul_pow, mul_pow]
    _ ≤ (24 : ℝ) ^ 41 * D_log ^ 41 * ((K₁ * 4 ^ 11 * 2 ^ 15) * D_log ^ D₃ * X ^ 16 * Z ^ 11) :=
        mul_le_mul_of_nonneg_left hτS41
          (mul_nonneg (pow_nonneg (by norm_num) 41) (pow_nonneg hD_log_pos.le 41))
    _ = ((24 : ℝ) ^ 41 * K₁ * 4 ^ 11 * 2 ^ 15) * D_log ^ (41 + D₃) * X ^ 16 * Z ^ 11 := by
        rw [pow_add D_log 41 D₃]; ring
end GapAndLargeShell

/-! ### 5. Main Roche-Newton Sum-Difference Theorem and Exponential Witness -/

section MainTheorem
private lemma pad_and_scale {T_pow K₀ C' D_log W : ℝ} {m n : ℕ} (hge : (2 / 3 : ℝ) ≤ D_log)
    (hmn : m ≤ n) (hK₀ : 0 ≤ K₀) (hW : 0 ≤ W) (hC : K₀ * ((3 : ℝ) / 2) ^ (n - m) ≤ C')
    (hbase : T_pow ≤ K₀ * D_log ^ m * W) : T_pow ≤ C' * D_log ^ n * W := by
  have h1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ (n - m) * D_log ^ (n - m) := by
    rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have hpad : D_log ^ m ≤ ((3 : ℝ) / 2) ^ (n - m) * D_log ^ n := by
    rw [show ((3 : ℝ) / 2) ^ (n - m) * D_log ^ n =
      D_log ^ m * (((3 : ℝ) / 2) ^ (n - m) * D_log ^ (n - m)) by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hmn]]
    simpa using mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) m)
  exact (hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpad hK₀) hW)).trans
    (by rw [show K₀ * (((3 : ℝ) / 2) ^ (n - m) * D_log ^ n) * W =
      (K₀ * ((3 : ℝ) / 2) ^ (n - m)) * D_log ^ n * W by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
          (pow_nonneg (by linarith) n)) hW)

private lemma log_two_mul_card_ge {A : Finset ℝ} (hA_ne : A.Nonempty) :
    (2 / 3 : ℝ) ≤ Real.log (2 * (#A : ℝ)) := by
  have : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA_ne.card_pos
  exact (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) ≤ Real.log 2).trans
    (Real.log_le_log zero_lt_two (by linarith))

private lemma card_pow_41_le_of_card_le {A : Finset ℝ} {f : ℝ → ℝ} {K D₄ : ℕ} {C : ℝ}
    (hA_ne : A.Nonempty) (hAK : #A ≤ K) (hC : (K : ℝ) ^ 41 * ((3 : ℝ) / 2) ^ D₄ ≤ C) :
    RocheNewtonBound C D₄ f A := by
  dsimp [RocheNewtonBound]; rw [mul_assoc (C * _)]
  refine pad_and_scale (log_two_mul_card_ge hA_ne) (Nat.zero_le D₄)
    (pow_nonneg (Nat.cast_nonneg K) 41)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 16) (pow_nonneg (Nat.cast_nonneg _) 11)) hC ?_
  rcases hA_ne with ⟨a₀, ha₀⟩
  have hX1 : (1 : ℝ) ≤ (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) :=
    Nat.one_le_cast.mpr (card_pos.mpr ⟨a₀, subset_nsmul_sub_pred A 7 ha₀⟩)
  have hZ1 : (1 : ℝ) ≤ (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ) := Nat.one_le_cast.mpr
    (card_pos.mpr ⟨f a₀, subset_nsmul_sub_pred (A.image f) 4 (mem_image_of_mem f ha₀)⟩)
  have hXZ1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX1 : (1 : ℝ) ≤ _ ^ 16)
    (one_le_pow₀ hZ1 : (1 : ℝ) ≤ _ ^ 11)
  rw [pow_zero, mul_one]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg #A) (Nat.cast_le.mpr hAK) 41).trans
    ((mul_one ((K : ℝ) ^ 41)).symm.trans_le
      (mul_le_mul_of_nonneg_left hXZ1 (pow_nonneg (Nat.cast_nonneg K) 41)))

private lemma rocheNewtonBound_mono_subset {C' C : ℝ} {D : ℕ} {f : ℝ → ℝ} {A' A : Finset ℝ}
    {k : ℕ} (hC' : 0 ≤ C') (hsub : A' ⊆ A) (hA'_ne : A'.Nonempty) (hcard : #A ≤ k * #A')
    (hC : (k : ℝ) ^ 41 * C' ≤ C) (hb : RocheNewtonBound C' D f A') :
    RocheNewtonBound C D f A := by
  dsimp [RocheNewtonBound] at hb ⊢
  have hlog_nn : 0 ≤ Real.log (2 * (#A' : ℝ)) := by linarith [log_two_mul_card_ge hA'_ne]
  have hlog_le : Real.log (2 * (#A' : ℝ)) ≤ Real.log (2 * (#A : ℝ)) :=
    Real.log_le_log (by have := hA'_ne.card_pos; positivity)
      (by have : (#A' : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (card_le_card hsub); linarith)
  have hX_sub : (#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) ≤ (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) :=
    Nat.cast_le.mpr (card_le_card (sub_subset_sub
      (nsmul_subset_nsmul_left (n := 8) hsub) (nsmul_subset_nsmul_left (n := 7) hsub)))
  have hZ_sub : (#((5 : ℕ) • A'.image f - (4 : ℕ) • A'.image f) : ℝ) ≤
      (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ) := Nat.cast_le.mpr (card_le_card
    (sub_subset_sub (nsmul_subset_nsmul_left (n := 5) (image_subset_image hsub))
      (nsmul_subset_nsmul_left (n := 4) (image_subset_image hsub))))
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le D) hC')
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hX_sub 16)
    (pow_nonneg (Nat.cast_nonneg _) 16) (mul_nonneg hC' (pow_nonneg (by linarith) D))
  have h2 := mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_sub 11)
    (pow_nonneg (Nat.cast_nonneg _) 11)
    (mul_nonneg (mul_nonneg hC' (pow_nonneg (by linarith) D)) (pow_nonneg (Nat.cast_nonneg _) 16))
  set R := (Real.log (2 * (#A : ℝ))) ^ D * (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) ^ 16 *
    (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ) ^ 11
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg (pow_nonneg (by linarith) D)
    (pow_nonneg (Nat.cast_nonneg _) 16)) (pow_nonneg (Nat.cast_nonneg _) 11)
  have hb' : (#A' : ℝ) ^ 41 ≤ C' * R := by have := hb.trans h2; dsimp [R]; linarith
  calc (#A : ℝ) ^ 41 ≤ ((k : ℝ) * (#A' : ℝ)) ^ 41 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard) 41
    _ = (k : ℝ) ^ 41 * (#A' : ℝ) ^ 41 := mul_pow _ _ 41
    _ ≤ (k : ℝ) ^ 41 * (C' * R) := mul_le_mul_of_nonneg_left hb' (pow_nonneg (Nat.cast_nonneg k) 41)
    _ = ((k : ℝ) ^ 41 * C') * R := by ring
    _ ≤ C * R := mul_le_mul_of_nonneg_right hC hR_nn
    _ = _ := by dsimp [R]; ring

private lemma roche_newton_mono_convex (M : ℕ) :
    ∃ (C_mc : ℝ) (D₄ : ℕ), 0 < C_mc ∧
      ∀ {I : Set ℝ}, IsOpen I → I.OrdConnected →
        ∀ {f : ℝ → ℝ}, StrictMonoOn f I → StrictConvexOn ℝ I f → InvShiftZeroBound M I f →
          ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I → A.Nonempty → RocheNewtonBound C_mc D₄ f A := by
  obtain ⟨C₃, D₃, hC₃, hstage3⟩ :=
    exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_ge
  let D₄ : ℕ := 41 + D₃; let μ_M : ℝ := 4 * ((M : ℝ) + 1)
  let K_low : ℝ := (2 * (24 * μ_M) ^ 2) ^ 16
  have hK_low_pos : 0 < K_low := pow_pos (mul_pos zero_lt_two (pow_pos (by positivity) 2)) 16
  let C_small : ℝ := ((2 : ℕ) : ℝ) ^ 41 * ((3 : ℝ) / 2) ^ D₄
  have hC_small_pos : 0 < C_small := mul_pos (pow_pos (by norm_num) 41) (pow_pos (by norm_num) D₄)
  let C_low : ℝ := K_low * ((3 : ℝ) / 2) ^ (D₄ - 32)
  let C_high : ℝ :=
    (24 : ℝ) ^ 41 * (C₃ * 4 ^ 11 * 4 ^ 15 * (2 * ((M : ℝ) + 1)) ^ 15) * 4 ^ 11 * 2 ^ 15
  let C_mc : ℝ := max C_small (max C_low C_high)
  refine ⟨C_mc, D₄, lt_of_lt_of_le hC_small_pos (le_max_left _ _),
    fun {I} hI_open hI_ord {f} hf_mono hf_conv hinv {A} hAI hA_ne ↦ ?_⟩
  by_cases hA2 : #A ≤ 2
  · exact card_pow_41_le_of_card_le hA_ne hA2 (le_max_left _ _)
  · let D_log := Real.log (2 * (#A : ℝ)); have hD_log_ge := log_two_mul_card_ge hA_ne
    have hD_log_pos : 0 < D_log := lt_of_lt_of_le (by positivity) hD_log_ge
    let X := (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ)
    let Z := (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ)
    have hM_ge2 : (2 : ℝ) ≤ 2 * (#A : ℝ) := by
      have : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (show 3 ≤ #A by omega)
      linarith
    have hdeg_le : ∀ r ∈ (Finset.univ : Finset (Fin #(distinctGaps A))),
        (gapMult A r : ℝ) ≤ 2 * (#A : ℝ) := fun r _ ↦ by
      have h1 : gapMult A r ≤ #A - 1 :=
        sum_gapMult_eq A ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ r)
      have hr_r : (gapMult A r : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [Nat.cast_nonneg (α := ℝ) #A]
    obtain ⟨τ, hS_ne, hτ_ge1, _, hS_reg, _, hτL_ge⟩ := exists_dyadicShell_natCast_sum_ge hM_ge2
      hdeg_le (K := ((#A - 1 : ℕ) : ℝ)) (by exact_mod_cast (show 0 < #A - 1 by omega))
      (by exact_mod_cast (sum_gapMult_eq A).ge)
    set S := dyadicShell (Finset.univ : Finset (Fin #(distinctGaps A)))
      (fun r ↦ (gapMult A r : ℝ)) τ
    have hA_le_τS : (#A : ℝ) ≤ 24 * D_log * (τ * (#S : ℝ)) := by
      have : (#A : ℝ) ≤ 2 * ((#A - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show #A ≤ 2 * (#A - 1) by omega)
      nlinarith [(div_le_iff₀ (by positivity : 0 < 12 * D_log)).mp hτL_ge]
    by_cases hτ_low : τ < μ_M
    · dsimp [RocheNewtonBound]; rw [mul_assoc (C_mc * D_log ^ D₄)]
      refine pad_and_scale hD_log_ge (show 32 ≤ D₄ by dsimp [D₄]; omega) hK_low_pos.le
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 16) (pow_nonneg (Nat.cast_nonneg _) 11))
        ((le_max_left _ _).trans (le_max_right _ _)) ?_
      have hA_le_S : (#A : ℝ) ≤ 24 * μ_M * D_log * (#S : ℝ) :=
        hA_le_τS.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) #S])
      have h28 : (#((2 : ℕ) • A - A) : ℝ) ≤ X := by
        have hsub := nsmul_sub_nsmul_subset hA_ne 2 1 6
        rw [one_nsmul] at hsub; exact Nat.cast_le.mpr (card_le_card hsub)
      have hX_quad : (#S : ℝ) ^ 2 ≤ 2 * X := by
        have hq := mul_sq_le_two_mul_card_two_sub_one A (by linarith) fun r hr ↦ (hS_reg r hr).1
        nlinarith [sq_nonneg (#S : ℝ)]
      have hA2_le : (#A : ℝ) ^ 2 ≤ (2 * (24 * μ_M) ^ 2) * D_log ^ 2 * X := by
        calc (#A : ℝ) ^ 2 ≤ (24 * μ_M * D_log * (#S : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_S 2
          _ = (24 * μ_M) ^ 2 * D_log ^ 2 * (#S : ℝ) ^ 2 := by rw [mul_pow, mul_pow]
          _ ≤ (24 * μ_M) ^ 2 * D_log ^ 2 * (2 * X) :=
              mul_le_mul_of_nonneg_left hX_quad (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = (2 * (24 * μ_M) ^ 2) * D_log ^ 2 * X := by ring
      have hpow16 : (#A : ℝ) ^ 32 ≤ K_low * D_log ^ 32 * X ^ 16 := by
        rw [show (#A : ℝ) ^ 32 = ((#A : ℝ) ^ 2) ^ 16 by rw [← pow_mul],
          show K_low * D_log ^ 32 * X ^ 16 = ((2 * (24 * μ_M) ^ 2) * D_log ^ 2 * X) ^ 16 by
            rw [mul_pow, mul_pow, ← pow_mul]]
        exact pow_le_pow_left₀ (sq_nonneg _) hA2_le 16
      have hZ_ge_A : (#A : ℝ) ≤ Z := by
        rw [← card_image_of_injOn (hf_mono.injOn.mono hAI)]
        exact Nat.cast_le.mpr (card_le_card (subset_nsmul_sub_pred (A.image f) 4))
      have hpow9 : (#A : ℝ) ^ 9 ≤ Z ^ 11 :=
        (pow_le_pow_right₀ (Nat.one_le_cast.mpr hA_ne.card_pos) (by omega : 9 ≤ 11)).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_ge_A 11)
      rw [show (#A : ℝ) ^ 41 = (#A : ℝ) ^ 32 * (#A : ℝ) ^ 9 by rw [← pow_add], ← mul_assoc]
      exact mul_le_mul hpow16 hpow9 (pow_nonneg (Nat.cast_nonneg _) 9)
        (mul_nonneg (mul_nonneg hK_low_pos.le (pow_nonneg hD_log_pos.le 32))
          (pow_nonneg (Nat.cast_nonneg _) 16))
    · have hC_high_nn : 0 ≤ C_high := mul_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (by norm_num) 41) (mul_nonneg (mul_nonneg (mul_nonneg hC₃.le
          (pow_nonneg (by norm_num) 11)) (pow_nonneg (by norm_num) 15))
          (pow_nonneg (by positivity) 15))) (pow_nonneg (by norm_num) 11))
        (pow_nonneg (by norm_num) 15)
      have hC_le : C_high ≤ C_mc := (le_max_right _ _).trans (le_max_right _ _)
      exact rocheNewtonBound_mono_subset (k := 1) hC_high_nn Subset.rfl hA_ne (by simp)
        (by simpa using hC_le)
        (roche_newton_large_shell hC₃ hstage3 hI_open hI_ord hf_mono hf_conv hinv
          hAI hA_ne hS_ne (not_lt.mp hτ_low) (fun r hr ↦ (hS_reg r hr).1) hA_le_τS hD_log_pos)

private lemma roche_newton_strictConvexOn (M : ℕ) :
    ∃ (C₄ : ℝ) (D₄ : ℕ), 0 < C₄ ∧
      ∀ {I : Set ℝ}, IsOpen I → I.OrdConnected →
        ∀ {f : ℝ → ℝ}, StrictConvexOn ℝ I f → InvShiftZeroBound M I f →
          ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I → A.Nonempty → RocheNewtonBound C₄ D₄ f A := by
  obtain ⟨C_mc, D₄, hC_mc, hmc⟩ := roche_newton_mono_convex M
  have h5_41_pos : (0 : ℝ) < ((5 : ℕ) : ℝ) ^ 41 := pow_pos (by norm_num) 41
  let C₄ : ℝ := max (((5 : ℕ) : ℝ) ^ 41 * ((3 : ℝ) / 2) ^ D₄) (((4 : ℕ) : ℝ) ^ 41 * C_mc)
  refine ⟨C₄, D₄, lt_of_lt_of_le (mul_pos h5_41_pos (pow_pos (by norm_num) D₄)) (le_max_left _ _),
    fun {I} hI_open hI_ord {f} hf_conv hinv {A} hAI hA_ne ↦ ?_⟩
  by_cases hA5 : #A ≤ 5
  · exact card_pow_41_le_of_card_le hA_ne hA5 (le_max_left _ _)
  · obtain ⟨I', A', hI'_open, hI'_ord, hI'sub, hA'A, hA'I', hcardA, hf'_conv, hm'⟩ :=
      hf_conv.exists_open_mono_or_anti_subset hI_open hI_ord hAI (by omega : 6 ≤ #A)
    have hA'_ne : A'.Nonempty := card_pos.mp (by omega)
    have hinv' := invShiftZeroBound_mono hI'_open hI'_ord hI'sub hf_conv hinv
    refine rocheNewtonBound_mono_subset hC_mc.le hA'A hA'_ne hcardA (le_max_right _ _) ?_
    rcases hm' with hmono | hanti
    · exact hmc hI'_open hI'_ord hmono hf'_conv hinv' hA'I' hA'_ne
    · have hI'_neg_ord : (-I').OrdConnected := ⟨fun _ hx _ hy _ hz ↦ Set.mem_neg.mpr
        (hI'_ord.out (Set.mem_neg.mp hy) (Set.mem_neg.mp hx) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩)⟩
      have hneg_res := hmc (hI'_open.preimage continuous_neg) hI'_neg_ord
        (fun _ hx _ hy hxy ↦ hanti (Set.mem_neg.mp hy) (Set.mem_neg.mp hx) (neg_lt_neg hxy))
        (strictConvexOn_comp_neg hf'_conv)
        (invShiftZeroBound_comp_neg hI'_open hI'_ord hf'_conv hinv')
        (by rw [coe_neg]; exact Set.neg_subset_neg.mpr hA'I') hA'_ne.neg
      dsimp [RocheNewtonBound] at hneg_res ⊢
      rwa [card_neg, nsmul_sub_nsmul_neg, card_neg, neg_image_comp_neg] at hneg_res

/-- **Roche-Newton Inverse-Shift Sum-Difference Bound**: for every `M : ℕ`, there exist `C₄ > 0`
and an absolute exponent `D₄ : ℕ` such that for any open order-connected `I ⊆ ℝ`, any strictly
convex or strictly concave `f : ℝ → ℝ` on `I` whose positive-step shift-difference inverses
`g_d = Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)` have differentiable iterated
derivatives of order `< 4` and at most `M` zeroes across orders `1` through `4` on
`Real.shiftDiff f d '' I.shiftDomain d`, and any finite nonempty `A ⊆ I`,
`(#A)^41 ≤ C₄ * (log(2 * #A))^{D₄} * #(8 • A - 7 • A)^16 * #(5 • A.image f - 4 • A.image f)^11`. -/
theorem exists_const_card_eight_sub_seven_pow_mul_five_sub_four_pow_ge (M : ℕ) :
    ∃ (C₄ : ℝ) (D₄ : ℕ), 0 < C₄ ∧
      ∀ {I : Set ℝ}, IsOpen I → I.OrdConnected →
        ∀ {f : ℝ → ℝ}, (StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) →
          (∀ ⦃d : ℝ⦄, 0 < d → ∀ k < 4,
            DifferentiableOn ℝ
              (iteratedDeriv k (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)))
              (Real.shiftDiff f d '' I.shiftDomain d)) →
          (∀ ⦃d : ℝ⦄, 0 < d →
            ∑ k ∈ Finset.Icc 1 4,
              {y ∈ Real.shiftDiff f d '' I.shiftDomain d |
                iteratedDeriv k
                  (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)) y = 0}.encard ≤
              (M : ℕ∞)) →
          ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I → A.Nonempty →
            (#A : ℝ) ^ 41 ≤
              C₄ * (Real.log (2 * (#A : ℝ))) ^ D₄ *
                (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) ^ 16 *
                (#((5 : ℕ) • A.image f - (4 : ℕ) • A.image f) : ℝ) ^ 11 := by
  obtain ⟨C₄, D₄, hC₄, hconv_thm⟩ := roche_newton_strictConvexOn M
  refine ⟨C₄, D₄, hC₄, fun {I} hI_open hI_ord {f} hf hdiff hzero {A} hAI hA_ne ↦ ?_⟩
  rcases hf with hcvx | hcnc
  · exact hconv_thm hI_open hI_ord hcvx ⟨hdiff, hzero⟩ hAI hA_ne
  · have hres := hconv_thm hI_open hI_ord hcnc.neg
      (invShiftZeroBound_neg hI_open hI_ord hcnc ⟨hdiff, hzero⟩) hAI hA_ne
    dsimp [RocheNewtonBound] at hres
    rwa [image_neg_fun, nsmul_sub_nsmul_neg, card_neg] at hres

/-- Concrete `M = 0` specialization of the Roche-Newton inverse-shift sum-difference bound to
`f = Real.exp` on `ℝ`. -/
theorem exists_const_card_eight_sub_seven_pow_mul_five_sub_four_exp_pow_ge :
    ∃ (C₄ : ℝ) (D₄ : ℕ), 0 < C₄ ∧
      ∀ {A : Finset ℝ}, A.Nonempty →
        (#A : ℝ) ^ 41 ≤
          C₄ * (Real.log (2 * (#A : ℝ))) ^ D₄ *
            (#((8 : ℕ) • A - (7 : ℕ) • A) : ℝ) ^ 16 *
            (#((5 : ℕ) • A.image Real.exp - (4 : ℕ) • A.image Real.exp) : ℝ) ^ 11 := by
  obtain ⟨C₄, D₄, hC₄, hmain⟩ :=
    exists_const_card_eight_sub_seven_pow_mul_five_sub_four_pow_ge 0
  refine ⟨C₄, D₄, hC₄, fun {A} hA_ne ↦
    hmain isOpen_univ Set.ordConnected_univ (Or.inl strictConvexOn_exp)
      (fun d hd k hk ↦ Real.differentiableOn_iteratedDeriv_invFunOn_shiftDiff isOpen_univ
        Real.contDiff_exp.contDiffOn (Or.inl strictConvexOn_exp) hd hk)
      (fun d hd ↦ ?_) (Set.subset_univ _) hA_ne⟩
  obtain ⟨_, himg, _, hzero⟩ := Real.exp_shiftDiff_invFunOn_deriv_zero_encard hd
  rw [Set.shiftDomain_univ, himg, hzero]
  exact zero_le

end MainTheorem

end Finset
