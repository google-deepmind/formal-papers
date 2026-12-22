module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.DyadicPigeonhole
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Higher-Convexity Squeezing Bounds on Finite Sets of Reals

This module formalizes Bradshaw's higher-convexity gap-squeezing method (`s = 1, 2, 3`) on finite
subsets of `ℝ`. Tracking elements of iterated sum-difference sets that lie inside the convex span
of the image set (`Finset.inSpanOf`) enables inductive gap-squeezing from first-order strict
convexity (`2B - B` vs `2g(B) - g(B)`) to second-order (`4g(B) - 3g(B)`) and third-order
(`8g(B) - 7g(B)`) iterated difference-sumsets under nonvanishing higher derivatives.

## Main declarations
* `Finset.inSpanOf`, `Finset.inSpanOf_def`, `Finset.mem_inSpanOf_iff`, `Finset.inSpanOf_subset`,
  `Finset.card_inSpanOf_le`, `Finset.card_inSpanOf_neg`: elements of a finite real set `W` bounded
  below and above by elements of `S`, together with reflection invariance.
* `Finset.card_two_sub_one_mul_inSpanOf_ge_cube`, `Finset.card_two_sub_one_mul_ge_cube`,
  `Finset.exists_const_max_card_two_sub_one_ge`: Stage 1 (`s = 1`) squeezing bounds for strictly
  monotone/antitone, strictly convex/concave functions.
* `Finset.strictMonoOn_and_strictConvexOn_or_of_iteratedDeriv_ne_zero`,
  `Finset.iteratedDeriv_shift_sub_descent`, `Finset.exists_const_dyadic_gap_squeezing_step`:
  Rolle-theorem derivative descent and the master dyadic gap-squeezing induction step taking
  `(p, a, b, c, d)` to `(2 * p, a, b + c, a + 2 * c, D')`.
* `Finset.exists_const_card_two_sub_one_pow_four_mul_four_sub_three_ge`: Stage 2 (`s = 2`)
  squeezing bound `|B|^7 ≤ C₂ (log(2|B|))^{D₂} |2B - B|^4 |(4g(B) - 3g(B)).inSpanOf(g(B))|`.
* `Finset.exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_inSpanOf_ge`,
  `Finset.exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_ge`: Stage 3 (`s = 3`)
  squeezing bounds `|B|^{15} ≤ C₃ (log(2|B|))^{D₃} |2B - B|^{11} |8g(B) - 7g(B)|`.
* `Finset.card_two_sub_one_mul_exp_ge_cube`,
  `Finset.exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_exp_ge`,
  `Finset.exists_nonempty_finset_exp_higher_squeezing_witness`: concrete non-vacuity witnesses for
  `g = Real.exp` on `Set.univ`.

## References

* Michalis Kokkinos, Oliver Roche-Newton, *Growth beyond exponent $3/2$ for convexity and
  iterated sum sets*, arXiv:2609.15265 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace Finset

/-! ### 1. Convex-Span Filtering (`Finset.inSpanOf`) and Pointwise Helpers -/

section InSpanOf

/-- The subset of `W : Finset ℝ` consisting of elements bounded both below and above by elements
of `S : Finset ℝ`, i.e., `{w ∈ W : (∃ l ∈ S, l ≤ w) ∧ (∃ u ∈ S, w ≤ u)}`. -/
noncomputable def inSpanOf (W S : Finset ℝ) : Finset ℝ :=
  W.filter fun w ↦ (∃ l ∈ S, l ≤ w) ∧ (∃ u ∈ S, w ≤ u)

/-- Definitional unfolding of `Finset.inSpanOf`. -/
theorem inSpanOf_def (W S : Finset ℝ) :
    W.inSpanOf S = W.filter fun w ↦ (∃ l ∈ S, l ≤ w) ∧ (∃ u ∈ S, w ≤ u) :=
  rfl

@[simp, grind =]
theorem mem_inSpanOf_iff {W S : Finset ℝ} {w : ℝ} :
    w ∈ W.inSpanOf S ↔ w ∈ W ∧ (∃ l ∈ S, l ≤ w) ∧ (∃ u ∈ S, w ≤ u) :=
  mem_filter

/-- `W.inSpanOf S` is a subset of `W`. -/
theorem inSpanOf_subset (W S : Finset ℝ) : W.inSpanOf S ⊆ W :=
  filter_subset _ _

/-- The cardinality of `W.inSpanOf S` is at most `#W`. -/
theorem card_inSpanOf_le (W S : Finset ℝ) : #(W.inSpanOf S) ≤ #W :=
  card_filter_le _ _

private lemma neg_mem_iff_finset {S : Finset ℝ} {x : ℝ} : x ∈ -S ↔ -x ∈ S := by
  rw [mem_neg]
  exact ⟨fun ⟨y, hy, h⟩ ↦ by rwa [show -x = y by linarith], fun h ↦ ⟨-x, h, neg_neg x⟩⟩

private lemma card_neg_finset (S : Finset ℝ) : #(-S) = #S :=
  card_bij (fun x _ ↦ -x) (fun _ hx ↦ neg_mem_iff_finset.mp hx) (fun _ _ _ _ h ↦ neg_inj.mp h)
    fun y hy ↦ ⟨-y, neg_mem_iff_finset.mpr (by simpa using hy), neg_neg y⟩

/-- Pointwise negation preserves the cardinality of `Finset.inSpanOf`. -/
theorem card_inSpanOf_neg (W S : Finset ℝ) : #((-W).inSpanOf (-S)) = #(W.inSpanOf S) := by
  refine card_bij (fun w _ ↦ -w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h) fun w hw ↦ ?_
  · rcases mem_inSpanOf_iff.mp hw with ⟨hwW, ⟨l, hlS, hlw⟩, ⟨u, huS, hwu⟩⟩
    exact mem_inSpanOf_iff.mpr ⟨neg_mem_iff_finset.mp hwW,
      ⟨-u, neg_mem_iff_finset.mp huS, neg_le_neg hwu⟩,
      ⟨-l, neg_mem_iff_finset.mp hlS, neg_le_neg hlw⟩⟩
  · rcases mem_inSpanOf_iff.mp hw with ⟨hwW, ⟨l, hlS, hlw⟩, ⟨u, huS, hwu⟩⟩
    exact ⟨-w, mem_inSpanOf_iff.mpr ⟨neg_mem_iff_finset.mpr (by simpa using hwW),
      ⟨-u, neg_mem_iff_finset.mpr (by simpa using huS), neg_le_neg hwu⟩,
      ⟨-l, neg_mem_iff_finset.mpr (by simpa using hlS), neg_le_neg hlw⟩⟩, neg_neg w⟩

private lemma image_neg_fun (B : Finset ℝ) (g : ℝ → ℝ) :
    B.image (fun x ↦ -g x) = -(B.image g) := by
  ext y; rw [neg_mem_iff_finset, mem_image, mem_image]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by linarith⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by linarith⟩⟩

private lemma neg_image_comp_neg (B : Finset ℝ) (g : ℝ → ℝ) :
    (-B).image (fun x ↦ g (-x)) = B.image g := by
  ext y; simp only [mem_image, neg_mem_iff_finset]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-x, hx, h⟩, fun ⟨b, hb, h⟩ ↦ ⟨-b, by simpa using hb, by simpa using h⟩⟩

private lemma nsmul_neg_finset (k : ℕ) (S : Finset ℝ) : k • (-S) = -(k • S) := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul]; ext x; simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]; ext x; rw [neg_mem_iff_finset, mem_add, mem_add]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦
        ⟨-a, neg_mem_iff_finset.mp ha, -b, neg_mem_iff_finset.mp hb, by linarith⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨-a, neg_mem_iff_finset.mpr (by simpa using ha),
        -b, neg_mem_iff_finset.mpr (by simpa using hb), by linarith⟩⟩

private lemma neg_sub_neg_finset (A C : Finset ℝ) : (-A) - (-C) = -(A - C) := by
  ext x; rw [neg_mem_iff_finset, mem_sub, mem_sub]
  exact ⟨fun ⟨a, ha, c, hc, h⟩ ↦
      ⟨-a, neg_mem_iff_finset.mp ha, -c, neg_mem_iff_finset.mp hc, by linarith⟩,
    fun ⟨a, ha, c, hc, h⟩ ↦ ⟨-a, neg_mem_iff_finset.mpr (by simpa using ha),
      -c, neg_mem_iff_finset.mpr (by simpa using hc), by linarith⟩⟩

private lemma nsmul_sub_nsmul_neg (p q : ℕ) (S : Finset ℝ) :
    p • (-S) - q • (-S) = -(p • S - q • S) := by
  rw [nsmul_neg_finset, nsmul_neg_finset, neg_sub_neg_finset]

private lemma nsmul_mem_nsmul_finset {S : Finset ℝ} {y : ℝ} (hy : y ∈ S) (k : ℕ) :
    k • y ∈ k • S := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact add_mem_add ih hy

private lemma subset_nsmul_sub_pred_inSpanOf {S : Finset ℝ} {p : ℕ} (hp : 1 ≤ p) :
    S ⊆ (p • S - (p - 1) • S).inSpanOf S := by
  intro y hy
  refine mem_inSpanOf_iff.mpr ⟨?_, ⟨y, hy, le_rfl⟩, ⟨y, hy, le_rfl⟩⟩
  have hmem := sub_mem_sub (nsmul_mem_nsmul_finset hy p) (nsmul_mem_nsmul_finset hy (p - 1))
  have heq : p • y - (p - 1) • y = y := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, succ_nsmul]
    exact add_sub_cancel_left ((p - 1) • y) y
  rwa [heq] at hmem

private lemma card_two_sub_one_pos_of_nonempty {B : Finset ℝ} (hB : B.Nonempty) :
    1 ≤ #((2 : ℕ) • B - B) := by
  rcases hB with ⟨x, hx⟩
  exact card_pos.mpr ⟨(2 : ℕ) • x - x, sub_mem_sub (nsmul_mem_nsmul_finset hx 2) hx⟩

private lemma nsmul_mono_finset {S₁ S₂ : Finset ℝ} (h : S₁ ⊆ S₂) (k : ℕ) :
    k • S₁ ⊆ k • S₂ := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact add_subset_add ih h

private lemma nsmul_sub_self_subset (G : Finset ℝ) (k : ℕ) :
    k • (G - G) ⊆ k • G - k • G := by
  induction k with
  | zero =>
    rw [zero_nsmul, zero_nsmul]; intro x hx; rw [mem_zero.mp hx]; simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]; intro x hx
    rcases mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
    rcases mem_sub.mp (ih hu) with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases mem_sub.mp hv with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    rw [show (a₁ - b₁) + (a₂ - b₂) = (a₁ + a₂) - (b₁ + b₂) by ring]
    exact sub_mem_sub (add_mem_add ha₁ ha₂) (add_mem_add hb₁ hb₂)

private lemma add_mem_two_mul_nsmul_sub {G Y : Finset ℝ} (hY : Y ⊆ G - G) {p : ℕ} (hp : 1 ≤ p)
    {g₀ w : ℝ} (hg₀ : g₀ ∈ G) (hw : w ∈ p • Y - (p - 1) • Y) :
    g₀ + w ∈ (2 * p) • G - (2 * p - 1) • G := by
  rcases mem_sub.mp hw with ⟨u, hu, v, hv, rfl⟩
  rcases mem_sub.mp (nsmul_sub_self_subset G p (nsmul_mono_finset hY p hu)) with
    ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_sub.mp (nsmul_sub_self_subset G (p - 1) (nsmul_mono_finset hY (p - 1) hv)) with
    ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  have hpos : g₀ + a₁ + b₂ ∈ (2 * p) • G := by
    have h1 : g₀ + a₁ + b₂ ∈ 1 • G + p • G + (p - 1) • G :=
      add_mem_add (add_mem_add (by simpa [one_nsmul] using hg₀) ha₁) hb₂
    rwa [← add_nsmul, ← add_nsmul, show 1 + p + (p - 1) = 2 * p by omega] at h1
  have hneg : b₁ + a₂ ∈ (2 * p - 1) • G := by
    have h2 : b₁ + a₂ ∈ p • G + (p - 1) • G := add_mem_add hb₁ ha₂
    rwa [← add_nsmul, show p + (p - 1) = 2 * p - 1 by omega] at h2
  rw [show g₀ + ((a₁ - b₁) - (a₂ - b₂)) = (g₀ + a₁ + b₂) - (b₁ + a₂) by ring]
  exact sub_mem_sub hpos hneg

end InSpanOf

/-! ### 2. Rolle Descent, Nonvanishing Higher Derivatives, and `(± x, ± g)` Symmetries -/

section RolleDescent

private lemma injOn_of_deriv_ne_zero {J : Set ℝ} (hJ_ord : J.OrdConnected)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f J) (hderiv : ∀ x ∈ J, deriv f x ≠ 0) :
    Set.InjOn f J := by
  intro x hx y hy hfeq
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsub : Set.Icc x y ⊆ J := hJ_ord.out hx hy
    obtain ⟨c, hc_mem, hc_zero⟩ := exists_deriv_eq_zero hlt (hf.continuousOn.mono hsub) hfeq
    exact False.elim (hderiv c (hsub (Set.Ioo_subset_Icc_self hc_mem)) hc_zero)
  · rfl
  · have hsub : Set.Icc y x ⊆ J := hJ_ord.out hy hx
    obtain ⟨c, hc_mem, hc_zero⟩ := exists_deriv_eq_zero hgt (hf.continuousOn.mono hsub) hfeq.symm
    exact False.elim (hderiv c (hsub (Set.Ioo_subset_Icc_self hc_mem)) hc_zero)

private lemma strictMonoOn_or_strictAntiOn_of_injOn {J : Set ℝ} (hJ_ord : J.OrdConnected)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f J) (hf_inj : Set.InjOn f J) :
    StrictMonoOn f J ∨ StrictAntiOn f J := by
  by_cases hsub : J.Subsingleton
  · exact Or.inl fun x hx y hy hxy ↦ False.elim (hxy.ne (hsub hx hy))
  · obtain ⟨u, hu, v, hv, huv_ne⟩ := Set.not_subsingleton_iff.mp hsub
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ J, ∃ b ∈ J, a < b :=
      huv_ne.lt_or_gt.elim (fun h ↦ ⟨u, hu, v, hv, h⟩) (fun h ↦ ⟨v, hv, u, hu, h⟩)
    have hIcc_mem : ∀ x ∈ J, ∀ y ∈ J, Set.Icc (min a x) (max b y) ⊆ J := fun x hx y hy ↦
      hJ_ord.out (by rcases min_choice a x with h | h <;> rwa [h])
        (by rcases max_choice b y with h | h <;> rwa [h])
    rcases (hf_inj.ne ha hb hab.ne).lt_or_gt with hfab | hfba
    · refine Or.inl fun x hx y hy hxy ↦ ?_
      have hIcc := hIcc_mem x hx y hy
      have hmM : min a x ≤ max b y := (min_le_left a x).trans (hab.le.trans (le_max_left b y))
      rcases (hf_cont.mono hIcc).strictMonoOn_of_injOn_Icc' hmM (hf_inj.mono hIcc) with hm | ha'
      · exact hm ⟨min_le_right a x, hxy.le.trans (le_max_right b y)⟩
          ⟨(min_le_right a x).trans hxy.le, le_max_right b y⟩ hxy
      · exact False.elim ((ha' ⟨min_le_left a x, hab.le.trans (le_max_left b y)⟩
          ⟨(min_le_left a x).trans hab.le, le_max_left b y⟩ hab).not_gt hfab)
    · refine Or.inr fun x hx y hy hxy ↦ ?_
      have hIcc := hIcc_mem x hx y hy
      have hmM : min a x ≤ max b y := (min_le_left a x).trans (hab.le.trans (le_max_left b y))
      rcases (hf_cont.mono hIcc).strictMonoOn_of_injOn_Icc' hmM (hf_inj.mono hIcc) with hm | ha'
      · exact False.elim ((hm ⟨min_le_left a x, hab.le.trans (le_max_left b y)⟩
          ⟨(min_le_left a x).trans hab.le, le_max_left b y⟩ hab).not_gt hfba)
      · exact ha' ⟨min_le_right a x, hxy.le.trans (le_max_right b y)⟩
          ⟨(min_le_right a x).trans hxy.le, le_max_right b y⟩ hxy

/-- If `g` is differentiable with nonvanishing first and second derivatives on an order-connected
set `J ⊆ ℝ`, then `g` is strictly monotone or strictly antitone on `J`, and strictly convex or
strictly concave on `J`. -/
theorem strictMonoOn_and_strictConvexOn_or_of_iteratedDeriv_ne_zero
    {J : Set ℝ} (hJ_ord : J.OrdConnected) {s : ℕ} (hs : 1 ≤ s) {g : ℝ → ℝ}
    (hdiff : ∀ k < s + 1, DifferentiableOn ℝ (iteratedDeriv k g) J)
    (hnz : ∀ k ∈ Finset.Icc 1 (s + 1), ∀ x ∈ J, iteratedDeriv k g x ≠ 0) :
    (StrictMonoOn g J ∨ StrictAntiOn g J) ∧
      (StrictConvexOn ℝ J g ∨ StrictConcaveOn ℝ J g) := by
  have hg_diff : DifferentiableOn ℝ g J := by simpa [iteratedDeriv_zero] using hdiff 0 (by omega)
  have hg'_diff : DifferentiableOn ℝ (deriv g) J := by
    simpa [iteratedDeriv_one] using hdiff 1 (by omega)
  have hg'_nz : ∀ x ∈ J, deriv g x ≠ 0 := fun x hx ↦ by
    simpa [iteratedDeriv_one] using hnz 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩) x hx
  have hg''_nz : ∀ x ∈ J, deriv (deriv g) x ≠ 0 := fun x hx ↦ by
    have h2 := hnz 2 (mem_Icc.mpr ⟨by omega, by omega⟩) x hx
    rwa [show iteratedDeriv 2 g = deriv (deriv g) by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      at h2
  refine ⟨strictMonoOn_or_strictAntiOn_of_injOn hJ_ord hg_diff.continuousOn
      (injOn_of_deriv_ne_zero hJ_ord hg_diff hg'_nz), ?_⟩
  rcases strictMonoOn_or_strictAntiOn_of_injOn hJ_ord hg'_diff.continuousOn
      (injOn_of_deriv_ne_zero hJ_ord hg'_diff hg''_nz) with hm | ha
  · exact Or.inl ((hm.mono interior_subset).strictConvexOn_of_deriv hJ_ord.convex
      hg_diff.continuousOn)
  · exact Or.inr ((ha.mono interior_subset).strictConcaveOn_of_deriv hJ_ord.convex
      hg_diff.continuousOn)

private lemma eqOn_iteratedDeriv_shift_sub {J : Set ℝ} (hJ_open : IsOpen J) {s : ℕ} {g : ℝ → ℝ}
    (hdiff : ∀ k < s + 1, DifferentiableOn ℝ (iteratedDeriv k g) J) (δ : ℝ) :
    ∀ k ≤ s,
      (∀ (_ : k < s), DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ g (x + δ) - g x))
        {x ∈ J | x + δ ∈ J}) ∧
      Set.EqOn (iteratedDeriv k (fun x ↦ g (x + δ) - g x))
        (fun x ↦ iteratedDeriv k g (x + δ) - iteratedDeriv k g x) {x ∈ J | x + δ ∈ J} := by
  set Jδ : Set ℝ := {x ∈ J | x + δ ∈ J}
  have hJδ_open : IsOpen Jδ := hJ_open.inter (hJ_open.preimage (continuous_id.add continuous_const))
  have hshift_sub_diff : ∀ m < s + 1, DifferentiableOn ℝ
      (fun x ↦ iteratedDeriv m g (x + δ) - iteratedDeriv m g x) Jδ := fun m hm x hx ↦ by
    have hm_d := hdiff m hm
    have hd1 : DifferentiableAt ℝ (fun y ↦ iteratedDeriv m g (y + δ)) x :=
      ((hm_d (x + δ) hx.2).differentiableAt (hJ_open.mem_nhds hx.2)).comp x
        (differentiableAt_id.add_const δ)
    have hd2 : DifferentiableAt ℝ (iteratedDeriv m g) x :=
      (hm_d x hx.1).differentiableAt (hJ_open.mem_nhds hx.1)
    exact (hd1.sub hd2).differentiableWithinAt
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun _ ↦ by simpa [iteratedDeriv_zero] using hshift_sub_diff 0 (by omega),
      fun _ _ ↦ by simp [iteratedDeriv_zero]⟩
  | succ k ih =>
    obtain ⟨_, heq_k⟩ := ih (by omega)
    have hk_diff := hdiff k (by omega)
    have hstep_eq : Set.EqOn (iteratedDeriv (k + 1) (fun x ↦ g (x + δ) - g x))
        (fun x ↦ iteratedDeriv (k + 1) g (x + δ) - iteratedDeriv (k + 1) g x) Jδ := fun x hx ↦ by
      have hev : iteratedDeriv k (fun y ↦ g (y + δ) - g y) =ᶠ[nhds x]
          fun y ↦ iteratedDeriv k g (y + δ) - iteratedDeriv k g y :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Jδ, hJδ_open.mem_nhds hx, heq_k⟩
      have hd1 : DifferentiableAt ℝ (fun y ↦ iteratedDeriv k g (y + δ)) x :=
        ((hk_diff (x + δ) hx.2).differentiableAt (hJ_open.mem_nhds hx.2)).comp x
          (differentiableAt_id.add_const δ)
      have hd2 : DifferentiableAt ℝ (iteratedDeriv k g) x :=
        (hk_diff x hx.1).differentiableAt (hJ_open.mem_nhds hx.1)
      have hd_sub : HasDerivAt (fun y ↦ iteratedDeriv k g (y + δ) - iteratedDeriv k g y)
          (deriv (fun y ↦ iteratedDeriv k g (y + δ)) x - deriv (iteratedDeriv k g) x) x :=
        hd1.hasDerivAt.sub hd2.hasDerivAt
      rw [iteratedDeriv_succ, hev.deriv_eq, hd_sub.deriv, deriv_comp_add_const,
        ← iteratedDeriv_succ]
    exact ⟨fun _ ↦ (hshift_sub_diff (k + 1) (by omega)).congr hstep_eq, hstep_eq⟩

/-- Rolle descent for discrete difference functions: if `g` has differentiable, nonvanishing
derivatives up to order `s + 1` on an open order-connected set `J ⊆ ℝ`, then for every `δ > 0`,
`g_δ(x) = g(x + δ) - g(x)` on `J_δ = {x ∈ J | x + δ ∈ J}` has differentiable, nonvanishing
derivatives up to order `s` on the open order-connected set `J_δ`. -/
theorem iteratedDeriv_shift_sub_descent
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) {s : ℕ} {g : ℝ → ℝ}
    (hdiff : ∀ k < s + 1, DifferentiableOn ℝ (iteratedDeriv k g) J)
    (hnz : ∀ k ∈ Finset.Icc 1 (s + 1), ∀ x ∈ J, iteratedDeriv k g x ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    IsOpen {x ∈ J | x + δ ∈ J} ∧
      {x ∈ J | x + δ ∈ J}.OrdConnected ∧
      (∀ k < s, DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ g (x + δ) - g x))
        {x ∈ J | x + δ ∈ J}) ∧
      (∀ k ∈ Finset.Icc 1 s, ∀ x ∈ {x ∈ J | x + δ ∈ J},
        iteratedDeriv k (fun x ↦ g (x + δ) - g x) x ≠ 0) := by
  refine ⟨hJ_open.inter (hJ_open.preimage (continuous_id.add continuous_const)),
    ⟨fun x hx y hy z hz ↦ ⟨hJ_ord.out hx.1 hy.1 hz,
      hJ_ord.out hx.2 hy.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩⟩,
    fun k hk ↦ (eqOn_iteratedDeriv_shift_sub hJ_open hdiff δ k hk.le).1 hk,
    fun k hk x hx hzero ↦ ?_⟩
  rcases mem_Icc.mp hk with ⟨_, hks⟩
  have heq := (eqOn_iteratedDeriv_shift_sub hJ_open hdiff δ k hks).2 hx
  rw [heq, sub_eq_zero] at hzero
  have hsub : Set.Icc x (x + δ) ⊆ J := hJ_ord.out hx.1 hx.2
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero (by linarith : x < x + δ)
    ((hdiff k (by omega)).continuousOn.mono hsub) hzero.symm
  rw [← iteratedDeriv_succ] at hc_deriv
  exact hnz (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) c
    (hsub (Set.Ioo_subset_Icc_self hc_mem)) hc_deriv

private lemma iteratedDeriv_neg_fun (k : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv k (fun x ↦ -g x) = fun x ↦ -iteratedDeriv k g x := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    ext x
    rw [iteratedDeriv_succ, ih, show (fun y ↦ -iteratedDeriv k g y) = -(iteratedDeriv k g) from rfl,
      deriv.neg, ← iteratedDeriv_succ]

private lemma strictConvexOn_comp_neg {J : Set ℝ} {g : ℝ → ℝ} (hg : StrictConvexOn ℝ J g) :
    StrictConvexOn ℝ (-J) (fun x ↦ g (-x)) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  · rw [Set.mem_neg, show -(a • x + b • y) = a • (-x) + b • (-y) by simp [smul_eq_mul]; ring]
    exact hg.1 (Set.mem_neg.mp hx) (Set.mem_neg.mp hy) ha hb hab
  · dsimp only
    rw [show -(a • x + b • y) = a • (-x) + b • (-y) by simp [smul_eq_mul]; ring]
    exact hg.2 (Set.mem_neg.mp hx) (Set.mem_neg.mp hy) (mt neg_inj.mp hxy) ha hb hab

private lemma strictConvexOn_shift_sub_strictMono {J : Set ℝ} {g : ℝ → ℝ}
    (hg_conv : StrictConvexOn ℝ J g) {δ x y : ℝ} (hδ : 0 < δ) (hxy : x < y)
    (hx : x ∈ J) (hyδ : y + δ ∈ J) :
    g (x + δ) - g x < g (y + δ) - g y := by
  set L : ℝ := y - x + δ
  have hL : 0 < L := by dsimp [L]; linarith
  set t : ℝ := (y - x) / L
  set u : ℝ := δ / L
  have ht : 0 < t := div_pos (by linarith) hL
  have hu : 0 < u := div_pos hδ hL
  have htu : t + u = 1 := by dsimp [t, u, L]; field_simp [hL.ne']
  have h1 := hg_conv.2 hx hyδ (by linarith) ht hu htu
  have h2 := hg_conv.2 hx hyδ (by linarith) hu ht (by linarith)
  have hc1 : t • x + u • (y + δ) = x + δ := by
    simp only [smul_eq_mul]; dsimp [t, u, L]; field_simp [hL.ne']; ring
  have hc2 : u • x + t • (y + δ) = y := by
    simp only [smul_eq_mul]; dsimp [t, u, L]; field_simp [hL.ne']; ring
  rw [hc1] at h1; rw [hc2] at h2
  simp only [smul_eq_mul] at h1 h2
  have hsum : (t + u) * g x + (u + t) * g (y + δ) = g x + g (y + δ) := by
    rw [htu, show u + t = 1 by linarith]; ring
  linarith

end RolleDescent

/-! ### 3. Shared Sorted-Gap Infrastructure and Stage 1 (`s = 1`) Squeezing -/

section GapInfrastructure

private noncomputable def gapFun (B : Finset ℝ) (i : Fin (#B - 1)) : ℝ :=
  B.orderEmbOfFin rfl ⟨i.val + 1, by omega⟩ - B.orderEmbOfFin rfl ⟨i.val, by omega⟩

private noncomputable def distinctGaps (B : Finset ℝ) : Finset ℝ :=
  (Finset.univ : Finset (Fin (#B - 1))).image (gapFun B)

private noncomputable def gapIndices (B : Finset ℝ) (r : Fin #(distinctGaps B)) :
    Finset (Fin (#B - 1)) :=
  Finset.univ.filter fun i ↦ gapFun B i = (distinctGaps B).orderEmbOfFin rfl r

private noncomputable def gapMult (B : Finset ℝ) (r : Fin #(distinctGaps B)) : ℕ :=
  #(gapIndices B r)

private noncomputable def gapElemIdx (B : Finset ℝ) (r : Fin #(distinctGaps B))
    (u : Fin (gapMult B r)) : Fin (#B - 1) :=
  (gapIndices B r).orderEmbOfFin rfl u

private noncomputable def firstHalfSet (B : Finset ℝ) (r : Fin #(distinctGaps B)) : Finset ℝ :=
  (Finset.univ.filter fun u : Fin (gapMult B r) ↦ u.val < gapMult B r / 2).image
    fun u ↦ B.orderEmbOfFin rfl ⟨(gapElemIdx B r u).val, by omega⟩

private lemma gapFun_pos (B : Finset ℝ) (i : Fin (#B - 1)) : 0 < gapFun B i :=
  sub_pos.mpr ((B.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))

private lemma distinctGap_pos (B : Finset ℝ) (r : Fin #(distinctGaps B)) :
    0 < (distinctGaps B).orderEmbOfFin rfl r := by
  rcases mem_image.mp (orderEmbOfFin_mem (distinctGaps B) rfl r) with ⟨i, _, hi⟩
  exact hi ▸ gapFun_pos B i

private lemma gapMult_pos (B : Finset ℝ) (r : Fin #(distinctGaps B)) : 1 ≤ gapMult B r := by
  rcases mem_image.mp (orderEmbOfFin_mem (distinctGaps B) rfl r) with ⟨i, _, hi⟩
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

private lemma gapElemIdx_gap (B : Finset ℝ) (r : Fin #(distinctGaps B)) (u : Fin (gapMult B r)) :
    gapFun B (gapElemIdx B r u) = (distinctGaps B).orderEmbOfFin rfl r :=
  (mem_filter.mp (orderEmbOfFin_mem (gapIndices B r) rfl u)).2

private lemma gapElemIdx_step_eq (B : Finset ℝ) (r : Fin #(distinctGaps B))
    (u : Fin (gapMult B r)) :
    B.orderEmbOfFin rfl ⟨(gapElemIdx B r u).val + 1, by omega⟩ =
      B.orderEmbOfFin rfl ⟨(gapElemIdx B r u).val, by omega⟩ +
        (distinctGaps B).orderEmbOfFin rfl r := by
  have h := gapElemIdx_gap B r u; dsimp [gapFun] at h; linarith

private lemma strictMono_gapElem_image_sub {J : Set ℝ} {g : ℝ → ℝ}
    (hg_conv : StrictConvexOn ℝ J g) {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ J)
    (r : Fin #(distinctGaps B)) :
    StrictMono fun u : Fin (gapMult B r) ↦
      g (B.orderEmbOfFin rfl ⟨(gapElemIdx B r u).val + 1, by omega⟩) -
        g (B.orderEmbOfFin rfl ⟨(gapElemIdx B r u).val, by omega⟩) := by
  intro u₁ u₂ hu
  dsimp only
  have hlt_idx : (gapElemIdx B r u₁).val < (gapElemIdx B r u₂).val :=
    Fin.lt_def.mp (((gapIndices B r).orderEmbOfFin rfl).strictMono hu)
  have hlt_b : B.orderEmbOfFin rfl ⟨(gapElemIdx B r u₁).val, by omega⟩ <
      B.orderEmbOfFin rfl ⟨(gapElemIdx B r u₂).val, by omega⟩ :=
    (B.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hlt_idx)
  have hs₁ := gapElemIdx_step_eq B r u₁
  have hs₂ := gapElemIdx_step_eq B r u₂
  have hmem₁ : B.orderEmbOfFin rfl ⟨(gapElemIdx B r u₁).val, by omega⟩ ∈ J :=
    hB (orderEmbOfFin_mem B rfl _)
  have hmem₂ : B.orderEmbOfFin rfl ⟨(gapElemIdx B r u₂).val, by omega⟩ +
      (distinctGaps B).orderEmbOfFin rfl r ∈ J :=
    hs₂ ▸ hB (orderEmbOfFin_mem B rfl _)
  rw [hs₁, hs₂]
  exact strictConvexOn_shift_sub_strictMono hg_conv (distinctGap_pos B r) hlt_b hmem₁ hmem₂

private lemma firstHalfSet_subset (B : Finset ℝ) (r : Fin #(distinctGaps B)) :
    firstHalfSet B r ⊆ B := fun _ hx ↦ by
  rcases mem_image.mp hx with ⟨_, _, rfl⟩; exact orderEmbOfFin_mem B rfl _

private lemma card_filter_val_lt {M k : ℕ} (hk : k ≤ M) :
    #(Finset.univ.filter fun u : Fin M ↦ u.val < k) = k :=
  (card_bij (fun u _ ↦ u.val) (fun _ hu ↦ mem_range.mpr (mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, (mem_range.mp hm).trans_le hk⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩).trans (card_range k)

private lemma card_firstHalfSet (B : Finset ℝ) (r : Fin #(distinctGaps B)) :
    #(firstHalfSet B r) = gapMult B r / 2 := by
  dsimp [firstHalfSet]
  rw [card_image_of_injective]
  · exact card_filter_val_lt (Nat.div_le_self _ 2)
  · intro u₁ u₂ heq
    exact ((gapIndices B r).orderEmbOfFin rfl).injective
      (Fin.ext (Fin.mk.inj ((B.orderEmbOfFin rfl).injective heq)))

private lemma firstHalfSet_subset_shift_domain {J : Set ℝ} {B : Finset ℝ}
    (hB : (↑B : Set ℝ) ⊆ J) (r : Fin #(distinctGaps B)) :
    (↑(firstHalfSet B r) : Set ℝ) ⊆ {x ∈ J | x + (distinctGaps B).orderEmbOfFin rfl r ∈ J} := by
  intro x hx
  rcases mem_image.mp (mem_coe.mp hx) with ⟨u, _, rfl⟩
  exact ⟨hB (orderEmbOfFin_mem B rfl _),
    (gapElemIdx_step_eq B r u) ▸ hB (orderEmbOfFin_mem B rfl _)⟩

private lemma sum_gapMult_eq (B : Finset ℝ) :
    ∑ r : Fin #(distinctGaps B), gapMult B r = #B - 1 := by
  dsimp [gapMult]; rw [← card_biUnion]
  · have hunion : (Finset.univ : Finset (Fin #(distinctGaps B))).biUnion (gapIndices B) =
        Finset.univ := by
      ext i; simp only [mem_biUnion, mem_univ, true_and, iff_true, gapIndices, mem_filter]
      have himg : gapFun B i ∈ Finset.univ.image ((distinctGaps B).orderEmbOfFin rfl) := by
        rw [image_orderEmbOfFin_univ]; exact mem_image_of_mem _ (mem_univ i)
      rcases mem_image.mp himg with ⟨r, _, hr⟩; exact ⟨r, hr.symm⟩
    rw [hunion, card_fin]
  · intro r₁ _ r₂ _ hr
    exact disjoint_left.mpr fun _ hi₁ hi₂ ↦ hr (((distinctGaps B).orderEmbOfFin rfl).injective
      (((mem_filter.mp hi₁).2).symm.trans (mem_filter.mp hi₂).2))

private lemma card_filter_le_fin {K : ℕ} (r : Fin K) :
    #(Finset.univ.filter fun s : Fin K ↦ s ≤ r) = r.val + 1 := by
  have heq : (Finset.univ.filter fun s : Fin K ↦ s ≤ r) =
      Finset.univ.filter fun s : Fin K ↦ s.val < r.val + 1 := by
    ext s; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega
  rw [heq]; exact card_filter_val_lt r.isLt

private lemma sum_gapMult_mul_rank_le_card_two_sub_one (B : Finset ℝ) :
    ∑ r : Fin #(distinctGaps B), gapMult B r * (r.val + 1) ≤ #((2 : ℕ) • B - B) := by
  let b := B.orderEmbOfFin rfl
  let d := (distinctGaps B).orderEmbOfFin rfl
  let Dom : Finset ((_ : Fin #(distinctGaps B)) × (Fin (#B - 1) × Fin #(distinctGaps B))) :=
    Finset.univ.sigma fun r ↦ gapIndices B r ×ˢ (Finset.univ.filter fun s ↦ s ≤ r)
  have hDom_card : #Dom = ∑ r : Fin #(distinctGaps B), gapMult B r * (r.val + 1) := by
    simp only [Dom, card_sigma, card_product, card_filter_le_fin, gapMult]
  rw [← hDom_card]
  refine card_le_card_of_injOn (fun x ↦ b ⟨x.2.1.val, by omega⟩ + d x.2.2) (fun x _ ↦ ?_)
    fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
  · dsimp only
    rcases mem_image.mp (orderEmbOfFin_mem (distinctGaps B) rfl x.2.2) with ⟨j, _, hj⟩
    have hval : b ⟨x.2.1.val, by omega⟩ + d x.2.2 =
        (b ⟨x.2.1.val, by omega⟩ + b ⟨j.val + 1, by omega⟩) - b ⟨j.val, by omega⟩ := by
      dsimp [d]; rw [← hj]; dsimp [gapFun, b]; ring
    rw [mem_coe, hval, two_nsmul]
    exact sub_mem_sub (add_mem_add (orderEmbOfFin_mem B rfl _) (orderEmbOfFin_mem B rfl _))
      (orderEmbOfFin_mem B rfl _)
  · rw [mem_coe] at hx₁ hx₂
    simp only [Dom, mem_sigma, mem_univ, true_and, mem_product, mem_filter] at hx₁ hx₂
    have hgap₁ : gapFun B x₁.2.1 = d x₁.1 := (mem_filter.mp hx₁.1).2
    have hgap₂ : gapFun B x₂.2.1 = d x₂.1 := (mem_filter.mp hx₂.1).2
    have hd_pos₁ : 0 < d x₁.2.2 := distinctGap_pos B x₁.2.2
    have hd_pos₂ : 0 < d x₂.2.2 := distinctGap_pos B x₂.2.2
    have hd_le₁ : d x₁.2.2 ≤ b ⟨x₁.2.1.val + 1, by omega⟩ - b ⟨x₁.2.1.val, by omega⟩ := by
      have hm := d.monotone hx₁.2; dsimp [gapFun, b, d] at hgap₁ hm ⊢; linarith
    have hd_le₂ : d x₂.2.2 ≤ b ⟨x₂.2.1.val + 1, by omega⟩ - b ⟨x₂.2.1.val, by omega⟩ := by
      have hm := d.monotone hx₂.2; dsimp [gapFun, b, d] at hgap₂ hm ⊢; linarith
    have hi_eq : x₁.2.1 = x₂.2.1 := by
      rcases lt_trichotomy x₁.2.1 x₂.2.1 with hlt | heqi | hgt
      · exfalso
        have hidx : x₁.2.1.val + 1 ≤ x₂.2.1.val := by have := Fin.lt_def.mp hlt; omega
        have hstep : b ⟨x₁.2.1.val + 1, by omega⟩ ≤ b ⟨x₂.2.1.val, by omega⟩ :=
          b.monotone (Fin.mk_le_mk.mpr hidx)
        dsimp only at heq; linarith
      · exact heqi
      · exfalso
        have hidx : x₂.2.1.val + 1 ≤ x₁.2.1.val := by have := Fin.lt_def.mp hgt; omega
        have hstep : b ⟨x₂.2.1.val + 1, by omega⟩ ≤ b ⟨x₁.2.1.val, by omega⟩ :=
          b.monotone (Fin.mk_le_mk.mpr hidx)
        dsimp only at heq; linarith
    have hr_eq : x₁.1 = x₂.1 :=
      d.injective (hgap₁.symm.trans ((congrArg (gapFun B) hi_eq).trans hgap₂))
    dsimp only at heq
    have hb_eq : b ⟨x₁.2.1.val, by omega⟩ = b ⟨x₂.2.1.val, by omega⟩ := by simp [hi_eq]
    have hs_eq : x₁.2.2 = x₂.2.2 := d.injective (by linarith)
    rcases x₁ with ⟨r₁, i₁, s₁⟩; rcases x₂ with ⟨r₂, i₂, s₂⟩
    dsimp at hr_eq hi_eq hs_eq; subst hr_eq hi_eq hs_eq; rfl

private lemma sq_le_two_mul_sum_rank {K : ℕ} (S : Finset (Fin K)) :
    (#S : ℝ) ^ 2 ≤ 2 * ∑ r ∈ S, (r.val + 1 : ℝ) := by
  let eS := S.orderEmbOfFin rfl
  have hsum_eq : ∑ r ∈ S, (r.val + 1 : ℝ) = ∑ j : Fin #S, ((eS j).val + 1 : ℝ) := by
    conv_lhs => rw [← map_orderEmbOfFin_univ S rfl, sum_map]
    rfl
  rw [hsum_eq]
  have hid_nat : ∀ (m : ℕ) (hm : m < #S), m ≤ (eS ⟨m, hm⟩).val := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.lt_of_succ_lt hm)
      have hlt_fin : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin #S) < ⟨m + 1, hm⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
      have h2 := Fin.lt_def.mp (eS.strictMono hlt_fin)
      omega
  have hstep1 : ∑ j : Fin #S, (j.val + 1 : ℝ) ≤ ∑ j : Fin #S, ((eS j).val + 1 : ℝ) :=
    sum_le_sum fun j _ ↦ by exact_mod_cast Nat.add_le_add_right (hid_nat j.val j.isLt) 1
  have hstep2 : (#S : ℝ) ^ 2 ≤ 2 * ∑ j : Fin #S, (j.val + 1 : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range fun m ↦ (m + 1 : ℝ)]
    generalize #S = L
    induction L with
    | zero => simp
    | succ L ih => rw [sum_range_succ]; push_cast; nlinarith
  linarith

private lemma mul_sq_div_two_le_card_two_sub_one (B : Finset ℝ)
    {S : Finset (Fin #(distinctGaps B))} {μ : ℝ} (hμ : 0 ≤ μ)
    (hge : ∀ r ∈ S, μ ≤ (gapMult B r : ℝ)) :
    μ * (#S : ℝ) ^ 2 / 2 ≤ (#((2 : ℕ) • B - B) : ℝ) := by
  have h1 : μ * ∑ r ∈ S, (r.val + 1 : ℝ) ≤ ∑ r ∈ S, (gapMult B r : ℝ) * (r.val + 1 : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (hge r hr) (by positivity)
  have h2 : ∑ r ∈ S, (gapMult B r : ℝ) * (r.val + 1 : ℝ) ≤
      ∑ r : Fin #(distinctGaps B), (gapMult B r : ℝ) * (r.val + 1 : ℝ) :=
    sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  have h3 : (∑ r : Fin #(distinctGaps B), (gapMult B r : ℝ) * (r.val + 1 : ℝ)) ≤
      (#((2 : ℕ) • B - B) : ℝ) := by
    exact_mod_cast sum_gapMult_mul_rank_le_card_two_sub_one B
  linarith [mul_le_mul_of_nonneg_left (sq_le_two_mul_sum_rank S) hμ]

private lemma open_consecutive_intervals_disjoint {T : ℕ} {y : Fin T → ℝ} (hy : StrictMono y)
    {i₁ i₂ : Fin (T - 1)} {z : ℝ}
    (hz₁ : y ⟨i₁.val, by omega⟩ < z ∧ z < y ⟨i₁.val + 1, by omega⟩)
    (hz₂ : y ⟨i₂.val, by omega⟩ < z ∧ z < y ⟨i₂.val + 1, by omega⟩) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
  · exfalso
    have hidx : i₁.val + 1 ≤ i₂.val := by have := Fin.lt_def.mp hlt; omega
    have hle : y ⟨i₁.val + 1, by omega⟩ ≤ y ⟨i₂.val, by omega⟩ :=
      hy.monotone (Fin.mk_le_mk.mpr hidx)
    linarith
  · exact heq
  · exfalso
    have hidx : i₂.val + 1 ≤ i₁.val := by have := Fin.lt_def.mp hgt; omega
    have hle : y ⟨i₂.val + 1, by omega⟩ ≤ y ⟨i₁.val, by omega⟩ :=
      hy.monotone (Fin.mk_le_mk.mpr hidx)
    linarith

private lemma not_mem_open_consecutive_interval {T : ℕ} {y : Fin T → ℝ} (hy : StrictMono y)
    (j : Fin T) (i : Fin (T - 1)) :
    ¬ (y ⟨i.val, by omega⟩ < y j ∧ y j < y ⟨i.val + 1, by omega⟩) := by
  rintro ⟨h1, h2⟩
  have hj1 := Fin.lt_def.mp (hy.lt_iff_lt.mp h1)
  have hj2 := Fin.lt_def.mp (hy.lt_iff_lt.mp h2)
  dsimp only at hj1 hj2; omega

private lemma add_two_mul_card_lt_eq_sq (m : ℕ) :
    m + 2 * #(((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ).filter fun pq ↦ pq.1 < pq.2) =
      m ^ 2 := by
  set U : Finset (Fin m × Fin m) := Finset.univ ×ˢ Finset.univ
  have hU_card : #U = m ^ 2 := by simp [U, sq]
  set Diag := U.filter fun pq ↦ pq.1 = pq.2
  set Lt := U.filter fun pq ↦ pq.1 < pq.2
  set Gt := U.filter fun pq ↦ pq.2 < pq.1
  have hDiag : #Diag = m := by
    have hb : #Diag = #(Finset.univ : Finset (Fin m)) :=
      card_bij (fun pq _ ↦ pq.1) (fun _ _ ↦ mem_univ _)
        (fun _ hp₁ _ hp₂ h ↦ Prod.ext h
          (((mem_filter.mp hp₁).2).symm.trans (h.trans (mem_filter.mp hp₂).2)))
        fun a _ ↦ ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ a, mem_univ a⟩, rfl⟩, rfl⟩
    rwa [card_fin] at hb
  have hGt : #Gt = #Lt :=
    card_bij (fun pq _ ↦ (pq.2, pq.1))
      (fun pq hpq ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        (mem_filter.mp hpq).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      fun pq hpq ↦ ⟨(pq.2, pq.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        (mem_filter.mp hpq).2⟩, Prod.eta pq⟩
  have hpart1 : Disjoint Diag (Lt ∪ Gt) := disjoint_left.mpr fun _ hd hlg ↦
    (mem_union.mp hlg).elim (fun hl ↦ (mem_filter.mp hl).2.ne (mem_filter.mp hd).2)
      fun hg ↦ (mem_filter.mp hg).2.ne (mem_filter.mp hd).2.symm
  have hpart2 : Disjoint Lt Gt :=
    disjoint_left.mpr fun _ hl hg ↦ lt_asymm (mem_filter.mp hl).2 (mem_filter.mp hg).2
  have hunion : Diag ∪ (Lt ∪ Gt) = U := by
    ext pq
    simp only [mem_union, Diag, Lt, Gt, mem_filter, U, mem_product, mem_univ, and_self, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (lt_trichotomy pq.1 pq.2).elim (Or.inr ∘ Or.inl)
      fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)⟩
  have htot : #U = #Diag + (#Lt + #Gt) := by
    rw [← hunion, card_union_of_disjoint hpart1, card_union_of_disjoint hpart2]
  rw [hU_card, hDiag, hGt] at htot
  change m + 2 * #Lt = m ^ 2; omega

end GapInfrastructure

section StageOne

private lemma sum_cube_le_sixteen_mul {K : ℕ} (m : Fin K → ℕ)
    {X Y : ℝ} (hU_pos : 0 < ∑ r : Fin K, (m r : ℝ) * (r.val + 1 : ℝ))
    (hV_pos : 0 < ∑ r : Fin K, (m r : ℝ) ^ 2)
    (hU_le : (∑ r : Fin K, (m r : ℝ) * (r.val + 1 : ℝ)) ≤ X)
    (hV_le : (∑ r : Fin K, (m r : ℝ) ^ 2) ≤ 2 * Y) :
    (∑ r : Fin K, (m r : ℝ)) ^ 3 ≤ 16 * X * Y := by
  set U : ℝ := ∑ r : Fin K, (m r : ℝ) * (r.val + 1 : ℝ)
  set V : ℝ := ∑ r : Fin K, (m r : ℝ) ^ 2
  have hUV_nonneg : 0 ≤ U ^ 2 / V := div_nonneg (sq_nonneg U) hV_pos.le
  set θ : ℝ := (U ^ 2 / V) ^ ((1 : ℝ) / 3)
  have hθ_nonneg : 0 ≤ θ := Real.rpow_nonneg hUV_nonneg _
  have hθV : θ ^ 3 * V = U ^ 2 := by
    have hθ_cube : θ ^ 3 = U ^ 2 / V := by
      dsimp [θ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hUV_nonneg]; norm_num
    rw [hθ_cube, div_mul_cancel₀ _ hV_pos.ne']
  set S_lo : Finset (Fin K) := Finset.univ.filter fun r : Fin K ↦ (r.val + 1 : ℝ) ≤ θ
  set S_hi : Finset (Fin K) := Finset.univ.filter fun r : Fin K ↦ ¬ ((r.val + 1 : ℝ) ≤ θ)
  set A_lo : ℝ := ∑ r ∈ S_lo, (m r : ℝ)
  set A_hi : ℝ := ∑ r ∈ S_hi, (m r : ℝ)
  have hA_lo_nn : 0 ≤ A_lo := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hA_hi_nn : 0 ≤ A_hi := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hpart := sum_filter_add_sum_filter_not Finset.univ (fun r : Fin K ↦ (r.val + 1 : ℝ) ≤ θ)
    fun r ↦ (m r : ℝ)
  have hS_lo_card : (#S_lo : ℝ) ≤ θ := by
    have hle_floor : #S_lo ≤ ⌊θ⌋₊ := by
      rw [← card_range ⌊θ⌋₊]
      refine card_le_card_of_injOn Fin.val (fun r hr ↦ ?_) fun _ _ _ _ h ↦ Fin.ext h
      have hr' : ((r.val + 1 : ℕ) : ℝ) ≤ θ := by exact_mod_cast (mem_filter.mp hr).2
      exact mem_range.mpr (by have := (Nat.le_floor_iff hθ_nonneg).mpr hr'; omega)
    exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hθ_nonneg)
  have hlo_sq : A_lo ^ 2 ≤ θ * V := by
    have hcs := sum_mul_sq_le_sq_mul_sq S_lo (fun r ↦ (m r : ℝ)) fun _ ↦ (1 : ℝ)
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hcs
    rw [mul_comm θ V]
    exact hcs.trans (mul_le_mul (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) hS_lo_card
      (Nat.cast_nonneg _) hV_pos.le)
  have hlo_cube : A_lo ^ 3 ≤ U * V := by
    have h6 : (A_lo ^ 3) ^ 2 ≤ (U * V) ^ 2 := by
      calc (A_lo ^ 3) ^ 2 = (A_lo ^ 2) ^ 3 := by ring
        _ ≤ (θ * V) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hlo_sq 3
        _ = (θ ^ 3 * V) * V ^ 2 := by ring
        _ = (U * V) ^ 2 := by rw [hθV]; ring
    nlinarith [mul_nonneg hU_pos.le hV_pos.le, pow_nonneg hA_lo_nn 3]
  have hhi_prod : θ * A_hi ≤ U := by
    calc θ * A_hi = ∑ r ∈ S_hi, θ * (m r : ℝ) := mul_sum _ _ _
      _ ≤ ∑ r ∈ S_hi, (m r : ℝ) * (r.val + 1 : ℝ) := sum_le_sum fun r hr ↦ by
          have hgt := not_le.mp (mem_filter.mp hr).2
          nlinarith [Nat.cast_nonneg (α := ℝ) (m r)]
      _ ≤ U := sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  have hhi_cube : A_hi ^ 3 ≤ U * V := by
    have h3 := pow_le_pow_left₀ (mul_nonneg hθ_nonneg hA_hi_nn) hhi_prod 3
    have hmulV : U ^ 2 * A_hi ^ 3 ≤ U ^ 2 * (U * V) := by
      calc U ^ 2 * A_hi ^ 3 = (θ * A_hi) ^ 3 * V := by rw [← hθV]; ring
        _ ≤ U ^ 3 * V := mul_le_mul_of_nonneg_right h3 hV_pos.le
        _ = U ^ 2 * (U * V) := by ring
    exact le_of_mul_le_mul_left hmulV (sq_pos_of_pos hU_pos)
  have hcomb : (A_lo + A_hi) ^ 3 ≤ 4 * (A_lo ^ 3 + A_hi ^ 3) := by
    nlinarith [show 0 ≤ 3 * (A_lo + A_hi) * (A_lo - A_hi) ^ 2 by positivity]
  rw [← hpart]
  have hUV_bound : U * V ≤ 2 * X * Y := by nlinarith [hU_pos.le.trans hU_le]
  linarith

private lemma sum_gapMult_sq_le_two_mul_card_inSpanOf {J : Set ℝ} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g J) (hg_conv : StrictConvexOn ℝ J g)
    {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ J) (hT2 : 2 ≤ #B) :
    ∑ r : Fin #(distinctGaps B), gapMult B r ^ 2 ≤
      2 * #(((2 : ℕ) • B.image g - B.image g).inSpanOf (B.image g)) := by
  let b := B.orderEmbOfFin rfl
  have hbJ : ∀ j : Fin #B, b j ∈ J := fun j ↦ hB (orderEmbOfFin_mem B rfl j)
  have hy_mono : StrictMono (fun j : Fin #B ↦ g (b j)) :=
    fun j₁ j₂ h ↦ hg_mono (hbJ j₁) (hbJ j₂) (b.strictMono h)
  set G := B.image g
  have hG_card : #G = #B := card_image_of_injOn (hg_mono.injOn.mono hB)
  have hG_sub : G ⊆ ((2 : ℕ) • G - G).inSpanOf G := by
    simpa [one_nsmul] using subset_nsmul_sub_pred_inSpanOf (S := G) (p := 2) (by omega)
  let Dom₂ : Finset ((r : Fin #(distinctGaps B)) × (Fin (gapMult B r) × Fin (gapMult B r))) :=
    Finset.univ.sigma fun r ↦
      ((Finset.univ : Finset (Fin (gapMult B r))) ×ˢ Finset.univ).filter fun pq ↦ pq.1 < pq.2
  let ψ : ((r : Fin #(distinctGaps B)) × (Fin (gapMult B r) × Fin (gapMult B r))) → ℝ :=
    fun ⟨r, pq⟩ ↦ g (b ⟨(gapElemIdx B r pq.2).val, by omega⟩) +
      (g (b ⟨(gapElemIdx B r pq.1).val + 1, by omega⟩) -
        g (b ⟨(gapElemIdx B r pq.1).val, by omega⟩))
  have hψ_open : ∀ x ∈ Dom₂,
      g (b ⟨(gapElemIdx B x.1 x.2.2).val, by omega⟩) < ψ x ∧
        ψ x < g (b ⟨(gapElemIdx B x.1 x.2.2).val + 1, by omega⟩) := by
    intro ⟨r, p, q⟩ hx
    simp only [Dom₂, mem_sigma, mem_univ, true_and, mem_filter, mem_product] at hx
    have hp_pos : g (b ⟨(gapElemIdx B r p).val, by omega⟩) <
        g (b ⟨(gapElemIdx B r p).val + 1, by omega⟩) := hy_mono (Fin.mk_lt_mk.mpr (by omega))
    have hconv_lt := strictMono_gapElem_image_sub hg_conv hB r hx
    dsimp [ψ, b] at hconv_lt ⊢
    exact ⟨by linarith, by linarith⟩
  have hψ_mem : ∀ x ∈ Dom₂, ψ x ∈ ((2 : ℕ) • G - G).inSpanOf G := fun x hx ↦ by
    obtain ⟨hlo, hhi⟩ := hψ_open x hx
    refine mem_inSpanOf_iff.mpr ⟨?_,
      ⟨_, mem_image_of_mem g (orderEmbOfFin_mem B rfl _), hlo.le⟩,
      ⟨_, mem_image_of_mem g (orderEmbOfFin_mem B rfl _), hhi.le⟩⟩
    rw [show ψ x = (g (b ⟨(gapElemIdx B x.1 x.2.2).val, by omega⟩) +
        g (b ⟨(gapElemIdx B x.1 x.2.1).val + 1, by omega⟩)) -
        g (b ⟨(gapElemIdx B x.1 x.2.1).val, by omega⟩) by dsimp [ψ]; ring, two_nsmul]
    exact sub_mem_sub (add_mem_add (mem_image_of_mem g (orderEmbOfFin_mem B rfl _))
      (mem_image_of_mem g (orderEmbOfFin_mem B rfl _)))
      (mem_image_of_mem g (orderEmbOfFin_mem B rfl _))
  have hψ_inj : Set.InjOn ψ Dom₂ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have ho₁ := hψ_open x₁ (mem_coe.mp hx₁)
    have ho₂ := hψ_open x₂ (mem_coe.mp hx₂)
    rw [heq] at ho₁
    have hidx_eq := open_consecutive_intervals_disjoint hy_mono ho₁ ho₂
    have hr_eq : x₁.1 = x₂.1 := ((distinctGaps B).orderEmbOfFin rfl).injective
      ((gapElemIdx_gap B x₁.1 x₁.2.2).symm.trans
        ((congrArg (gapFun B) hidx_eq).trans (gapElemIdx_gap B x₂.1 x₂.2.2)))
    rcases x₁ with ⟨r₁, p₁, q₁⟩; rcases x₂ with ⟨r₂, p₂, q₂⟩
    dsimp at hr_eq hidx_eq heq; subst hr_eq
    have hq_eq : q₁ = q₂ := ((gapIndices B r₁).orderEmbOfFin rfl).injective hidx_eq
    subst hq_eq; dsimp [ψ, b] at heq
    have hp_eq : p₁ = p₂ :=
      (strictMono_gapElem_image_sub hg_conv hB r₁).injective (by linarith)
    subst hp_eq; rfl
  have hdisj : Disjoint G (Dom₂.image ψ) := disjoint_left.mpr fun y hyG hyψ ↦ by
    rcases mem_image.mp hyG with ⟨x, hxB, rfl⟩
    rcases mem_image.mp (show x ∈ Finset.univ.image b by rwa [image_orderEmbOfFin_univ]) with
      ⟨j, _, rfl⟩
    rcases mem_image.mp hyψ with ⟨w, hwDom, hw_eq⟩
    have ho := hψ_open w hwDom; rw [hw_eq] at ho
    exact not_mem_open_consecutive_interval hy_mono j (gapElemIdx B w.1 w.2.2) ho
  have hcard_inSpan : #B + #Dom₂ ≤ #(((2 : ℕ) • G - G).inSpanOf G) := by
    calc #B + #Dom₂ = #G + #(Dom₂.image ψ) := by rw [hG_card, card_image_of_injOn hψ_inj]
      _ = #(G ∪ Dom₂.image ψ) := (card_union_of_disjoint hdisj).symm
      _ ≤ #(((2 : ℕ) • G - G).inSpanOf G) :=
          card_le_card (union_subset hG_sub (image_subset_iff.mpr hψ_mem))
  have hDom₂_eq : 2 * #Dom₂ + ∑ r : Fin #(distinctGaps B), gapMult B r =
      ∑ r : Fin #(distinctGaps B), gapMult B r ^ 2 := by
    simp only [Dom₂, card_sigma, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by rw [add_comm]; exact add_two_mul_card_lt_eq_sq (gapMult B r)
  have hsum_m := sum_gapMult_eq B
  omega

private lemma card_two_sub_one_mul_inSpanOf_ge_cube_of_mono_convex {J : Set ℝ} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g J) (hg_conv : StrictConvexOn ℝ J g)
    {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ J) :
    (#B : ℝ) ^ 3 ≤
      128 * (#((2 : ℕ) • B - B) : ℝ) *
        (#(((2 : ℕ) • B.image g - B.image g).inSpanOf (B.image g)) : ℝ) := by
  by_cases h0 : #B = 0
  · rw [h0]; norm_num; positivity
  · by_cases h1 : #B = 1
    · have hne : B.Nonempty := card_pos.mp (by omega)
      have hX : (1 : ℝ) ≤ (#((2 : ℕ) • B - B) : ℝ) := by
        exact_mod_cast card_two_sub_one_pos_of_nonempty hne
      have hsub := subset_nsmul_sub_pred_inSpanOf (S := B.image g) (p := 2) (by omega)
      have hY : (1 : ℝ) ≤ (#(((2 : ℕ) • B.image g - B.image g).inSpanOf (B.image g)) : ℝ) := by
        have hle : #(B.image g) ≤ #(((2 : ℕ) • B.image g - B.image g).inSpanOf (B.image g)) := by
          simpa [one_nsmul] using card_le_card hsub
        exact_mod_cast (hne.image g).card_pos.trans_le hle
      rw [h1]; push_cast; nlinarith
    · have hT2 : 2 ≤ #B := by omega
      have hne_fin : (Finset.univ : Finset (Fin (#B - 1))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
      have hK_pos : 0 < #(distinctGaps B) := (hne_fin.image (gapFun B)).card_pos
      let r0 : Fin #(distinctGaps B) := ⟨0, hK_pos⟩
      have hm0 : (1 : ℝ) ≤ (gapMult B r0 : ℝ) := by exact_mod_cast gapMult_pos B r0
      have hU_pos : 0 < ∑ r : Fin #(distinctGaps B), (gapMult B r : ℝ) * (r.val + 1 : ℝ) :=
        lt_of_lt_of_le (by positivity)
          (single_le_sum (f := fun r : Fin #(distinctGaps B) ↦ (gapMult B r : ℝ) * (r.val + 1 : ℝ))
            (fun _ _ ↦ by positivity) (mem_univ r0))
      have hV_pos : 0 < ∑ r : Fin #(distinctGaps B), (gapMult B r : ℝ) ^ 2 :=
        lt_of_lt_of_le (by positivity)
          (single_le_sum (f := fun r : Fin #(distinctGaps B) ↦ (gapMult B r : ℝ) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (mem_univ r0))
      have hU_le : (∑ r : Fin #(distinctGaps B), (gapMult B r : ℝ) * (r.val + 1 : ℝ)) ≤
          (#((2 : ℕ) • B - B) : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr (sum_gapMult_mul_rank_le_card_two_sub_one B)
        simpa using h
      have hV_le : (∑ r : Fin #(distinctGaps B), (gapMult B r : ℝ) ^ 2) ≤
          2 * (#(((2 : ℕ) • B.image g - B.image g).inSpanOf (B.image g)) : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr
          (sum_gapMult_sq_le_two_mul_card_inSpanOf hg_mono hg_conv hB hT2)
        simpa using h
      have hcs16 := sum_cube_le_sixteen_mul (gapMult B) hU_pos hV_pos hU_le hV_le
      have hsum_r : ∑ r : Fin #(distinctGaps B), (gapMult B r : ℝ) = ((#B - 1 : ℕ) : ℝ) := by
        exact_mod_cast sum_gapMult_eq B
      rw [hsum_r] at hcs16
      have hT_le : (#B : ℝ) ≤ 2 * ((#B - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show #B ≤ 2 * (#B - 1) by omega)
      have hT_cube : (#B : ℝ) ^ 3 ≤ 8 * ((#B - 1 : ℕ) : ℝ) ^ 3 := by
        calc (#B : ℝ) ^ 3 ≤ (2 * ((#B - 1 : ℕ) : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg #B) hT_le 3
          _ = 8 * ((#B - 1 : ℕ) : ℝ) ^ 3 := by ring
      linarith

private lemma card_two_sub_one_mul_inSpanOf_ge_cube_of_convex {J : Set ℝ} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g J ∨ StrictAntiOn g J) (hg_conv : StrictConvexOn ℝ J g)
    {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ J) :
    (#B : ℝ) ^ 3 ≤
      128 * (#((2 : ℕ) • B - B) : ℝ) *
        (#(((2 : ℕ) • B.image g - B.image g).inSpanOf (B.image g)) : ℝ) := by
  rcases hg_mono with hm | ha
  · exact card_two_sub_one_mul_inSpanOf_ge_cube_of_mono_convex hm hg_conv hB
  · have hm_neg : StrictMonoOn (fun x ↦ g (-x)) (-J) :=
      fun _ hx _ hy hxy ↦ ha (Set.mem_neg.mp hy) (Set.mem_neg.mp hx) (neg_lt_neg hxy)
    have hB_neg : (↑(-B) : Set ℝ) ⊆ -J := fun _ hx ↦
      Set.mem_neg.mpr (hB (mem_coe.mpr (neg_mem_iff_finset.mp (mem_coe.mp hx))))
    have h := card_two_sub_one_mul_inSpanOf_ge_cube_of_mono_convex hm_neg
      (strictConvexOn_comp_neg hg_conv) hB_neg
    have hcard2 : #((2 : ℕ) • (-B) - (-B)) = #((2 : ℕ) • B - B) := by
      rw [nsmul_neg_finset, neg_sub_neg_finset, card_neg_finset]
    rwa [card_neg_finset, hcard2, neg_image_comp_neg] at h

/-- **Stage 1 (`s = 1`) higher-convexity squeezing bound with `Finset.inSpanOf`**:
for any `J ⊆ ℝ`, any strictly monotone or strictly antitone and strictly convex or strictly
concave function `g : ℝ → ℝ` on `J`, and any finite set `B ⊆ J`,
`(#B)^3 ≤ 128 * #(2 • B - B) * #(((2 • B.image g - B.image g).inSpanOf (B.image g)))`. -/
theorem card_two_sub_one_mul_inSpanOf_ge_cube {J : Set ℝ} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g J ∨ StrictAntiOn g J)
    (hg_conv : StrictConvexOn ℝ J g ∨ StrictConcaveOn ℝ J g)
    {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ J) :
    (#B : ℝ) ^ 3 ≤
      128 * (#((2 : ℕ) • B - B) : ℝ) *
        (#(((2 : ℕ) • B.image g - B.image g).inSpanOf (B.image g)) : ℝ) := by
  rcases hg_conv with hconv | hconc
  · exact card_two_sub_one_mul_inSpanOf_ge_cube_of_convex hg_mono hconv hB
  · have hg_mono' : StrictMonoOn (fun x ↦ -g x) J ∨ StrictAntiOn (fun x ↦ -g x) J :=
      hg_mono.elim (fun hm ↦ Or.inr fun _ hx _ hy h ↦ neg_lt_neg (hm hx hy h))
        fun ha ↦ Or.inl fun _ hx _ hy h ↦ neg_lt_neg (ha hx hy h)
    have h := card_two_sub_one_mul_inSpanOf_ge_cube_of_convex hg_mono' hconc.neg hB
    rwa [image_neg_fun, nsmul_neg_finset, neg_sub_neg_finset, card_inSpanOf_neg] at h

/-- **Stage 1 (`s = 1`) squeezing bound**: for any strictly monotone or antitone and strictly
convex or concave function `g` on `J ⊆ ℝ` and any finite `B ⊆ J`,
`(#B)^3 ≤ 128 * #(2 • B - B) * #(2 • B.image g - B.image g)`. -/
theorem card_two_sub_one_mul_ge_cube {J : Set ℝ} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g J ∨ StrictAntiOn g J)
    (hg_conv : StrictConvexOn ℝ J g ∨ StrictConcaveOn ℝ J g)
    {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ J) :
    (#B : ℝ) ^ 3 ≤
      128 * (#((2 : ℕ) • B - B) : ℝ) * (#((2 : ℕ) • B.image g - B.image g) : ℝ) := by
  have h1 := card_two_sub_one_mul_inSpanOf_ge_cube hg_mono hg_conv hB
  have h2 : (#(((2 : ℕ) • B.image g - B.image g).inSpanOf (B.image g)) : ℝ) ≤
      (#((2 : ℕ) • B.image g - B.image g) : ℝ) := by exact_mod_cast card_inSpanOf_le _ _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **Bradshaw's `3/2`-exponent maximum bound (`s = 1`)**: there exists an absolute constant
`c > 0` such that `max #(2 • B - B) #(2 • B.image g - B.image g) ≥ c * (#B)^{3/2}` for every
strictly monotone/antitone, strictly convex/concave `g` on `J` and finite `B ⊆ J`. -/
theorem exists_const_max_card_two_sub_one_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ {J : Set ℝ} {g : ℝ → ℝ},
      (StrictMonoOn g J ∨ StrictAntiOn g J) →
      (StrictConvexOn ℝ J g ∨ StrictConcaveOn ℝ J g) →
      ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J →
        c * (#B : ℝ) ^ ((3 : ℝ) / 2) ≤
          (max #((2 : ℕ) • B - B) #((2 : ℕ) • B.image g - B.image g) : ℝ) := by
  refine ⟨1 / 12, by positivity, fun {J g} hg_mono hg_conv {B} hB ↦ ?_⟩
  set M : ℝ := (max #((2 : ℕ) • B - B) #((2 : ℕ) • B.image g - B.image g) : ℝ)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hX : (#((2 : ℕ) • B - B) : ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_left _ _
  have hY : (#((2 : ℕ) • B.image g - B.image g) : ℝ) ≤ M := by
    dsimp [M]; exact_mod_cast le_max_right _ _
  have hcube := card_two_sub_one_mul_ge_cube hg_mono hg_conv hB
  have hXY := mul_le_mul hX hY (Nat.cast_nonneg #((2 : ℕ) • B.image g - B.image g)) hM_nn
  have hrpow_sq : ((#B : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (#B : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((#B : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg #B)]
    norm_num
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg #B) ((3 : ℝ) / 2)]

end StageOne

/-! ### 4. Master Dyadic Gap-Squeezing Step and Stages 2 & 3 (`s = 2, 3`) -/

section MasterDyadicSqueezing

private def SqueezingStepHyp (s p a b c d : ℕ) (C : ℝ) : Prop :=
  ∀ {J : Set ℝ}, IsOpen J → J.OrdConnected →
    ∀ {g : ℝ → ℝ},
      (∀ k < s + 1, DifferentiableOn ℝ (iteratedDeriv k g) J) →
      (∀ k ∈ Finset.Icc 1 (s + 1), ∀ x ∈ J, iteratedDeriv k g x ≠ 0) →
      ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J → B.Nonempty →
        (#B : ℝ) ^ c ≤
          C * (Real.log (2 * (#B : ℝ))) ^ d *
            (#((2 : ℕ) • B - B) : ℝ) ^ b *
            (#((p • B.image g - (p - 1) • B.image g).inSpanOf (B.image g)) : ℝ) ^ a

private def MonoConvexStepOut (s p a b c D' : ℕ) (C' : ℝ) : Prop :=
  ∀ {J : Set ℝ}, IsOpen J → J.OrdConnected →
    ∀ {g : ℝ → ℝ}, StrictMonoOn g J → StrictConvexOn ℝ J g →
      (∀ k < s + 2, DifferentiableOn ℝ (iteratedDeriv k g) J) →
      (∀ k ∈ Finset.Icc 1 (s + 2), ∀ x ∈ J, iteratedDeriv k g x ≠ 0) →
      ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J → B.Nonempty →
        (#B : ℝ) ^ (a + 2 * c) ≤ C' * (Real.log (2 * (#B : ℝ))) ^ D' *
          (#((2 : ℕ) • B - B) : ℝ) ^ (b + c) *
          (#(((2 * p) • B.image g - (2 * p - 1) • B.image g).inSpanOf (B.image g)) : ℝ) ^ a

private lemma pad_and_scale {T_pow K₀ C' D_log W : ℝ} {m n : ℕ}
    (hge : (2 / 3 : ℝ) ≤ D_log) (hmn : m ≤ n) (hK₀ : 0 ≤ K₀) (hW : 0 ≤ W)
    (hC : K₀ * ((3 : ℝ) / 2) ^ (n - m) ≤ C') (hbase : T_pow ≤ K₀ * D_log ^ m * W) :
    T_pow ≤ C' * D_log ^ n * W := by
  have h1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ (n - m) * D_log ^ (n - m) := by
    rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have hpad : D_log ^ m ≤ ((3 : ℝ) / 2) ^ (n - m) * D_log ^ n := by
    calc D_log ^ m = D_log ^ m * 1 := (mul_one _).symm
      _ ≤ D_log ^ m * (((3 : ℝ) / 2) ^ (n - m) * D_log ^ (n - m)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) m)
      _ = ((3 : ℝ) / 2) ^ (n - m) * (D_log ^ m * D_log ^ (n - m)) := by ring
      _ = ((3 : ℝ) / 2) ^ (n - m) * D_log ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
  calc T_pow ≤ K₀ * (((3 : ℝ) / 2) ^ (n - m) * D_log ^ n) * W :=
        hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpad hK₀) hW)
    _ = (K₀ * ((3 : ℝ) / 2) ^ (n - m)) * D_log ^ n * W := by ring
    _ ≤ C' * D_log ^ n * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) n)) hW

private noncomputable def shiftDiffImage (B : Finset ℝ) (g : ℝ → ℝ)
    (r : Fin #(distinctGaps B)) : Finset ℝ :=
  (firstHalfSet B r).image fun x ↦ g (x + (distinctGaps B).orderEmbOfFin rfl r) - g x

private noncomputable def shiftDiffSpanSet (B : Finset ℝ) (g : ℝ → ℝ) (p : ℕ)
    (r : Fin #(distinctGaps B)) : Finset ℝ :=
  (p • shiftDiffImage B g r - (p - 1) • shiftDiffImage B g r).inSpanOf (shiftDiffImage B g r)

private lemma shiftDiffSpanSet_eq (B : Finset ℝ) (g : ℝ → ℝ) (p : ℕ)
    (r : Fin #(distinctGaps B)) :
    (p • (firstHalfSet B r).image (fun x ↦ g (x + (distinctGaps B).orderEmbOfFin rfl r) - g x) -
      (p - 1) • (firstHalfSet B r).image
        (fun x ↦ g (x + (distinctGaps B).orderEmbOfFin rfl r) - g x)).inSpanOf
      ((firstHalfSet B r).image
        (fun x ↦ g (x + (distinctGaps B).orderEmbOfFin rfl r) - g x)) =
      shiftDiffSpanSet B g p r :=
  rfl

private lemma card_squeezed_second_half_ge {J : Set ℝ} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g J) (hg_conv : StrictConvexOn ℝ J g)
    {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ J) {p : ℕ} (hp : 1 ≤ p)
    {S : Finset (Fin #(distinctGaps B))} {τ : ℝ} (hτ4 : 4 ≤ τ)
    (hS_lo : ∀ r ∈ S, τ ≤ (gapMult B r : ℝ))
    {r₀ : Fin #(distinctGaps B)} (hr₀_min : ∀ r ∈ S, #(shiftDiffSpanSet B g p r₀) ≤
      #(shiftDiffSpanSet B g p r)) :
    (τ / 4) * (#S : ℝ) * (#(shiftDiffSpanSet B g p r₀) : ℝ) ≤
      (#(((2 * p) • B.image g - (2 * p - 1) • B.image g).inSpanOf (B.image g)) : ℝ) := by
  let b := B.orderEmbOfFin rfl
  have hbJ : ∀ j : Fin #B, b j ∈ J := fun j ↦ hB (orderEmbOfFin_mem B rfl j)
  have hy_mono : StrictMono (fun j : Fin #B ↦ g (b j)) :=
    fun j₁ j₂ h ↦ hg_mono (hbJ j₁) (hbJ j₂) (b.strictMono h)
  let Q_set : ∀ r : Fin #(distinctGaps B), Finset (Fin (gapMult B r)) :=
    fun r ↦ Finset.univ.filter fun q ↦ gapMult B r / 2 ≤ q.val
  let DomS : Finset ((r : Fin #(distinctGaps B)) × (Fin (gapMult B r) × ℝ)) :=
    S.sigma fun r ↦ Q_set r ×ˢ shiftDiffSpanSet B g p r
  let Φ : ((r : Fin #(distinctGaps B)) × (Fin (gapMult B r) × ℝ)) → ℝ :=
    fun ⟨r, qw⟩ ↦ g (b ⟨(gapElemIdx B r qw.1).val, by omega⟩) + qw.2
  have hΦ_open : ∀ z ∈ DomS,
      g (b ⟨(gapElemIdx B z.1 z.2.1).val, by omega⟩) < Φ z ∧
        Φ z < g (b ⟨(gapElemIdx B z.1 z.2.1).val + 1, by omega⟩) := by
    intro ⟨r, q, w⟩ hz
    simp only [DomS, mem_sigma, mem_product, Q_set, mem_filter, mem_univ, true_and] at hz
    rcases hz with ⟨_, hhq, hwW⟩
    rcases mem_inSpanOf_iff.mp hwW with ⟨_, ⟨l, hlY, hlw⟩, ⟨u_val, huY, hwu⟩⟩
    rcases mem_image.mp hlY with ⟨x_l, hxlB, rfl⟩
    rcases mem_image.mp hxlB with ⟨u_l, _, rfl⟩
    rcases mem_image.mp huY with ⟨x_u, hxuB, rfl⟩
    rcases mem_image.mp hxuB with ⟨u_u, huu_filt, rfl⟩
    have hl_pos : 0 < g (B.orderEmbOfFin rfl ⟨(gapElemIdx B r u_l).val, by omega⟩ +
        (distinctGaps B).orderEmbOfFin rfl r) -
        g (B.orderEmbOfFin rfl ⟨(gapElemIdx B r u_l).val, by omega⟩) := by
      rw [← gapElemIdx_step_eq B r u_l]
      exact sub_pos.mpr (hy_mono (Fin.mk_lt_mk.mpr (by omega)))
    have hu_lt_q : u_u < q := Fin.mk_lt_mk.mpr (lt_of_lt_of_le (mem_filter.mp huu_filt).2 hhq)
    have hu_lt_gq := strictMono_gapElem_image_sub hg_conv hB r hu_lt_q
    dsimp only at hu_lt_gq
    rw [gapElemIdx_step_eq B r u_u] at hu_lt_gq
    dsimp [Φ, b] at hl_pos hu_lt_gq ⊢
    exact ⟨by linarith, by linarith⟩
  have hΦ_mem : ∀ z ∈ DomS,
      Φ z ∈ ((2 * p) • B.image g - (2 * p - 1) • B.image g).inSpanOf (B.image g) := by
    intro ⟨r, q, w⟩ hz
    obtain ⟨hlo, hhi⟩ := hΦ_open ⟨r, q, w⟩ hz
    simp only [DomS, mem_sigma, mem_product] at hz
    have hY_sub : shiftDiffImage B g r ⊆ B.image g - B.image g := fun y hy ↦ by
      rcases mem_image.mp hy with ⟨x, hxB₁, rfl⟩
      rcases mem_image.mp hxB₁ with ⟨u, _, rfl⟩
      rw [← gapElemIdx_step_eq B r u]
      exact sub_mem_sub (mem_image_of_mem g (orderEmbOfFin_mem B rfl _))
        (mem_image_of_mem g (orderEmbOfFin_mem B rfl _))
    refine mem_inSpanOf_iff.mpr ⟨add_mem_two_mul_nsmul_sub hY_sub hp
      (mem_image_of_mem g (orderEmbOfFin_mem B rfl _)) (mem_inSpanOf_iff.mp hz.2.2).1,
      ⟨_, mem_image_of_mem g (orderEmbOfFin_mem B rfl _), hlo.le⟩,
      ⟨_, mem_image_of_mem g (orderEmbOfFin_mem B rfl _), hhi.le⟩⟩
  have hΦ_inj : Set.InjOn Φ DomS := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have ho₁ := hΦ_open z₁ (mem_coe.mp hz₁)
    have ho₂ := hΦ_open z₂ (mem_coe.mp hz₂)
    rw [heq] at ho₁
    have hidx_eq := open_consecutive_intervals_disjoint hy_mono ho₁ ho₂
    have hr_eq : z₁.1 = z₂.1 := ((distinctGaps B).orderEmbOfFin rfl).injective
      ((gapElemIdx_gap B z₁.1 z₁.2.1).symm.trans
        ((congrArg (gapFun B) hidx_eq).trans (gapElemIdx_gap B z₂.1 z₂.2.1)))
    rcases z₁ with ⟨r₁, q₁, w₁⟩; rcases z₂ with ⟨r₂, q₂, w₂⟩
    dsimp at hr_eq hidx_eq heq; subst hr_eq
    have hq_eq : q₁ = q₂ := ((gapIndices B r₁).orderEmbOfFin rfl).injective hidx_eq
    subst hq_eq; dsimp [Φ] at heq
    have hw_eq : w₁ = w₂ := by linarith
    subst hw_eq; rfl
  have hDomS_le : (#DomS : ℝ) ≤
      (#(((2 * p) • B.image g - (2 * p - 1) • B.image g).inSpanOf (B.image g)) : ℝ) :=
    Nat.cast_le.mpr ((card_image_of_injOn hΦ_inj).symm ▸
      card_le_card (image_subset_iff.mpr hΦ_mem))
  have hQ_ge : ∀ r ∈ S, τ / 4 ≤ (#(Q_set r) : ℝ) := fun r hr ↦ by
    have hpart := card_filter_add_card_filter_not
      (p := fun q : Fin (gapMult B r) ↦ gapMult B r / 2 ≤ q.val) (s := Finset.univ)
    rw [card_fin] at hpart
    have hlt_c : #(Finset.univ.filter fun q : Fin (gapMult B r) ↦ ¬ gapMult B r / 2 ≤ q.val) =
        gapMult B r / 2 := by
      simp only [not_le]
      exact card_filter_val_lt (Nat.div_le_self _ 2)
    have hm_ge4 : 4 ≤ gapMult B r := by
      have : (4 : ℝ) ≤ (gapMult B r : ℝ) := hτ4.trans (hS_lo r hr)
      exact_mod_cast this
    have hQ_nat : gapMult B r - 1 ≤ 2 * #(Q_set r) := by dsimp [Q_set]; omega
    have hQ_r : (gapMult B r : ℝ) - 1 ≤ 2 * (#(Q_set r) : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hQ_nat
      rw [Nat.cast_sub (by omega)] at this; simpa using this
    linarith [hS_lo r hr]
  refine le_trans ?_ hDomS_le
  simp only [DomS, card_sigma, card_product, Nat.cast_sum, Nat.cast_mul]
  calc (τ / 4) * (#S : ℝ) * (#(shiftDiffSpanSet B g p r₀) : ℝ)
      = ∑ _r ∈ S, (τ / 4) * (#(shiftDiffSpanSet B g p r₀) : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ r ∈ S, (#(Q_set r) : ℝ) * (#(shiftDiffSpanSet B g p r) : ℝ) :=
        sum_le_sum fun r hr ↦ mul_le_mul (hQ_ge r hr) (Nat.cast_le.mpr (hr₀_min r hr))
          (Nat.cast_nonneg _) (by positivity)

private lemma master_step_large_shell
    {s p a b c d : ℕ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C)
    (hrec : SqueezingStepHyp s p a b c d C)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected)
    {g : ℝ → ℝ} (hg_mono : StrictMonoOn g J) (hg_conv : StrictConvexOn ℝ J g)
    (hdiff : ∀ k < s + 2, DifferentiableOn ℝ (iteratedDeriv k g) J)
    (hnz : ∀ k ∈ Finset.Icc 1 (s + 2), ∀ x ∈ J, iteratedDeriv k g x ≠ 0)
    {B : Finset ℝ} (hB : (↑B : Set ℝ) ⊆ J)
    {S : Finset (Fin #(distinctGaps B))} (hS_ne : S.Nonempty)
    {τ : ℝ} (hτ4 : 4 ≤ τ) (hS_lo : ∀ r ∈ S, τ ≤ (gapMult B r : ℝ))
    (hτL_T : (#B : ℝ) / (24 * Real.log (2 * (#B : ℝ))) ≤ τ * (#S : ℝ))
    (hD_log_ge : (2 / 3 : ℝ) ≤ Real.log (2 * (#B : ℝ))) :
    (#B : ℝ) ^ (a + 2 * c) ≤
      (C * 4 ^ (a + c) * 2 ^ c * 24 ^ (a + 2 * c)) *
        (Real.log (2 * (#B : ℝ))) ^ (d + a + 2 * c) *
        (#((2 : ℕ) • B - B) : ℝ) ^ (b + c) *
        (#(((2 * p) • B.image g - (2 * p - 1) • B.image g).inSpanOf (B.image g)) : ℝ) ^ a := by
  obtain ⟨r₀, hr₀S, hr₀_min⟩ := exists_min_image S (fun r ↦ #(shiftDiffSpanSet B g p r)) hS_ne
  have hm4 : 4 ≤ gapMult B r₀ := by
    have : (4 : ℝ) ≤ (gapMult B r₀ : ℝ) := hτ4.trans (hS_lo r₀ hr₀S)
    exact_mod_cast this
  have hh_ge : τ / 4 ≤ ((gapMult B r₀ / 2 : ℕ) : ℝ) := by
    have hdiv : gapMult B r₀ - 1 ≤ 2 * (gapMult B r₀ / 2) := by omega
    have hdiv_r : (gapMult B r₀ : ℝ) - 1 ≤ 2 * ((gapMult B r₀ / 2 : ℕ) : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hdiv
      rw [Nat.cast_sub (by omega)] at this; simpa using this
    linarith [hS_lo r₀ hr₀S]
  obtain ⟨hJr_open, hJr_ord, hJr_diff, hJr_nz⟩ :=
    iteratedDeriv_shift_sub_descent hJ_open hJ_ord hdiff hnz (distinctGap_pos B r₀)
  have hB₁_ne : (firstHalfSet B r₀).Nonempty := by rw [← card_pos, card_firstHalfSet]; omega
  have hrec₀ := hrec hJr_open hJr_ord hJr_diff hJr_nz
    (firstHalfSet_subset_shift_domain hB r₀) hB₁_ne
  rw [shiftDiffSpanSet_eq B g p r₀] at hrec₀
  set W₀ : ℝ := (#(shiftDiffSpanSet B g p r₀) : ℝ)
  set D_log : ℝ := Real.log (2 * (#B : ℝ))
  set X : ℝ := (#((2 : ℕ) • B - B) : ℝ)
  set Z : ℝ := (#(((2 * p) • B.image g - (2 * p - 1) • B.image g).inSpanOf (B.image g)) : ℝ)
  have hD_log_pos : 0 < D_log := lt_of_lt_of_le (by positivity) hD_log_ge
  have hW₀_nn : 0 ≤ W₀ := Nat.cast_nonneg _
  have hX_nn : 0 ≤ X := Nat.cast_nonneg _
  have hZ_nn : 0 ≤ Z := Nat.cast_nonneg _
  have hlog_le : Real.log (2 * (#(firstHalfSet B r₀) : ℝ)) ≤ D_log := by
    have hpos1 : 0 < 2 * (#(firstHalfSet B r₀) : ℝ) := by have := hB₁_ne.card_pos; positivity
    have hle1 : (#(firstHalfSet B r₀) : ℝ) ≤ (#B : ℝ) :=
      Nat.cast_le.mpr (card_le_card (firstHalfSet_subset B r₀))
    exact Real.log_le_log hpos1 (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * (#(firstHalfSet B r₀) : ℝ)) := by
    have h1 : (2 : ℝ) ≤ 2 * (#(firstHalfSet B r₀) : ℝ) := by
      have : (1 : ℝ) ≤ (#(firstHalfSet B r₀) : ℝ) := by exact_mod_cast hB₁_ne.card_pos
      linarith
    exact (Real.log_pos one_lt_two).le.trans (Real.log_le_log zero_lt_two h1)
  have hX_sub : (#((2 : ℕ) • firstHalfSet B r₀ - firstHalfSet B r₀) : ℝ) ≤ X :=
    Nat.cast_le.mpr (card_le_card (sub_subset_sub
      (nsmul_mono_finset (firstHalfSet_subset B r₀) 2) (firstHalfSet_subset B r₀)))
  have hind₀ : (τ / 4) ^ c ≤ C * D_log ^ d * X ^ b * W₀ ^ a := by
    have hp_d := pow_le_pow_left₀ hlog_nn hlog_le d
    have hp_b := pow_le_pow_left₀ (Nat.cast_nonneg _) hX_sub b
    have hprod_db := mul_le_mul (mul_le_mul_of_nonneg_left hp_d hC.le) hp_b
      (pow_nonneg (Nat.cast_nonneg _) b) (mul_nonneg hC.le (pow_nonneg hD_log_pos.le d))
    have hc_le : (τ / 4) ^ c ≤ (#(firstHalfSet B r₀) : ℝ) ^ c := by
      rw [card_firstHalfSet]; exact pow_le_pow_left₀ (by positivity) hh_ge c
    exact hc_le.trans (hrec₀.trans (mul_le_mul_of_nonneg_right hprod_db (pow_nonneg hW₀_nn a)))
  have hZ_lo : (τ / 4) * (#S : ℝ) * W₀ ≤ Z :=
    card_squeezed_second_half_ge hg_mono hg_conv hB hp hτ4 hS_lo hr₀_min
  have hZa : (τ / 4) ^ a * (#S : ℝ) ^ a * (τ / 4) ^ c ≤ C * D_log ^ d * X ^ b * Z ^ a := by
    calc (τ / 4) ^ a * (#S : ℝ) ^ a * (τ / 4) ^ c
        ≤ (τ / 4) ^ a * (#S : ℝ) ^ a * (C * D_log ^ d * X ^ b * W₀ ^ a) :=
          mul_le_mul_of_nonneg_left hind₀ (by positivity)
      _ = C * D_log ^ d * X ^ b * ((τ / 4 * (#S : ℝ) * W₀) ^ a) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ C * D_log ^ d * X ^ b * Z ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hZ_lo a)
            (mul_nonneg (mul_nonneg hC.le (pow_nonneg hD_log_pos.le d)) (pow_nonneg hX_nn b))
  have hXc : (τ * (#S : ℝ) ^ 2 / 2) ^ c ≤ X ^ c :=
    pow_le_pow_left₀ (by positivity) (mul_sq_div_two_le_card_two_sub_one B (by linarith) hS_lo) c
  have hcomb_Lτ : (τ * (#S : ℝ)) ^ (a + 2 * c) ≤
      (4 ^ (a + c) * 2 ^ c) * (C * D_log ^ d * X ^ (b + c) * Z ^ a) := by
    have hprod := mul_le_mul hZa hXc (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le (pow_nonneg hD_log_pos.le d))
        (pow_nonneg hX_nn b)) (pow_nonneg hZ_nn a))
    have hlhs : ((τ / 4) ^ a * (#S : ℝ) ^ a * (τ / 4) ^ c) * (τ * (#S : ℝ) ^ 2 / 2) ^ c =
        (τ * (#S : ℝ)) ^ (a + 2 * c) / (4 ^ (a + c) * 2 ^ c) := by
      rw [div_pow, div_pow, div_pow, mul_pow, ← pow_mul, pow_add _ a, pow_add _ a]
      ring
    have hrhs : (C * D_log ^ d * X ^ b * Z ^ a) * X ^ c =
        C * D_log ^ d * X ^ (b + c) * Z ^ a := by rw [pow_add]; ring
    rw [hlhs, hrhs, div_le_iff₀ (by positivity)] at hprod; linarith
  have hT_pow : (#B : ℝ) ^ (a + 2 * c) ≤
      (24 ^ (a + 2 * c) * D_log ^ (a + 2 * c)) * (τ * (#S : ℝ)) ^ (a + 2 * c) := by
    have h1 := pow_le_pow_left₀ (by positivity) hτL_T (a + 2 * c)
    rw [div_pow, mul_pow, div_le_iff₀ (by positivity)] at h1; linarith
  calc (#B : ℝ) ^ (a + 2 * c)
      ≤ (24 ^ (a + 2 * c) * D_log ^ (a + 2 * c)) *
          ((4 ^ (a + c) * 2 ^ c) * (C * D_log ^ d * X ^ (b + c) * Z ^ a)) :=
        hT_pow.trans (mul_le_mul_of_nonneg_left hcomb_Lτ (by positivity))
    _ = (C * 4 ^ (a + c) * 2 ^ c * 24 ^ (a + 2 * c)) *
          D_log ^ (d + a + 2 * c) * X ^ (b + c) * Z ^ a := by
        rw [show d + a + 2 * c = d + (a + 2 * c) by omega, pow_add D_log d]; ring

private lemma master_step_mono_convex
    {s p a b c d : ℕ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C)
    (hrec : SqueezingStepHyp s p a b c d C) :
    ∃ (C' : ℝ) (D' : ℕ), 0 < C' ∧ MonoConvexStepOut s p a b c D' C' := by
  set D' : ℕ := max (2 * (b + c)) (d + a + 2 * c)
  set C_small : ℝ := (2 : ℝ) ^ (a + 2 * c) * ((3 : ℝ) / 2) ^ (D' - 0)
  set C_caseA : ℝ := ((2 : ℝ) * 96 ^ 2) ^ (b + c) * ((3 : ℝ) / 2) ^ (D' - 2 * (b + c))
  set C_caseB : ℝ := C * 4 ^ (a + c) * 2 ^ c * 24 ^ (a + 2 * c) *
    ((3 : ℝ) / 2) ^ (D' - (d + a + 2 * c))
  set C' : ℝ := max C_small (max C_caseA C_caseB)
  refine ⟨C', D', lt_of_lt_of_le (by positivity : 0 < C_small) (le_max_left _ _),
    fun {J} hJ_open hJ_ord {g} hg_mono hg_conv hdiff hnz {B} hB hB_ne ↦ ?_⟩
  have hT_pos : 1 ≤ #B := hB_ne.card_pos
  set D_log : ℝ := Real.log (2 * (#B : ℝ))
  have hD_log_ge : (2 / 3 : ℝ) ≤ D_log := by
    have h2T : (2 : ℝ) ≤ 2 * (#B : ℝ) := by
      have : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hT_pos
      linarith
    exact (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two h2T)
  have hD_log_pos : 0 < D_log := lt_of_lt_of_le (by positivity) hD_log_ge
  set X : ℝ := (#((2 : ℕ) • B - B) : ℝ)
  set Z : ℝ := (#(((2 * p) • B.image g - (2 * p - 1) • B.image g).inSpanOf (B.image g)) : ℝ)
  have hW_nn : 0 ≤ X ^ (b + c) * Z ^ a :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) a)
  have hX_ge1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (card_two_sub_one_pos_of_nonempty hB_ne)
  have hZ_ge_T : (#B : ℝ) ≤ Z := by
    have hsub := subset_nsmul_sub_pred_inSpanOf (S := B.image g) (p := 2 * p) (by omega)
    rw [← card_image_of_injOn (hg_mono.injOn.mono hB)]
    exact Nat.cast_le.mpr (card_le_card hsub)
  have hZ_ge1 : (1 : ℝ) ≤ Z := (Nat.one_le_cast.mpr hT_pos).trans hZ_ge_T
  rw [mul_assoc (C' * D_log ^ D')]
  by_cases hT2 : #B ≤ 2
  · refine pad_and_scale hD_log_ge (Nat.zero_le D') (by positivity) hW_nn (le_max_left _ _) ?_
    have hpowT := pow_le_pow_left₀ (Nat.cast_nonneg #B) (by exact_mod_cast hT2 : (#B : ℝ) ≤ 2)
      (a + 2 * c)
    have hXZ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX_ge1 : 1 ≤ X ^ (b + c))
      (one_le_pow₀ hZ_ge1 : 1 ≤ Z ^ a)
    rw [pow_zero, mul_one]
    calc (#B : ℝ) ^ (a + 2 * c) ≤ (2 : ℝ) ^ (a + 2 * c) * 1 := by linarith
      _ ≤ (2 : ℝ) ^ (a + 2 * c) * (X ^ (b + c) * Z ^ a) :=
          mul_le_mul_of_nonneg_left hXZ (by positivity)
  · have hT3 : 3 ≤ #B := by omega
    have hM_ge2 : (2 : ℝ) ≤ 2 * (#B : ℝ) := by
      have : (3 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hT3
      linarith
    have hdeg_le : ∀ r ∈ (Finset.univ : Finset (Fin #(distinctGaps B))),
        (gapMult B r : ℝ) ≤ 2 * (#B : ℝ) := fun r _ ↦ by
      have h1 : gapMult B r ≤ #B - 1 :=
        sum_gapMult_eq B ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ r)
      have hr_r : (gapMult B r : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [Nat.cast_nonneg (α := ℝ) #B]
    have hN_pos : (0 : ℝ) < ((#B - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < #B - 1 by omega)
    obtain ⟨τ, hS_ne, hτ_ge1, _, hS_reg, _, hτL_ge⟩ :=
      exists_dyadicShell_natCast_sum_ge hM_ge2 hdeg_le hN_pos
        (by exact_mod_cast (sum_gapMult_eq B).ge)
    set S := dyadicShell (Finset.univ : Finset (Fin #(distinctGaps B)))
      (fun r ↦ (gapMult B r : ℝ)) τ
    have hτL_T : (#B : ℝ) / (24 * D_log) ≤ τ * (#S : ℝ) := by
      have hT_le_2N : (#B : ℝ) ≤ 2 * ((#B - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show #B ≤ 2 * (#B - 1) by omega)
      have h1 : (#B : ℝ) / (24 * D_log) ≤ ((#B - 1 : ℕ) : ℝ) / (12 * D_log) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      exact h1.trans hτL_ge
    by_cases hτ4 : τ < 4
    · refine pad_and_scale hD_log_ge (le_max_left (2 * (b + c)) _) (by positivity) hW_nn
        ((le_max_left _ _).trans (le_max_right _ _)) ?_
      have hL_ge : (#B : ℝ) / (96 * D_log) ≤ (#S : ℝ) := by
        have hdiv : (#B : ℝ) / (24 * D_log) ≤ 4 * (#S : ℝ) :=
          hτL_T.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) #S])
        rw [div_le_iff₀ (by positivity)] at hdiv ⊢; linarith
      have hX_quad := mul_sq_div_two_le_card_two_sub_one B (by linarith) fun r hr ↦ (hS_reg r hr).1
      have hT2_le : (#B : ℝ) ^ 2 ≤ ((2 : ℝ) * 96 ^ 2) * D_log ^ 2 * X := by
        have hsqL := pow_le_pow_left₀ (by positivity) hL_ge 2
        have hsqX : ((#B : ℝ) / (96 * D_log)) ^ 2 ≤ 2 * X := by nlinarith [sq_nonneg (#S : ℝ)]
        rw [div_pow, div_le_iff₀ (by positivity)] at hsqX; nlinarith
      have hpow_bc : (#B : ℝ) ^ (2 * (b + c)) ≤
          ((2 : ℝ) * 96 ^ 2) ^ (b + c) * D_log ^ (2 * (b + c)) * X ^ (b + c) := by
        rw [pow_mul (#B : ℝ), pow_mul D_log, ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (sq_nonneg _) hT2_le (b + c)
      have hT1_r : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hT_pos
      have hexp := pow_le_pow_right₀ hT1_r (show 2 * c ≤ 2 * (b + c) by omega)
      calc (#B : ℝ) ^ (a + 2 * c) = (#B : ℝ) ^ (2 * c) * (#B : ℝ) ^ a := by rw [pow_add, mul_comm]
        _ ≤ (#B : ℝ) ^ (2 * (b + c)) * Z ^ a :=
            mul_le_mul hexp (pow_le_pow_left₀ (Nat.cast_nonneg #B) hZ_ge_T a)
              (by positivity) (by positivity)
        _ ≤ (((2 : ℝ) * 96 ^ 2) ^ (b + c) * D_log ^ (2 * (b + c)) * X ^ (b + c)) * Z ^ a :=
            mul_le_mul_of_nonneg_right hpow_bc (pow_nonneg (Nat.cast_nonneg _) a)
        _ = ((2 : ℝ) * 96 ^ 2) ^ (b + c) * D_log ^ (2 * (b + c)) * (X ^ (b + c) * Z ^ a) := by ring
    · refine pad_and_scale hD_log_ge (le_max_right _ (d + a + 2 * c)) (by positivity) hW_nn
        ((le_max_right _ _).trans (le_max_right _ _)) ?_
      have hlarge := master_step_large_shell hp hC hrec hJ_open hJ_ord hg_mono hg_conv
        hdiff hnz hB hS_ne (not_lt.mp hτ4) (fun r hr ↦ (hS_reg r hr).1) hτL_T hD_log_ge
      linarith

private lemma master_step_of_strictConvexOn
    {s p a b c D' : ℕ} {C' : ℝ} (hstep : MonoConvexStepOut s p a b c D' C')
    {J₀ : Set ℝ} (hJ₀_open : IsOpen J₀) (hJ₀_ord : J₀.OrdConnected)
    {g₀ : ℝ → ℝ} (hm₀ : StrictMonoOn g₀ J₀ ∨ StrictAntiOn g₀ J₀) (hc₀ : StrictConvexOn ℝ J₀ g₀)
    (hdiff₀ : ∀ k < s + 2, DifferentiableOn ℝ (iteratedDeriv k g₀) J₀)
    (hnz₀ : ∀ k ∈ Finset.Icc 1 (s + 2), ∀ x ∈ J₀, iteratedDeriv k g₀ x ≠ 0)
    {B₀ : Finset ℝ} (hB₀ : (↑B₀ : Set ℝ) ⊆ J₀) (hB₀_ne : B₀.Nonempty) :
    (#B₀ : ℝ) ^ (a + 2 * c) ≤ C' * (Real.log (2 * (#B₀ : ℝ))) ^ D' *
      (#((2 : ℕ) • B₀ - B₀) : ℝ) ^ (b + c) *
      (#(((2 * p) • B₀.image g₀ - (2 * p - 1) • B₀.image g₀).inSpanOf (B₀.image g₀)) : ℝ) ^ a := by
  rcases hm₀ with hm | ha
  · exact hstep hJ₀_open hJ₀_ord hm hc₀ hdiff₀ hnz₀ hB₀ hB₀_ne
  · have hJ_neg_open : IsOpen (-J₀) := hJ₀_open.preimage continuous_neg
    have hJ_neg_ord : (-J₀).OrdConnected := ⟨fun _ hx _ hy _ hz ↦ Set.mem_neg.mpr
      (hJ₀_ord.out (Set.mem_neg.mp hy) (Set.mem_neg.mp hx) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩)⟩
    have hm_neg : StrictMonoOn (fun x ↦ g₀ (-x)) (-J₀) :=
      fun _ hx _ hy hxy ↦ ha (Set.mem_neg.mp hy) (Set.mem_neg.mp hx) (neg_lt_neg hxy)
    have hdiff_neg : ∀ k < s + 2,
        DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ g₀ (-x))) (-J₀) := fun k hk ↦ by
      rw [show iteratedDeriv k (fun x ↦ g₀ (-x)) =
          fun x ↦ (-1 : ℝ) ^ k * iteratedDeriv k g₀ (-x) by
        ext x; simpa [smul_eq_mul] using iteratedDeriv_comp_neg k g₀ x]
      intro x hx
      have hd_at := (hdiff₀ k hk (-x) (Set.mem_neg.mp hx)).differentiableAt
        (hJ₀_open.mem_nhds (Set.mem_neg.mp hx))
      exact ((hd_at.comp x differentiableAt_id.neg).const_mul ((-1 : ℝ) ^ k)).differentiableWithinAt
    have hnz_neg : ∀ k ∈ Finset.Icc 1 (s + 2), ∀ x ∈ -J₀,
        iteratedDeriv k (fun y ↦ g₀ (-y)) x ≠ 0 := fun k hk x hx ↦ by
      rw [iteratedDeriv_comp_neg, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero k (by norm_num)) (hnz₀ k hk (-x) (Set.mem_neg.mp hx))
    have hB_neg_sub : (↑(-B₀) : Set ℝ) ⊆ -J₀ := fun _ hx ↦
      Set.mem_neg.mpr (hB₀ (mem_coe.mpr (neg_mem_iff_finset.mp (mem_coe.mp hx))))
    have hB_neg_ne : (-B₀).Nonempty :=
      let ⟨x, hx⟩ := hB₀_ne; ⟨-x, neg_mem_iff_finset.mpr (by simpa using hx)⟩
    have hres := hstep hJ_neg_open hJ_neg_ord hm_neg (strictConvexOn_comp_neg hc₀)
      hdiff_neg hnz_neg hB_neg_sub hB_neg_ne
    have hc2 : #((2 : ℕ) • (-B₀) - (-B₀)) = #((2 : ℕ) • B₀ - B₀) := by
      rw [nsmul_neg_finset, neg_sub_neg_finset, card_neg_finset]
    rwa [card_neg_finset, hc2, neg_image_comp_neg] at hres

/-- **Master Dyadic Gap-Squeezing Induction Step**: transforms a Stage `s` (`s ≥ 1`)
higher-convexity squeezing bound with parameters `(p, a, b, c, d)` into a Stage `s + 1` bound
with parameters `(2 * p, a, b + c, a + 2 * c, D')`. -/
theorem exists_const_dyadic_gap_squeezing_step
    {s p a b c d : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C)
    (hrec : ∀ {J : Set ℝ}, IsOpen J → J.OrdConnected →
      ∀ {g : ℝ → ℝ},
        (∀ k < s + 1, DifferentiableOn ℝ (iteratedDeriv k g) J) →
        (∀ k ∈ Finset.Icc 1 (s + 1), ∀ x ∈ J, iteratedDeriv k g x ≠ 0) →
        ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J → B.Nonempty →
          (#B : ℝ) ^ c ≤
            C * (Real.log (2 * (#B : ℝ))) ^ d *
              (#((2 : ℕ) • B - B) : ℝ) ^ b *
              (#((p • B.image g - (p - 1) • B.image g).inSpanOf (B.image g)) : ℝ) ^ a) :
    ∃ (C' : ℝ) (D' : ℕ), 0 < C' ∧
      ∀ {J : Set ℝ}, IsOpen J → J.OrdConnected →
        ∀ {g : ℝ → ℝ},
          (∀ k < s + 2, DifferentiableOn ℝ (iteratedDeriv k g) J) →
          (∀ k ∈ Finset.Icc 1 (s + 2), ∀ x ∈ J, iteratedDeriv k g x ≠ 0) →
          ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J → B.Nonempty →
            (#B : ℝ) ^ (a + 2 * c) ≤
              C' * (Real.log (2 * (#B : ℝ))) ^ D' *
                (#((2 : ℕ) • B - B) : ℝ) ^ (b + c) *
                (#(((2 * p) • B.image g - (2 * p - 1) • B.image g).inSpanOf
                  (B.image g)) : ℝ) ^ a := by
  obtain ⟨C', D', hC', hstep⟩ := master_step_mono_convex hp hC hrec
  refine ⟨C', D', hC', fun {J} hJ_open hJ_ord {g} hdiff hnz {B} hB hB_ne ↦ ?_⟩
  obtain ⟨hmono, hconv⟩ := strictMonoOn_and_strictConvexOn_or_of_iteratedDeriv_ne_zero
    hJ_ord (Nat.le_add_right_of_le hs) hdiff hnz
  rcases hconv with hc | hconc
  · exact master_step_of_strictConvexOn hstep hJ_open hJ_ord hmono hc hdiff hnz hB hB_ne
  · have hmono' : StrictMonoOn (fun x ↦ -g x) J ∨ StrictAntiOn (fun x ↦ -g x) J :=
      hmono.elim (fun hm ↦ Or.inr fun _ hx _ hy h ↦ neg_lt_neg (hm hx hy h))
        fun ha ↦ Or.inl fun _ hx _ hy h ↦ neg_lt_neg (ha hx hy h)
    have hdiff' : ∀ k < s + 2, DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ -g x)) J :=
      fun k hk ↦ by rw [iteratedDeriv_neg_fun]; exact (hdiff k hk).neg
    have hnz' : ∀ k ∈ Finset.Icc 1 (s + 2), ∀ x ∈ J, iteratedDeriv k (fun y ↦ -g y) x ≠ 0 :=
      fun k hk x hx ↦ by rw [iteratedDeriv_neg_fun]; exact neg_ne_zero.mpr (hnz k hk x hx)
    have hres := master_step_of_strictConvexOn hstep hJ_open hJ_ord hmono' hconc.neg
      hdiff' hnz' hB hB_ne
    rwa [image_neg_fun, nsmul_sub_nsmul_neg, card_inSpanOf_neg] at hres

/-- **Stage 2 (`s = 2`) higher-convexity squeezing bound**: if `g` has differentiable, nonvanishing
first, second, and third derivatives on an open order-connected set `J ⊆ ℝ`, then for every finite
nonempty `B ⊆ J`, `(#B)^7 ≤ C₂ * (log(2 * #B))^{D₂} * #(2 • B - B)^4 *`
`#(((4 • B.image g - 3 • B.image g).inSpanOf (B.image g)))`. -/
theorem exists_const_card_two_sub_one_pow_four_mul_four_sub_three_ge :
    ∃ (C₂ : ℝ) (D₂ : ℕ), 0 < C₂ ∧ ∀ {J : Set ℝ}, IsOpen J → J.OrdConnected →
      ∀ {g : ℝ → ℝ}, (∀ k < 3, DifferentiableOn ℝ (iteratedDeriv k g) J) →
        (∀ k ∈ Finset.Icc 1 3, ∀ x ∈ J, iteratedDeriv k g x ≠ 0) →
        ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J → B.Nonempty →
          (#B : ℝ) ^ 7 ≤ C₂ * (Real.log (2 * (#B : ℝ))) ^ D₂ * (#((2 : ℕ) • B - B) : ℝ) ^ 4 *
            (#(((4 : ℕ) • B.image g - (3 : ℕ) • B.image g).inSpanOf (B.image g)) : ℝ) := by
  have hbase : SqueezingStepHyp 1 2 1 1 3 0 128 := fun {_} _ hJ_ord {_} hdiff hnz {_} hB _ ↦ by
    obtain ⟨hm, hc⟩ :=
      strictMonoOn_and_strictConvexOn_or_of_iteratedDeriv_ne_zero hJ_ord le_rfl hdiff hnz
    simpa [one_nsmul] using card_two_sub_one_mul_inSpanOf_ge_cube hm hc hB
  obtain ⟨C₂, D₂, hC₂, hstep⟩ := exists_const_dyadic_gap_squeezing_step
    (s := 1) (p := 2) (a := 1) (b := 1) (c := 3) (d := 0) le_rfl (by omega) (by positivity) hbase
  exact ⟨C₂, D₂, hC₂, fun {J} hJ_open hJ_ord {g} hdiff hnz {B} hB hB_ne ↦ by
    simpa using hstep hJ_open hJ_ord hdiff hnz hB hB_ne⟩

/-- **Stage 3 (`s = 3`) higher-convexity squeezing bound with `Finset.inSpanOf`**: if `g` has
differentiable, nonvanishing derivatives of orders `1, 2, 3, 4` on an open order-connected set
`J ⊆ ℝ`, then for every finite nonempty `B ⊆ J`, `(#B)^{15} ≤ C₃ * (log(2 * #B))^{D₃} *`
`#(2 • B - B)^{11} * #(((8 • B.image g - 7 • B.image g).inSpanOf (B.image g)))`. -/
theorem exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_inSpanOf_ge :
    ∃ (C₃ : ℝ) (D₃ : ℕ), 0 < C₃ ∧ ∀ {J : Set ℝ}, IsOpen J → J.OrdConnected →
      ∀ {g : ℝ → ℝ}, (∀ k < 4, DifferentiableOn ℝ (iteratedDeriv k g) J) →
        (∀ k ∈ Finset.Icc 1 4, ∀ x ∈ J, iteratedDeriv k g x ≠ 0) →
        ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J → B.Nonempty →
          (#B : ℝ) ^ 15 ≤ C₃ * (Real.log (2 * (#B : ℝ))) ^ D₃ * (#((2 : ℕ) • B - B) : ℝ) ^ 11 *
            (#(((8 : ℕ) • B.image g - (7 : ℕ) • B.image g).inSpanOf (B.image g)) : ℝ) := by
  obtain ⟨C₂, D₂, hC₂, hstage2⟩ := exists_const_card_two_sub_one_pow_four_mul_four_sub_three_ge
  have hbase2 : SqueezingStepHyp 2 4 1 4 7 D₂ C₂ :=
    fun {_} hJ_open hJ_ord {_} hdiff hnz {_} hB hB_ne ↦ by
      simpa using hstage2 hJ_open hJ_ord hdiff hnz hB hB_ne
  obtain ⟨C₃, D₃, hC₃, hstep⟩ := exists_const_dyadic_gap_squeezing_step
    (s := 2) (p := 4) (a := 1) (b := 4) (c := 7) (d := D₂) (by omega) (by omega) hC₂ hbase2
  exact ⟨C₃, D₃, hC₃, fun {J} hJ_open hJ_ord {g} hdiff hnz {B} hB hB_ne ↦ by
    simpa using hstep hJ_open hJ_ord hdiff hnz hB hB_ne⟩

/-- **Stage 3 (`s = 3`) higher-convexity squeezing bound**: if `g` has differentiable, nonvanishing
derivatives of orders `1, 2, 3, 4` on an open order-connected set `J ⊆ ℝ`, then for every finite
nonempty `B ⊆ J`,
`(#B)^{15} ≤ C₃ * (log(2 * #B))^{D₃} * #(2 • B - B)^{11} * #(8 • B.image g - 7 • B.image g)`. -/
theorem exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_ge :
    ∃ (C₃ : ℝ) (D₃ : ℕ), 0 < C₃ ∧ ∀ {J : Set ℝ}, IsOpen J → J.OrdConnected →
      ∀ {g : ℝ → ℝ}, (∀ k < 4, DifferentiableOn ℝ (iteratedDeriv k g) J) →
        (∀ k ∈ Finset.Icc 1 4, ∀ x ∈ J, iteratedDeriv k g x ≠ 0) →
        ∀ {B : Finset ℝ}, (↑B : Set ℝ) ⊆ J → B.Nonempty →
          (#B : ℝ) ^ 15 ≤ C₃ * (Real.log (2 * (#B : ℝ))) ^ D₃ * (#((2 : ℕ) • B - B) : ℝ) ^ 11 *
            (#((8 : ℕ) • B.image g - (7 : ℕ) • B.image g) : ℝ) := by
  obtain ⟨C₃, D₃, hC₃, hstage3⟩ :=
    exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_inSpanOf_ge
  refine ⟨C₃, D₃, hC₃, fun {J} hJ_open hJ_ord {g} hdiff hnz {B} hB hB_ne ↦ ?_⟩
  have h1 := hstage3 hJ_open hJ_ord hdiff hnz hB hB_ne
  have h2 : (#(((8 : ℕ) • B.image g - (7 : ℕ) • B.image g).inSpanOf (B.image g)) : ℝ) ≤
      (#((8 : ℕ) • B.image g - (7 : ℕ) • B.image g) : ℝ) := by exact_mod_cast card_inSpanOf_le _ _
  have hge2 : (2 : ℝ) ≤ 2 * (#B : ℝ) := by
    have : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB_ne.card_pos
    linarith
  have hlog_pos : 0 ≤ Real.log (2 * (#B : ℝ)) :=
    (Real.log_pos one_lt_two).le.trans (Real.log_le_log zero_lt_two hge2)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end MasterDyadicSqueezing

/-! ### 5. Concrete Non-Vacuity Witnesses (`g = Real.exp` on `Set.univ`) -/

section NonVacuityWitnesses

/-- Concrete Stage 1 (`s = 1`) specialization to `g = Real.exp` on `Set.univ`. -/
theorem card_two_sub_one_mul_exp_ge_cube (B : Finset ℝ) :
    (#B : ℝ) ^ 3 ≤ 128 * (#((2 : ℕ) • B - B) : ℝ) *
      (#((2 : ℕ) • B.image Real.exp - B.image Real.exp) : ℝ) :=
  card_two_sub_one_mul_ge_cube (Or.inl (Real.exp_strictMono.strictMonoOn Set.univ))
    (Or.inl strictConvexOn_exp) (Set.subset_univ _)

/-- Concrete Stage 3 (`s = 3`) specialization to `g = Real.exp` on `Set.univ`: every iterated
derivative of `Real.exp` equals `Real.exp`, which is globally smooth and strictly positive. -/
theorem exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_exp_ge :
    ∃ (C₃ : ℝ) (D₃ : ℕ), 0 < C₃ ∧ ∀ {B : Finset ℝ}, B.Nonempty →
      (#B : ℝ) ^ 15 ≤ C₃ * (Real.log (2 * (#B : ℝ))) ^ D₃ * (#((2 : ℕ) • B - B) : ℝ) ^ 11 *
        (#((8 : ℕ) • B.image Real.exp - (7 : ℕ) • B.image Real.exp) : ℝ) := by
  obtain ⟨C₃, D₃, hC₃, hstage3⟩ := exists_const_card_two_sub_one_pow_eleven_mul_eight_sub_seven_ge
  refine ⟨C₃, D₃, hC₃, fun {B} hB_ne ↦ hstage3 isOpen_univ Set.ordConnected_univ
    (fun k _ ↦ ?_) (fun k _ x _ ↦ ?_) (Set.subset_univ _) hB_ne⟩
  · rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    exact Real.differentiable_exp.differentiableOn
  · rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]; exact (Real.exp_pos x).ne'

/-- Joint intended-domain non-vacuity witness: for every `n ≥ 1`, `B = (Finset.range n).image (↑)`
on `J = Set.univ` with `g = Real.exp` is a finite subset of cardinality `n` jointly satisfying all
hypotheses of Stages 1, 2, and 3. -/
theorem exists_nonempty_finset_exp_higher_squeezing_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : Finset ℝ, B.Nonempty ∧ #B = n ∧ (↑B : Set ℝ) ⊆ Set.univ ∧
      IsOpen (Set.univ : Set ℝ) ∧ (Set.univ : Set ℝ).OrdConnected ∧
      (∀ k < 4, DifferentiableOn ℝ (iteratedDeriv k Real.exp) Set.univ) ∧
      (∀ k ∈ Finset.Icc 1 4, ∀ x ∈ (Set.univ : Set ℝ), iteratedDeriv k Real.exp x ≠ 0) :=
  ⟨(Finset.range n).image fun m : ℕ ↦ (m : ℝ),
    ⟨0, mem_image.mpr ⟨0, mem_range.mpr (by omega), Nat.cast_zero⟩⟩,
    by rw [card_image_of_injective _ Nat.cast_injective, card_range],
    Set.subset_univ _, isOpen_univ, Set.ordConnected_univ,
    fun k _ ↦ by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
      exact Real.differentiable_exp.differentiableOn,
    fun k _ x _ ↦ by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]; exact (Real.exp_pos x).ne'⟩

end NonVacuityWitnesses

end Finset
