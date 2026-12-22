module

public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi

/-!
# Countable-Offspring Multitype Stochastic Substitution Processes

Extends `PaperLib.Probability.BranchingProcess.MultitypeSubstitution` from finite choice spaces
`κ i` to arbitrary `[∀ i, Countable (κ i)]` choice spaces under first- and second-moment
summability (`countableOffspringMeanMatrix`, `tsum` expectations, PGF/Laplace factorizations,
second central moments, `L^1`/`L^2` propagation, tower laws, variance bound, canonical process
realization, and infinite-support `Fin 2 × ℕ` witnesses).

## References

* Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai, Yu-Liang Wu, *Projected Spread Models*,
  arXiv:2501.01091 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Countable offspring mean matrix -/

section CountableMeanMatrix

/-- Offspring mean matrix `M i j = ∑' k, (p i k).toReal * (offspring i k j : ℝ)` for arbitrary
choice spaces `κ i`. -/
def countableOffspringMeanMatrix {ι : Type*} {κ : ι → Type*} (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) : Matrix ι ι ℝ :=
  fun i j ↦ ∑' k, (p i k).toReal * (offspring i k j : ℝ)

theorem countableOffspringMeanMatrix_def {ι : Type*} {κ : ι → Type*} (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) :
    countableOffspringMeanMatrix p offspring =
      fun i j ↦ ∑' k, (p i k).toReal * (offspring i k j : ℝ) := rfl

@[simp, grind =]
theorem countableOffspringMeanMatrix_apply {ι : Type*} {κ : ι → Type*} (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (i j : ι) :
    countableOffspringMeanMatrix p offspring i j =
      ∑' k, (p i k).toReal * (offspring i k j : ℝ) := rfl

/-- Every entry of `countableOffspringMeanMatrix p offspring` is nonnegative. -/
theorem countableOffspringMeanMatrix_nonneg {ι : Type*} {κ : ι → Type*} (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (i j : ι) :
    0 ≤ countableOffspringMeanMatrix p offspring i j :=
  tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- When every choice space `κ i` is finite, `countableOffspringMeanMatrix` agrees with
`offspringMeanMatrix`. -/
theorem countableOffspringMeanMatrix_eq_offspringMeanMatrix {ι : Type*} {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) :
    countableOffspringMeanMatrix p offspring = offspringMeanMatrix p offspring := by
  ext i j; simp [countableOffspringMeanMatrix_apply, offspringMeanMatrix_apply, tsum_fintype]

end CountableMeanMatrix

/-! ### 2. Countable expectation, moment, and generating-function identities -/

section CountablePMFMoments

private lemma summable_pmf_toReal {α : Type*} (μ : PMF α) :
    Summable fun a : α ↦ (μ a).toReal := ENNReal.summable_toReal μ.tsum_coe_ne_top

private lemma tsum_pmf_toReal {α : Type*} (μ : PMF α) : ∑' a : α, (μ a).toReal = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a)
  rw [μ.tsum_coe, ENNReal.toReal_one] at h; exact h.symm

private lemma tsum_pmf_map_mul_ennreal {α β : Type*} (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' b : β, (μ.map g) b * f b = ∑' a : α, μ a * f (g a) := by
  simp only [PMF.map_apply]; simp_rw [← ENNReal.tsum_mul_right]; rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_; rw [tsum_eq_single (g a) fun b hb ↦ by simp [hb]]; simp

private lemma tsum_addConvPMF_mul_ennreal {M : Type*} [AddCommMonoid M] (μ ν : PMF M)
    (f : M → ℝ≥0∞) :
    ∑' z : M, addConvPMF μ ν z * f z = ∑' x : M, μ x * ∑' y : M, ν y * f (x + y) := by
  simp only [addConvPMF_def, PMF.bind_apply]; simp_rw [← ENNReal.tsum_mul_right]; rw [tsum_comm]
  refine tsum_congr fun x ↦ ?_; simp_rw [mul_assoc, ENNReal.tsum_mul_left]; congr 1
  exact tsum_pmf_map_mul_ennreal ν (fun y ↦ x + y) f

private lemma tsum_pmf_mul_ennreal_eq {α : Type*} (μ : PMF α) {f : α → ℝ} (_hf : ∀ a, 0 ≤ f a) :
    ∑' a : α, μ a * ENNReal.ofReal (f a) = ∑' a : α, ENNReal.ofReal ((μ a).toReal * f a) :=
  tsum_congr fun a ↦ by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top a)]

private lemma summable_pmf_mul_iff_tsum_ne_top {α : Type*} (μ : PMF α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    Summable (fun a ↦ (μ a).toReal * f a) ↔ ∑' a, μ a * ENNReal.ofReal (f a) ≠ ⊤ := by
  rw [tsum_pmf_mul_ennreal_eq μ hf]
  exact ⟨fun h ↦ h.tsum_ofReal_ne_top, fun h ↦ (ENNReal.summable_toReal h).congr fun a ↦
    ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hf a))⟩

private lemma tsum_pmf_mul_eq_toReal_tsum {α : Type*} (μ : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : Summable fun a ↦ (μ a).toReal * f a) :
    ∑' a : α, (μ a).toReal * f a = (∑' a : α, μ a * ENNReal.ofReal (f a)).toReal := by
  rw [tsum_pmf_mul_ennreal_eq μ hf,
    ← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a)) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a))]

private lemma tsum_addConvPMF_mul_add_ennreal {M : Type*} [AddCommMonoid M] (μ ν : PMF M)
    {g : M → ℝ≥0∞} (hg_add : ∀ x y, g (x + y) = g x + g y) :
    ∑' z : M, addConvPMF μ ν z * g z = (∑' x : M, μ x * g x) + (∑' y : M, ν y * g y) := by
  rw [tsum_addConvPMF_mul_ennreal]
  have hinner (x : M) : ∑' y : M, ν y * g (x + y) = g x + ∑' y : M, ν y * g y := by
    simp_rw [hg_add x, left_distrib, tsum_add, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
  simp_rw [hinner, left_distrib, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private lemma tsum_natConvPMF_mul_add_ennreal {M : Type*} [AddCommMonoid M] (m : ℕ) (ν : PMF M)
    {g : M → ℝ≥0∞} (hg0 : g 0 = 0) (hg_add : ∀ x y, g (x + y) = g x + g y) :
    ∑' y : M, natConvPMF m ν y * g y = (m : ℝ≥0∞) * ∑' y : M, ν y * g y := by
  induction m with
  | zero => rw [natConvPMF_zero, tsum_eq_single 0 (fun y hy ↦ by
      simp [PMF.pure_apply_of_ne _ _ hy])]; simp [hg0]
  | succ m ih => rw [natConvPMF_succ, tsum_addConvPMF_mul_add_ennreal _ _ hg_add, ih,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma tsum_fold_addConvPMF_mul_add_ennreal {M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → PMF M) {g : M → ℝ≥0∞} (hg0 : g 0 = 0) (hg_add : ∀ x y, g (x + y) = g x + g y) :
    ∑' y : M, (s.fold addConvPMF (PMF.pure 0) f) y * g y = ∑ i ∈ s, ∑' y : M, f i y * g y := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.fold_empty, Finset.sum_empty, tsum_eq_single 0 (fun y hy ↦ by
      simp [PMF.pure_apply_of_ne _ _ hy])]; simp [hg0]
  | insert a s ha ih => rw [Finset.fold_insert ha, tsum_addConvPMF_mul_add_ennreal _ _ hg_add, ih,
      Finset.sum_insert ha]

private lemma tsum_branchStepPMF_mul_coord_ennreal {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (n : ι → ℕ) (j : ι) :
    ∑' y : ι → ℕ, branchStepPMF p offspring n y * (y j : ℝ≥0∞) =
      ∑ i : ι, (n i : ℝ≥0∞) * ∑' k : κ i, p i k * (offspring i k j : ℝ≥0∞) := by
  let g : (ι → ℕ) → ℝ≥0∞ := fun y ↦ (y j : ℝ≥0∞)
  rw [branchStepPMF_def, tsum_fold_addConvPMF_mul_add_ennreal _ _ (by simp) (fun _ _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_natConvPMF_mul_add_ennreal _ _ (by simp) (fun _ _ ↦ by simp),
    tsum_pmf_map_mul_ennreal]

private lemma pos_sub_neg_eq_self (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total x 0 with h | h <;> simp [h]

private lemma tsum_pmf_map_mul_of_nonneg {α β : Type*} (μ : PMF α) (g : α → β) {f : β → ℝ}
    (hf0 : ∀ b, 0 ≤ f b) (hs : Summable fun a ↦ (μ a).toReal * f (g a)) :
    Summable (fun b ↦ ((μ.map g) b).toReal * f b) ∧
      ∑' b : β, ((μ.map g) b).toReal * f b = ∑' a : α, (μ a).toReal * f (g a) := by
  have hne : ∑' b : β, (μ.map g) b * ENNReal.ofReal (f b) ≠ ⊤ := by
    rw [tsum_pmf_map_mul_ennreal, tsum_pmf_mul_ennreal_eq μ fun a ↦ hf0 (g a)]
    exact hs.tsum_ofReal_ne_top
  have hbs := (summable_pmf_mul_iff_tsum_ne_top (μ.map g) hf0).mpr hne
  refine ⟨hbs, ?_⟩; rw [tsum_pmf_mul_eq_toReal_tsum (μ.map g) hf0 hbs, tsum_pmf_map_mul_ennreal,
    tsum_pmf_mul_eq_toReal_tsum μ (fun a ↦ hf0 (g a)) hs]

/-- Pushforward `tsum` formula for `PMF.map` under absolute summability. -/
theorem tsum_pmf_map_mul_of_summable {α β : Type*} (μ : PMF α) (g : α → β) (f : β → ℝ)
    (hs : Summable fun a ↦ (μ a).toReal * f (g a)) :
    Summable (fun b ↦ ((μ.map g) b).toReal * f b) ∧
      ∑' b : β, ((μ.map g) b).toReal * f b = ∑' a : α, (μ a).toReal * f (g a) := by
  have hs_abs : Summable fun a ↦ (μ a).toReal * |f (g a)| := by
    simpa [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hs.abs
  have hfp_s : Summable fun a ↦ (μ a).toReal * max (f (g a)) 0 := .of_nonneg_of_le
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)) (fun a ↦
      mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) ENNReal.toReal_nonneg)
    hs_abs
  have hfm_s : Summable fun a ↦ (μ a).toReal * max (-f (g a)) 0 := .of_nonneg_of_le
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)) (fun a ↦
      mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) ENNReal.toReal_nonneg)
    hs_abs
  have hp :=
    tsum_pmf_map_mul_of_nonneg μ g (f := fun b ↦ max (f b) 0) (fun _ ↦ le_max_right _ _) hfp_s
  have hm :=
    tsum_pmf_map_mul_of_nonneg μ g (f := fun b ↦ max (-f b) 0) (fun _ ↦ le_max_right _ _) hfm_s
  exact ⟨(hp.1.sub hm.1).congr fun b ↦ by rw [← mul_sub, ← pos_sub_neg_eq_self], by
    calc ∑' b : β, ((μ.map g) b).toReal * f b = ∑' b : β, (((μ.map g) b).toReal * max (f b) 0 -
            ((μ.map g) b).toReal * max (-f b) 0) :=
          tsum_congr fun b ↦ by rw [← mul_sub, ← pos_sub_neg_eq_self]
      _ = (∑' b : β, ((μ.map g) b).toReal * max (f b) 0) -
            ∑' b : β, ((μ.map g) b).toReal * max (-f b) 0 := hp.1.tsum_sub hm.1
      _ = (∑' a : α, (μ a).toReal * max (f (g a)) 0) -
            ∑' a : α, (μ a).toReal * max (-f (g a)) 0 := by rw [hp.2, hm.2]
      _ = ∑' a : α, ((μ a).toReal * max (f (g a)) 0 -
            (μ a).toReal * max (-f (g a)) 0) := (hfp_s.tsum_sub hfm_s).symm
      _ = ∑' a : α, (μ a).toReal * f (g a) :=
          tsum_congr fun a ↦ by rw [← mul_sub, ← pos_sub_neg_eq_self]⟩

/-- Pushforward `tsum` formula for `PMF.map` against any bounded real function. -/
theorem tsum_pmf_map_mul_of_bounded {α β : Type*} (μ : PMF α) (g : α → β) (f : β → ℝ)
    {C : ℝ} (hC : ∀ b, |f b| ≤ C) :
    Summable (fun b ↦ ((μ.map g) b).toReal * f b) ∧
      ∑' b : β, ((μ.map g) b).toReal * f b = ∑' a : α, (μ a).toReal * f (g a) := by
  refine tsum_pmf_map_mul_of_summable μ g f (summable_abs_iff.mp (.of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) (fun a ↦ ?_) ((summable_pmf_toReal μ).mul_right C)))
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hC (g a)) ENNReal.toReal_nonneg

private lemma tsum_addConvPMF_mul_of_nonneg {M : Type*} [AddCommMonoid M] (μ ν : PMF M)
    {f : M → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hy : ∀ x, Summable fun y ↦ (ν y).toReal * f (x + y))
    (hx : Summable fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * f (x + y)) :
    Summable (fun z ↦ (addConvPMF μ ν z).toReal * f z) ∧
      ∑' z : M, (addConvPMF μ ν z).toReal * f z =
        ∑' x : M, (μ x).toReal * ∑' y : M, (ν y).toReal * f (x + y) := by
  have h_eq : ∑' z : M, addConvPMF μ ν z * ENNReal.ofReal (f z) =
      ∑' x : M, μ x * ENNReal.ofReal (∑' y : M, (ν y).toReal * f (x + y)) := by
    rw [tsum_addConvPMF_mul_ennreal]; refine tsum_congr fun x ↦ ?_
    rw [tsum_pmf_mul_ennreal_eq ν fun y ↦ hf0 (x + y), ← ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 (x + y))) (hy x)]
  have hne : ∑' z : M, addConvPMF μ ν z * ENNReal.ofReal (f z) ≠ ⊤ := by
    rw [h_eq, tsum_pmf_mul_ennreal_eq μ
      fun x ↦ tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 (x + y))]
    exact hx.tsum_ofReal_ne_top
  have hz := (summable_pmf_mul_iff_tsum_ne_top (addConvPMF μ ν) hf0).mpr hne
  refine ⟨hz, ?_⟩; rw [tsum_pmf_mul_eq_toReal_tsum (addConvPMF μ ν) hf0 hz, h_eq,
    ← tsum_pmf_mul_eq_toReal_tsum μ
      (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 (x + y))) hx]

/-- Double-`tsum` Fubini formula for `addConvPMF μ ν` under absolute summability. -/
theorem tsum_addConvPMF_mul_of_summable {M : Type*} [AddCommMonoid M] (μ ν : PMF M)
    (f : M → ℝ) (hy : ∀ x, Summable fun y ↦ (ν y).toReal * f (x + y))
    (hx : Summable fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * |f (x + y)|) :
    Summable (fun z ↦ (addConvPMF μ ν z).toReal * f z) ∧
      Summable (fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * f (x + y)) ∧
      ∑' z : M, (addConvPMF μ ν z).toReal * f z =
        ∑' x : M, (μ x).toReal * ∑' y : M, (ν y).toReal * f (x + y) := by
  have hy_abs (x : M) : Summable fun y ↦ (ν y).toReal * |f (x + y)| := by
    simpa [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using (hy x).abs
  have hyp (x : M) : Summable fun y ↦ (ν y).toReal * max (f (x + y)) 0 := .of_nonneg_of_le
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)) (fun y ↦
      mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) ENNReal.toReal_nonneg)
    (hy_abs x)
  have hym (x : M) : Summable fun y ↦ (ν y).toReal * max (-f (x + y)) 0 := .of_nonneg_of_le
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)) (fun y ↦
      mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) ENNReal.toReal_nonneg)
    (hy_abs x)
  have hxp : Summable fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * max (f (x + y)) 0 :=
    .of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ ↦
        mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))) (fun x ↦ mul_le_mul_of_nonneg_left
      ((hyp x).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left
        (max_le (le_abs_self _) (abs_nonneg _)) ENNReal.toReal_nonneg) (hy_abs x))
      ENNReal.toReal_nonneg) hx
  have hxm : Summable fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * max (-f (x + y)) 0 :=
    .of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ ↦
        mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))) (fun x ↦ mul_le_mul_of_nonneg_left
      ((hym x).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left
        (max_le (neg_le_abs _) (abs_nonneg _)) ENNReal.toReal_nonneg) (hy_abs x))
      ENNReal.toReal_nonneg) hx
  have hp := tsum_addConvPMF_mul_of_nonneg μ ν (f := fun z ↦ max (f z) 0)
    (fun _ ↦ le_max_right _ _) hyp hxp
  have hm := tsum_addConvPMF_mul_of_nonneg μ ν (f := fun z ↦ max (-f z) 0)
    (fun _ ↦ le_max_right _ _) hym hxm
  have hsub_y (x : M) : ∑' y, (ν y).toReal * f (x + y) =
      (∑' y, (ν y).toReal * max (f (x + y)) 0) - ∑' y, (ν y).toReal * max (-f (x + y)) 0 := by
    rw [← (hyp x).tsum_sub (hym x)]
    exact tsum_congr fun y ↦ by rw [← mul_sub, ← pos_sub_neg_eq_self]
  refine ⟨(hp.1.sub hm.1).congr fun z ↦ by rw [← mul_sub, ← pos_sub_neg_eq_self],
    (hxp.sub hxm).congr fun x ↦ by rw [← mul_sub, ← hsub_y x], ?_⟩
  calc ∑' z : M, (addConvPMF μ ν z).toReal * f z = ∑' z : M, ((addConvPMF μ ν z).toReal *
          max (f z) 0 - (addConvPMF μ ν z).toReal * max (-f z) 0) :=
        tsum_congr fun z ↦ by rw [← mul_sub, ← pos_sub_neg_eq_self]
    _ = (∑' z : M, (addConvPMF μ ν z).toReal * max (f z) 0) -
          ∑' z : M, (addConvPMF μ ν z).toReal * max (-f z) 0 := hp.1.tsum_sub hm.1
    _ = (∑' x : M, (μ x).toReal * ∑' y, (ν y).toReal * max (f (x + y)) 0) -
          ∑' x : M, (μ x).toReal * ∑' y, (ν y).toReal * max (-f (x + y)) 0 := by rw [hp.2, hm.2]
    _ = ∑' x : M, ((μ x).toReal * ∑' y, (ν y).toReal * max (f (x + y)) 0 -
          (μ x).toReal * ∑' y, (ν y).toReal * max (-f (x + y)) 0) := (hxp.tsum_sub hxm).symm
    _ = ∑' x : M, (μ x).toReal * ∑' y, (ν y).toReal * f (x + y) :=
        tsum_congr fun x ↦ by rw [← mul_sub, ← hsub_y x]

/-- Double-`tsum` Fubini formula for `addConvPMF μ ν` against any bounded real function. -/
theorem tsum_addConvPMF_mul_of_bounded {M : Type*} [AddCommMonoid M] (μ ν : PMF M)
    (f : M → ℝ) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Summable (fun z ↦ (addConvPMF μ ν z).toReal * f z) ∧
      Summable (fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * f (x + y)) ∧
      ∑' z : M, (addConvPMF μ ν z).toReal * f z =
        ∑' x : M, (μ x).toReal * ∑' y : M, (ν y).toReal * f (x + y) := by
  have hy (x : M) : Summable fun y ↦ (ν y).toReal * f (x + y) := by
    refine summable_abs_iff.mp (.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
      ((summable_pmf_toReal ν).mul_right C))
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hC (x + y)) ENNReal.toReal_nonneg
  have hx : Summable fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * |f (x + y)| := by
    refine .of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ ↦
        mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)))
      (fun x ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      ((summable_pmf_toReal μ).mul_right C)
    calc ∑' y, (ν y).toReal * |f (x + y)| ≤ ∑' y, (ν y).toReal * C := ((hy x).abs.congr fun y ↦
            by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]).tsum_le_tsum
            (fun y ↦ mul_le_mul_of_nonneg_left (hC (x + y)) ENNReal.toReal_nonneg)
            ((summable_pmf_toReal ν).mul_right C)
      _ = C := by rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
  exact tsum_addConvPMF_mul_of_summable μ ν f hy hx

/-- Linear additivity of `addConvPMF` expectations for summable additive observables `g`. -/
theorem tsum_addConvPMF_mul_of_add_of_summable {M : Type*} [AddCommMonoid M] (μ ν : PMF M)
    {g : M → ℝ} (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hμ : Summable fun x ↦ (μ x).toReal * g x) (hν : Summable fun y ↦ (ν y).toReal * g y) :
    Summable (fun z ↦ (addConvPMF μ ν z).toReal * g z) ∧
      ∑' z : M, (addConvPMF μ ν z).toReal * g z =
        (∑' x : M, (μ x).toReal * g x) + (∑' y : M, (ν y).toReal * g y) := by
  have hμ_abs : Summable fun x ↦ (μ x).toReal * |g x| := by
    simpa [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hμ.abs
  have hν_abs : Summable fun y ↦ (ν y).toReal * |g y| := by
    simpa [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hν.abs
  have hy (x : M) : Summable fun y ↦ (ν y).toReal * g (x + y) := by
    simp_rw [hg_add x, mul_add]; exact ((summable_pmf_toReal ν).mul_right (g x)).add hν
  have hy_abs (x : M) : Summable fun y ↦ (ν y).toReal * |g (x + y)| := by
    simpa [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using (hy x).abs
  have hx : Summable fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * |g (x + y)| := by
    refine .of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ ↦
        mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))) (fun x ↦ ?_)
      (hμ_abs.add ((summable_pmf_toReal μ).mul_right (∑' y, (ν y).toReal * |g y|)))
    have hle : ∑' y, (ν y).toReal * |g (x + y)| ≤ |g x| + ∑' y, (ν y).toReal * |g y| := by
      calc ∑' y, (ν y).toReal * |g (x + y)| ≤ ∑' y, ((ν y).toReal * |g x| + (ν y).toReal * |g y|) :=
            (hy_abs x).tsum_le_tsum (fun y ↦ by
              calc (ν y).toReal * |g (x + y)| ≤ (ν y).toReal * (|g x| + |g y|) := by
                    rw [hg_add x]
                    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) ENNReal.toReal_nonneg
                _ = (ν y).toReal * |g x| + (ν y).toReal * |g y| := mul_add _ _ _)
              (((summable_pmf_toReal ν).mul_right |g x|).add hν_abs)
        _ = |g x| + ∑' y, (ν y).toReal * |g y| := by rw [((summable_pmf_toReal ν).mul_right
            |g x|).tsum_add hν_abs, tsum_mul_right, tsum_pmf_toReal, one_mul]
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
  have hfub := tsum_addConvPMF_mul_of_summable μ ν g hy hx
  refine ⟨hfub.1, hfub.2.2.trans ?_⟩
  have hinner (x : M) : ∑' y, (ν y).toReal * g (x + y) = g x + ∑' y, (ν y).toReal * g y := by
    simp_rw [hg_add x, mul_add]; rw [((summable_pmf_toReal ν).mul_right (g x)).tsum_add hν,
      tsum_mul_right, tsum_pmf_toReal, one_mul]
  simp_rw [hinner, mul_add]; rw [hμ.tsum_add ((summable_pmf_toReal μ).mul_right
    (∑' y, (ν y).toReal * g y)), tsum_mul_right, tsum_pmf_toReal, one_mul]

/-- Linear scaling of `natConvPMF m ν` expectations for summable additive observables `g`. -/
theorem tsum_natConvPMF_mul_of_add_of_summable {M : Type*} [AddCommMonoid M] (m : ℕ) (ν : PMF M)
    {g : M → ℝ} (hg0 : g 0 = 0) (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hν : Summable fun y ↦ (ν y).toReal * g y) :
    Summable (fun y ↦ (natConvPMF m ν y).toReal * g y) ∧
      ∑' y : M, (natConvPMF m ν y).toReal * g y = (m : ℝ) * ∑' y : M, (ν y).toReal * g y := by
  induction m with
  | zero =>
    have hz : (fun y ↦ (natConvPMF 0 ν y).toReal * g y) = fun _ ↦ 0 := by
      ext y; by_cases hy : y = 0 <;> simp [hy, hg0, natConvPMF_zero]
    exact ⟨hz ▸ summable_zero, by rw [hz, tsum_zero, Nat.cast_zero, zero_mul]⟩
  | succ m ih =>
    have hadd := tsum_addConvPMF_mul_of_add_of_summable (natConvPMF m ν) ν hg_add ih.1 hν
    exact ⟨by simpa [natConvPMF_succ] using hadd.1, by
      rw [natConvPMF_succ, hadd.2, ih.2, Nat.cast_add, Nat.cast_one, add_mul, one_mul]⟩

/-- Truncated indicator expectation bound for `natConvPMF m ν` on nonnegative additive `g`. -/
theorem tsum_natConvPMF_indicator_mul_le {M : Type*} [AddCommMonoid M] (m : ℕ) (ν : PMF M)
    {g : M → ℝ} (hg0 : g 0 = 0) (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hg_nn : ∀ x, 0 ≤ g x) (hν : Summable fun x ↦ (ν x).toReal * g x) (s : Set M) :
    Summable (fun y ↦ (natConvPMF m ν y).toReal * s.indicator g y) ∧
      ∑' y : M, (natConvPMF m ν y).toReal * s.indicator g y ≤
        (m : ℝ) * ∑' x : M, (ν x).toReal * g x := by
  have hfull := tsum_natConvPMF_mul_of_add_of_summable m ν hg0 hg_add hν
  have hind_le (y : M) : s.indicator g y ≤ g y := by by_cases hy : y ∈ s <;> simp [hy, hg_nn y]
  have hsum : Summable (fun y ↦ (natConvPMF m ν y).toReal * s.indicator g y) := .of_nonneg_of_le
    (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun z _ ↦ hg_nn z) y))
    (fun y ↦ mul_le_mul_of_nonneg_left (hind_le y) ENNReal.toReal_nonneg) hfull.1
  exact ⟨hsum, (hsum.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (hind_le y)
    ENNReal.toReal_nonneg) hfull.1).trans_eq hfull.2⟩

section BranchStepCountable

variable {ι : Type*} [Fintype ι] {κ : ι → Type*}
  (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))

/-- Coordinatewise first-moment summability for `branchStepPMF p offspring n`. -/
theorem summable_branchStepPMF_mul_coord_of_summable
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (n : ι → ℕ) (j : ι) :
    Summable fun y : ι → ℕ ↦ (branchStepPMF p offspring n y).toReal * (y j : ℝ) := by
  refine (summable_pmf_mul_iff_tsum_ne_top (branchStepPMF p offspring n)
    (fun y ↦ Nat.cast_nonneg (y j))).mpr ?_
  have hcast : (fun y : ι → ℕ ↦ branchStepPMF p offspring n y * ENNReal.ofReal (y j : ℝ)) =
      fun y ↦ branchStepPMF p offspring n y * (y j : ℝ≥0∞) := by ext y; simp
  rw [hcast, tsum_branchStepPMF_mul_coord_ennreal]
  refine ne_of_lt
    (ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_)
  have hpi : (fun k ↦ p i k * (offspring i k j : ℝ≥0∞)) =
      fun k ↦ p i k * ENNReal.ofReal (offspring i k j : ℝ) := by ext k; simp
  rw [hpi, lt_top_iff_ne_top]
  exact (summable_pmf_mul_iff_tsum_ne_top (p i) (fun k ↦ Nat.cast_nonneg _)).mp (hsumm i j)

/-- Exact coordinatewise linear expectation identity for `branchStepPMF p offspring n`. -/
theorem tsum_branchStepPMF_mul_coord_countable
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (n : ι → ℕ) (j : ι) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (y j : ℝ) =
      ∑ i, (n i : ℝ) * ∑' k, (p i k).toReal * (offspring i k j : ℝ) := by
  have hy := summable_branchStepPMF_mul_coord_of_summable p offspring hsumm n j
  rw [tsum_pmf_mul_eq_toReal_tsum (branchStepPMF p offspring n) (fun y ↦ Nat.cast_nonneg _) hy]
  have hcast : (fun y : ι → ℕ ↦ branchStepPMF p offspring n y * ENNReal.ofReal (y j : ℝ)) =
      fun y ↦ branchStepPMF p offspring n y * (y j : ℝ≥0∞) := by ext y; simp
  have hpi (i : ι) : (fun k ↦ p i k * (offspring i k j : ℝ≥0∞)) =
      fun k ↦ p i k * ENNReal.ofReal (offspring i k j : ℝ) := by ext k; simp
  rw [hcast, tsum_branchStepPMF_mul_coord_ennreal]; simp_rw [hpi]
  have hne (i : ι) : ∑' k : κ i, p i k * ENNReal.ofReal (offspring i k j : ℝ) ≠ ⊤ :=
    (summable_pmf_mul_iff_tsum_ne_top (p i) (fun k ↦ Nat.cast_nonneg _)).mp (hsumm i j)
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hne i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← tsum_pmf_mul_eq_toReal_tsum (p i) (fun k ↦ Nat.cast_nonneg _) (hsumm i j)]

/-- Dot-product first-moment summability for `branchStepPMF p offspring n`. -/
theorem summable_branchStepPMF_mul_dotProduct_of_summable
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (n : ι → ℕ) (w : ι → ℝ) :
    Summable fun y : ι → ℕ ↦ (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ) * w j) := by
  have hterm (y : ι → ℕ) : (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ) * w j) =
      ∑ j, ((branchStepPMF p offspring n y).toReal * (y j : ℝ)) * w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]; exact summable_sum fun j _ ↦
    (summable_branchStepPMF_mul_coord_of_summable p offspring hsumm n j).mul_right (w j)

/-- Countable linear expectation identity for `branchStepPMF p offspring n` against `w`. -/
theorem tsum_branchStepPMF_mul_dotProduct_countable
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (n : ι → ℕ) (w : ι → ℝ) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ) * w j) =
      ∑ i, (n i : ℝ) * ∑' k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * w j := by
  have htermL (y : ι → ℕ) : (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ) * w j) =
      ∑ j, ((branchStepPMF p offspring n y).toReal * (y j : ℝ)) * w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have htermR (i : ι) (k : κ i) : (p i k).toReal * (∑ j, (offspring i k j : ℝ) * w j) =
      ∑ j, ((p i k).toReal * (offspring i k j : ℝ)) * w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [htermL, htermR]; rw [Summable.tsum_finsetSum (fun j _ ↦
    (summable_branchStepPMF_mul_coord_of_summable p offspring hsumm n j).mul_right (w j))]
  simp_rw [tsum_mul_right, tsum_branchStepPMF_mul_coord_countable p offspring hsumm n,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Summable.tsum_finsetSum (fun j _ ↦ (hsumm i j).mul_right (w j))]
  simp_rw [tsum_mul_right, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix-vector form of the countable one-step linear expectation identity for `branchStepPMF`. -/
theorem tsum_branchStepPMF_mul_dotProduct_eq_mulVec_countable
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (n : ι → ℕ) (w : ι → ℝ) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ) * w j) =
      ∑ i, (n i : ℝ) * ((countableOffspringMeanMatrix p offspring) *ᵥ w) i := by
  rw [tsum_branchStepPMF_mul_dotProduct_countable p offspring hsumm n w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hterm (k : κ i) : (p i k).toReal * ∑ j, (offspring i k j : ℝ) * w j =
      ∑ j, ((p i k).toReal * (offspring i k j : ℝ)) * w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm, Matrix.mulVec, dotProduct, countableOffspringMeanMatrix_apply]
  rw [Summable.tsum_finsetSum fun j _ ↦ (hsumm i j).mul_right (w j)]; simp_rw [tsum_mul_right]

/-- Branching convolution expectation decomposition for `branchStepPMF p offspring (m + n)` against
any bounded real function `φ`. -/
theorem tsum_branchStepPMF_add_eq (m n : ι → ℕ) (φ : (ι → ℕ) → ℝ) {C : ℝ}
    (hC : ∀ z, |φ z| ≤ C) :
    ∑' z : ι → ℕ, (branchStepPMF p offspring (m + n) z).toReal * φ z =
      ∑' x : ι → ℕ, (branchStepPMF p offspring m x).toReal *
        ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * φ (x + y) := by
  rw [branchStepPMF_add]; exact (tsum_addConvPMF_mul_of_bounded _ _ φ hC).2.2

private lemma tsum_branchStepPMF_mul_of_mul_nonneg_le_one (n : ι → ℕ) {φ : (ι → ℕ) → ℝ}
    (hφ_zero : φ 0 = 1) (hφ_mul : ∀ x y, φ (x + y) = φ x * φ y)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_le : ∀ x, φ x ≤ 1) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * φ y =
      ∏ i, (∑' k, (p i k).toReal * φ (offspring i k)) ^ (n i) := by
  let Φ : (ι → ℕ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  have hΦ0 : Φ 0 = 1 := by simp [Φ, hφ_zero]
  have hΦ_mul (x y : ι → ℕ) : Φ (x + y) = Φ x * Φ y := by
    simp [Φ, hφ_mul, ENNReal.ofReal_mul (hφ_nn x)]
  have hadd (μ ν : PMF (ι → ℕ)) :
      ∑' z, addConvPMF μ ν z * Φ z = (∑' x, μ x * Φ x) * (∑' y, ν y * Φ y) := by
    rw [tsum_addConvPMF_mul_ennreal]
    have hinner (x : ι → ℕ) : ∑' y, ν y * Φ (x + y) = Φ x * ∑' y, ν y * Φ y := by
      simp_rw [hΦ_mul x, ← mul_assoc, mul_comm _ (Φ x), mul_assoc, ENNReal.tsum_mul_left]
    simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right]
  have hnat (m : ℕ) (ν : PMF (ι → ℕ)) : ∑' y, natConvPMF m ν y * Φ y = (∑' y, ν y * Φ y) ^ m := by
    induction m with
    | zero => rw [natConvPMF_zero, tsum_eq_single 0 (fun y hy ↦ by
        simp [PMF.pure_apply_of_ne _ _ hy])]; simp [hΦ0]
    | succ m ih => rw [natConvPMF_succ, hadd, ih, pow_succ]
  have hfold (s : Finset ι) :
      ∑' y, (s.fold addConvPMF (PMF.pure 0)
        (fun i ↦ natConvPMF (n i) ((p i).map (offspring i)))) y * Φ y =
        ∏ i ∈ s, (∑' k, p i k * Φ (offspring i k)) ^ (n i) := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.fold_empty, Finset.prod_empty,
        tsum_eq_single 0 (fun y hy ↦ by simp [PMF.pure_apply_of_ne _ _ hy])]; simp [hΦ0]
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, hadd, hnat, ih, Finset.prod_insert ha, tsum_pmf_map_mul_ennreal]
  have henn : ∑' y, branchStepPMF p offspring n y * Φ y =
      ∏ i, (∑' k, p i k * Φ (offspring i k)) ^ (n i) := by
    simpa [branchStepPMF_def] using hfold Finset.univ
  have hs_y : Summable fun y : ι → ℕ ↦ (branchStepPMF p offspring n y).toReal * φ y :=
    .of_nonneg_of_le (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hφ_nn y))
      (fun y ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hφ_le y)) (summable_pmf_toReal _)
  have hs_k (i : ι) : Summable fun k : κ i ↦ (p i k).toReal * φ (offspring i k) :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (hφ_nn _))
      (fun k ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hφ_le _)) (summable_pmf_toReal _)
  rw [tsum_pmf_mul_eq_toReal_tsum (branchStepPMF p offspring n) hφ_nn hs_y, henn,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_pow, ← tsum_pmf_mul_eq_toReal_tsum (p i) (fun _ ↦ hφ_nn _) (hs_k i)]

/-- Countable multivariate probability generating function factorization for `branchStepPMF` on
`s : ι → ℝ` with `∀ j, 0 ≤ s j` and `∀ j, s j ≤ 1`. -/
theorem tsum_branchStepPMF_prod_pow_countable (n : ι → ℕ) {s : ι → ℝ} (hs0 : ∀ j, 0 ≤ s j)
    (hs1 : ∀ j, s j ≤ 1) :
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * ∏ j, s j ^ (y j) =
      ∏ i, (∑' k, (p i k).toReal * ∏ j, s j ^ (offspring i k j)) ^ (n i) :=
  tsum_branchStepPMF_mul_of_mul_nonneg_le_one p offspring n (by simp)
    (fun _ _ ↦ by simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib])
    (fun y ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs0 j) (y j))
    (fun y ↦ Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hs0 j) (y j))
      (fun j _ ↦ pow_le_one₀ (hs0 j) (hs1 j)))

/-- Countable nonpositive exponential (Laplace) moment-generating factorization for `branchStepPMF`
when `θ ≤ 0` and `∀ j, 0 ≤ w j`. -/
theorem tsum_branchStepPMF_exp_mul_nonpos_countable (n : ι → ℕ) {θ : ℝ} (hθ : θ ≤ 0)
    {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∑' y : ι → ℕ,
        (branchStepPMF p offspring n y).toReal * Real.exp (θ * ∑ j, (y j : ℝ) * w j) =
      ∏ i, (∑' k, (p i k).toReal * Real.exp (θ * ∑ j, (offspring i k j : ℝ) * w j)) ^ (n i) :=
  tsum_branchStepPMF_mul_of_mul_nonneg_le_one p offspring n (by simp)
    (fun _ _ ↦ by simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      mul_add, Real.exp_add]) (fun _ ↦ (Real.exp_pos _).le)
    (fun y ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw j))))

private lemma summable_of_summable_sq_pmf' {α : Type*} (μ : PMF α) {g : α → ℝ}
    (hg2 : Summable fun a ↦ (μ a).toReal * (g a) ^ 2) :
    Summable fun a ↦ (μ a).toReal * g a := by
  refine summable_abs_iff.mp (.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun a ↦ ?_)
    ((summable_pmf_toReal μ).add hg2))
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (g a), abs_nonneg (g a)])
    ENNReal.toReal_nonneg

private lemma summable_sq_sub_of_summable_sq_pmf {α : Type*} (μ : PMF α) {g : α → ℝ}
    (hg2 : Summable fun a ↦ (μ a).toReal * (g a) ^ 2) (c : ℝ) :
    Summable fun a ↦ (μ a).toReal * (g a - c) ^ 2 := by
  refine .of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (fun a ↦ ?_)
    ((hg2.mul_left 2).add ((summable_pmf_toReal μ).mul_right (2 * c ^ 2)))
  calc (μ a).toReal * (g a - c) ^ 2 ≤ (μ a).toReal * (2 * (g a) ^ 2 + 2 * c ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (g a + c)]) ENNReal.toReal_nonneg
    _ = 2 * ((μ a).toReal * (g a) ^ 2) + (μ a).toReal * (2 * c ^ 2) := by ring

private lemma tsum_pure_zero_mul_sq {M : Type*} [AddCommMonoid M] {g : M → ℝ} (hg0 : g 0 = 0) :
    Summable (fun y ↦ ((PMF.pure (0 : M)) y).toReal * (g y) ^ 2) ∧
      Summable (fun y ↦ ((PMF.pure (0 : M)) y).toReal *
        (g y - ∑' x, ((PMF.pure (0 : M)) x).toReal * g x) ^ 2) ∧
      ∑' y, ((PMF.pure (0 : M)) y).toReal *
        (g y - ∑' x, ((PMF.pure (0 : M)) x).toReal * g x) ^ 2 = 0 := by
  have hz1 : (fun y : M ↦ ((PMF.pure (0 : M)) y).toReal * (g y) ^ 2) = fun _ ↦ 0 := by
    ext y; by_cases hy : y = 0 <;> simp [hy, hg0]
  have hz2 : (fun y : M ↦ ((PMF.pure (0 : M)) y).toReal *
      (g y - ∑' x, ((PMF.pure (0 : M)) x).toReal * g x) ^ 2) = fun _ ↦ 0 := by
    ext y; by_cases hy : y = 0
    · subst hy; rw [tsum_eq_single 0 (fun x hx ↦ by simp [PMF.pure_apply_of_ne _ _ hx])]; simp [hg0]
    · simp [PMF.pure_apply_of_ne _ _ hy]
  exact ⟨hz1 ▸ summable_zero, hz2 ▸ summable_zero, by rw [hz2, tsum_zero]⟩

private lemma tsum_addConvPMF_sq_sub_of_add_of_summable {M : Type*} [AddCommMonoid M]
    (μ ν : PMF M) {g : M → ℝ} (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hμ2 : Summable fun x ↦ (μ x).toReal * (g x) ^ 2)
    (hν2 : Summable fun y ↦ (ν y).toReal * (g y) ^ 2) :
    let m₁ := ∑' x : M, (μ x).toReal * g x; let m₂ := ∑' y : M, (ν y).toReal * g y
    Summable (fun z ↦ (addConvPMF μ ν z).toReal * (g z) ^ 2) ∧
      Summable (fun z ↦ (addConvPMF μ ν z).toReal * (g z - (m₁ + m₂)) ^ 2) ∧
      ∑' z : M, (addConvPMF μ ν z).toReal * (g z - (m₁ + m₂)) ^ 2 =
        (∑' x : M, (μ x).toReal * (g x - m₁) ^ 2) + (∑' y : M, (ν y).toReal * (g y - m₂) ^ 2) := by
  intro m₁ m₂; have hν1 := summable_of_summable_sq_pmf' ν hν2
  have hμ_sub2 := summable_sq_sub_of_summable_sq_pmf μ hμ2 m₁
  have hν_sub2 := summable_sq_sub_of_summable_sq_pmf ν hν2 m₂
  have hν_sub1 : Summable fun y ↦ (ν y).toReal * (g y - m₂) := by
    simp_rw [mul_sub]; exact hν1.sub ((summable_pmf_toReal ν).mul_right m₂)
  have hm₂ : ∑' y : M, (ν y).toReal * (g y - m₂) = 0 := by
    simp_rw [mul_sub]; rw [hν1.tsum_sub ((summable_pmf_toReal ν).mul_right m₂),
      tsum_mul_right, tsum_pmf_toReal, one_mul, sub_self]
  let f : M → ℝ := fun z ↦ (g z - (m₁ + m₂)) ^ 2
  have hy (x : M) : Summable fun y ↦ (ν y).toReal * f (x + y) := by
    refine .of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (fun y ↦ ?_)
      (((summable_pmf_toReal ν).mul_right (2 * (g x - m₁) ^ 2)).add (hν_sub2.mul_left 2))
    calc (ν y).toReal * f (x + y)
        ≤ (ν y).toReal * (2 * (g x - m₁) ^ 2 + 2 * (g y - m₂) ^ 2) := mul_le_mul_of_nonneg_left
          (by simp only [f, hg_add x y]; nlinarith [sq_nonneg ((g x - m₁) - (g y - m₂))])
          ENNReal.toReal_nonneg
      _ = (ν y).toReal * (2 * (g x - m₁) ^ 2) + 2 * ((ν y).toReal * (g y - m₂) ^ 2) := by ring
  have hinner (x : M) : ∑' y : M, (ν y).toReal * f (x + y) =
      (g x - m₁) ^ 2 + ∑' y : M, (ν y).toReal * (g y - m₂) ^ 2 := by
    simp_rw [show ∀ y, (ν y).toReal * f (x + y) = (ν y).toReal * (g x - m₁) ^ 2 +
      2 * (g x - m₁) * ((ν y).toReal * (g y - m₂)) + (ν y).toReal * (g y - m₂) ^ 2
      from fun y ↦ by simp only [f, hg_add x y]; ring]
    have hs1 := (summable_pmf_toReal ν).mul_right ((g x - m₁) ^ 2)
    have hs2 := hν_sub1.mul_left (2 * (g x - m₁))
    rw [(hs1.add hs2).tsum_add hν_sub2, hs1.tsum_add hs2, tsum_mul_right, tsum_pmf_toReal,
      one_mul, tsum_mul_left, hm₂, mul_zero, add_zero]
  have hx : Summable fun x ↦ (μ x).toReal * ∑' y, (ν y).toReal * |f (x + y)| := by
    simp_rw [show ∀ x y, |f (x + y)| = f (x + y) from fun _ _ ↦ abs_of_nonneg (sq_nonneg _),
      hinner, mul_add]
    exact hμ_sub2.add ((summable_pmf_toReal μ).mul_right _)
  have hfub := tsum_addConvPMF_mul_of_summable μ ν f hy hx
  have hadd_sq : Summable fun z ↦ (addConvPMF μ ν z).toReal * (g z) ^ 2 := by
    refine .of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (fun z ↦ ?_)
      ((hfub.1.mul_left 2).add ((summable_pmf_toReal (addConvPMF μ ν)).mul_right
        (2 * (m₁ + m₂) ^ 2)))
    calc (addConvPMF μ ν z).toReal * (g z) ^ 2
        ≤ (addConvPMF μ ν z).toReal * (2 * f z + 2 * (m₁ + m₂) ^ 2) :=
          mul_le_mul_of_nonneg_left (by simp only [f]; nlinarith [sq_nonneg (g z - 2 * (m₁ + m₂))])
            ENNReal.toReal_nonneg
      _ = 2 * ((addConvPMF μ ν z).toReal * f z) +
          (addConvPMF μ ν z).toReal * (2 * (m₁ + m₂) ^ 2) := by ring
  refine ⟨hadd_sq, hfub.1, hfub.2.2.trans ?_⟩; simp_rw [hinner, mul_add]
  rw [hμ_sub2.tsum_add ((summable_pmf_toReal μ).mul_right _), tsum_mul_right, tsum_pmf_toReal,
    one_mul]

private lemma tsum_natConvPMF_sq_sub_of_add_of_summable {M : Type*} [AddCommMonoid M] (m : ℕ)
    (ν : PMF M) {g : M → ℝ} (hg0 : g 0 = 0) (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hν2 : Summable fun y ↦ (ν y).toReal * (g y) ^ 2) :
    Summable (fun y ↦ (natConvPMF m ν y).toReal * (g y) ^ 2) ∧
      Summable (fun y ↦
        (natConvPMF m ν y).toReal * (g y - ∑' x, (natConvPMF m ν x).toReal * g x) ^ 2) ∧
      ∑' y, (natConvPMF m ν y).toReal * (g y - ∑' x, (natConvPMF m ν x).toReal * g x) ^ 2 =
        (m : ℝ) * ∑' y, (ν y).toReal * (g y - ∑' x, (ν x).toReal * g x) ^ 2 := by
  have hν1 := summable_of_summable_sq_pmf' ν hν2
  induction m with
  | zero =>
    have h0 := tsum_pure_zero_mul_sq hg0; simpa [natConvPMF_zero] using ⟨h0.1, h0.2.1, h0.2.2⟩
  | succ m ih =>
    have hadd_m := (tsum_addConvPMF_mul_of_add_of_summable (natConvPMF m ν) ν hg_add
      (tsum_natConvPMF_mul_of_add_of_summable m ν hg0 hg_add hν1).1 hν1).2
    have hsq := tsum_addConvPMF_sq_sub_of_add_of_summable (natConvPMF m ν) ν hg_add ih.1 hν2
    dsimp only at hsq; rw [natConvPMF_succ, hadd_m]; exact ⟨hsq.1, hsq.2.1, hsq.2.2.trans (by
      rw [ih.2.2, Nat.cast_add, Nat.cast_one, add_mul, one_mul])⟩

private lemma tsum_fold_addConvPMF_sq_sub_of_add_of_summable {M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → PMF M) {g : M → ℝ} (hg0 : g 0 = 0)
    (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hf2 : ∀ i ∈ s, Summable fun y ↦ (f i y).toReal * (g y) ^ 2) :
    Summable (fun y ↦ (s.fold addConvPMF (PMF.pure 0) f y).toReal * (g y) ^ 2) ∧
      Summable (fun y ↦ (s.fold addConvPMF (PMF.pure 0) f y).toReal *
        (g y - ∑' x, (s.fold addConvPMF (PMF.pure 0) f x).toReal * g x) ^ 2) ∧
      ∑' y, (s.fold addConvPMF (PMF.pure 0) f y).toReal *
        (g y - ∑' x, (s.fold addConvPMF (PMF.pure 0) f x).toReal * g x) ^ 2 =
        ∑ i ∈ s, ∑' y, (f i y).toReal * (g y - ∑' x, (f i x).toReal * g x) ^ 2 := by
  classical
  have hf1 : ∀ i ∈ s, Summable fun y ↦ (f i y).toReal * g y :=
    fun i hi ↦ summable_of_summable_sq_pmf' (f i) (hf2 i hi)
  induction s using Finset.induction_on with
  | empty =>
    have h0 := tsum_pure_zero_mul_sq hg0; simpa [Finset.fold_empty] using ⟨h0.1, h0.2.1, h0.2.2⟩
  | @insert a s ha ih =>
    have ih' := ih (fun i hi ↦ hf2 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    have hs1 := summable_of_summable_sq_pmf' _ ih'.1
    have hmean := (tsum_addConvPMF_mul_of_add_of_summable (f a) (s.fold addConvPMF (PMF.pure 0) f)
      hg_add (hf1 a (Finset.mem_insert_self a s)) hs1).2
    have hsq := tsum_addConvPMF_sq_sub_of_add_of_summable (f a)
      (s.fold addConvPMF (PMF.pure 0) f) hg_add (hf2 a (Finset.mem_insert_self a s)) ih'.1
    dsimp only at hsq; rw [Finset.fold_insert ha, hmean]
    exact ⟨hsq.1, hsq.2.1, hsq.2.2.trans (by rw [ih'.2.2, Finset.sum_insert ha])⟩

private lemma summable_dotProduct_sq_of_summable_sq
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (i : ι) (w : ι → ℝ) :
    Summable fun k : κ i ↦ (p i k).toReal * (∑ j, (offspring i k j : ℝ) * w j) ^ 2 := by
  have hsum_j : Summable fun k : κ i ↦
      ∑ j : ι, (p i k).toReal * (offspring i k j : ℝ) ^ 2 * w j ^ 2 := by
    simpa [Finset.sum_fn] using
      summable_sum (s := Finset.univ) fun j _ ↦ (hsumm2 i j).mul_right (w j ^ 2)
  refine .of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (fun k ↦ ?_)
    (hsum_j.mul_left (Fintype.card ι : ℝ))
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j : ι ↦ (offspring i k j : ℝ) * w j)
  rw [Finset.card_univ] at hcs
  calc (p i k).toReal * (∑ j, (offspring i k j : ℝ) * w j) ^ 2
      ≤ (p i k).toReal * ((Fintype.card ι : ℝ) * ∑ j, ((offspring i k j : ℝ) * w j) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs ENNReal.toReal_nonneg
    _ = (Fintype.card ι : ℝ) * ∑ j, (p i k).toReal * (offspring i k j : ℝ) ^ 2 * w j ^ 2 := by
        rw [mul_left_comm, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second-moment summability for `branchStepPMF p offspring n` under componentwise second-moment
summability of the offspring distributions. -/
theorem summable_branchStepPMF_mul_sq_of_summable_sq
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (n : ι → ℕ) (w : ι → ℝ) :
    Summable fun y : ι → ℕ ↦
      (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ) * w j) ^ 2 := by
  let g : (ι → ℕ) → ℝ := fun y ↦ ∑ j, (y j : ℝ) * w j
  have hg_add (x y : ι → ℕ) : g (x + y) = g x + g y := by
    simp only [g, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hf2 (i : ι) (_ : i ∈ Finset.univ) : Summable fun y : ι → ℕ ↦
      (natConvPMF (n i) ((p i).map (offspring i)) y).toReal * (g y) ^ 2 :=
    (tsum_natConvPMF_sq_sub_of_add_of_summable (n i) ((p i).map (offspring i)) (by simp [g]) hg_add
      (tsum_pmf_map_mul_of_summable (p i) (offspring i) (fun y ↦ (g y) ^ 2)
        (summable_dotProduct_sq_of_summable_sq p offspring hsumm2 i w)).1).1
  simpa [branchStepPMF_def, g] using (tsum_fold_addConvPMF_sq_sub_of_add_of_summable Finset.univ
    (fun i ↦ natConvPMF (n i) ((p i).map (offspring i))) (by simp [g]) hg_add hf2).1

/-- Exact countable second central moment identity for `branchStepPMF p offspring n`. -/
theorem tsum_branchStepPMF_sq_sub_mean_countable
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (n : ι → ℕ) (w : ι → ℝ) :
    let mean := ∑ i, (n i : ℝ) * ∑' k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * w j
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * ((∑ j, (y j : ℝ) * w j) - mean) ^ 2 =
      ∑ i, (n i : ℝ) * ∑' k, (p i k).toReal * ((∑ j, (offspring i k j : ℝ) * w j) -
        ∑' k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2 := by
  intro mean; have hsumm1 (i j : ι) := summable_of_summable_sq_pmf' (p i) (hsumm2 i j)
  let g : (ι → ℕ) → ℝ := fun y ↦ ∑ j, (y j : ℝ) * w j
  have hg_add (x y : ι → ℕ) : g (x + y) = g x + g y := by
    simp only [g, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hmap2 (i : ι) : Summable fun y : ι → ℕ ↦ (((p i).map (offspring i)) y).toReal * (g y) ^ 2 :=
    (tsum_pmf_map_mul_of_summable (p i) (offspring i) (fun y ↦ (g y) ^ 2)
      (summable_dotProduct_sq_of_summable_sq p offspring hsumm2 i w)).1
  have hfold := tsum_fold_addConvPMF_sq_sub_of_add_of_summable Finset.univ
    (fun i ↦ natConvPMF (n i) ((p i).map (offspring i))) (by simp [g]) hg_add
    (fun i _ ↦ (tsum_natConvPMF_sq_sub_of_add_of_summable (n i) ((p i).map (offspring i))
      (by simp [g]) hg_add (hmap2 i)).1)
  have hmean_eq : ∑' x, (branchStepPMF p offspring n x).toReal * g x = mean :=
    tsum_branchStepPMF_mul_dotProduct_countable p offspring hsumm1 n w
  rw [branchStepPMF_def] at hmean_eq; have hvar := hfold.2.2; rw [hmean_eq] at hvar
  rw [branchStepPMF_def, hvar]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(tsum_natConvPMF_sq_sub_of_add_of_summable (n i) ((p i).map (offspring i))
    (by simp [g]) hg_add (hmap2 i)).2.2]; congr 1
  rw [(tsum_pmf_map_mul_of_summable (p i) (offspring i) g (summable_of_summable_sq_pmf' (p i)
    (summable_dotProduct_sq_of_summable_sq p offspring hsumm2 i w))).2]
  exact (tsum_pmf_map_mul_of_summable (p i) (offspring i)
    (fun y ↦ (g y - ∑' k', (p i k').toReal * g (offspring i k')) ^ 2)
    (summable_sq_sub_of_summable_sq_pmf (p i)
      (summable_dotProduct_sq_of_summable_sq p offspring hsumm2 i w) _)).2

/-- Countable variance upper bound for `branchStepPMF p offspring n` against `w`. -/
theorem tsum_branchStepPMF_sq_sub_mean_le_countable [Nonempty ι]
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (n : ι → ℕ) (w : ι → ℝ) :
    let mean := ∑ i, (n i : ℝ) * ∑' k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * w j
    let C := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ∑' k, (p i k).toReal * ((∑ j, (offspring i k j : ℝ) * w j) -
        ∑' k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2
    ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal *
        ((∑ j, (y j : ℝ) * w j) - mean) ^ 2 ≤ C * ∑ i, (n i : ℝ) := by
  intro mean C; rw [tsum_branchStepPMF_sq_sub_mean_countable p offspring hsumm2 n w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun i ↦ ∑' k, (p i k).toReal *
    ((∑ j, (offspring i k j : ℝ) * w j) -
      ∑' k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2) (Finset.mem_univ i))
    (Nat.cast_nonneg _)

end BranchStepCountable

end CountablePMFMoments

/-! ### 3. Countable process moments, conditional expectations, and canonical realization -/

section CountableProcess

private lemma piNatSingletonMeasurable {ι : Type*} [Finite ι] (n : ι → ℕ) :
    MeasurableSet ({n} : Set (ι → ℕ)) := by
  rw [show ({n} : Set (ι → ℕ)) = Set.univ.pi fun i ↦ {n i} by ext x; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (n i)

private lemma eqConstMeasurable {Ω ι : Type*} [Finite ι] {m : MeasurableSpace Ω}
    {f : Ω → (ι → ℕ)} (hf : Measurable[m] f) (n : ι → ℕ) :
    MeasurableSet[m] {ω | f ω = n} := hf (piNatSingletonMeasurable n)

private lemma measurable_of_piNat_singleton {Ω ι : Type*} [Finite ι] {m : MeasurableSpace Ω}
    {f : Ω → (ι → ℕ)} (hf : ∀ y : ι → ℕ, MeasurableSet[m] (f ⁻¹' {y})) :
    Measurable[m] f := fun s _ ↦ by
  rw [show f ⁻¹' s = ⋃ y ∈ s, f ⁻¹' {y} by ext ω; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ hf y

private lemma measure_pi_nat_ext_countable {ι : Type*} [Finite ι] {μ ν : Measure (ι → ℕ)}
    (h : ∀ n : ι → ℕ, μ {n} = ν {n}) : μ = ν := by
  ext s _
  rw [show s = ⋃ n ∈ s, ({n} : Set (ι → ℕ)) by simp,
    measure_biUnion (Set.to_countable s) (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun n _ ↦ piNatSingletonMeasurable n),
    measure_biUnion (Set.to_countable s) (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun n _ ↦ piNatSingletonMeasurable n)]
  simp_rw [h]

private lemma lintegral_comp_eq_tsum_piNat {Ω ι : Type*} [Finite ι] {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → (ι → ℕ)} (hX : Measurable X) (f : (ι → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, f (X ω) ∂μ = ∑' n : ι → ℕ, μ {ω | X ω = n} * f n := by
  have hm (n : ι → ℕ) : MeasurableSet {ω | X ω = n} := eqConstMeasurable hX n
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ι → ℕ ↦ {ω | X ω = n}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hpart : (⋃ n : ι → ℕ, {ω | X ω = n}) = Set.univ := by ext ω; simp [Set.mem_iUnion]
  conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hpart, lintegral_iUnion hm hdisj]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_congr_ae ((ae_restrict_mem (hm n)).mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω; rw [hω]), lintegral_const, Measure.restrict_apply_univ]
  ring

private lemma lintegral_comp_succ_eq_countable {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω}
    {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) (t : ℕ) (f : (ι → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, f (α (t + 1) ω) ∂μ =
      ∑' n : ι → ℕ, μ {ω | α t ω = n} * ∑' y : ι → ℕ, branchStepPMF p offspring n y * f y := by
  have hm_t (n : ι → ℕ) : MeasurableSet {ω | α t ω = n} :=
    eqConstMeasurable ((hproc.adapted t).mono (ℱ.le t) le_rfl) n
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ι → ℕ ↦ {ω | α t ω = n}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hpart : (⋃ n : ι → ℕ, {ω | α t ω = n}) = Set.univ := by ext ω; simp [Set.mem_iUnion]
  conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hpart, lintegral_iUnion hm_t hdisj]
  refine tsum_congr fun n ↦ ?_; change ∫⁻ ω, f (α (t + 1) ω) ∂(μ.restrict {ω | α t ω = n}) = _
  rw [lintegral_comp_eq_tsum_piNat ((hproc.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl) f,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  rw [Measure.restrict_apply (eqConstMeasurable ((hproc.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl)
    y), Set.inter_comm]
  have hlaw := hproc.branch_law t Set.univ .univ n y
  simp only [Set.univ_inter] at hlaw; rw [hlaw, mul_assoc]

/-- Propagation of `L^1` integrability of the total population size across generations under
first-moment summability. -/
theorem integrable_sum_of_integrable_zero_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) (t : ℕ) :
    Integrable (fun ω ↦ ∑ i, (α t ω i : ℝ)) μ := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    let S : ℕ → Ω → ℝ := fun s ω ↦ ∑ i, (α s ω i : ℝ)
    have hm_S (s : ℕ) : Measurable (S s) := Finset.measurable_sum _ fun j _ ↦
      measurable_from_top.comp
        ((measurable_pi_apply j).comp ((hproc.adapted s).mono (ℱ.le s) le_rfl))
    let Mrow : ι → ℝ := fun i ↦ ∑ j, ∑' k, (p i k).toReal * (offspring i k j : ℝ)
    let C : ℝ := ∑ i, Mrow i
    have hMrow_nn (i : ι) : 0 ≤ Mrow i := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hbranch_le (n : ι → ℕ) :
        ∑' y : ι → ℕ, branchStepPMF p offspring n y * ENNReal.ofReal (∑ j, (y j : ℝ)) ≤
          ENNReal.ofReal C * ENNReal.ofReal (∑ i, (n i : ℝ)) := by
      have hcast (y : ι → ℕ) : ENNReal.ofReal (∑ j, (y j : ℝ)) = ∑ j, (y j : ℝ≥0∞) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _]; simp
      calc ∑' y : ι → ℕ, branchStepPMF p offspring n y * ENNReal.ofReal (∑ j, (y j : ℝ))
          = ∑ i : ι, ∑ j : ι, (n i : ℝ≥0∞) * ∑' k : κ i, p i k * (offspring i k j : ℝ≥0∞) := by
            simp_rw [hcast, Finset.mul_sum]; rw [Summable.tsum_finsetSum fun _ _ ↦
              CompleteLattice.summable]; simp_rw [tsum_branchStepPMF_mul_coord_ennreal]
            exact Finset.sum_comm
        _ = ∑ i : ι, (n i : ℝ≥0∞) * ENNReal.ofReal (Mrow i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
              tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have heq : (fun k ↦ p i k * (offspring i k j : ℝ≥0∞)) =
                fun k ↦ p i k * ENNReal.ofReal (offspring i k j : ℝ) := by ext k; simp
            rw [heq, tsum_pmf_mul_ennreal_eq (p i) (fun _ ↦ Nat.cast_nonneg _),
              ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
                (Nat.cast_nonneg _)) (hsumm i j)]
        _ ≤ ∑ i : ι, (n i : ℝ≥0∞) * ENNReal.ofReal C := Finset.sum_le_sum fun i _ ↦ by
            gcongr; exact Finset.single_le_sum (fun a _ ↦ hMrow_nn a) (Finset.mem_univ i)
        _ = ENNReal.ofReal C * ENNReal.ofReal (∑ i, (n i : ℝ)) := by
            rw [← Finset.sum_mul, mul_comm,
              ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _]
            simp only [ENNReal.ofReal_natCast]
    have hlint_lt : ∫⁻ ω, ‖S (t + 1) ω‖ₑ ∂μ < ⊤ := by
      have heq_norm (s : ℕ) (ω : Ω) : ‖S s ω‖ₑ = ENNReal.ofReal (S s ω) := by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg (α := ℝ) _)]
      simp_rw [heq_norm]
      rw [lintegral_comp_succ_eq_countable hproc t (fun y ↦ ENNReal.ofReal (∑ j, (y j : ℝ)))]
      calc ∑' n : ι → ℕ, μ {ω | α t ω = n} * ∑' y : ι → ℕ,
            branchStepPMF p offspring n y * ENNReal.ofReal (∑ j, (y j : ℝ))
          ≤ ∑' n : ι → ℕ, μ {ω | α t ω = n} *
              (ENNReal.ofReal C * ENNReal.ofReal (∑ i, (n i : ℝ))) :=
            tsum_le_tsum fun n ↦ mul_le_mul_right (hbranch_le n) _
        _ = ENNReal.ofReal C *
              ∑' n : ι → ℕ, μ {ω | α t ω = n} * ENNReal.ofReal (∑ i, (n i : ℝ)) := by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n ↦ by ring
        _ = ENNReal.ofReal C * ∫⁻ ω, ‖S t ω‖ₑ ∂μ := by
            congr 1; rw [lintegral_congr (heq_norm t), lintegral_comp_eq_tsum_piNat
              ((hproc.adapted t).mono (ℱ.le t) le_rfl) (fun n ↦ ENNReal.ofReal (∑ i, (n i : ℝ)))]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ih.2
    exact ⟨(hm_S (t + 1)).aestronglyMeasurable, hlint_lt⟩

/-- Propagation of `L^2` integrability of the total population size across generations under
second-moment summability on a finite measure space. -/
theorem memLp_two_sum_of_memLp_zero_countable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α : ℕ → Ω → (ι → ℕ)}
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) (t : ℕ) :
    MemLp (fun ω ↦ ∑ i, (α t ω i : ℝ)) 2 μ := by
  induction t with
  | zero => exact hL2
  | succ t ih =>
    let S : ℕ → Ω → ℝ := fun s ω ↦ ∑ i, (α s ω i : ℝ)
    have hm_S (s : ℕ) : Measurable (S s) := Finset.measurable_sum _ fun j _ ↦
      measurable_from_top.comp
        ((measurable_pi_apply j).comp ((hproc.adapted s).mono (ℱ.le s) le_rfl))
    let w : ι → ℝ := fun _ ↦ 1
    let Cvar : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ∑' k, (p i k).toReal * ((∑ j, (offspring i k j : ℝ) * w j) -
        ∑' k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2
    have hCvar_nn : 0 ≤ Cvar := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact le_trans (tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (Finset.le_sup' (f := fun i ↦ ∑' k, (p i k).toReal * ((∑ j, (offspring i k j : ℝ) * w j) -
          ∑' k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2) (Finset.mem_univ i₀))
    let Mrow : ι → ℝ := fun i ↦ ∑' k, (p i k).toReal * ∑ j, (offspring i k j : ℝ) * w j
    let Cmean : ℝ := ∑ i, Mrow i
    have hMrow_nn (i : ι) : 0 ≤ Mrow i := tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) zero_le_one)
    have hstep_sq (n : ι → ℕ) :
        ∑' y : ι → ℕ, branchStepPMF p offspring n y * ENNReal.ofReal ((∑ j, (y j : ℝ)) ^ 2) ≤
          ENNReal.ofReal (2 * Cvar) * ENNReal.ofReal (∑ i, (n i : ℝ)) +
            ENNReal.ofReal (2 * Cmean ^ 2) * ENNReal.ofReal ((∑ i, (n i : ℝ)) ^ 2) := by
      let mean := ∑ i, (n i : ℝ) * Mrow i
      have hvar_bd := tsum_branchStepPMF_sq_sub_mean_le_countable p offspring hsumm2 n w
      dsimp only at hvar_bd
      have hsq_s : Summable fun y ↦ (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ)) ^ 2 :=
        by simpa [w] using summable_branchStepPMF_mul_sq_of_summable_sq p offspring hsumm2 n w
      have hvar_s := summable_sq_sub_of_summable_sq_pmf (branchStepPMF p offspring n) hsq_s mean
      have hmean_le : mean ≤ Cmean * ∑ i, (n i : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_comm Cmean]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun a _ ↦ hMrow_nn a) (Finset.mem_univ i)) (Nat.cast_nonneg _)
      have hreal_bd : ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ)) ^ 2 ≤
            2 * Cvar * (∑ i, (n i : ℝ)) + 2 * Cmean ^ 2 * (∑ i, (n i : ℝ)) ^ 2 := by
        calc ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ)) ^ 2
            ≤ ∑' y : ι → ℕ, (2 * ((branchStepPMF p offspring n y).toReal *
                ((∑ j, (y j : ℝ)) - mean) ^ 2) +
                (branchStepPMF p offspring n y).toReal * (2 * mean ^ 2)) :=
              hsq_s.tsum_le_tsum (fun y ↦ by
                have hle : (∑ j, (y j : ℝ)) ^ 2 ≤ 2 * ((∑ j, (y j : ℝ)) - mean) ^ 2 +
                    2 * mean ^ 2 := by nlinarith [sq_nonneg ((∑ j, (y j : ℝ)) - 2 * mean)]
                calc (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ)) ^ 2
                    ≤ (branchStepPMF p offspring n y).toReal *
                        (2 * ((∑ j, (y j : ℝ)) - mean) ^ 2 + 2 * mean ^ 2) :=
                      mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
                  _ = _ := by ring)
                ((hvar_s.mul_left 2).add ((summable_pmf_toReal _).mul_right (2 * mean ^ 2)))
          _ = 2 * ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal *
                ((∑ j, (y j : ℝ) * w j) - mean) ^ 2 + 2 * mean ^ 2 := by
              rw [(hvar_s.mul_left 2).tsum_add ((summable_pmf_toReal _).mul_right _),
                tsum_mul_left, tsum_mul_right, tsum_pmf_toReal, one_mul]; simp [w]
          _ ≤ 2 * (Cvar * ∑ i, (n i : ℝ)) + 2 * (Cmean * ∑ i, (n i : ℝ)) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hvar_bd zero_le_two)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
                  mul_nonneg (Nat.cast_nonneg _) (hMrow_nn _)) hmean_le 2) zero_le_two)
          _ = 2 * Cvar * (∑ i, (n i : ℝ)) + 2 * Cmean ^ 2 * (∑ i, (n i : ℝ)) ^ 2 := by ring
      calc ∑' y : ι → ℕ, branchStepPMF p offspring n y * ENNReal.ofReal ((∑ j, (y j : ℝ)) ^ 2)
          = ENNReal.ofReal (∑' y : ι → ℕ,
              (branchStepPMF p offspring n y).toReal * (∑ j, (y j : ℝ)) ^ 2) := by
            rw [tsum_pmf_mul_ennreal_eq _ (fun _ ↦ sq_nonneg _), ← ENNReal.ofReal_tsum_of_nonneg
              (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsq_s]
        _ ≤ ENNReal.ofReal (2 * Cvar * (∑ i, (n i : ℝ)) + 2 * Cmean ^ 2 * (∑ i, (n i : ℝ)) ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal_bd
        _ = _ := by
            rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg zero_le_two hCvar_nn)
                  (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (by positivity),
              ENNReal.ofReal_mul (mul_nonneg zero_le_two hCvar_nn),
              ENNReal.ofReal_mul (mul_nonneg zero_le_two (sq_nonneg Cmean))]
    have hlint_lt : ∫⁻ ω, ‖(S (t + 1) ω) ^ 2‖ₑ ∂μ < ⊤ := by
      have heq_sq (s : ℕ) (ω : Ω) : ‖(S s ω) ^ 2‖ₑ = ENNReal.ofReal ((S s ω) ^ 2) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      have heq_lin (ω : Ω) : ‖S t ω‖ₑ = ENNReal.ofReal (S t ω) := by
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg (α := ℝ) _)]
      have hih1 : ∫⁻ ω, ‖S t ω‖ₑ ∂μ < ⊤ := (ih.integrable one_le_two).hasFiniteIntegral
      have h1 : ∫⁻ ω, ENNReal.ofReal (S t ω) ∂μ < ⊤ := by simpa only [heq_lin] using hih1
      have hih2 : ∫⁻ ω, ‖(S t ω) ^ 2‖ₑ ∂μ < ⊤ := ih.integrable_sq.hasFiniteIntegral
      have h2 : ∫⁻ ω, ENNReal.ofReal ((S t ω) ^ 2) ∂μ < ⊤ := by simpa only [heq_sq] using hih2
      simp_rw [heq_sq]
      rw [lintegral_comp_succ_eq_countable hproc t (fun y ↦ ENNReal.ofReal ((∑ j, (y j : ℝ)) ^ 2))]
      calc ∑' n : ι → ℕ, μ {ω | α t ω = n} * ∑' y : ι → ℕ,
            branchStepPMF p offspring n y * ENNReal.ofReal ((∑ j, (y j : ℝ)) ^ 2)
          ≤ ∑' n : ι → ℕ, μ {ω | α t ω = n} *
              (ENNReal.ofReal (2 * Cvar) * ENNReal.ofReal (∑ i, (n i : ℝ)) +
                ENNReal.ofReal (2 * Cmean ^ 2) * ENNReal.ofReal ((∑ i, (n i : ℝ)) ^ 2)) :=
            tsum_le_tsum fun n ↦ mul_le_mul_right (hstep_sq n) _
        _ = ENNReal.ofReal (2 * Cvar) * ∫⁻ ω, ENNReal.ofReal (S t ω) ∂μ +
              ENNReal.ofReal (2 * Cmean ^ 2) * ∫⁻ ω, ENNReal.ofReal ((S t ω) ^ 2) ∂μ := by
            simp_rw [mul_add, tsum_add]
            rw [lintegral_comp_eq_tsum_piNat ((hproc.adapted t).mono (ℱ.le t) le_rfl)
                (fun n ↦ ENNReal.ofReal (∑ i, (n i : ℝ))),
              lintegral_comp_eq_tsum_piNat ((hproc.adapted t).mono (ℱ.le t) le_rfl)
                (fun n ↦ ENNReal.ofReal ((∑ i, (n i : ℝ)) ^ 2))]
            congr 1 <;> rw [← ENNReal.tsum_mul_left] <;> exact tsum_congr fun n ↦ by ring
        _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1,
             ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩
    exact (memLp_two_iff_integrable_sq (hm_S (t + 1)).aestronglyMeasurable).mpr
      ⟨((hm_S (t + 1)).pow_const 2).aestronglyMeasurable, hlint_lt⟩

/-- Disintegration over a single configuration `{ω | α t ω = n}` on an `ℱ t`-measurable event `B`
for any integrable observable `f (α (t + 1) ω)`. -/
theorem setIntegral_inter_eq_const_comp_succ_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α : ℕ → Ω → (ι → ℕ)} (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {t : ℕ} {B : Set Ω} (hB : MeasurableSet[ℱ t] B) (n : ι → ℕ) (f : (ι → ℕ) → ℝ)
    (hf : IntegrableOn (fun ω ↦ f (α (t + 1) ω)) (B ∩ {ω | α t ω = n}) μ) :
    ∫ ω in B ∩ {ω | α t ω = n}, f (α (t + 1) ω) ∂μ = μ.real (B ∩ {ω | α t ω = n}) *
      ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * f y := by
  let A : Set Ω := B ∩ {ω | α t ω = n}; change ∫ ω in A, f (α (t + 1) ω) ∂μ = μ.real A * _
  by_cases hA0 : μ A = 0
  · rw [setIntegral_measure_zero _ hA0, Measure.real, hA0, ENNReal.toReal_zero, zero_mul]
  · let T : (ι → ℕ) → Set Ω := fun y ↦ A ∩ {ω | α (t + 1) ω = y}
    have hTm (y : ι → ℕ) : MeasurableSet (T y) :=
      ((ℱ.le t B hB).inter (eqConstMeasurable ((hproc.adapted t).mono (ℱ.le t) le_rfl) n)).inter
        (eqConstMeasurable ((hproc.adapted (t + 1)).mono (ℱ.le (t + 1)) le_rfl) y)
    have hTdisj : Pairwise (Function.onFun Disjoint T) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hUnion : (⋃ y : ι → ℕ, T y) = A := by ext ω; simp [T, Set.mem_iUnion]
    have hsum := hasSum_integral_iUnion hTm hTdisj (by rwa [hUnion])
    have hterm (y : ι → ℕ) : ∫ ω in T y, f (α (t + 1) ω) ∂μ =
        μ.real A * ((branchStepPMF p offspring n y).toReal * f y) := by
      rw [setIntegral_congr_fun (hTm y) fun ω hω ↦ by
          simp only [T, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω; rw [hω.2],
        setIntegral_const, smul_eq_mul]
      have hlaw : μ (T y) = μ A * branchStepPMF p offspring n y := hproc.branch_law t B hB n y
      rw [Measure.real, hlaw, ENNReal.toReal_mul]; simp only [Measure.real]; ring
    have hs_A :
        Summable fun y : ι → ℕ ↦ μ.real A * ((branchStepPMF p offspring n y).toReal * f y) :=
      hsum.summable.congr fun y ↦ hterm y
    have hA_real_ne : μ.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hA0, measure_ne_top μ A⟩
    have hs_y : Summable fun y : ι → ℕ ↦ (branchStepPMF p offspring n y).toReal * f y := by
      simpa [← mul_assoc, inv_mul_cancel₀ hA_real_ne, one_mul] using hs_A.mul_left (μ.real A)⁻¹
    conv_lhs => rw [← hUnion, integral_iUnion hTm hTdisj (by rwa [hUnion])]
    simp_rw [hterm]; exact hs_y.tsum_mul_left (μ.real A)

/-- Countable tower identity on `ℱ t`-measurable events `B` for `f (α (t + 1) ω)`. -/
theorem setIntegral_comp_succ_eq_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α : ℕ → Ω → (ι → ℕ)} (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {t : ℕ} {B : Set Ω} (hB : MeasurableSet[ℱ t] B) (f : (ι → ℕ) → ℝ)
    (hf : Integrable (fun ω ↦ f (α (t + 1) ω)) μ)
    (hg : Integrable (fun ω ↦ ∑' y, (branchStepPMF p offspring (α t ω) y).toReal * f y) μ) :
    ∫ ω in B, f (α (t + 1) ω) ∂μ =
      ∫ ω in B, (∑' y : ι → ℕ, (branchStepPMF p offspring (α t ω) y).toReal * f y) ∂μ := by
  let S : (ι → ℕ) → Set Ω := fun n ↦ B ∩ {ω | α t ω = n}
  have hSm (n : ι → ℕ) : MeasurableSet (S n) :=
    (ℱ.le t B hB).inter (eqConstMeasurable ((hproc.adapted t).mono (ℱ.le t) le_rfl) n)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  rw [← (show (⋃ n : ι → ℕ, S n) = B by ext ω; simp [S, Set.mem_iUnion]),
    integral_iUnion hSm hSdisj hf.integrableOn, integral_iUnion hSm hSdisj hg.integrableOn]
  refine tsum_congr fun n ↦ ?_
  rw [setIntegral_inter_eq_const_comp_succ_countable hproc hB n f hf.integrableOn,
    setIntegral_congr_fun (hSm n) fun ω hω ↦ by
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω; rw [hω.2],
    setIntegral_const, smul_eq_mul]

/-- One-step conditional second central moment bound along a countable-offspring stochastic
substitution process. -/
theorem integral_sq_dotProduct_succ_sub_mulVec_le_countable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α : ℕ → Ω → (ι → ℕ)}
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) (t : ℕ) (w : ι → ℝ) :
    let Cw := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ∑' k, (p i k).toReal * ((∑ j, (offspring i k j : ℝ) * w j) -
        ∑' k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * w j) ^ 2
    ∫ ω, ((∑ j, (α (t + 1) ω j : ℝ) * w j) -
        ∑ i, (α t ω i : ℝ) * ((countableOffspringMeanMatrix p offspring) *ᵥ w) i) ^ 2 ∂μ ≤
      Cw * ∫ ω, ∑ i, (α t ω i : ℝ) ∂μ := by
  intro Cw; have hsumm1 (i j : ι) := summable_of_summable_sq_pmf' (p i) (hsumm2 i j)
  let g : (ι → ℕ) → ℝ := fun y ↦ ∑ j, (y j : ℝ) * w j
  let m : (ι → ℕ) → ℝ :=
    fun n ↦ ∑ i, (n i : ℝ) * ((countableOffspringMeanMatrix p offspring) *ᵥ w) i
  let Y : Ω → ℝ := fun ω ↦ g (α (t + 1) ω); let Z : Ω → ℝ := fun ω ↦ m (α t ω)
  have hmem_dot (s : ℕ) (u : ι → ℝ) : MemLp (fun ω ↦ ∑ i, (α s ω i : ℝ) * u i) 2 μ := by
    have ht := memLp_two_sum_of_memLp_zero_countable hsumm2 hproc hL2 s
    have hm_s : Measurable (α s) := (hproc.adapted s).mono (ℱ.le s) le_rfl
    refine (ht.const_mul (∑ i, |u i|)).mono' ((Finset.measurable_sum _ fun i _ ↦
      (measurable_from_top.comp ((measurable_pi_apply i).comp hm_s)).mul_const (u i))
        |>.stronglyMeasurable.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm (|u i|)]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α s ω j)) (Finset.mem_univ i))
      (abs_nonneg _)
  have hf_le (n : ι → ℕ) :
      ∑' y : ι → ℕ, (branchStepPMF p offspring n y).toReal * (g y - m n) ^ 2 ≤
        Cw * ∑ i, (n i : ℝ) := by
    have hb := tsum_branchStepPMF_sq_sub_mean_le_countable p offspring hsumm2 n w
    dsimp only at hb; rwa [← tsum_branchStepPMF_mul_dotProduct_countable p offspring hsumm1 n w,
      tsum_branchStepPMF_mul_dotProduct_eq_mulVec_countable p offspring hsumm1 n w] at hb
  let S : (ι → ℕ) → Set Ω := fun n ↦ {ω | α t ω = n}
  have hSm (n : ι → ℕ) : MeasurableSet (S n) := ℱ.le t _ (eqConstMeasurable (hproc.adapted t) n)
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsub_int : Integrable (fun ω ↦ (Y ω - Z ω) ^ 2) μ :=
    ((hmem_dot (t + 1) w).sub (hmem_dot t _)).integrable_sq
  have hrhs_int : Integrable (fun ω ↦ Cw * ∑ i, (α t ω i : ℝ)) μ :=
    ((memLp_two_sum_of_memLp_zero_countable hsumm2 hproc hL2 t).integrable one_le_two).const_mul Cw
  change ∫ ω, (Y ω - Z ω) ^ 2 ∂μ ≤ _
  rw [← integral_const_mul, ← setIntegral_univ (f := fun ω ↦ (Y ω - Z ω) ^ 2),
    ← setIntegral_univ (f := fun ω ↦ Cw * ∑ i, (α t ω i : ℝ)),
    ← (show (⋃ n : ι → ℕ, S n) = Set.univ by ext ω; simp [S, Set.mem_iUnion]),
    integral_iUnion hSm hSdisj hsub_int.integrableOn,
    integral_iUnion hSm hSdisj hrhs_int.integrableOn]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (hasSum_integral_iUnion hSm hSdisj hsub_int.integrableOn).summable
    (hasSum_integral_iUnion hSm hSdisj hrhs_int.integrableOn).summable
  have hc1 : ∫ ω in S n, (Y ω - Z ω) ^ 2 ∂μ = ∫ ω in S n, (g (α (t + 1) ω) - m n) ^ 2 ∂μ :=
    setIntegral_congr_fun (hSm n) fun ω hω ↦ by simp only [S, mem_ofPred_eq] at hω; simp [Y, Z, hω]
  have hc1_int : IntegrableOn (fun ω ↦ (g (α (t + 1) ω) - m n) ^ 2) (Set.univ ∩ S n) μ := by
    rw [Set.univ_inter]; exact hsub_int.integrableOn.congr_fun (fun ω hω ↦ by
      simp only [S, mem_ofPred_eq] at hω; simp [Y, Z, hω]) (hSm n)
  have hstep := setIntegral_inter_eq_const_comp_succ_countable hproc
    (@MeasurableSet.univ Ω (ℱ t)) n (fun y ↦ (g y - m n) ^ 2) hc1_int
  simp only [Set.univ_inter] at hstep; rw [hc1, hstep, setIntegral_congr_fun (hSm n) fun ω hω ↦ by
    simp only [S, mem_ofPred_eq] at hω; rw [hω], setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hf_le n) ENNReal.toReal_nonneg

/-- Additive splitting of `canonicalSubstStep offspring t (m₁ + m₂) ω` into the first `m₁`
offspring blocks and the shifted `m₂` offspring blocks. -/
theorem canonicalSubstStep_add {ι : Type*} [Fintype ι] {κ : ι → Type*}
    (offspring : ∀ i, κ i → (ι → ℕ)) (t : ℕ) (m₁ m₂ : ι → ℕ)
    (ω : CanonicalSubstSample ι κ) :
    canonicalSubstStep offspring t (m₁ + m₂) ω =
      canonicalSubstStep offspring t m₁ ω +
        ∑ i : ι, ∑ r ∈ Finset.range (m₂ i), offspring i (ω (t, i, m₁ i + r) i) := by
  ext j; simp only [canonicalSubstStep_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_range_add,
    Finset.sum_add_distrib]

private lemma map_add_eq_addConvPMF_toMeasure_countable {Ω ι : Type*} [Finite ι]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → (ι → ℕ)} (hU : Measurable U) (hV : Measurable V) (hUV : U ⟂ᵢ[μ] V)
    {ν₁ ν₂ : PMF (ι → ℕ)} (hμU : μ.map U = ν₁.toMeasure) (hμV : μ.map V = ν₂.toMeasure) :
    μ.map (fun ω ↦ U ω + V ω) = (addConvPMF ν₁ ν₂).toMeasure := by
  classical
  refine measure_pi_nat_ext_countable fun z ↦ ?_
  have hS : MeasurableSet ({p : (ι → ℕ) × (ι → ℕ) | p.1 + p.2 = z}) :=
    (measurable_fst.add measurable_snd) (piNatSingletonMeasurable z)
  change (μ.map (U + V)) {z} = _; rw [Measure.map_apply (hU.add hV) (piNatSingletonMeasurable z)]
  change μ ((fun ω ↦ (U ω, V ω)) ⁻¹' {p : (ι → ℕ) × (ι → ℕ) | p.1 + p.2 = z}) = _
  rw [← Measure.map_apply (hU.prodMk hV) hS, hUV.map_prod_eq_prod_map_map hU.aemeasurable
    hV.aemeasurable, hμU, hμV, Measure.prod_apply hS]
  change ∫⁻ x, ν₂.toMeasure {y | x + y = z} ∂ν₁.toMeasure = _
  rw [lintegral_countable', PMF.toMeasure_apply_singleton _ _ (piNatSingletonMeasurable z),
    addConvPMF_def, PMF.bind_apply]
  refine tsum_congr fun x ↦ ?_
  rw [ν₁.toMeasure_apply_singleton x (piNatSingletonMeasurable x), mul_comm]; congr 1
  rw [PMF.toMeasure_apply_eq_tsum, PMF.map_apply]
  exact tsum_congr fun y ↦ by by_cases hxy : x + y = z <;> simp [hxy, eq_comm, Ne.symm]

private lemma map_canonicalSubstStep_eq_countable {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (t : ℕ) (n : ι → ℕ) :
    (canonicalSubstMeasure p).map (canonicalSubstStep offspring t n) =
      (branchStepPMF p offspring n).toMeasure := by
  classical
  let μ := canonicalSubstMeasure p
  let Z : ι → ℕ → CanonicalSubstSample ι κ → (ι → ℕ) := fun i r ω ↦ offspring i (ω (t, i, r) i)
  have hm_Z (i : ι) (r : ℕ) : Measurable (Z i r) := (measurable_of_countable (offspring i)).comp
    ((measurable_pi_apply i).comp (measurable_pi_apply (t, i, r)))
  have hlaw_Z (i : ι) (r : ℕ) : μ.map (Z i r) = ((p i).map (offspring i)).toMeasure := by
    have hm1 : Measurable (fun f : ∀ j, κ j ↦ f i) := measurable_pi_apply i
    have hm2 : Measurable (offspring i) := measurable_of_countable _
    change μ.map (((offspring i ∘ fun f : ∀ j, κ j ↦ f i) ∘ fun ω ↦ ω (t, i, r))) = _
    rw [← Measure.map_map (hm2.comp hm1) (measurable_pi_apply _),
      show μ.map (fun ω ↦ ω (t, i, r)) = Measure.pi (fun j ↦ (p j).toMeasure) by
        simpa [μ, canonicalSubstMeasure_def] using Measure.infinitePi_map_eval
          (fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun j ↦ (p j).toMeasure)) (t, i, r),
      ← Measure.map_map hm2 hm1, (measurePreserving_eval _ i).map_eq,
      ← (p i).toMeasure_map (offspring i) hm2]
  have hZ_indep : iIndepFun (fun q : ι × ℕ ↦ Z q.1 q.2) μ :=
    ((show iIndepFun (fun u (ω : CanonicalSubstSample ι κ) ↦ ω u) μ by
      simpa [μ, canonicalSubstMeasure_def] using
        iIndepFun_infinitePi (P := fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun j ↦ (p j).toMeasure))
          (X := fun _ f ↦ f) (fun _ ↦ measurable_id)).precomp
      (fun a b hab ↦ by simpa using hab : Function.Injective fun q : ι × ℕ ↦ (t, q.1, q.2))).comp
      (fun q f ↦ offspring q.1 (f q.1))
      fun q ↦ (measurable_of_countable (offspring q.1)).comp (measurable_pi_apply q.1)
  have hnat_law (i : ι) (m : ℕ) : μ.map (fun ω ↦ ∑ r ∈ Finset.range m, Z i r ω) =
      (natConvPMF m ((p i).map (offspring i))).toMeasure := by
    induction m with
    | zero => simp [Measure.map_const, PMF.toMeasure_pure]
    | succ m ih =>
      rw [show (fun ω ↦ ∑ r ∈ Finset.range (m + 1), Z i r ω) = fun ω ↦
        (∑ r ∈ Finset.range m, Z i r ω) + Z i m ω by ext ω j; simp [Finset.sum_range_succ],
        natConvPMF_succ]
      have hind : (fun ω ↦ ∑ r ∈ Finset.range m, Z i r ω) ⟂ᵢ[μ] Z i m := by
        rw [← (show (∑ r ∈ Finset.range m, Z i r) = fun ω ↦ ∑ r ∈ Finset.range m, Z i r ω by
          ext ω j; simp [Finset.sum_apply])]
        exact (hZ_indep.precomp (g := fun r : ℕ ↦ (i, r)) fun a b hab ↦ by simpa using hab)
          |>.indepFun_sum_range_succ (fun r ↦ hm_Z i r) m
      exact map_add_eq_addConvPMF_toMeasure_countable
        (Finset.measurable_sum _ fun r _ ↦ hm_Z i r) (hm_Z i m) hind ih (hlaw_Z i m)
  have hfold_law (s : Finset ι) : μ.map (fun ω ↦ ∑ i ∈ s, ∑ r ∈ Finset.range (n i), Z i r ω) =
      (s.fold addConvPMF (PMF.pure 0)
        fun i ↦ natConvPMF (n i) ((p i).map (offspring i))).toMeasure := by
    induction s using Finset.induction_on with
    | empty => simp [Measure.map_const, PMF.toMeasure_pure]
    | @insert a s ha ih =>
      rw [show (fun ω ↦ ∑ i ∈ insert a s, ∑ r ∈ Finset.range (n i), Z i r ω) = fun ω ↦
          (∑ r ∈ Finset.range (n a), Z a r ω) + ∑ i ∈ s, ∑ r ∈ Finset.range (n i), Z i r ω by
          ext ω j; simp [Finset.sum_insert ha], Finset.fold_insert ha]
      let S : Finset (ι × ℕ) :=
        (Finset.range (n a)).map ⟨fun r ↦ (a, r), fun _ _ h ↦ by simpa using h⟩
      let T : Finset (ι × ℕ) := s.biUnion fun i ↦
        (Finset.range (n i)).map ⟨fun r ↦ (i, r), fun _ _ h ↦ by simpa using h⟩
      have hST : Disjoint S T := Finset.disjoint_left.mpr fun q hqS hqT ↦ by
        simp only [S, T, Finset.mem_map, Finset.mem_range, Finset.mem_biUnion] at hqS hqT
        rcases hqS with ⟨_, _, rfl⟩; rcases hqT with ⟨i, hi, _, _, hiq⟩
        exact ha ((show i = a from congrArg Prod.fst hiq) ▸ hi)
      have hind_sum : (fun ω ↦ ∑ r ∈ Finset.range (n a), Z a r ω) ⟂ᵢ[μ]
          (fun ω ↦ ∑ i ∈ s, ∑ r ∈ Finset.range (n i), Z i r ω) := by
        rw [show (fun ω ↦ ∑ r ∈ Finset.range (n a), Z a r ω) =
            (fun f : S → (ι → ℕ) ↦ ∑ q : S, f q) ∘ (fun ω (q : S) ↦ Z q.val.1 q.val.2 ω) by
              ext ω j; simp only [Function.comp_apply, Finset.sum_apply]
              rw [Finset.sum_coe_sort S (fun q ↦ Z q.1 q.2 ω j), Finset.sum_map]; rfl,
          show (fun ω ↦ ∑ i ∈ s, ∑ r ∈ Finset.range (n i), Z i r ω) =
            (fun f : T → (ι → ℕ) ↦ ∑ q : T, f q) ∘ (fun ω (q : T) ↦ Z q.val.1 q.val.2 ω) by
              ext ω j; simp only [Function.comp_apply, Finset.sum_apply]
              rw [Finset.sum_coe_sort T (fun q ↦ Z q.1 q.2 ω j)]; dsimp only [T]
              rw [Finset.sum_biUnion fun i _ j' _ hij ↦ Finset.disjoint_left.mpr fun q hqi hqj ↦ by
                simp only [Finset.mem_map] at hqi hqj; rcases hqi with ⟨_, _, rfl⟩
                rcases hqj with ⟨_, _, hq⟩; exact hij (congrArg Prod.fst hq).symm]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_map]; rfl]
        exact (hZ_indep.indepFun_finset S T hST (fun q ↦ hm_Z q.1 q.2)).comp
          (Finset.measurable_sum _ fun q _ ↦ measurable_pi_apply q)
          (Finset.measurable_sum _ fun q _ ↦ measurable_pi_apply q)
      exact map_add_eq_addConvPMF_toMeasure_countable (Finset.measurable_sum _ fun r _ ↦ hm_Z a r)
        (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦ hm_Z i r)
        hind_sum (hnat_law a (n a)) ih
  exact branchStepPMF_def p offspring n ▸ hfold_law Finset.univ

/-- `canonicalSubstProcess offspring α₀` satisfies `IsStochasticSubstitutionProcess` for arbitrary
countable offspring choice spaces `[∀ i, Countable (κ i)]`. -/
theorem isStochasticSubstitutionProcess_canonicalSubstProcess_countable {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (α₀ : ι → ℕ) :
    IsStochasticSubstitutionProcess (canonicalSubstFiltration κ) (canonicalSubstMeasure p)
      p offspring (canonicalSubstProcess offspring α₀) := by
  classical
  let ℱ := canonicalSubstFiltration κ; let μ := canonicalSubstMeasure p
  let comapEval := fun u : ℕ × ι × ℕ ↦
    MeasurableSpace.comap (fun ω : CanonicalSubstSample ι κ ↦ ω u) inferInstance
  let 𝒢 : ℕ → MeasurableSpace (CanonicalSubstSample ι κ) :=
    fun t ↦ ⨆ u ∈ {u : ℕ × ι × ℕ | u.1 = t}, comapEval u
  have hm_step (t : ℕ) (n : ι → ℕ) : Measurable[𝒢 t] (canonicalSubstStep offspring t n) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦
      (measurable_of_countable (offspring i)).comp ((measurable_pi_apply i).comp
        (measurable_iff_comap_le.mpr (le_biSup comapEval
          (show (t, i, r) ∈ {u : ℕ × ι × ℕ | u.1 = t} from rfl))))
  have h𝒢_le (t : ℕ) : 𝒢 t ≤ ℱ (t + 1) := iSup₂_le fun u hu ↦
    le_biSup comapEval (by simp only [Set.mem_ofPred_eq] at hu ⊢; omega)
  have hadapt : ∀ t, Measurable[ℱ t] (canonicalSubstProcess offspring α₀ t) := fun t ↦ by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      refine measurable_of_piNat_singleton fun y ↦ ?_
      rw [show canonicalSubstProcess offspring α₀ (t + 1) ⁻¹' {y} = ⋃ n : ι → ℕ,
        ({ω | canonicalSubstProcess offspring α₀ t ω = n} ∩
          {ω | canonicalSubstStep offspring t n ω = y}) by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, canonicalSubstProcess_succ,
          Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hn, hy⟩ ↦ hn ▸ hy⟩]
      exact MeasurableSet.iUnion fun n ↦ (ℱ.mono t.le_succ _ (eqConstMeasurable ih n)).inter
        (h𝒢_le t _ (eqConstMeasurable (hm_step t n) y))
  have hcoord_indep : iIndep comapEval μ := by
    simpa [μ, canonicalSubstMeasure_def] using
      (iIndepFun_infinitePi (P := fun _ : ℕ × ι × ℕ ↦ Measure.pi (fun j ↦ (p j).toMeasure))
        (X := fun _ f ↦ f) (fun _ ↦ measurable_id)).iIndep
  refine ⟨hadapt, fun t B hB n y ↦ ?_⟩
  have hindep_FG : Indep (ℱ t) (𝒢 t) μ := indep_iSup_of_disjoint
    (fun u ↦ (measurable_pi_apply u).comap_le) hcoord_indep
    (Set.disjoint_left.mpr fun u hu1 hu2 ↦ lt_irrefl t (hu2 ▸ hu1))
  let A : Set (CanonicalSubstSample ι κ) := B ∩ {ω | canonicalSubstProcess offspring α₀ t ω = n}
  rw [show B ∩ {ω | canonicalSubstProcess offspring α₀ t ω = n} ∩
      {ω | canonicalSubstProcess offspring α₀ (t + 1) ω = y} =
      A ∩ {ω | canonicalSubstStep offspring t n ω = y} by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, canonicalSubstProcess_succ]
      exact ⟨fun ⟨⟨hBω, hn⟩, hy⟩ ↦ ⟨⟨hBω, hn⟩, hn ▸ hy⟩,
        fun ⟨⟨hBω, hn⟩, hy⟩ ↦ ⟨⟨hBω, hn⟩, hn ▸ hy⟩⟩,
    show μ (A ∩ {ω | canonicalSubstStep offspring t n ω = y}) =
      μ A * μ {ω | canonicalSubstStep offspring t n ω = y} by
      simpa using hindep_FG A {ω | canonicalSubstStep offspring t n ω = y}
        (hB.inter (eqConstMeasurable (hadapt t) n)) (eqConstMeasurable (hm_step t n) y)]
  congr 1; change μ (canonicalSubstStep offspring t n ⁻¹' {y}) = _
  rw [← Measure.map_apply ((hm_step t n).mono ((h𝒢_le t).trans (ℱ.le (t + 1))) le_rfl)
    (piNatSingletonMeasurable y), map_canonicalSubstStep_eq_countable,
    PMF.toMeasure_apply_singleton _ _ (piNatSingletonMeasurable y)]

end CountableProcess

/-! ### 4. Concrete infinite-support Fin 2 × ℕ witnesses -/

section Fin2CountableWitnesses

private def geomWitnessPMF (r : ℝ≥0) (hr : r < 1) : PMF ℕ :=
  ⟨fun k ↦ ((1 - r : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) ^ k, by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    have hpow : (fun k : ℕ ↦ (r : ℝ≥0∞) ^ k) = fun k ↦ ((r ^ k : ℝ≥0) : ℝ≥0∞) := by ext k; simp
    rw [ENNReal.tsum_mul_left, hpow, ← ENNReal.coe_tsum (NNReal.summable_geometric hr),
      NNReal.tsum_geometric hr, ← ENNReal.coe_mul, mul_inv_cancel₀ (tsub_pos_of_lt hr).ne',
      ENNReal.coe_one]⟩

private lemma geomWitnessPMF_ne_zero (r : ℝ≥0) (hr : r < 1) (hr0 : r ≠ 0) (k : ℕ) :
    geomWitnessPMF r hr k ≠ 0 :=
  mul_ne_zero (ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hr).ne')
    (pow_ne_zero k (ENNReal.coe_ne_zero.mpr hr0))

private lemma geomWitnessPMF_toReal (r : ℝ≥0) (hr : r < 1) (k : ℕ) :
    (geomWitnessPMF r hr k).toReal = (1 - (r : ℝ)) * (r : ℝ) ^ k := by
  change (((1 - r : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) ^ k).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow, ENNReal.coe_toReal,
    NNReal.coe_sub hr.le, NNReal.coe_one]

private lemma summable_geomWitness_sq (r : ℝ≥0) (hr : r < 1) :
    Summable fun k : ℕ ↦ (geomWitnessPMF r hr k).toReal * (k : ℝ) ^ 2 := by
  have hnorm : ‖(r : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg r.coe_nonneg]; exact mod_cast hr
  exact ((hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 - (r : ℝ))).congr
    fun k ↦ by rw [geomWitnessPMF_toReal]; ring

private lemma summable_geomWitness_coe (r : ℝ≥0) (hr : r < 1) :
    Summable fun k : ℕ ↦ (geomWitnessPMF r hr k).toReal * (k : ℝ) :=
  summable_of_summable_sq_pmf' (geomWitnessPMF r hr) (summable_geomWitness_sq r hr)

private lemma tsum_geomWitness_coe (r : ℝ≥0) (hr : r < 1) :
    ∑' k : ℕ, (geomWitnessPMF r hr k).toReal * (k : ℝ) = (r : ℝ) / (1 - (r : ℝ)) := by
  have hnorm : ‖(r : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg r.coe_nonneg]; exact mod_cast hr
  have h1 : ∑' k : ℕ, (geomWitnessPMF r hr k).toReal * (k : ℝ) =
      (1 - (r : ℝ)) * ∑' k : ℕ, (k : ℝ) * (r : ℝ) ^ k := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [geomWitnessPMF_toReal]; ring
  rw [h1, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  field_simp [sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hr : (r : ℝ) < 1))]

private lemma tsum_geomWitness_const (r : ℝ≥0) (hr : r < 1) (c : ℝ) :
    ∑' k : ℕ, (geomWitnessPMF r hr k).toReal * c = c := by
  rw [tsum_mul_right, tsum_pmf_toReal, one_mul]

private def fin2CountableProbs : ∀ _ : Fin 2, PMF ℕ
  | 0 => geomWitnessPMF (1 / 2) (by norm_num)
  | 1 => geomWitnessPMF (1 / 3) (by norm_num)

private def fin2CountableOffspring (i : Fin 2) (k : ℕ) (j : Fin 2) : ℕ :=
  if i.val = 0 then (if j.val = 0 then k + 1 else 1) else (if j.val = 0 then 1 else 2 * k + 1)

private lemma nontrivial_canonicalSubstSample_fin2_nat :
    Nontrivial (CanonicalSubstSample (Fin 2) (fun _ ↦ ℕ)) :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ zero_ne_one (congrFun (congrFun h (0, 0, 0)) 0)⟩

/-- Positive non-vacuity witness for countable-offspring multitype stochastic substitution:
`canonicalSubstProcess` on `Fin 2 × ℕ` with shifted geometric offspring laws realizes an
infinite-support, second-moment-summable stochastic substitution process with mean matrix
`[[2, 1], [1, 2]]`, integrable population at all `t`, and probabilities `2^{-(k+1)}`. -/
theorem exists_fin2_countable_isStochasticSubstitutionProcess :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 2, PMF ℕ)
      (offspring : ∀ _ : Fin 2, ℕ → (Fin 2 → ℕ)) (α : ℕ → Ω → (Fin 2 → ℕ)),
      IsStochasticSubstitutionProcess ℱ μ p offspring α ∧
      (∀ i : Fin 2, ((p i).map (offspring i)).support.Infinite) ∧
      (∀ i j : Fin 2, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2) ∧
      countableOffspringMeanMatrix p offspring =
        Matrix.of (fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2) ∧
      (∀ t, Integrable (fun ω ↦ ∑ i, (α t ω i : ℝ)) μ) ∧
      (∀ k : ℕ, μ {ω | α 1 ω = ![k + 1, 1]} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (k + 1)) := by
  let α₀ : Fin 2 → ℕ := Pi.single 0 1; let Ω := CanonicalSubstSample (Fin 2) (fun _ ↦ ℕ)
  let α := canonicalSubstProcess fin2CountableOffspring α₀
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess_countable
    fin2CountableProbs fin2CountableOffspring α₀
  have hsupp_p (i : Fin 2) (k : ℕ) : fin2CountableProbs i k ≠ 0 := by
    fin_cases i
    · exact geomWitnessPMF_ne_zero (1 / 2) (by norm_num) (by norm_num) k
    · exact geomWitnessPMF_ne_zero (1 / 3) (by norm_num) (by norm_num) k
  have hinf (i : Fin 2) :
      ((fin2CountableProbs i).map (fin2CountableOffspring i)).support.Infinite := by
    rw [PMF.support_map]
    refine Set.infinite_of_injective_forall_mem (fun a b hab ↦ ?_) fun k ↦ ⟨k, hsupp_p i k, rfl⟩
    fin_cases i
    · simpa [fin2CountableOffspring] using congrFun hab 0
    · simpa [fin2CountableOffspring] using congrFun hab 1
  have hsumm2 (i j : Fin 2) : Summable fun k ↦
      (fin2CountableProbs i k).toReal * (fin2CountableOffspring i k j : ℝ) ^ 2 := by
    fin_cases i <;> fin_cases j <;> dsimp only [fin2CountableProbs]
    · refine (((summable_geomWitness_sq (1 / 2) (by norm_num)).add
        ((summable_geomWitness_coe (1 / 2) (by norm_num)).mul_left 2)).add
        (summable_pmf_toReal (geomWitnessPMF (1 / 2) (by norm_num)))).congr fun k ↦ ?_
      simp [fin2CountableOffspring]; ring
    · exact (summable_pmf_toReal (geomWitnessPMF (1 / 2) (by norm_num))).congr fun k ↦ by
        simp [fin2CountableOffspring]
    · exact (summable_pmf_toReal (geomWitnessPMF (1 / 3) (by norm_num))).congr fun k ↦ by
        simp [fin2CountableOffspring]
    · refine (((summable_geomWitness_sq (1 / 3) (by norm_num)).mul_left 4).add
        (((summable_geomWitness_coe (1 / 3) (by norm_num)).mul_left 4).add
          (summable_pmf_toReal (geomWitnessPMF (1 / 3) (by norm_num))))).congr fun k ↦ ?_
      simp [fin2CountableOffspring]; ring
  have hsumm1 (i j : Fin 2) := summable_of_summable_sq_pmf' (fin2CountableProbs i) (hsumm2 i j)
  have hmean : countableOffspringMeanMatrix fin2CountableProbs fin2CountableOffspring =
      Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp only [countableOffspringMeanMatrix_apply, Matrix.of_apply, fin2CountableProbs]
    · have hc (k : ℕ) : (geomWitnessPMF (1 / 2) (by norm_num) k).toReal *
          (fin2CountableOffspring ⟨0, by decide⟩ k ⟨0, by decide⟩ : ℝ) =
          (geomWitnessPMF (1 / 2) (by norm_num) k).toReal * (k : ℝ) +
            (geomWitnessPMF (1 / 2) (by norm_num) k).toReal := by
        simp [fin2CountableOffspring]; ring
      simp_rw [hc]; rw [(summable_geomWitness_coe (1 / 2) (by norm_num)).tsum_add
        (summable_pmf_toReal _), tsum_geomWitness_coe, tsum_pmf_toReal]; norm_num
    · have hc (k : ℕ) : (geomWitnessPMF (1 / 2) (by norm_num) k).toReal *
          (fin2CountableOffspring ⟨0, by decide⟩ k ⟨1, by decide⟩ : ℝ) =
          (geomWitnessPMF (1 / 2) (by norm_num) k).toReal * 1 := by simp [fin2CountableOffspring]
      simp_rw [hc, tsum_geomWitness_const]
    · have hc (k : ℕ) : (geomWitnessPMF (1 / 3) (by norm_num) k).toReal *
          (fin2CountableOffspring ⟨1, by decide⟩ k ⟨0, by decide⟩ : ℝ) =
          (geomWitnessPMF (1 / 3) (by norm_num) k).toReal * 1 := by simp [fin2CountableOffspring]
      simp_rw [hc, tsum_geomWitness_const]
    · have hc (k : ℕ) : (geomWitnessPMF (1 / 3) (by norm_num) k).toReal *
          (fin2CountableOffspring ⟨1, by decide⟩ k ⟨1, by decide⟩ : ℝ) =
          2 * ((geomWitnessPMF (1 / 3) (by norm_num) k).toReal * (k : ℝ)) +
            (geomWitnessPMF (1 / 3) (by norm_num) k).toReal := by
        simp [fin2CountableOffspring]; ring
      simp_rw [hc]; rw [((summable_geomWitness_coe (1 / 3) (by norm_num)).mul_left 2).tsum_add
        (summable_pmf_toReal _), tsum_mul_left, tsum_geomWitness_coe, tsum_pmf_toReal]; norm_num
  have h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) (canonicalSubstMeasure fin2CountableProbs) := by
    simp only [α, canonicalSubstProcess_zero]; exact integrable_const _
  have hint (t : ℕ) :
      Integrable (fun ω ↦ ∑ i, (α t ω i : ℝ)) (canonicalSubstMeasure fin2CountableProbs) :=
    integrable_sum_of_integrable_zero_countable hsumm1 hproc h0 t
  have hlaw (k : ℕ) : canonicalSubstMeasure fin2CountableProbs {ω | α 1 ω = ![k + 1, 1]} =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (k + 1) := by
    have hb := hproc.branch_law 0 Set.univ .univ α₀ ![k + 1, 1]
    rw [show Set.univ ∩ {ω : Ω | α 0 ω = α₀} ∩ {ω : Ω | α 1 ω = ![k + 1, 1]} =
        {ω : Ω | α 1 ω = ![k + 1, 1]} by ext ω; simp [α],
      show Set.univ ∩ {ω : Ω | α 0 ω = α₀} = (Set.univ : Set Ω) by ext ω; simp [α],
      measure_univ, one_mul, branchStepPMF_single_one, PMF.map_apply] at hb
    rw [hb, tsum_eq_single k]
    · have heq : ![k + 1, 1] = fin2CountableOffspring 0 k := by
        ext j; fin_cases j <;> simp [fin2CountableOffspring]
      simp only [heq, ↓reduceIte]
      change ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ k = _
      have hsub : (1 - (1 / 2 : ℝ≥0) : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; norm_num
      rw [hsub, ← pow_succ']
    · intro k' hk'; have hne : ![k + 1, 1] ≠ fin2CountableOffspring 0 k' := fun h ↦
        hk' (by simpa [fin2CountableOffspring] using (congrFun h 0).symm)
      simp only [hne, ↓reduceIte]
  exact ⟨Ω, nontrivial_canonicalSubstSample_fin2_nat, inferInstance, canonicalSubstFiltration _,
    canonicalSubstMeasure fin2CountableProbs, inferInstance, fin2CountableProbs,
    fin2CountableOffspring, α, hproc, hinf, hsumm2, hmean, hint, hlaw⟩

/-- Negative sharpness witness for countable-offspring multitype stochastic substitution: the
constant adapted process `α t ω = Pi.single 0 1` violates `IsStochasticSubstitutionProcess` for
the infinite-support `Fin 2 × ℕ` mechanism. -/
theorem exists_fin2_countable_not_isStochasticSubstitutionProcess :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 2, PMF ℕ)
      (offspring : ∀ _ : Fin 2, ℕ → (Fin 2 → ℕ)) (α : ℕ → Ω → (Fin 2 → ℕ)),
      (∀ t, Measurable[ℱ t] (α t)) ∧ ¬ IsStochasticSubstitutionProcess ℱ μ p offspring α := by
  let α₀ : Fin 2 → ℕ := Pi.single 0 1; let Ω := CanonicalSubstSample (Fin 2) (fun _ ↦ ℕ)
  let α : ℕ → Ω → (Fin 2 → ℕ) := fun _ _ ↦ α₀
  refine ⟨Ω, nontrivial_canonicalSubstSample_fin2_nat, inferInstance, canonicalSubstFiltration _,
    canonicalSubstMeasure fin2CountableProbs, inferInstance, fin2CountableProbs,
    fin2CountableOffspring, α, fun _ ↦ measurable_const, fun hproc ↦ ?_⟩
  have hb := hproc.branch_law 0 Set.univ .univ α₀ α₀
  rw [show Set.univ ∩ {ω : Ω | α 0 ω = α₀} ∩ {ω : Ω | α 1 ω = α₀} = (Set.univ : Set Ω) by
      ext ω; simp [α], show Set.univ ∩ {ω : Ω | α 0 ω = α₀} = (Set.univ : Set Ω) by ext ω; simp [α],
    measure_univ, one_mul, branchStepPMF_single_one, PMF.map_apply] at hb
  have hzero (k : ℕ) : α₀ ≠ fin2CountableOffspring 0 k := fun h ↦ by
    have h1 := congrFun h 1
    change (Pi.single 0 1 : Fin 2 → ℕ) 1 = fin2CountableOffspring 0 k 1 at h1
    norm_num [Pi.single_apply, fin2CountableOffspring] at h1
  simp [hzero] at hb

end Fin2CountableWitnesses

end ProbabilityTheory
