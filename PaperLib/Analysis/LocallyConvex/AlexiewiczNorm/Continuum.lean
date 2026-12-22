module

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Decomposition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Sequence and Integral Alexiewicz Norms

Extends `PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic` and
`PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Decomposition` with:
1. the discrete sequence Alexiewicz norm `PaperLib.MeasureTheory.alexiewiczSeqNorm` on `ℕ →₀ ℝ`;
2. the damped integral primitive `PaperLib.MeasureTheory.dampedIntegral` and integral Alexiewicz
   discrepancy and norm `PaperLib.MeasureTheory.integralAlexiewiczDiscrepancy` /
   `PaperLib.MeasureTheory.integralAlexiewiczNorm` on compactly supported interval-integrable
   functions;
3. concrete sharpness, growth-separation, and unit-decomposition examples.

## Main definitions

* `PaperLib.MeasureTheory.seqToSpikeTrain`, `PaperLib.MeasureTheory.dampedSeqPartialSum`,
  `PaperLib.MeasureTheory.alexiewiczSeqNorm`: discrete sequence embedding, causal damped partial
  sums, and discrete sequence Alexiewicz norm on `ℕ →₀ ℝ`.
* `PaperLib.MeasureTheory.dampedIntegral`, `PaperLib.MeasureTheory.integralAlexiewiczDiscrepancy`,
  `PaperLib.MeasureTheory.integralAlexiewiczNorm`: exponentially damped integral primitive, hybrid
  discrepancy, and integral Alexiewicz norm.

## Main results

* `PaperLib.MeasureTheory.alexiewiczSeqNorm_add_le`,
  `PaperLib.MeasureTheory.alexiewiczSeqNorm_eq_alexiewiczNorm`: subadditivity and isometric
  identification with the impulse-train Alexiewicz norm.
* `PaperLib.MeasureTheory.continuousOn_dampedIntegral`,
  `PaperLib.MeasureTheory.dampedIntegral_hasDerivAt_of_continuousAt`,
  `PaperLib.MeasureTheory.integralAlexiewiczNorm_eq_max_Icc`,
  `PaperLib.MeasureTheory.integralAlexiewiczNorm_le_integral`: continuity, differentiability,
  compact-interval attainment, and `L¹` bound for damped primitives.

## References

* Russell A. Gordon, *The Integrals of Lebesgue, Denjoy, Perron, and Henstock*,
  Graduate Studies in Mathematics, vol. 4, American Mathematical Society, 1994,
  DOI: 10.1090/gsm/004.
* Erik Talvila, *The regulated primitive integral*, Illinois Journal of Mathematics 53 (2009),
  no. 4, 1187–1219, DOI: 10.1215/ijm/1290435346.
* Bernhard A. Moser, Michael Lunglmayr, *Spiking Neural Networks in the Alexiewicz Topology: A
  New Perspective on Analysis and Error Bounds*, arXiv:2305.05772 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Finset Function Set Filter Topology
open scoped ENNReal NNReal Interval

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

private lemma sum_filter_le_eq_of_subset {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (u : α →₀ ℝ) {S : Finset α} (hS : u.support ⊆ S) (n : α) (g : α → ℝ → M)
    (hg : ∀ k, g k 0 = 0) :
    ∑ k ∈ u.support.filter (· ≤ n), g k (u k) = ∑ k ∈ S.filter (· ≤ n), g k (u k) := by
  refine Finset.sum_subset (Finset.filter_subset_filter _ hS) fun k hk hnk ↦ ?_
  have hnot : k ∉ u.support := fun hm ↦
    hnk (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hk).2⟩)
  rw [Finsupp.notMem_support_iff.mp hnot, hg k]

/-! ### Discrete sequence Alexiewicz norm -/

/-- Embed `u : ℕ →₀ ℝ` into `ℝ →₀ ℝ` via `n ↦ (n : ℝ)`. -/
noncomputable def seqToSpikeTrain (u : ℕ →₀ ℝ) : ℝ →₀ ℝ := u.mapDomain Nat.cast

theorem seqToSpikeTrain_def (u : ℕ →₀ ℝ) : seqToSpikeTrain u = u.mapDomain Nat.cast := by rfl

@[simp] theorem seqToSpikeTrain_zero : seqToSpikeTrain 0 = 0 := by simp [seqToSpikeTrain_def]

@[simp] theorem seqToSpikeTrain_single (k : ℕ) (a : ℝ) :
    seqToSpikeTrain (Finsupp.single k a) = Finsupp.single (k : ℝ) a := by simp [seqToSpikeTrain_def]

theorem seqToSpikeTrain_add (u₁ u₂ : ℕ →₀ ℝ) :
    seqToSpikeTrain (u₁ + u₂) = seqToSpikeTrain u₁ + seqToSpikeTrain u₂ := by
  simp [seqToSpikeTrain_def, Finsupp.mapDomain_add]

theorem seqToSpikeTrain_smul (c : ℝ) (u : ℕ →₀ ℝ) :
    seqToSpikeTrain (c • u) = c • seqToSpikeTrain u := by exact Finsupp.mapDomain_smul c u

theorem seqToSpikeTrain_neg (u : ℕ →₀ ℝ) : seqToSpikeTrain (-u) = -seqToSpikeTrain u := by
  rw [← neg_one_smul ℝ u, seqToSpikeTrain_smul, neg_one_smul]

theorem seqToSpikeTrain_sub (u₁ u₂ : ℕ →₀ ℝ) :
    seqToSpikeTrain (u₁ - u₂) = seqToSpikeTrain u₁ - seqToSpikeTrain u₂ := by
  rw [sub_eq_add_neg, seqToSpikeTrain_add, seqToSpikeTrain_neg, sub_eq_add_neg]

@[simp] theorem seqToSpikeTrain_apply_natCast (u : ℕ →₀ ℝ) (n : ℕ) :
    seqToSpikeTrain u (n : ℝ) = u n := by
  exact Finsupp.mapDomain_apply_of_injective Nat.cast_injective u n

theorem seqToSpikeTrain_support (u : ℕ →₀ ℝ) :
    (seqToSpikeTrain u).support = u.support.image Nat.cast := by
  exact Finsupp.mapDomain_support_of_injective Nat.cast_injective u

/-- Causal damped partial sum `∑ k ≤ n, u k * β ^ (n - k)` of `u : ℕ →₀ ℝ`. -/
noncomputable def dampedSeqPartialSum (β : ℝ) (u : ℕ →₀ ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ u.support.filter (· ≤ n), u k * β ^ (n - k)

theorem dampedSeqPartialSum_def (β : ℝ) (u : ℕ →₀ ℝ) (n : ℕ) :
    dampedSeqPartialSum β u n = ∑ k ∈ u.support.filter (· ≤ n), u k * β ^ (n - k) := by rfl

@[simp, grind =] theorem dampedSeqPartialSum_zero (β : ℝ) (n : ℕ) :
    dampedSeqPartialSum β 0 n = 0 := by simp [dampedSeqPartialSum_def]

theorem dampedSeqPartialSum_eq_sum_finset (β : ℝ) {u : ℕ →₀ ℝ} {S : Finset ℕ}
    (hS : u.support ⊆ S) (n : ℕ) :
    dampedSeqPartialSum β u n = ∑ k ∈ S.filter (· ≤ n), u k * β ^ (n - k) := by
  exact sum_filter_le_eq_of_subset u hS n (fun k a ↦ a * β ^ (n - k)) (fun _ ↦ zero_mul _)

theorem dampedSeqPartialSum_add (β : ℝ) (u₁ u₂ : ℕ →₀ ℝ) (n : ℕ) :
    dampedSeqPartialSum β (u₁ + u₂) n =
      dampedSeqPartialSum β u₁ n + dampedSeqPartialSum β u₂ n := by
  rw [dampedSeqPartialSum_eq_sum_finset β Finsupp.support_add,
    dampedSeqPartialSum_eq_sum_finset β Finset.subset_union_left,
    dampedSeqPartialSum_eq_sum_finset β Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_apply, add_mul]

theorem dampedSeqPartialSum_neg (β : ℝ) (u : ℕ →₀ ℝ) (n : ℕ) :
    dampedSeqPartialSum β (-u) n = -dampedSeqPartialSum β u n := by
  rw [dampedSeqPartialSum_eq_sum_finset β (Finsupp.support_neg _).subset, dampedSeqPartialSum_def,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_apply, neg_mul]

theorem dampedSeqPartialSum_sub (β : ℝ) (u₁ u₂ : ℕ →₀ ℝ) (n : ℕ) :
    dampedSeqPartialSum β (u₁ - u₂) n =
      dampedSeqPartialSum β u₁ n - dampedSeqPartialSum β u₂ n := by
  rw [sub_eq_add_neg, dampedSeqPartialSum_add, dampedSeqPartialSum_neg, sub_eq_add_neg]

theorem dampedSeqPartialSum_smul (β c : ℝ) (u : ℕ →₀ ℝ) (n : ℕ) :
    dampedSeqPartialSum β (c • u) n = c * dampedSeqPartialSum β u n := by
  rw [dampedSeqPartialSum_eq_sum_finset β Finsupp.support_smul, dampedSeqPartialSum_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, smul_eq_mul, mul_assoc]

@[simp, grind =] theorem dampedSeqPartialSum_single (β : ℝ) (k : ℕ) (a : ℝ) (n : ℕ) :
    dampedSeqPartialSum β (Finsupp.single k a) n = if k ≤ n then a * β ^ (n - k) else 0 := by
  rw [dampedSeqPartialSum_eq_sum_finset β Finsupp.support_single_subset]
  split_ifs with hkn <;> simp [Finset.filter_singleton, hkn]

theorem dampedSeqPartialSum_step (β : ℝ) (u : ℕ →₀ ℝ) (n : ℕ) :
    dampedSeqPartialSum β u (n + 1) = β * dampedSeqPartialSum β u n + u (n + 1) := by
  let S := insert (n + 1) u.support
  have hpart : S.filter (· ≤ n + 1) = insert (n + 1) (S.filter (· ≤ n)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_insert, S]; constructor
    · rintro ⟨rfl | hk, hle⟩
      · exact Or.inl rfl
      · exact (eq_or_lt_of_le hle).elim Or.inl fun hlt ↦
          Or.inr ⟨Or.inr hk, Nat.lt_succ_iff.mp hlt⟩
    · rintro (rfl | ⟨hk, hle⟩)
      · exact ⟨Or.inl rfl, le_rfl⟩
      · exact ⟨hk, hle.trans (Nat.le_succ n)⟩
  rw [dampedSeqPartialSum_eq_sum_finset β (Finset.subset_insert _ _) (n + 1),
    dampedSeqPartialSum_eq_sum_finset β (Finset.subset_insert _ _) n, hpart,
    Finset.sum_insert, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum, add_comm]
  · refine congrArg (· + _) ?_
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Nat.sub_add_comm (Finset.mem_filter.mp hk).2, pow_succ]; ring
  · simp [Finset.mem_filter]

theorem dampedSeqPartialSum_eq_mul_of_disjoint (β : ℝ) (u : ℕ →₀ ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hdisj : ∀ k ∈ u.support, k ≤ m ∨ n < k) :
    dampedSeqPartialSum β u n = β ^ (n - m) * dampedSeqPartialSum β u m := by
  have hfilt : u.support.filter (· ≤ n) = u.support.filter (· ≤ m) := by
    ext k; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hk, hkn⟩ ↦ ⟨hk, (hdisj k hk).elim id fun h ↦ absurd hkn (not_le_of_gt h)⟩,
      fun ⟨hk, hkm⟩ ↦ ⟨hk, hkm.trans hmn⟩⟩
  rw [dampedSeqPartialSum_def, hfilt, dampedSeqPartialSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [← Nat.sub_add_sub_cancel hmn (Finset.mem_filter.mp hk).2, pow_add]; ring

private lemma dampedKernel_natCast_eq_pow (α : ℝ≥0∞) (m : ℕ) :
    dampedKernel α (m : ℝ) = (dampedKernel α 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, dampedKernel_add α (Nat.cast_nonneg m) zero_le_one, ih, pow_succ]

theorem dampedSeqPartialSum_eq_dampedPartialSum (α : ℝ≥0∞) (u : ℕ →₀ ℝ) (n : ℕ) :
    dampedSeqPartialSum (dampedKernel α 1) u n =
      dampedPartialSum α (seqToSpikeTrain u) (n : ℝ) := by
  rw [dampedSeqPartialSum_def, dampedPartialSum_def, seqToSpikeTrain_support]
  refine Finset.sum_bij (fun k _ ↦ (k : ℝ))
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hk).1,
        Nat.cast_le.mpr (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ Nat.cast_injective h)
    (fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨ht_img, htn⟩
      rcases Finset.mem_image.mp ht_img with ⟨k, hk_supp, rfl⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨hk_supp, Nat.cast_le.mp htn⟩, rfl⟩)
    (fun k hk ↦ by
      rw [seqToSpikeTrain_apply_natCast, ← Nat.cast_sub (Finset.mem_filter.mp hk).2,
        dampedKernel_natCast_eq_pow])

/-- Discrete sequence Alexiewicz norm `max_{n ∈ u.support} |dampedSeqPartialSum β u n|`. -/
noncomputable def alexiewiczSeqNorm (β : ℝ) (u : ℕ →₀ ℝ) : ℝ :=
  if h : u.support.Nonempty then
    (u.support.image fun n ↦ |dampedSeqPartialSum β u n|).max' (h.image _) else 0

theorem alexiewiczSeqNorm_def (β : ℝ) (u : ℕ →₀ ℝ) :
    alexiewiczSeqNorm β u = if h : u.support.Nonempty then
      (u.support.image fun n ↦ |dampedSeqPartialSum β u n|).max' (h.image _) else 0 := by rfl

@[simp, grind =] theorem alexiewiczSeqNorm_zero (β : ℝ) : alexiewiczSeqNorm β 0 = 0 := by
  simp [alexiewiczSeqNorm_def]

@[simp, grind =] theorem alexiewiczSeqNorm_single (β : ℝ) (k : ℕ) (a : ℝ) :
    alexiewiczSeqNorm β (Finsupp.single k a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (Finsupp.single k a).support = {k} := Finsupp.support_single k ha
    rw [alexiewiczSeqNorm_def]; split_ifs with hne
    · simp [hsupp]
    · exact False.elim (hne ⟨k, hsupp ▸ Finset.mem_singleton_self k⟩)

theorem alexiewiczSeqNorm_nonneg (β : ℝ) (u : ℕ →₀ ℝ) : 0 ≤ alexiewiczSeqNorm β u := by
  rw [alexiewiczSeqNorm_def]; split_ifs with h
  · obtain ⟨n, hn⟩ := h
    exact (abs_nonneg _).trans
      (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun m ↦ |dampedSeqPartialSum β u m|) hn))
  · exact le_rfl

theorem abs_dampedSeqPartialSum_le_alexiewiczSeqNorm {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (u : ℕ →₀ ℝ) (n : ℕ) : |dampedSeqPartialSum β u n| ≤ alexiewiczSeqNorm β u := by
  by_cases hfilt : (u.support.filter (· ≤ n)).Nonempty
  · let m₀ := (u.support.filter (· ≤ n)).max' hfilt
    have hm₀_mem := Finset.max'_mem _ hfilt; have hm₀_supp := (Finset.mem_filter.mp hm₀_mem).1
    have hdisj : ∀ k ∈ u.support, k ≤ m₀ ∨ n < k := fun k hk ↦
      (le_or_gt k n).imp (fun hkn ↦ Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hk, hkn⟩)) id
    rw [dampedSeqPartialSum_eq_mul_of_disjoint β u (Finset.mem_filter.mp hm₀_mem).2 hdisj,
      abs_mul, abs_of_nonneg (pow_nonneg hβ0 _)]
    have hm₀_norm : |dampedSeqPartialSum β u m₀| ≤ alexiewiczSeqNorm β u := by
      rw [alexiewiczSeqNorm_def]; split_ifs with hne
      · exact Finset.le_max' _ _
          (Finset.mem_image_of_mem (fun k ↦ |dampedSeqPartialSum β u k|) hm₀_supp)
      · exact False.elim (hne ⟨m₀, hm₀_supp⟩)
    calc β ^ (n - m₀) * |dampedSeqPartialSum β u m₀| ≤ 1 * |dampedSeqPartialSum β u m₀| :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hβ0 hβ1) (abs_nonneg _)
      _ ≤ alexiewiczSeqNorm β u := by rwa [one_mul]
  · rw [dampedSeqPartialSum_def, Finset.not_nonempty_iff_eq_empty.mp hfilt, Finset.sum_empty,
      abs_zero]; exact alexiewiczSeqNorm_nonneg β u

theorem alexiewiczSeqNorm_le_iff {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {u : ℕ →₀ ℝ} {r : ℝ} :
    alexiewiczSeqNorm β u ≤ r ↔ ∀ n : ℕ, |dampedSeqPartialSum β u n| ≤ r := by
  refine ⟨fun h n ↦ (abs_dampedSeqPartialSum_le_alexiewiczSeqNorm hβ0 hβ1 u n).trans h, fun h ↦ ?_⟩
  rw [alexiewiczSeqNorm_def]; split_ifs with hne
  · rw [Finset.max'_le_iff]; rintro y hy; rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩; exact h n
  · exact (abs_nonneg _).trans (h 0)

theorem alexiewiczSeqNorm_lt_iff {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {u : ℕ →₀ ℝ} {r : ℝ} :
    alexiewiczSeqNorm β u < r ↔ ∀ n : ℕ, |dampedSeqPartialSum β u n| < r := by
  refine ⟨fun h n ↦ (abs_dampedSeqPartialSum_le_alexiewiczSeqNorm hβ0 hβ1 u n).trans_lt h, ?_⟩
  intro h; rw [alexiewiczSeqNorm_def]; split_ifs with hne
  · rw [Finset.max'_lt_iff]; rintro y hy; rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩; exact h n
  · exact (abs_nonneg _).trans_lt (h 0)

theorem alexiewiczSeqNorm_eq_sup_finset {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {u : ℕ →₀ ℝ}
    {S : Finset ℕ} (hS : u.support ⊆ S) (hSne : S.Nonempty) :
    alexiewiczSeqNorm β u = (S.image fun n ↦ |dampedSeqPartialSum β u n|).max' (hSne.image _) := by
  refine le_antisymm ?_ ?_
  · rw [alexiewiczSeqNorm_def]; split_ifs with hne
    · rw [Finset.max'_le_iff]; rintro y hy; rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      exact Finset.le_max' _ _
        (Finset.mem_image_of_mem (fun k ↦ |dampedSeqPartialSum β u k|) (hS hn))
    · obtain ⟨n, hn⟩ := hSne
      exact (abs_nonneg _).trans
        (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k ↦ |dampedSeqPartialSum β u k|) hn))
  · rw [Finset.max'_le_iff]; rintro y hy; rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
    exact abs_dampedSeqPartialSum_le_alexiewiczSeqNorm hβ0 hβ1 u n

@[simp, grind =] theorem alexiewiczSeqNorm_eq_zero {β : ℝ} {u : ℕ →₀ ℝ} :
    alexiewiczSeqNorm β u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ alexiewiczSeqNorm_zero β⟩; by_contra hne
  have hsupp : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let k₀ := u.support.min' hsupp; have hk₀_mem := u.support.min'_mem hsupp
  have hfilt : u.support.filter (· ≤ k₀) = {k₀} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hn, hnk⟩ ↦ le_antisymm hnk (u.support.min'_le n hn), fun hn ↦ ⟨hn ▸ hk₀_mem, hn.le⟩⟩
  have hval : dampedSeqPartialSum β u k₀ = u k₀ := by
    rw [dampedSeqPartialSum_def, hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
  have hle0 : |dampedSeqPartialSum β u k₀| ≤ 0 := by
    rw [alexiewiczSeqNorm_def, dite_eq_left hsupp] at h
    linarith [Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun k ↦ |dampedSeqPartialSum β u k|) hk₀_mem)]
  rw [hval, abs_nonpos_iff] at hle0; exact (Finsupp.mem_support_iff.mp hk₀_mem) hle0

@[simp, grind =] theorem alexiewiczSeqNorm_neg (β : ℝ) (u : ℕ →₀ ℝ) :
    alexiewiczSeqNorm β (-u) = alexiewiczSeqNorm β u := by
  rw [alexiewiczSeqNorm_def, alexiewiczSeqNorm_def, Finsupp.support_neg]; split_ifs with hne
  · congr 1; exact Finset.image_congr fun n _ ↦ by rw [dampedSeqPartialSum_neg, abs_neg]
  · rfl

theorem alexiewiczSeqNorm_smul (β c : ℝ) (u : ℕ →₀ ℝ) :
    alexiewiczSeqNorm β (c • u) = |c| * alexiewiczSeqNorm β u := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [alexiewiczSeqNorm_def, alexiewiczSeqNorm_def, Finsupp.support_smul_eq hc]
    split_ifs with hne
    · have himg : ((u.support.image fun n ↦ |dampedSeqPartialSum β (c • u) n|)) =
          (u.support.image fun n ↦ |dampedSeqPartialSum β u n|).image (|c| * ·) := by
        rw [Finset.image_image]
        exact Finset.image_congr fun n _ ↦ by
          dsimp only [Function.comp_def]; rw [dampedSeqPartialSum_smul, abs_mul]
      simp_rw [himg]
      exact (Monotone.map_finset_max' (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (abs_nonneg c))
        (hne.image _)).symm
    · rw [mul_zero]

theorem alexiewiczSeqNorm_add_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (u₁ u₂ : ℕ →₀ ℝ) :
    alexiewiczSeqNorm β (u₁ + u₂) ≤ alexiewiczSeqNorm β u₁ + alexiewiczSeqNorm β u₂ :=
  (alexiewiczSeqNorm_le_iff hβ0 hβ1).mpr fun n ↦ by
    rw [dampedSeqPartialSum_add]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_dampedSeqPartialSum_le_alexiewiczSeqNorm hβ0 hβ1 u₁ n)
        (abs_dampedSeqPartialSum_le_alexiewiczSeqNorm hβ0 hβ1 u₂ n))

theorem alexiewiczSeqNorm_eq_alexiewiczNorm (α : ℝ≥0∞) (u : ℕ →₀ ℝ) :
    alexiewiczSeqNorm (dampedKernel α 1) u = alexiewiczNorm α (seqToSpikeTrain u) := by
  have hsupp_eq : (seqToSpikeTrain u).support.Nonempty ↔ u.support.Nonempty := by
    rw [seqToSpikeTrain_support, Finset.image_nonempty]
  by_cases hu : u.support.Nonempty
  · have hs : (seqToSpikeTrain u).support.Nonempty := hsupp_eq.mpr hu
    rw [alexiewiczSeqNorm_def, alexiewiczNorm_def, dite_eq_left hu, dite_eq_left hs]
    have himg : (seqToSpikeTrain u).support.image
          (fun t ↦ |dampedPartialSum α (seqToSpikeTrain u) t|) =
        u.support.image (fun n ↦ |dampedSeqPartialSum (dampedKernel α 1) u n|) := by
      rw [seqToSpikeTrain_support, Finset.image_image]
      exact Finset.image_congr fun n _ ↦ by
        dsimp only [Function.comp_def]; rw [dampedSeqPartialSum_eq_dampedPartialSum]
    simp_rw [himg]
  · have hs : ¬(seqToSpikeTrain u).support.Nonempty := fun h ↦ hu (hsupp_eq.mp h)
    rw [alexiewiczSeqNorm_def, alexiewiczNorm_def, dite_eq_right hu, dite_eq_right hs]

/-! ### Integral Alexiewicz norm and damped primitives -/

/-- Causal exponentially damped integral primitive. -/
noncomputable def dampedIntegral (α : ℝ≥0∞) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, dampedKernel α (t - s) * f s

theorem dampedIntegral_def (α : ℝ≥0∞) (f : ℝ → ℝ) (t : ℝ) :
    dampedIntegral α f t = ∫ s in (0 : ℝ)..t, dampedKernel α (t - s) * f s := by rfl

@[simp] theorem dampedIntegral_zero (α : ℝ≥0∞) (t : ℝ) : dampedIntegral α 0 t = 0 := by
  simp [dampedIntegral_def]

@[simp] theorem dampedIntegral_top_param (f : ℝ → ℝ) (t : ℝ) : dampedIntegral ⊤ f t = 0 := by
  rw [dampedIntegral_def]; refine intervalIntegral.integral_zero_ae ?_
  have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
  filter_upwards [hne] with s hst _
  rw [dampedKernel_top, ite_eq_right (sub_ne_zero.mpr hst.symm), zero_mul]

theorem dampedIntegral_zero_param (f : ℝ → ℝ) (t : ℝ) :
    dampedIntegral 0 f t = ∫ s in (0 : ℝ)..t, f s := by simp [dampedIntegral_def]

theorem intervalIntegrable_dampedKernel_mul (α : ℝ≥0∞) (t : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ dampedKernel α (t - s) * f s) volume a b := by
  by_cases hα : α = ⊤
  · subst hα; refine (IntervalIntegrable.zero (μ := volume) (a := a) (b := b)).congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne] with s hst
    rw [dampedKernel_top, ite_eq_right (sub_ne_zero.mpr hst.symm), zero_mul]; rfl
  · have hcont : Continuous fun s : ℝ ↦ dampedKernel α (t - s) := by
      simp_rw [dampedKernel_of_ne_top hα]; continuity
    exact hf.continuousOn_mul hcont.continuousOn

theorem dampedIntegral_add (α : ℝ≥0∞) {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (hf₁ : IntervalIntegrable f₁ volume 0 t) (hf₂ : IntervalIntegrable f₂ volume 0 t) :
    dampedIntegral α (f₁ + f₂) t = dampedIntegral α f₁ t + dampedIntegral α f₂ t := by
  simp_rw [dampedIntegral_def, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add
    (intervalIntegrable_dampedKernel_mul α t hf₁) (intervalIntegrable_dampedKernel_mul α t hf₂)

theorem dampedIntegral_neg (α : ℝ≥0∞) (f : ℝ → ℝ) (t : ℝ) :
    dampedIntegral α (-f) t = -dampedIntegral α f t := by
  simp_rw [dampedIntegral_def, Pi.neg_apply, mul_neg, intervalIntegral.integral_neg]

theorem dampedIntegral_sub (α : ℝ≥0∞) {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (hf₁ : IntervalIntegrable f₁ volume 0 t) (hf₂ : IntervalIntegrable f₂ volume 0 t) :
    dampedIntegral α (f₁ - f₂) t = dampedIntegral α f₁ t - dampedIntegral α f₂ t := by
  rw [sub_eq_add_neg, dampedIntegral_add α hf₁ hf₂.neg, dampedIntegral_neg, sub_eq_add_neg]

theorem dampedIntegral_smul (α : ℝ≥0∞) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    dampedIntegral α (c • f) t = c * dampedIntegral α f t := by
  simp_rw [dampedIntegral_def, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    intervalIntegral.integral_const_mul]

theorem dampedIntegral_step (α : ℝ≥0∞) {f : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hf : IntervalIntegrable f volume 0 t) :
    dampedIntegral α f t = dampedKernel α (t - s) * dampedIntegral α f s +
      ∫ u in s..t, dampedKernel α (t - u) * f u := by
  have hf0s := hf.mono_set (uIcc_subset_uIcc_left
    (by rw [uIcc_of_le (hs.trans hst)]; exact ⟨hs, hst⟩))
  have hfst := hf.mono_set (uIcc_subset_uIcc_right
    (by rw [uIcc_of_le (hs.trans hst)]; exact ⟨hs, hst⟩))
  rw [dampedIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_dampedKernel_mul α t hf0s) (intervalIntegrable_dampedKernel_mul α t hfst)]
  congr 1; rw [dampedIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [uIcc_of_le hs] at hu
  rw [show t - u = (t - s) + (s - u) by ring,
    dampedKernel_add α (sub_nonneg.mpr hst) (sub_nonneg.mpr hu.2), mul_assoc]

theorem dampedIntegral_eq_mul_exp {α : ℝ≥0∞} (hα : α ≠ ⊤) (f : ℝ → ℝ) (t : ℝ) :
    dampedIntegral α f t =
      Real.exp (-(α.toReal * t)) * ∫ s in (0 : ℝ)..t, Real.exp (α.toReal * s) * f s := by
  rw [dampedIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [dampedKernel_of_ne_top hα, ← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem continuousOn_dampedIntegral {α : ℝ≥0∞} {f : ℝ → ℝ} {T : ℝ}
    (hf : IntervalIntegrable f volume 0 T) : ContinuousOn (dampedIntegral α f) (Icc 0 T) := by
  rcases le_or_gt 0 T with hT | hT
  · by_cases hα : α = ⊤
    · subst hα
      exact continuousOn_const.congr fun t _ ↦ dampedIntegral_top_param f t
    · have hexp_c : Continuous (fun s : ℝ ↦ Real.exp (α.toReal * s)) := by fun_prop
      have hexp_int : IntegrableOn (fun s ↦ Real.exp (α.toReal * s) * f s) (uIcc 0 T) volume := by
        rw [uIcc_of_le hT]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
          (hf.continuousOn_mul hexp_c.continuousOn)
      have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (α.toReal * s) * f s)
          (Icc 0 T) := by
        rw [← uIcc_of_le hT]
        exact intervalIntegral.continuousOn_primitive_interval hexp_int
      have hexp_cont : ContinuousOn (fun t ↦ Real.exp (-(α.toReal * t))) (Icc 0 T) := by fun_prop
      exact (hexp_cont.mul hprim).congr fun t _ ↦ dampedIntegral_eq_mul_exp hα f t
  · rw [Icc_eq_empty (not_le_of_gt hT)]
    exact continuousOn_empty _

private lemma intervalIntegrable_of_vanish {f : ℝ → ℝ} {T t : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) (hvan : ∀ s ∉ Icc 0 T, f s = 0)
    (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t := by
  rcases le_or_gt t T with htT | hTt
  · exact hf.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ⟨ht, htT⟩))
  · have hTt_ii : IntervalIntegrable f volume T t := by
      refine (IntervalIntegrable.zero (μ := volume) (a := T) (b := t)).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hTt.le]
      exact Eventually.of_forall fun s hs ↦ (hvan s fun hmem ↦ not_le_of_gt hs.1 hmem.2).symm
    exact hf.trans hTt_ii

theorem dampedIntegral_eq_mul_of_vanish (α : ℝ≥0∞) {f : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (ht : T ≤ t) (hf : IntervalIntegrable f volume 0 T) (hvan : ∀ s ∉ Icc 0 T, f s = 0) :
    dampedIntegral α f t = dampedKernel α (t - T) * dampedIntegral α f T := by
  rw [dampedIntegral_step α hT ht (intervalIntegrable_of_vanish hT hf hvan (hT.trans ht))]
  have htail : ∫ u in T..t, dampedKernel α (t - u) * f u = 0 := by
    refine intervalIntegral.integral_zero_ae ?_; rw [uIoc_of_le ht]
    exact Eventually.of_forall fun u hu ↦ by
      rw [hvan u (fun hmem ↦ not_le_of_gt hu.1 hmem.2), mul_zero]
  rw [htail, add_zero]

theorem dampedIntegral_hasDerivAt_of_continuousAt {α : ℝ≥0∞} (hα : α ≠ ⊤) {f : ℝ → ℝ} {t : ℝ}
    (hf_ii : IntervalIntegrable f volume 0 t) (hf_sm : StronglyMeasurableAtFilter f (𝓝 t))
    (hf_cont : ContinuousAt f t) :
    HasDerivAt (dampedIntegral α f) (f t - α.toReal * dampedIntegral α f t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (α.toReal * s) * f s
  have hg_c : Continuous (fun s : ℝ ↦ Real.exp (α.toReal * s)) := by fun_prop
  have hg_sm : StronglyMeasurableAtFilter g (𝓝 t) := by
    obtain ⟨s, hs, hfs⟩ := hf_sm
    exact ⟨s, hs, hg_c.stronglyMeasurable.aestronglyMeasurable.mul hfs⟩
  have hG := intervalIntegral.integral_hasDerivAt_right (hf_ii.continuousOn_mul hg_c.continuousOn)
    hg_sm (hg_c.continuousAt.mul hf_cont)
  have hE : HasDerivAt (fun u : ℝ ↦ Real.exp (-(α.toReal * u)))
      (-α.toReal * Real.exp (-(α.toReal * t))) t :=
    ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul α.toReal).neg).congr_deriv
      (by simp [mul_comm])
  have hderiv_eq : (-α.toReal * Real.exp (-(α.toReal * t))) * (∫ s in (0 : ℝ)..t, g s) +
      Real.exp (-(α.toReal * t)) * g t = f t - α.toReal * dampedIntegral α f t := by
    rw [dampedIntegral_eq_mul_exp hα f t]; dsimp [g]
    have h1 : Real.exp (-(α.toReal * t)) * (Real.exp (α.toReal * t) * f t) = f t := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h1]; ring
  refine ((hE.mul hG).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv
    hderiv_eq
  change dampedIntegral α f u = Real.exp (-(α.toReal * u)) * ∫ s in (0 : ℝ)..u, g s
  exact dampedIntegral_eq_mul_exp hα f u

/-- Integral Alexiewicz discrepancy between `η` and `f` over `[0, ∞)`. -/
noncomputable def integralAlexiewiczDiscrepancy (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (f : ℝ → ℝ) : ℝ :=
  ⨆ t : Set.Ici (0 : ℝ), |dampedPartialSum α η t - dampedIntegral α f t|

/-- Integral Alexiewicz norm `⨆ t : Ici (0 : ℝ), |dampedIntegral α f t|`. -/
noncomputable def integralAlexiewiczNorm (α : ℝ≥0∞) (f : ℝ → ℝ) : ℝ :=
  integralAlexiewiczDiscrepancy α 0 f

theorem integralAlexiewiczDiscrepancy_def (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (f : ℝ → ℝ) :
    integralAlexiewiczDiscrepancy α η f =
      ⨆ t : Set.Ici (0 : ℝ), |dampedPartialSum α η t - dampedIntegral α f t| := by rfl

theorem integralAlexiewiczNorm_def (α : ℝ≥0∞) (f : ℝ → ℝ) :
    integralAlexiewiczNorm α f = integralAlexiewiczDiscrepancy α 0 f := by rfl

theorem integralAlexiewiczNorm_eq_iSup (α : ℝ≥0∞) (f : ℝ → ℝ) :
    integralAlexiewiczNorm α f = ⨆ t : Set.Ici (0 : ℝ), |dampedIntegral α f t| := by
  simp [integralAlexiewiczNorm_def, integralAlexiewiczDiscrepancy_def]

theorem integralAlexiewiczDiscrepancy_nonneg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (f : ℝ → ℝ) :
    0 ≤ integralAlexiewiczDiscrepancy α η f := by exact Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem integralAlexiewiczNorm_nonneg (α : ℝ≥0∞) (f : ℝ → ℝ) :
    0 ≤ integralAlexiewiczNorm α f := by exact integralAlexiewiczDiscrepancy_nonneg α 0 f

theorem bddAbove_abs_dampedIntegral_of_vanish (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hvan : ∀ s ∉ Icc 0 T, f s = 0) :
    ∃ t₀ ∈ Icc 0 T, ∀ t ∈ Ici (0 : ℝ), |dampedIntegral α f t| ≤ |dampedIntegral α f t₀| := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩
    (continuousOn_dampedIntegral hf).abs
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  rcases le_or_gt t T with htT | hTt
  · exact hmax ⟨ht, htT⟩
  · rw [dampedIntegral_eq_mul_of_vanish α hT hTt.le hf hvan, abs_mul,
      abs_of_nonneg (dampedKernel_nonneg α (t - T))]
    calc dampedKernel α (t - T) * |dampedIntegral α f T| ≤ 1 * |dampedIntegral α f t₀| :=
        mul_le_mul (dampedKernel_le_one (sub_nonneg.mpr hTt.le)) (hmax ⟨hT, le_rfl⟩)
          (abs_nonneg _) zero_le_one
      _ = |dampedIntegral α f t₀| := one_mul _

theorem bddAbove_integralAlexiewiczDiscrepancy (α : ℝ≥0∞) (η : ℝ →₀ ℝ) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) (hvan : ∀ s ∉ Icc 0 T, f s = 0) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
      |dampedPartialSum α η t - dampedIntegral α f t|) := by
  obtain ⟨t₀, _, ht₀⟩ := bddAbove_abs_dampedIntegral_of_vanish α hT hf hvan
  refine ⟨alexiewiczNorm α η + |dampedIntegral α f t₀|, ?_⟩; rintro _ ⟨t, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (abs_dampedPartialSum_le_alexiewiczNorm α η t)
      (ht₀ t t.property))

theorem bddAbove_integralAlexiewiczNorm (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hvan : ∀ s ∉ Icc 0 T, f s = 0) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |dampedIntegral α f t|) := by
  simpa using bddAbove_integralAlexiewiczDiscrepancy α 0 hT hf hvan

theorem abs_sub_dampedIntegral_le_integralAlexiewiczDiscrepancy (α : ℝ≥0∞) (η : ℝ →₀ ℝ)
    {f : ℝ → ℝ} (hbdd : BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
      |dampedPartialSum α η t - dampedIntegral α f t|))
    {t : ℝ} (ht : 0 ≤ t) :
    |dampedPartialSum α η t - dampedIntegral α f t| ≤ integralAlexiewiczDiscrepancy α η f := by
  exact le_ciSup hbdd ⟨t, ht⟩

theorem abs_dampedIntegral_le_integralAlexiewiczNorm (α : ℝ≥0∞) {f : ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |dampedIntegral α f t|))
    {t : ℝ} (ht : 0 ≤ t) : |dampedIntegral α f t| ≤ integralAlexiewiczNorm α f := by
  rw [integralAlexiewiczNorm_eq_iSup]; exact le_ciSup hbdd ⟨t, ht⟩

theorem integralAlexiewiczDiscrepancy_le_iff {α : ℝ≥0∞} {η : ℝ →₀ ℝ} {f : ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
      |dampedPartialSum α η t - dampedIntegral α f t|)) {r : ℝ} (_ : 0 ≤ r) :
    integralAlexiewiczDiscrepancy α η f ≤ r ↔
      ∀ t : ℝ, 0 ≤ t → |dampedPartialSum α η t - dampedIntegral α f t| ≤ r := by
  exact ⟨fun h _ ht ↦
      (abs_sub_dampedIntegral_le_integralAlexiewiczDiscrepancy α η hbdd ht).trans h,
    fun h ↦ ciSup_le fun t ↦ h t t.property⟩

theorem integralAlexiewiczNorm_eq_max_Icc (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hvan : ∀ s ∉ Icc 0 T, f s = 0) :
    ∃ t₀ ∈ Icc 0 T, integralAlexiewiczNorm α f = |dampedIntegral α f t₀| := by
  obtain ⟨t₀, ht₀, hmax⟩ := bddAbove_abs_dampedIntegral_of_vanish α hT hf hvan
  refine ⟨t₀, ht₀, le_antisymm ?_ ?_⟩
  · rw [integralAlexiewiczNorm_eq_iSup]; exact ciSup_le fun t ↦ hmax t t.property
  · exact abs_dampedIntegral_le_integralAlexiewiczNorm α
      (bddAbove_integralAlexiewiczNorm α hT hf hvan) ht₀.1

@[simp] theorem integralAlexiewiczNorm_zero (α : ℝ≥0∞) : integralAlexiewiczNorm α 0 = 0 := by
  simp [integralAlexiewiczNorm_eq_iSup]

@[simp] theorem integralAlexiewiczNorm_neg (α : ℝ≥0∞) (f : ℝ → ℝ) :
    integralAlexiewiczNorm α (-f) = integralAlexiewiczNorm α f := by
  simp [integralAlexiewiczNorm_eq_iSup, dampedIntegral_neg]

theorem integralAlexiewiczNorm_smul (α : ℝ≥0∞) (c : ℝ) (f : ℝ → ℝ) :
    integralAlexiewiczNorm α (c • f) = |c| * integralAlexiewiczNorm α f := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp_rw [integralAlexiewiczNorm_eq_iSup, dampedIntegral_smul, abs_mul]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm

theorem integralAlexiewiczNorm_add_le (α : ℝ≥0∞) {f₁ f₂ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf₁ : IntervalIntegrable f₁ volume 0 T) (hf₂ : IntervalIntegrable f₂ volume 0 T)
    (hvan₁ : ∀ s ∉ Icc 0 T, f₁ s = 0) (hvan₂ : ∀ s ∉ Icc 0 T, f₂ s = 0) :
    integralAlexiewiczNorm α (f₁ + f₂) ≤
      integralAlexiewiczNorm α f₁ + integralAlexiewiczNorm α f₂ := by
  have hbdd₁ := bddAbove_integralAlexiewiczNorm α hT hf₁ hvan₁
  have hbdd₂ := bddAbove_integralAlexiewiczNorm α hT hf₂ hvan₂
  rw [integralAlexiewiczNorm_eq_iSup]; refine ciSup_le fun t ↦ ?_
  rw [dampedIntegral_add α
      (intervalIntegrable_of_vanish hT hf₁ hvan₁ t.property)
    (intervalIntegrable_of_vanish hT hf₂ hvan₂ t.property)]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_dampedIntegral_le_integralAlexiewiczNorm α hbdd₁ t.property)
      (abs_dampedIntegral_le_integralAlexiewiczNorm α hbdd₂ t.property))

theorem integralAlexiewiczDiscrepancy_le_add (α : ℝ≥0∞) (η : ℝ →₀ ℝ) {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) (hvan : ∀ s ∉ Icc 0 T, f s = 0) :
    integralAlexiewiczDiscrepancy α η f ≤ alexiewiczNorm α η + integralAlexiewiczNorm α f := by
  have hbdd := bddAbove_integralAlexiewiczNorm α hT hf hvan
  rw [integralAlexiewiczDiscrepancy_def]
  exact ciSup_le fun t ↦ (abs_sub _ _).trans
    (add_le_add (abs_dampedPartialSum_le_alexiewiczNorm α η t)
      (abs_dampedIntegral_le_integralAlexiewiczNorm α hbdd t.property))

theorem integralAlexiewiczNorm_le_integral (α : ℝ≥0∞) {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hvan : ∀ s ∉ Icc 0 T, f s = 0) :
    integralAlexiewiczNorm α f ≤ ∫ s in (0 : ℝ)..T, |f s| := by
  obtain ⟨t₀, ht₀, hmax⟩ := integralAlexiewiczNorm_eq_max_Icc α hT hf hvan
  rw [hmax, dampedIntegral_def]
  have hf0t₀ : IntervalIntegrable f volume 0 t₀ :=
    hf.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht₀))
  have hft₀T : IntervalIntegrable f volume t₀ T :=
    hf.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hT]; exact ht₀))
  have hii := intervalIntegrable_dampedKernel_mul α t₀ hf0t₀
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (f := fun s ↦ dampedKernel α (t₀ - s) * f s) (μ := volume) ht₀.1
  have h2 : ∫ s in (0 : ℝ)..t₀, |dampedKernel α (t₀ - s) * f s| ≤ ∫ s in (0 : ℝ)..t₀, |f s| := by
    refine intervalIntegral.integral_mono_on ht₀.1 hii.abs hf0t₀.abs fun s hs ↦ ?_
    rw [abs_mul, abs_of_nonneg (dampedKernel_nonneg α (t₀ - s))]
    exact mul_le_of_le_one_left (abs_nonneg _) (dampedKernel_le_one (sub_nonneg.mpr hs.2))
  have h3 : ∫ s in (0 : ℝ)..t₀, |f s| ≤ ∫ s in (0 : ℝ)..T, |f s| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf0t₀.abs hft₀T.abs]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht₀.2 fun _ _ ↦ abs_nonneg _)
  exact h1.trans (h2.trans h3)

/-! ### Active sharpness and decomposition witnesses -/

-- Sharpness witness for `discrepancyNorm_le_two_mul_alexiewiczNorm`.
example :
    let η : ℝ →₀ ℝ := Finsupp.single 0 1 - Finsupp.single 1 2 + Finsupp.single 2 1
    alexiewiczNorm 0 η = 1 ∧ discrepancyNorm 0 η = 2 ∧
      discrepancyNorm 0 η = 2 * alexiewiczNorm 0 η := by
  intro η
  have hsupp : η.support = {0, 1, 2} := by
    ext x; simp only [η, Finsupp.mem_support_iff, add_apply, sub_apply,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne x 0 with rfl | hx0; · norm_num
    rcases eq_or_ne x 1 with rfl | hx1; · norm_num
    rcases eq_or_ne x 2 with rfl | hx2; · norm_num
    rw [ite_eq_right hx0, ite_eq_right hx1, ite_eq_right hx2]
    exact ⟨fun h ↦ False.elim (by norm_num at h),
      fun h ↦ False.elim (h.elim hx0 (fun h ↦ h.elim hx1 hx2))⟩
  have hps0 : dampedPartialSum 0 η 0 = 1 := by
    simp [η, dampedPartialSum_add, dampedPartialSum_sub]; norm_num
  have hA : alexiewiczNorm 0 η = 1 := by
    refine le_antisymm ?_
      (by calc (1 : ℝ) = |dampedPartialSum 0 η 0| := by rw [hps0]; norm_num
        _ ≤ alexiewiczNorm 0 η := abs_dampedPartialSum_le_alexiewiczNorm 0 η 0)
    rw [alexiewiczNorm_eq_sup_finset 0 (subset_of_eq hsupp) ⟨0, by simp⟩, Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    simp only [η, dampedPartialSum_add, dampedPartialSum_sub, dampedPartialSum_single,
      dampedKernel_zero_param, mul_one]
    rcases Finset.mem_insert.mp hu with rfl | hu; · norm_num
    rcases Finset.mem_insert.mp hu with rfl | hu; · norm_num
    rw [Finset.mem_singleton.mp hu]; norm_num
  have hD : discrepancyNorm 0 η = 2 := by
    have hη1 : η 1 = -2 := by simp [η]
    have h2le : (2 : ℝ) ≤ maxAmp η := by
      have h1 := abs_apply_le_maxAmp η 1
      rw [hη1] at h1; norm_num at h1; exact h1
    exact le_antisymm
      ((discrepancyNorm_le_two_mul_alexiewiczNorm 0 η).trans (by rw [hA]; norm_num))
      (h2le.trans (maxAmp_le_discrepancyNorm 0 η))
  exact ⟨hA, hD, by rw [hA, hD]; norm_num⟩

private lemma alternating_prefix_sum (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k = if Even m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; rcases Nat.even_or_odd m with hm | hm
    · rw [ite_eq_left hm, ite_eq_right (by rwa [Nat.even_add_one, not_not]), pow_succ,
        hm.neg_one_pow]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hm),
        ite_eq_left (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hm)), pow_succ,
        hm.neg_one_pow]; ring

-- Growth-separation witness: `∑ k < N, (-1)^k δ_k` (`N ≥ 1`) has undamped Alexiewicz norm `1`
-- and `ℓ²` norm `Real.sqrt N`.
example {N : ℕ} (hN : 1 ≤ N) :
    let ηN : ℝ →₀ ℝ := ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k) • Finsupp.single (k : ℝ) 1
    alexiewiczNorm 0 ηN = 1 ∧ l2LeakyNorm ⊤ ηN = Real.sqrt N := by
  intro ηN
  let t : Fin N → ℝ := fun i ↦ (i : ℝ); let x : Fin N → ℝ := fun i ↦ (-1 : ℝ) ^ (i : ℕ)
  have ht_inj : Function.Injective t := fun a b h ↦ Fin.ext (Nat.cast_injective h)
  have hηN : ηN = finVecToSpikeTrain t x := by
    rw [finVecToSpikeTrain_def,
      Fin.sum_univ_eq_sum_range (fun k ↦ Finsupp.single (k : ℝ) ((-1 : ℝ) ^ k))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsupp' : ηN.support = (Finset.range N).image Nat.cast := by
    rw [hηN, finVecToSpikeTrain_support_eq_of_injective ht_inj
      (fun i ↦ pow_ne_zero _ (by norm_num))]
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, t]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨k, hk, hk'⟩ ↦ ⟨⟨k, hk⟩, hk'⟩⟩
  have hval : ∀ m : ℕ, m < N → ηN (m : ℝ) = (-1 : ℝ) ^ m := fun m hm ↦ by
    rw [hηN]; exact finVecToSpikeTrain_apply_of_injective ht_inj x ⟨m, hm⟩
  have hps : ∀ m : ℕ, m < N →
      dampedPartialSum 0 ηN (m : ℝ) = if Even m then 1 else 0 := fun m _ ↦ by
    rw [dampedPartialSum_zero_param, hsupp']
    have hfilt : ((Finset.range N).image (Nat.cast : ℕ → ℝ)).filter (· ≤ (m : ℝ)) =
        (Finset.range (m + 1)).image Nat.cast := by
      ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      exact ⟨by rintro ⟨⟨k, _, rfl⟩, hkm⟩; exact ⟨k, Nat.lt_succ_of_le (Nat.cast_le.mp hkm), rfl⟩,
        by rintro ⟨k, hkm, rfl⟩
           exact ⟨⟨k, by omega, rfl⟩, Nat.cast_le.mpr (Nat.lt_succ_iff.mp hkm)⟩⟩
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
      Finset.sum_congr rfl (fun k hk ↦ hval k (by have := Finset.mem_range.mp hk; omega)),
      alternating_prefix_sum]
  have hA : alexiewiczNorm 0 ηN = 1 := by
    have hne : ((Finset.range N).image (Nat.cast : ℕ → ℝ)).Nonempty :=
      ⟨(0 : ℝ), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN, Nat.cast_zero⟩⟩
    refine le_antisymm ?_ ?_
    · rw [alexiewiczNorm_eq_sup_finset 0 (subset_of_eq hsupp') hne, Finset.max'_le_iff]
      rintro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
      rw [hps m (Finset.mem_range.mp hm)]; split_ifs <;> norm_num
    · have h0 := hps 0 hN
      have hev0 : Even (0 : ℕ) := by decide
      simp only [Nat.cast_zero, hev0, ↓reduceIte] at h0
      calc (1 : ℝ) = |dampedPartialSum 0 ηN 0| := by rw [h0]; norm_num
        _ ≤ alexiewiczNorm 0 ηN := abs_dampedPartialSum_le_alexiewiczNorm 0 ηN 0
  have hL2 : l2LeakyNorm ⊤ ηN = Real.sqrt N := by
    rw [l2LeakyNorm_def, hsupp', Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    have hcongr : ∑ k ∈ Finset.range N, (dampedPartialSum ⊤ ηN (k : ℝ)) ^ 2 =
        ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_congr rfl fun k hk ↦ by
      rw [dampedPartialSum_top_param, hval k (Finset.mem_range.mp hk), ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ⟨hA, hL2⟩

-- Explicit unit-norm integer decomposition witness on `ψ = 2 δ₀ - 4 δ₁ + 3 δ₂ - δ₃`.
example :
    let ψ : ℝ →₀ ℝ :=
      Finsupp.single 0 2 - Finsupp.single 1 4 + Finsupp.single 2 3 - Finsupp.single 3 1
    let Δ₁ : ℝ →₀ ℝ :=
      Finsupp.single 0 1 - Finsupp.single 1 2 + Finsupp.single 2 2 - Finsupp.single 3 1
    let Δ₂ : ℝ →₀ ℝ := Finsupp.single 0 1 - Finsupp.single 1 2 + Finsupp.single 2 1
    IsIntValued ψ ∧ IsIntValued Δ₁ ∧ IsIntValued Δ₂ ∧
      alexiewiczNorm 0 ψ = 2 ∧ unitNormLayer ψ = Δ₁ ∧ ψ - unitNormLayer ψ = Δ₂ ∧
      alexiewiczNorm 0 Δ₁ = 1 ∧ alexiewiczNorm 0 Δ₂ = 1 ∧ ψ = Δ₁ + Δ₂ := by
  intro ψ Δ₁ Δ₂
  have hψ_int : IsIntValued ψ := by
    simpa [ψ] using (((IsIntValued.single (0 : ℝ) 2).sub (IsIntValued.single (1 : ℝ) 4)).add
      (IsIntValued.single (2 : ℝ) 3)).sub (IsIntValued.single (3 : ℝ) 1)
  have hΔ₁_int : IsIntValued Δ₁ := by
    simpa [Δ₁] using (((IsIntValued.single (0 : ℝ) 1).sub (IsIntValued.single (1 : ℝ) 2)).add
      (IsIntValued.single (2 : ℝ) 2)).sub (IsIntValued.single (3 : ℝ) 1)
  have hΔ₂_int : IsIntValued Δ₂ := by
    simpa [Δ₂] using ((IsIntValued.single (0 : ℝ) 1).sub (IsIntValued.single (1 : ℝ) 2)).add
      (IsIntValued.single (2 : ℝ) 1)
  have hsum : ψ = Δ₁ + Δ₂ := by
    ext t; simp only [ψ, Δ₁, Δ₂, add_apply, sub_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hsupp_ψ : ψ.support = {0, 1, 2, 3} := by
    ext x; simp only [ψ, Finsupp.mem_support_iff, add_apply, sub_apply,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne x 0 with rfl | hx0; · norm_num
    rcases eq_or_ne x 1 with rfl | hx1; · norm_num
    rcases eq_or_ne x 2 with rfl | hx2; · norm_num
    rcases eq_or_ne x 3 with rfl | hx3; · norm_num
    rw [ite_eq_right hx0, ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx3]
    exact ⟨fun h ↦ False.elim (by norm_num at h),
      fun h ↦ False.elim (h.elim hx0 (fun h ↦ h.elim hx1 (fun h ↦ h.elim hx2 hx3)))⟩
  have hps_eval : ∀ u : ℝ, dampedPartialSum 0 ψ u = (if 0 ≤ u then 2 else 0) -
      (if 1 ≤ u then 4 else 0) + (if 2 ≤ u then 3 else 0) - (if 3 ≤ u then 1 else 0) := fun u ↦ by
    simp [ψ, dampedPartialSum_add, dampedPartialSum_sub]
  have hps0 : dampedPartialSum 0 ψ 0 = 2 := by rw [hps_eval]; norm_num
  have hps1 : dampedPartialSum 0 ψ 1 = -2 := by rw [hps_eval]; norm_num
  have hps2 : dampedPartialSum 0 ψ 2 = 1 := by rw [hps_eval]; norm_num
  have hps3 : dampedPartialSum 0 ψ 3 = 0 := by rw [hps_eval]; norm_num
  have hψ_norm : alexiewiczNorm 0 ψ = 2 := by
    refine le_antisymm ?_ (by calc (2 : ℝ) = |dampedPartialSum 0 ψ 0| := by rw [hps0]; norm_num
      _ ≤ alexiewiczNorm 0 ψ := abs_dampedPartialSum_le_alexiewiczNorm 0 ψ 0)
    rw [alexiewiczNorm_eq_sup_finset 0 (subset_of_eq hsupp_ψ) ⟨0, by simp⟩, Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rcases Finset.mem_insert.mp hu with rfl | hu; · rw [hps0]; norm_num
    rcases Finset.mem_insert.mp hu with rfl | hu; · rw [hps1]; norm_num
    rcases Finset.mem_insert.mp hu with rfl | hu; · rw [hps2]; norm_num
    rw [Finset.mem_singleton.mp hu, hps3]; norm_num
  have hcard : ψ.support.card = 4 := by
    rw [hsupp_ψ, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have he_eq : (fun i : Fin ψ.support.card ↦ ((i : ℕ) : ℝ)) = ψ.support.orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl (fun i ↦ ?_) (fun i j hij ↦ Nat.cast_lt.mpr hij)
    have him : ((i : ℕ) : ℝ) ∈ ({0, 1, 2, 3} : Finset ℝ) := by
      rcases i with ⟨k, hk⟩; have hk4 : k < 4 := hcard ▸ hk
      match k with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | n + 4 => omega
    have hset : (ψ.support : Set ℝ) = (({0, 1, 2, 3} : Finset ℝ) : Set ℝ) :=
      Finset.coe_inj.mpr hsupp_ψ
    exact Finset.mem_coe.mp (hset ▸ Finset.mem_coe.mpr him)
  have hs : ∀ k : Fin ψ.support.card,
      (Int.sign (Real.truncZero (dampedPartialSum 0 ψ (ψ.support.orderEmbOfFin rfl k))) : ℝ) =
        if (k : ℕ) = 0 then 1 else if (k : ℕ) = 1 then -1 else if (k : ℕ) = 2 then 1 else 0 := by
    intro k; rw [← congrFun he_eq k]; rcases k with ⟨k, hk⟩; have hk4 : k < 4 := hcard ▸ hk
    match k with
    | 0 =>
      simp only [Nat.cast_zero, ↓reduceIte]
      rw [hps0, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.truncZero_intCast]; norm_num
    | 1 =>
      simp only [Nat.cast_one, one_ne_zero, ↓reduceIte]
      rw [hps1, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.truncZero_intCast]; norm_num
    | 2 =>
      simp only [Nat.cast_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [hps2, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Real.truncZero_intCast]; norm_num
    | 3 => simp [hps3]
    | n + 4 => omega
  have hlayer : unitNormLayer ψ = Δ₁ := by
    ext t; by_cases ht : t ∈ Set.range (ψ.support.orderEmbOfFin rfl)
    · obtain ⟨i, rfl⟩ := ht
      rw [unitNormLayer_def, finVecToSpikeTrain_apply_of_injective
        (ψ.support.orderEmbOfFin rfl).injective, bidiagonalMatrix_mulVec]
      split_ifs with hi0
      · rw [hs i, hi0, ite_eq_left rfl, ← congrFun he_eq i, hi0]; norm_num [Δ₁]
      · rw [hs i, hs ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩, ← congrFun he_eq i]
        rcases i with ⟨k, hk⟩; dsimp only at hi0 ⊢; have hk4 : k < 4 := hcard ▸ hk
        match k with
        | 0 => exact absurd rfl hi0
        | 1 => norm_num [Δ₁]
        | 2 => norm_num [Δ₁]
        | 3 => norm_num [Δ₁]
        | n + 4 => omega
    · have hnot_mem : t ∉ ψ.support := fun hm ↦ by
        have hm' : t ∈ (ψ.support : Set ℝ) := hm
        rw [← Finset.range_orderEmbOfFin ψ.support rfl] at hm'; exact ht hm'
      have h0 : unitNormLayer ψ t = 0 := by
        rw [unitNormLayer_def, finVecToSpikeTrain_apply_of_notMem_range _ _ ht]
      have ht0 : t ≠ 0 := fun h ↦ hnot_mem (hsupp_ψ ▸ h ▸ by simp)
      have ht1 : t ≠ 1 := fun h ↦ hnot_mem (hsupp_ψ ▸ h ▸ by simp)
      have ht2 : t ≠ 2 := fun h ↦ hnot_mem (hsupp_ψ ▸ h ▸ by simp)
      have ht3 : t ≠ 3 := fun h ↦ hnot_mem (hsupp_ψ ▸ h ▸ by simp)
      rw [h0]; simp [Δ₁, ht0.symm, ht1.symm, ht2.symm, ht3.symm]
  have hsub : ψ - unitNormLayer ψ = Δ₂ := by rw [hlayer, hsum]; abel
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by rw [h0, alexiewiczNorm_zero] at hψ_norm; norm_num at hψ_norm
  exact ⟨hψ_int, hΔ₁_int, hΔ₂_int, hψ_norm, hlayer, hsub,
    hlayer ▸ alexiewiczNorm_zero_unitNormLayer hψ_int hψ_ne,
    by rw [← hsub, alexiewiczNorm_zero_sub_unitNormLayer hψ_int hψ_ne, hψ_norm]; norm_num, hsum⟩


end PaperLib.MeasureTheory
