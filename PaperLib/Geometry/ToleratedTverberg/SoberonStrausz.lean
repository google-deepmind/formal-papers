/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ToleratedTverberg.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.NumberTheory.Bertrand
import PaperLib.Geometry.Convex.Tverberg

/-!
# The Soberón–Strausz Tolerated Tverberg Theorem and Consequences

This module proves the tolerated Tverberg bound of Soberón and Strausz
(*Discrete & Computational Geometry* 47 (2012), no. 3, 455–460, Theorem 1) on
`EuclideanSpace ℝ (Fin d)` (`Convex.soberon_strausz_toleratedTverbergNumber_le`), via
Soberón–Strausz Lemma 1 (group-compatible origin capture with tolerance) and Sarkaria's
tensor-product lifting over `Fin r`, together with its consequences:

1. **Soberón–Strausz prime-power theorem**:
   for `1 ≤ d`, any prime power `r` (`IsPrimePow r`), and any `t : ℕ`,
   `toleratedTverbergNumber d t r ≤ (r - 1) * (t + 1) * (d + 1) + 1`.
2. **Finite-dimensional vector-space form**:
   `Convex.soberon_strausz_hasTolerantPartition`, transporting the Euclidean bound along a linear
   equivalence `E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`.
3. **García-Colín (`r = 2`) and Larman (`r = 2, t = 1`) corollaries**:
   `Convex.garcia_colin_toleratedTverbergNumber_two_le` and
   `Convex.larman_toleratedTverbergNumber_one_two_le`.
4. **Unconditional composite-`r` bound via Bertrand's postulate**:
   `Convex.toleratedTverbergNumber_le_two_mul_sub_two`, proving
   `toleratedTverbergNumber d t r ≤ (2 * r - 2) * (t + 1) * (d + 1) + 1` for every `1 ≤ d` and
   every `2 ≤ r` (without assuming `r` is a prime power) by choosing a prime `r ≤ p ≤ 2 * (r - 1)`
   via `Nat.exists_prime_lt_and_le_two_mul` and merging `p` parts down to `r` parts.
5. **Integer-floor tolerance lower bounds**:
   `Convex.soberon_strausz_div_sub_one_le_setTolerance` and
   `Convex.soberon_strausz_div_sub_one_le_minTolerance`.

Base-case (under standard Lean axioms) witnesses (`t = 0`, `r = 1`, `d = 1`, and Mulzer–Stein
all-dimension halving)
and hypothesis-sharpness counterexamples (under standard Lean axioms) (`r = 1` and `d = 0`) are
proved unconditionally
in `PaperLib.Geometry.ToleratedTverberg.Basic` and
`PaperLib.Geometry.ToleratedTverberg.MulzerStein`.

## Main declarations

* `Convex.soberon_strausz_toleratedTverbergNumber_le`
* `Convex.soberon_strausz_hasTolerantPartition`
* `Convex.garcia_colin_toleratedTverbergNumber_two_le`
* `Convex.larman_toleratedTverbergNumber_one_two_le`
* `Convex.toleratedTverbergNumber_le_two_mul_sub_two`
* `Convex.soberon_strausz_div_sub_one_le_setTolerance`
* `Convex.soberon_strausz_div_sub_one_le_minTolerance`
-/

@[expose] public section

namespace Convex

open Function Set Finset

private lemma exists_min_norm_of_isCompact_convex {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {M : Set F} (hne : M.Nonempty) (hcomp : IsCompact M)
    (hconv : Convex ℝ M) :
    ∃ x ∈ M, (∀ w ∈ M, ‖x‖ ≤ ‖w‖) ∧ ∀ w ∈ M, ‖x‖ ^ 2 ≤ inner ℝ x w := by
  obtain ⟨x, hx_mem, hx_min⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv 0
  refine ⟨x, hx_mem, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hbdd : BddBelow (Set.range fun y : M ↦ ‖(0 : F) - y‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    have hle := ciInf_le hbdd ⟨w, hw⟩
    rw [← hx_min] at hle
    simpa only [zero_sub, norm_neg] using hle
  · have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv hx_mem).mp hx_min w hw
    have h2 : inner ℝ (0 - x) (w - x) = ‖x‖ ^ 2 - inner ℝ x w := by
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]; ring
    linarith

private lemma exists_finset_weights_of_mem_convexHull_image {E ι : Type*} [AddCommGroup E]
    [Module ℝ E] {s : Finset ι} {f : ι → E} {p : E}
    (hp : p ∈ convexHull ℝ (f '' (s : Set ι))) :
    ∃ w : ι → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧ ∑ i ∈ s, w i • f i = p := by
  classical
  have himg : f '' (s : Set ι) = Set.range fun x : s ↦ f x.val := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩, fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩⟩
  rw [himg, convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨t, u, hu0, hu1, hcomb⟩ := hp
  let w₀ : s → ℝ := fun x ↦ if x ∈ t then u x else 0
  have hw₀0 : ∀ x : s, 0 ≤ w₀ x := fun x ↦ by
    dsimp only [w₀]; split_ifs with hx; exacts [hu0 x hx, le_rfl]
  have hw₀1 : ∑ x : s, w₀ x = 1 := by
    change ∑ x : s, (if x ∈ t then u x else 0) = 1
    rw [Finset.sum_ite_mem, Finset.univ_inter, hu1]
  have hw₀sum : ∑ x : s, w₀ x • f x.val = p := by
    rw [affineCombination_eq_linear_combination t (fun x : s ↦ f x.val) u hu1] at hcomb
    change ∑ x : s, (if x ∈ t then u x else 0) • f x.val = p
    simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, hcomb]
  refine ⟨fun i ↦ if hi : i ∈ s then w₀ ⟨i, hi⟩ else 0,
    fun i hi ↦ by simp only [hi, ↓reduceDIte]; exact hw₀0 ⟨i, hi⟩, ?_, ?_⟩
  · convert hw₀1 using 1
    rw [← Finset.sum_attach (s := s)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [x.property]
  · convert hw₀sum using 1
    rw [← Finset.sum_attach (s := s)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [x.property]

private lemma exists_subset_card_le_dim_of_min_norm {p : ℕ} {ι : Type*}
    {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin p)} {p₀ : EuclideanSpace ℝ (Fin p)}
    (hp₀ : p₀ ≠ 0) (hmem : p₀ ∈ convexHull ℝ (f '' (s : Set ι)))
    (hinner : ∀ i ∈ s, ‖p₀‖ ^ 2 ≤ inner ℝ p₀ (f i)) :
    ∃ A ⊆ s, A.card ≤ p ∧ p₀ ∈ convexHull ℝ (f '' (A : Set ι)) := by
  classical
  obtain ⟨κ, _, z, w, hzs, hz_aff, hw0, hw1, hwsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hz_eq : ∀ a : κ, inner ℝ p₀ (z a) = ‖p₀‖ ^ 2 := fun a ↦ by
    obtain ⟨ia, hia, hza⟩ := hzs (Set.mem_range_self a)
    have hge : ‖p₀‖ ^ 2 ≤ inner ℝ p₀ (z a) := hza ▸ hinner ia hia
    by_contra hne
    have hlt : ‖p₀‖ ^ 2 < inner ℝ p₀ (z a) := lt_of_le_of_ne hge (Ne.symm hne)
    have h1 : ∑ b : κ, w b * ‖p₀‖ ^ 2 < ∑ b : κ, w b * inner ℝ p₀ (z b) := by
      refine Finset.sum_lt_sum (fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 b).le)
        ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left hlt (hw0 a)⟩
      obtain ⟨ib, hib, hzb⟩ := hzs (Set.mem_range_self b)
      exact hzb ▸ hinner ib hib
    have hsum_eq : ∑ b : κ, w b * inner ℝ p₀ (z b) = ‖p₀‖ ^ 2 := by
      calc ∑ b : κ, w b * inner ℝ p₀ (z b)
          = ∑ b : κ, inner ℝ p₀ (w b • z b) := by simp_rw [real_inner_smul_right]
        _ = inner ℝ p₀ (∑ b : κ, w b • z b) := (inner_sum _ _ _).symm
        _ = ‖p₀‖ ^ 2 := by rw [hwsum, real_inner_self_eq_norm_sq]
    have hsum_left : ∑ b : κ, w b * ‖p₀‖ ^ 2 = ‖p₀‖ ^ 2 := by
      rw [← Finset.sum_mul, hw1, one_mul]
    linarith
  have horth : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker (innerSL ℝ p₀).toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨_, ⟨ia, rfl⟩, _, ⟨ib, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, vsub_eq_sub, inner_sub_right]
    rw [hz_eq ia, hz_eq ib, sub_self]
  have hker_ne_top : LinearMap.ker (innerSL ℝ p₀).toLinearMap ≠ ⊤ := fun htop ↦ by
    have : p₀ ∈ LinearMap.ker (innerSL ℝ p₀).toLinearMap := htop ▸ Submodule.mem_top
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
    exact hp₀ this
  have hfin_lt : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) < p :=
    (Submodule.finrank_mono horth).trans_lt
      ((Submodule.finrank_lt hker_ne_top).trans_eq finrank_euclideanSpace_fin)
  have hcard_le : Fintype.card κ ≤ p := by
    have h1 := AffineIndependent.card_le_finrank_succ hz_aff
    omega
  choose g hgS hgf using fun a : κ ↦ hzs (Set.mem_range_self a)
  let A : Finset ι := Finset.univ.image g
  refine ⟨A, Finset.image_subset_iff.mpr fun a _ ↦ hgS a,
    Finset.card_image_le.trans (by simpa using hcard_le), ?_⟩
  refine mem_convexHull_of_exists_fintype w z (fun a ↦ (hw0 a).le) hw1 (fun a ↦ ?_) hwsum
  exact ⟨g a, Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ a)), hgf a⟩

private lemma exists_segment_norm_lt_of_inner_nonpos {p : ℕ}
    {x₀ u : EuclideanSpace ℝ (Fin p)} (hx₀ : x₀ ≠ 0) (hu : inner ℝ x₀ u ≤ 0) :
    ∃ q ∈ segment ℝ x₀ u, ‖q‖ < ‖x₀‖ := by
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx₀)
  have hdiff_ne : u - x₀ ≠ 0 := fun h0_diff ↦ by
    rw [sub_eq_zero.mp h0_diff, real_inner_self_eq_norm_sq] at hu
    linarith
  have hdiff_pos : 0 < ‖u - x₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdiff_ne)
  let t : ℝ := min (1 / 2) (‖x₀‖ ^ 2 / ‖u - x₀‖ ^ 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hnorm_pos hdiff_pos)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let q : EuclideanSpace ℝ (Fin p) := (1 - t) • x₀ + t • u
  refine ⟨q, ⟨1 - t, t, by linarith, ht_pos.le, by ring, rfl⟩, ?_⟩
  have hq_eq : q = x₀ + t • (u - x₀) := by
    simp only [q, smul_sub, sub_smul, one_smul]
    abel
  have hq_sq : ‖q‖ ^ 2 < ‖x₀‖ ^ 2 := by
    have hexp :
        ‖q‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * t * inner ℝ x₀ (u - x₀) + t ^ 2 * ‖u - x₀‖ ^ 2 := by
      rw [hq_eq, @norm_add_sq_real (EuclideanSpace ℝ (Fin p)), real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      ring
    have hinner_diff : inner ℝ x₀ (u - x₀) ≤ -‖x₀‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    have ht_bound : t * ‖u - x₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hdiff_pos.le).trans_eq
        (div_mul_cancel₀ _ hdiff_pos.ne')
    calc ‖q‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * t * inner ℝ x₀ (u - x₀) + t * (t * ‖u - x₀‖ ^ 2) := by
          linarith [hexp]
      _ ≤ ‖x₀‖ ^ 2 + 2 * t * (-‖x₀‖ ^ 2) + t * ‖x₀‖ ^ 2 := by gcongr
      _ = ‖x₀‖ ^ 2 - t * ‖x₀‖ ^ 2 := by ring
      _ < ‖x₀‖ ^ 2 := sub_lt_self _ (mul_pos ht_pos hnorm_pos)
  by_contra! hle
  linarith [sq_le_sq' (by linarith [norm_nonneg q, norm_nonneg x₀]) hle]

private lemma exists_inner_nonpos_of_zero_mem_convexHull_range {p : ℕ} {G : Type*}
    {f : G → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h0 : (0 : EuclideanSpace ℝ (Fin p)) ∈ convexHull ℝ (Set.range f)) :
    ∃ g : G, inner ℝ x₀ (f g) ≤ 0 := by
  by_contra! hall
  rw [convexHull_range_eq_exists_affineCombination] at h0
  obtain ⟨t, w, hw0, hw1, hcomb⟩ := h0
  rw [affineCombination_eq_linear_combination t f w hw1] at hcomb
  obtain ⟨g₀, hg₀t, hg₀⟩ : ∃ g₀ ∈ t, 0 < w g₀ := by
    by_contra! hle
    have h0w : ∑ g ∈ t, w g = 0 := Finset.sum_eq_zero fun g hg ↦
      le_antisymm (hle g hg) (hw0 g hg)
    linarith
  have hpos : 0 < inner ℝ x₀ (0 : EuclideanSpace ℝ (Fin p)) := by
    rw [← hcomb, inner_sum]
    simp_rw [real_inner_smul_right]
    exact lt_of_lt_of_le (mul_pos hg₀ (hall g₀))
      (Finset.single_le_sum (fun g hg ↦ mul_nonneg (hw0 g hg) (hall g).le) hg₀t)
  simp at hpos

/-- **Soberón–Strausz Lemma 1** (*Discrete & Computational Geometry* 47 (2012), 457):
if a finite group `G` with `Fintype.card G ≤ p` acts compatibly on `n ≥ p * (t + 1) + 1` orbits
in `EuclideanSpace ℝ (Fin p)`, then there is a selection across the orbits that captures the origin
with tolerance `t`. -/
private lemma soberon_strausz_orbit_tolerance {p : ℕ} (hp : 1 ≤ p)
    {G : Type*} [AddCommGroup G] [Fintype G] (hG : Fintype.card G ≤ p) :
    ∀ (t : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (_hι : p * (t + 1) + 1 ≤ Fintype.card ι)
      (act : G → ι → EuclideanSpace ℝ (Fin p))
      (_horbit : ∀ i : ι, (0 : EuclideanSpace ℝ (Fin p)) ∈
        convexHull ℝ (Set.range fun g ↦ act g i))
      (_hequiv : ∀ (g : G) (s : Finset ι) (γ : ι → G),
        (0 : EuclideanSpace ℝ (Fin p)) ∈
          convexHull ℝ ((fun i ↦ act (γ i) i) '' (s : Set ι)) →
        (0 : EuclideanSpace ℝ (Fin p)) ∈
          convexHull ℝ ((fun i ↦ act (g + γ i) i) '' (s : Set ι))),
      ∃ α : ι → G, ∀ C : Finset ι, C.card ≤ t →
        (0 : EuclideanSpace ℝ (Fin p)) ∈
          convexHull ℝ ((fun i ↦ act (α i) i) '' ((Cᶜ : Finset ι) : Set ι))
  | 0, ι, _, _, hι, act, horbit, _ => by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) + 1 ≤ Fintype.card ι := by
      simpa [finrank_euclideanSpace_fin] using hι
    obtain ⟨z, hzS, h0z⟩ := Convex.colorful_caratheodory_fintype hfin horbit
    choose α hα using hzS
    refine ⟨α, fun C hC ↦ ?_⟩
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
    subst hC0
    have himg : (fun i ↦ act (α i) i) '' ((∅ᶜ : Finset ι) : Set ι) = Set.range z := by
      ext y
      simp only [Finset.compl_empty, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hα i).symm.trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hα i).trans hi⟩⟩
    rwa [himg]
  | t + 1, ι, _, _, hι, act, horbit, hequiv => by
    classical
    by_contra! hnot
    have hlt_card : t + 1 ≤ Fintype.card ι := by
      have hp1 : t + 1 ≤ p * (t + 1 + 1) := by nlinarith
      omega
    have hno : ∀ α : ι → G, ∃ C : Finset ι, C.card = t + 1 ∧
        (0 : EuclideanSpace ℝ (Fin p)) ∉
          convexHull ℝ ((fun i ↦ act (α i) i) '' ((Cᶜ : Finset ι) : Set ι)) := fun α ↦ by
      obtain ⟨C₀, hC₀_card, hC₀_not⟩ := hnot α
      obtain ⟨C, hC₀_sub, hC_card⟩ := Finset.exists_superset_card_eq hC₀_card hlt_card
      refine ⟨C, hC_card, fun hmem ↦ hC₀_not (convexHull_mono (Set.image_mono ?_) hmem)⟩
      simpa only [Finset.coe_subset, Finset.compl_subset_compl]
    let Cs : Finset (Finset ι) := Finset.powersetCard (t + 1) Finset.univ
    have hCs_ne : Cs.Nonempty := by
      obtain ⟨C, hC⟩ := hno (fun _ ↦ 0)
      exact ⟨C, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hC.1⟩⟩
    let M : (ι → G) → Finset ι → Set (EuclideanSpace ℝ (Fin p)) := fun α C ↦
      convexHull ℝ ((fun i ↦ act (α i) i) '' ((Cᶜ : Finset ι) : Set ι))
    have hM_ne : ∀ (α : ι → G) (C : Finset ι), C ∈ Cs → (M α C).Nonempty := fun α C hC ↦ by
      have hCc : C.card = t + 1 := (Finset.mem_powersetCard.mp hC).2
      have hpos : 0 < (Cᶜ : Finset ι).card := by
        rw [Finset.card_compl, hCc]
        have hp2 : t + 1 < p * (t + 1 + 1) + 1 := by nlinarith
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
      exact ⟨act (α i₀) i₀, subset_convexHull ℝ _ ⟨i₀, Finset.mem_coe.mpr hi₀, rfl⟩⟩
    have hM_comp : ∀ α C, IsCompact (M α C) := fun α C ↦
      ((Cᶜ : Finset ι).finite_toSet.image _).isCompact_convexHull ℝ
    have hM_conv : ∀ α C, Convex ℝ (M α C) := fun α C ↦ convex_convexHull ℝ _
    let pMin : (α : ι → G) → (C : Finset ι) → C ∈ Cs → EuclideanSpace ℝ (Fin p) :=
      fun α C hC ↦ Classical.choose
        (exists_min_norm_of_isCompact_convex (hM_ne α C hC) (hM_comp α C) (hM_conv α C))
    have hpMin_mem : ∀ α C hC, pMin α C hC ∈ M α C := fun α C hC ↦
      (Classical.choose_spec
        (exists_min_norm_of_isCompact_convex (hM_ne α C hC) (hM_comp α C) (hM_conv α C))).1
    have hpMin_norm : ∀ α C hC, ∀ w ∈ M α C, ‖pMin α C hC‖ ≤ ‖w‖ := fun α C hC ↦
      (Classical.choose_spec
        (exists_min_norm_of_isCompact_convex (hM_ne α C hC) (hM_comp α C) (hM_conv α C))).2.1
    have hpMin_inner : ∀ α C hC, ∀ w ∈ M α C,
        ‖pMin α C hC‖ ^ 2 ≤ inner ℝ (pMin α C hC) w := fun α C hC ↦
      (Classical.choose_spec
        (exists_min_norm_of_isCompact_convex (hM_ne α C hC) (hM_comp α C) (hM_conv α C))).2.2
    let P : (ι → G) → ℝ := fun α ↦ Cs.sup' hCs_ne (fun C ↦ if hC : C ∈ Cs then ‖pMin α C hC‖ else 0)
    have hP_ge : ∀ (α : ι → G) (C : Finset ι) (hC : C ∈ Cs), ‖pMin α C hC‖ ≤ P α := by
      intro α C hC
      simpa only [P, hC, ↓reduceDIte] using
        Finset.le_sup' (fun D ↦ if hD : D ∈ Cs then ‖pMin α D hD‖ else 0) hC
    obtain ⟨α₀, -, hα₀_min⟩ :=
      (Finset.univ : Finset (ι → G)).exists_min_image P Finset.univ_nonempty
    obtain ⟨C₀, hC₀_mem, hC₀_sup⟩ :=
      Finset.exists_mem_eq_sup' hCs_ne (fun C ↦ if hC : C ∈ Cs then ‖pMin α₀ C hC‖ else 0)
    have hPα₀_eq : P α₀ = ‖pMin α₀ C₀ hC₀_mem‖ := by
      simpa only [P, hC₀_mem, ↓reduceDIte] using hC₀_sup
    have hp₀_pos : 0 < P α₀ := by
      obtain ⟨C', hC'_card, hC'_not⟩ := hno α₀
      have hC' : C' ∈ Cs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C', hC'_card⟩
      have hne0 : pMin α₀ C' hC' ≠ 0 := fun h0 ↦ hC'_not (h0 ▸ hpMin_mem α₀ C' hC')
      exact lt_of_lt_of_le (norm_pos_iff.mpr hne0) (hP_ge α₀ C' hC')
    let p₀ : EuclideanSpace ℝ (Fin p) := pMin α₀ C₀ hC₀_mem
    have hp₀_ne : p₀ ≠ 0 := norm_pos_iff.mp (by rw [← hPα₀_eq]; exact hp₀_pos)
    have hp₀_inner_pt : ∀ i ∈ C₀ᶜ, ‖p₀‖ ^ 2 ≤ inner ℝ p₀ (act (α₀ i) i) := fun i hi ↦
      hpMin_inner α₀ C₀ hC₀_mem _ (subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
    obtain ⟨A, hA_sub, hA_card, hp₀_A⟩ := exists_subset_card_le_dim_of_min_norm hp₀_ne
      (hpMin_mem α₀ C₀ hC₀_mem) hp₀_inner_pt
    let B : Finset ι := Aᶜ
    let ιB := {i : ι // i ∈ B}
    have hιB_card : p * (t + 1) + 1 ≤ Fintype.card ιB := by
      rw [Fintype.card_coe, Finset.card_compl]
      have hmul : p * (t + 1 + 1) = p * (t + 1) + p := by ring
      omega
    let actB : G → ιB → EuclideanSpace ℝ (Fin p) := fun g b ↦ act g b.val
    have horbitB : ∀ b : ιB,
        (0 : EuclideanSpace ℝ (Fin p)) ∈ convexHull ℝ (Set.range fun g ↦ actB g b) :=
      fun b ↦ horbit b.val
    have hequivB : ∀ (g : G) (sB : Finset ιB) (γB : ιB → G),
        (0 : EuclideanSpace ℝ (Fin p)) ∈
          convexHull ℝ ((fun b ↦ actB (γB b) b) '' (sB : Set ιB)) →
        (0 : EuclideanSpace ℝ (Fin p)) ∈
          convexHull ℝ ((fun b ↦ actB (g + γB b) b) '' (sB : Set ιB)) := by
      intro g sB γB hmem
      let emb : ιB ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let s : Finset ι := sB.map emb
      let γ : ι → G := fun i ↦ if hi : i ∈ B then γB ⟨i, hi⟩ else 0
      have hγB : ∀ a : ιB, γ a.val = γB a := fun a ↦ by
        simp only [γ, a.property, ↓reduceDIte, Subtype.coe_eta]
      have himg1 : ((fun b ↦ actB (γB b) b) '' (sB : Set ιB)) =
          ((fun i ↦ act (γ i) i) '' (s : Set ι)) := by
        ext y
        simp only [Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a.val, Finset.mem_map.mpr ⟨a, ha, rfl⟩, by simp only [actB, hγB a]⟩
        · rintro ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
          exact ⟨a, ha, by simp only [emb, Function.Embedding.coeFn_mk, actB, hγB a]⟩
      have himg2 : ((fun b ↦ actB (g + γB b) b) '' (sB : Set ιB)) =
          ((fun i ↦ act (g + γ i) i) '' (s : Set ι)) := by
        ext y
        simp only [Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a.val, Finset.mem_map.mpr ⟨a, ha, rfl⟩, by simp only [actB, hγB a]⟩
        · rintro ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
          exact ⟨a, ha, by simp only [emb, Function.Embedding.coeFn_mk, actB, hγB a]⟩
      rw [himg2]
      exact hequiv g s γ (himg1 ▸ hmem)
    obtain ⟨β, hβ⟩ := soberon_strausz_orbit_tolerance hp hG t hιB_card actB horbitB hequivB
    choose h hh using fun b : ιB ↦
      exists_inner_nonpos_of_zero_mem_convexHull_range (x₀ := p₀) (horbit b.val)
    let φ : ιB → G := fun b ↦ h b - β b
    have hfib : ∃ g : G, t + 2 ≤ (Finset.univ.filter fun b : ιB ↦ φ b = g).card := by
      by_contra! hall
      have hle_sum : Fintype.card ιB ≤ Fintype.card G * (t + 1) := by
        calc Fintype.card ιB
            = (Finset.univ : Finset ιB).card := (Finset.card_univ).symm
          _ = ∑ g ∈ (Finset.univ : Finset G),
                (Finset.univ.filter fun b : ιB ↦ φ b = g).card :=
              Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
          _ ≤ ∑ _g ∈ (Finset.univ : Finset G), (t + 1) := Finset.sum_le_sum fun g _ ↦ by
              have hg := hall g; omega
          _ = Fintype.card G * (t + 1) := by simp
      have hmul : Fintype.card G * (t + 1) ≤ p * (t + 1) := Nat.mul_le_mul_right (t + 1) hG
      omega
    obtain ⟨g, hg_card⟩ := hfib
    let α₁ : ι → G := fun i ↦ if hi : i ∈ B then g + β ⟨i, hi⟩ else α₀ i
    have hP_lt : P α₁ < ‖p₀‖ := by
      refine (Finset.sup'_lt_iff hCs_ne).mpr fun C' hC' ↦ ?_
      have hC'_card : C'.card = t + 1 := (Finset.mem_powersetCard.mp hC').2
      by_cases hCB : (C' ∩ B).card ≤ t
      · let D : Finset ιB := Finset.univ.filter fun b : ιB ↦ b.val ∈ C'
        have hD_card : D.card ≤ t := by
          have hsub : D.image Subtype.val ⊆ C' ∩ B := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨b, hb, rfl⟩
            exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2, b.property⟩
          have hcard_eq : (D.image Subtype.val).card = D.card :=
            Finset.card_image_of_injective D Subtype.val_injective
          exact hcard_eq ▸ (Finset.card_le_card hsub).trans hCB
        have h0_Dc := hequivB g (Dᶜ) β (hβ D hD_card)
        have hsub_M : ((fun b ↦ actB (g + β b) b) '' ((Dᶜ : Finset ιB) : Set ιB)) ⊆
            ((fun i ↦ act (α₁ i) i) '' ((C'ᶜ : Finset ι) : Set ι)) := by
          rintro _ ⟨b, hb, rfl⟩
          have hbD : b ∉ D := Finset.mem_compl.mp (Finset.mem_coe.mp hb)
          have hbC' : b.val ∉ C' := fun hc ↦ hbD (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hc⟩)
          refine ⟨b.val, Finset.mem_coe.mpr (Finset.mem_compl.mpr hbC'), ?_⟩
          simp only [α₁, b.property, ↓reduceDIte, Subtype.coe_eta, actB]
        have h0_M : (0 : EuclideanSpace ℝ (Fin p)) ∈ M α₁ C' :=
          convexHull_mono hsub_M h0_Dc
        have hle0 : ‖pMin α₁ C' hC'‖ ≤ 0 := by
          simpa using hpMin_norm α₁ C' hC' 0 h0_M
        have hp₀_pos' : 0 < ‖p₀‖ := by rw [← hPα₀_eq]; exact hp₀_pos
        have hif : (if hC'₁ : C' ∈ Cs then ‖pMin α₁ C' hC'₁‖ else 0) = ‖pMin α₁ C' hC'‖ := by
          simp only [hC', ↓reduceDIte]
        linarith
      · have hC'_inter_eq : C' ∩ B = C' := Finset.eq_of_subset_of_card_le
          Finset.inter_subset_left (by omega)
        have hC'_sub_B : C' ⊆ B := by
          intro i hi
          rw [← hC'_inter_eq] at hi
          exact (Finset.mem_inter.mp hi).2
        have hA_sub_Cc : A ⊆ C'ᶜ := by
          intro i hiA
          exact Finset.mem_compl.mpr fun hiC' ↦
            Finset.mem_compl.mp (hC'_sub_B hiC') hiA
        have hp₀_M : p₀ ∈ M α₁ C' := by
          have himg_A : ((fun i ↦ act (α₀ i) i) '' (A : Set ι)) =
              ((fun i ↦ act (α₁ i) i) '' (A : Set ι)) := by
            ext y
            simp only [Set.mem_image, Finset.mem_coe]
            constructor <;> rintro ⟨i, hiA, rfl⟩ <;>
              exact ⟨i, hiA, by have hnB : i ∉ B := Finset.notMem_compl.mpr hiA; simp [α₁, hnB]⟩
          rw [himg_A] at hp₀_A
          exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hA_sub_Cc)) hp₀_A
        let Fg : Finset ιB := Finset.univ.filter fun b : ιB ↦ φ b = g
        let D : Finset ιB := Finset.univ.filter fun b : ιB ↦ b.val ∈ C'
        have hD_le : D.card ≤ t + 1 := by
          have hsub : D.image Subtype.val ⊆ C' := fun i hi ↦ by
            rcases Finset.mem_image.mp hi with ⟨b, hb, rfl⟩
            exact (Finset.mem_filter.mp hb).2
          have hcard_eq : (D.image Subtype.val).card = D.card :=
            Finset.card_image_of_injective D Subtype.val_injective
          exact hcard_eq ▸ (Finset.card_le_card hsub).trans hC'_card.le
        have hnot_sub : ¬ Fg ⊆ D := fun hsub ↦ by
          have hcard_le := Finset.card_le_card hsub
          have hFg_ge : t + 2 ≤ Fg.card := hg_card
          omega
        obtain ⟨b, hbFg, hbD⟩ := Finset.not_subset.mp hnot_sub
        have hbC' : b.val ∉ C' := fun hc ↦ hbD (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hc⟩)
        have hb_eq : g + β b = h b :=
          (eq_add_of_sub_eq (Finset.mem_filter.mp hbFg).2).symm
        have hact_eq : act (α₁ b.val) b.val = act (h b) b.val := by
          simp only [α₁, b.property, ↓reduceDIte, Subtype.coe_eta, hb_eq]
        have hact_M : act (α₁ b.val) b.val ∈ M α₁ C' :=
          subset_convexHull ℝ _ ⟨b.val, Finset.mem_coe.mpr (Finset.mem_compl.mpr hbC'), rfl⟩
        have hinner_le : inner ℝ p₀ (act (α₁ b.val) b.val) ≤ 0 := hact_eq ▸ hh b
        obtain ⟨q, hq_seg, hq_lt⟩ := exists_segment_norm_lt_of_inner_nonpos hp₀_ne hinner_le
        have hq_M : q ∈ M α₁ C' := (hM_conv α₁ C').segment_subset hp₀_M hact_M hq_seg
        have hle_q : ‖pMin α₁ C' hC'‖ ≤ ‖q‖ := hpMin_norm α₁ C' hC' q hq_M
        have hif : (if hC'₁ : C' ∈ Cs then ‖pMin α₁ C' hC'₁‖ else 0) = ‖pMin α₁ C' hC'‖ := by
          simp only [hC', ↓reduceDIte]
        linarith
    have hmin := hα₀_min α₁ (Finset.mem_univ α₁)
    linarith [hPα₀_eq]

private lemma sarkaria_vec_sum {r : ℕ} (hr : 2 ≤ r) (a : Fin (r - 1)) :
    ∑ k : Fin r, (if k.val < r - 1 then (if k.val = a.val then (1 : ℝ) else 0) else -1) = 0 := by
  let k_last : Fin r := ⟨r - 1, by omega⟩
  let k_a : Fin r := ⟨a.val, by omega⟩
  have hka_mem : k_a ∈ Finset.univ.erase k_last := Finset.mem_erase.mpr
    ⟨fun heq ↦ by have : a.val = r - 1 := congrArg Fin.val heq; omega, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k_last), ← Finset.add_sum_erase _ _ hka_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase k_last).erase k_a,
      (if k.val < r - 1 then (if k.val = a.val then (1 : ℝ) else 0) else -1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne_a : k ≠ k_a := (Finset.mem_erase.mp hk).1
    have hne_last : k ≠ k_last := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    have hlt : k.val < r - 1 := by
      have := k.isLt; have : k.val ≠ r - 1 := fun h ↦ hne_last (Fin.ext h); omega
    have hne_val : k.val ≠ a.val := fun h ↦ hne_a (Fin.ext h)
    simp [hlt, hne_val]
  rw [hrest]
  simp [k_last, k_a, a.isLt]

private lemma sarkaria_vec_rel {r : ℕ} (hr : 2 ≤ r) (c : Fin r → ℝ)
    (hc : ∀ a : Fin (r - 1),
      ∑ k : Fin r, c k * (if k.val < r - 1 then (if k.val = a.val then (1 : ℝ) else 0) else -1) = 0)
    (k₁ k₂ : Fin r) : c k₁ = c k₂ := by
  let k_last : Fin r := ⟨r - 1, by omega⟩
  suffices h_eq_last : ∀ k : Fin r, c k = c k_last from (h_eq_last k₁).trans (h_eq_last k₂).symm
  intro k
  by_cases hlt : k.val < r - 1
  · let a : Fin (r - 1) := ⟨k.val, hlt⟩
    have h0 := hc a
    have hk_mem : k ∈ Finset.univ.erase k_last := Finset.mem_erase.mpr
      ⟨fun heq ↦ by have : k.val = r - 1 := congrArg Fin.val heq; omega, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k_last),
      ← Finset.add_sum_erase _ _ hk_mem] at h0
    have hrest : ∑ j ∈ (Finset.univ.erase k_last).erase k,
        c j * (if j.val < r - 1 then (if j.val = a.val then (1 : ℝ) else 0) else -1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne_k : j ≠ k := (Finset.mem_erase.mp hj).1
      have hne_last : j ≠ k_last := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      have hjlt : j.val < r - 1 := by
        have := j.isLt; have : j.val ≠ r - 1 := fun h ↦ hne_last (Fin.ext h); omega
      have hne_val : j.val ≠ k.val := fun h ↦ hne_k (Fin.ext h)
      simp [a, hjlt, hne_val]
    rw [hrest] at h0
    simp only [k_last, lt_self_iff_false, ↓reduceIte, a, hlt] at h0
    linarith
  · exact congrArg c (Fin.ext (by change k.val = r - 1; have := k.isLt; omega))

private lemma hasIndexedTolerantPartition_soberon_strausz {d r t : ℕ} [NeZero r]
    (hd : 1 ≤ d) (hr : 2 ≤ r) {ι : Type} [Fintype ι]
    (hcard : (r - 1) * (t + 1) * (d + 1) + 1 ≤ Fintype.card ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    HasIndexedTolerantPartition f r t := by
  classical
  let p := (r - 1) * (d + 1)
  have hp : 1 ≤ p := Nat.mul_pos (by omega) (by omega)
  have hG : Fintype.card (Fin r) ≤ p := by
    rw [Fintype.card_fin]
    have hp2 : (r - 1) * 2 ≤ (r - 1) * (d + 1) := Nat.mul_le_mul_left (r - 1) (by omega)
    omega
  have hι : p * (t + 1) + 1 ≤ Fintype.card ι := by
    have : p * (t + 1) = (r - 1) * (t + 1) * (d + 1) := by dsimp [p]; ring
    omega
  let y : ι → Fin (d + 1) → ℝ := fun i ↦ Fin.lastCases 1 (fun j ↦ f i j)
  let v : Fin r → Fin (r - 1) → ℝ := fun k a ↦
    if k.val < r - 1 then (if k.val = a.val then (1 : ℝ) else 0) else -1
  let act : Fin r → ι → EuclideanSpace ℝ (Fin p) := fun k i ↦
    WithLp.toLp 2 (fun q : Fin p ↦ v k (finProdFinEquiv.symm q).1 * y i (finProdFinEquiv.symm q).2)
  have hact_apply : ∀ (k : Fin r) (i : ι) (a : Fin (r - 1)) (b : Fin (d + 1)),
      act k i (finProdFinEquiv (a, b)) = v k a * y i b := fun k i a b ↦ by
    simp [act]
  have horbit : ∀ i : ι,
      (0 : EuclideanSpace ℝ (Fin p)) ∈ convexHull ℝ (Set.range fun k ↦ act k i) := fun i ↦ by
    let w : Fin r → ℝ := fun _ ↦ (r : ℝ)⁻¹
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw1 : ∑ k : Fin r, w k = 1 := by simp [w, hr0]
    refine mem_convexHull_of_exists_fintype w (fun k ↦ act k i) (fun _ ↦ by positivity)
      hw1 (fun k ↦ Set.mem_range_self k) ?_
    ext q
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, hact_apply]
    calc ∑ k : Fin r, w k * (v k a * y i b)
        = (r : ℝ)⁻¹ * (∑ k : Fin r, v k a) * y i b := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring
      _ = 0 := by rw [sarkaria_vec_sum hr a]; ring
  have hequiv : ∀ (g : Fin r) (s : Finset ι) (γ : ι → Fin r),
      (0 : EuclideanSpace ℝ (Fin p)) ∈ convexHull ℝ ((fun i ↦ act (γ i) i) '' (s : Set ι)) →
      (0 : EuclideanSpace ℝ (Fin p)) ∈
        convexHull ℝ ((fun i ↦ act (g + γ i) i) '' (s : Set ι)) := by
    intro g s γ hmem
    obtain ⟨w, hw0, hw1, hwsum⟩ := exists_finset_weights_of_mem_convexHull_image hmem
    let bucket : Fin r → Finset ι := fun k ↦ s.filter fun i ↦ γ i = k
    have hc_const : ∀ (b : Fin (d + 1)) (k₁ k₂ : Fin r),
        (∑ i ∈ bucket k₁, w i * y i b) = ∑ i ∈ bucket k₂, w i * y i b := fun b ↦
      sarkaria_vec_rel hr (fun k ↦ ∑ i ∈ bucket k, w i * y i b) fun a ↦ by
        have h0ab : ∑ i ∈ s, w i * act (γ i) i (finProdFinEquiv (a, b)) = 0 := by
          have h0 : (∑ i ∈ s, w i • act (γ i) i) (finProdFinEquiv (a, b)) = 0 := by
            rw [hwsum]; rfl
          simpa [smul_eq_mul] using h0
        have hrew : ∀ i ∈ s, w i * act (γ i) i (finProdFinEquiv (a, b)) =
            w i * y i b * v (γ i) a := fun i _ ↦ by
          rw [hact_apply]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_fiberwise_of_maps_to (g := γ)
          (t := (Finset.univ : Finset (Fin r))) (fun _ _ ↦ Finset.mem_univ _)] at h0ab
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h0ab
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    have hsum_zero : ∑ i ∈ s, w i • act (g + γ i) i = 0 := by
      ext q
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply, hact_apply]
      have hrew : ∀ i ∈ s, w i * (v (g + γ i) a * y i b) =
          w i * y i b * v (g + γ i) a := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_fiberwise_of_maps_to (g := γ)
        (t := (Finset.univ : Finset (Fin r))) (fun _ _ ↦ Finset.mem_univ _)]
      have hfac : ∑ k : Fin r, ∑ i ∈ bucket k, w i * y i b * v (g + γ i) a =
          (∑ i ∈ bucket 0, w i * y i b) * ∑ k : Fin r, v (g + k) a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : ∑ i ∈ bucket k, w i * y i b * v (g + γ i) a =
            (∑ i ∈ bucket k, w i * y i b) * v (g + k) a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        rw [hk, hc_const b k 0]
      rw [hfac]
      change (∑ i ∈ bucket 0, w i * y i b) * ∑ k : Fin r, v (Equiv.addLeft g k) a = 0
      rw [Equiv.sum_comp (Equiv.addLeft g) (fun k ↦ v k a), sarkaria_vec_sum hr a, mul_zero]
    rw [← hsum_zero, ← Finset.centerMass_eq_of_sum_1 s (fun i ↦ act (g + γ i) i) hw1]
    exact s.centerMass_mem_convexHull hw0 (by linarith) fun i hi ↦ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  obtain ⟨α, hα⟩ := soberon_strausz_orbit_tolerance hp hG t hι act horbit hequiv
  let P : Fin r → Finset ι := fun k ↦ Finset.univ.filter fun i ↦ α i = k
  refine hasIndexedTolerantPartition_iff.mpr ⟨P, isIndexedTolerantPartition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro k₁ k₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne (((Finset.mem_filter.mp hi₁).2).symm.trans (Finset.mem_filter.mp hi₂).2)
  · intro i
    exact ⟨α i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  · intro J hJ
    obtain ⟨w, hw0, hw1, hwsum⟩ := exists_finset_weights_of_mem_convexHull_image (hα J hJ)
    have hbucket : ∀ k : Fin r, (Jᶜ).filter (fun i ↦ α i = k) = P k \ J := fun k ↦ by
      ext i
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and,
        P]
      exact and_comm
    have hc_const : ∀ (b : Fin (d + 1)) (k₁ k₂ : Fin r),
        (∑ i ∈ P k₁ \ J, w i * y i b) = ∑ i ∈ P k₂ \ J, w i * y i b := fun b ↦
      sarkaria_vec_rel hr (fun k ↦ ∑ i ∈ P k \ J, w i * y i b) fun a ↦ by
        have h0ab : ∑ i ∈ Jᶜ, w i * act (α i) i (finProdFinEquiv (a, b)) = 0 := by
          have h0 : (∑ i ∈ Jᶜ, w i • act (α i) i) (finProdFinEquiv (a, b)) = 0 := by
            rw [hwsum]; rfl
          simpa [smul_eq_mul] using h0
        have hrew : ∀ i ∈ Jᶜ, w i * act (α i) i (finProdFinEquiv (a, b)) =
            w i * y i b * v (α i) a := fun i _ ↦ by
          rw [hact_apply]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_fiberwise_of_maps_to (g := α)
          (t := (Finset.univ : Finset (Fin r))) (fun _ _ ↦ Finset.mem_univ _)] at h0ab
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h0ab
        rw [hbucket k, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hiP : α i = k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
          rw [hiP]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpart_sum : ∀ k : Fin r, ∑ i ∈ P k \ J, (r : ℝ) * w i = 1 := fun k ↦ by
      have hy_last : ∀ i : ι, y i (Fin.last d) = 1 := fun _ ↦ Fin.lastCases_last
      have hconst : ∀ m : Fin r, ∑ i ∈ P m \ J, w i = ∑ i ∈ P k \ J, w i := fun m ↦ by
        simpa only [hy_last, mul_one] using hc_const (Fin.last d) m k
      have htot : ∑ m : Fin r, ∑ i ∈ P m \ J, w i = 1 := by
        have := Finset.sum_fiberwise_of_maps_to (s := Jᶜ) (g := α)
          (t := (Finset.univ : Finset (Fin r))) (fun _ _ ↦ Finset.mem_univ _) w
        simpa only [hbucket, hw1] using this
      have hmul : (r : ℝ) * ∑ i ∈ P k \ J, w i = 1 := by
        calc (r : ℝ) * ∑ i ∈ P k \ J, w i
            = ∑ _m : Fin r, ∑ i ∈ P k \ J, w i := by simp
          _ = ∑ m : Fin r, ∑ i ∈ P m \ J, w i := Finset.sum_congr rfl fun m _ ↦ (hconst m).symm
          _ = 1 := htot
      rwa [← Finset.mul_sum]
    let p_common : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ (r : ℝ) * ∑ i ∈ P 0 \ J, w i * f i j)
    refine ⟨p_common, Set.mem_iInter.mpr fun k ↦ ?_⟩
    have hp_eq : ∑ i ∈ P k \ J, ((r : ℝ) * w i) • f i = p_common := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        p_common]
      have hcj := hc_const j.castSucc k 0
      have hy_cast : ∀ i : ι, y i j.castSucc = f i j := fun _ ↦ Fin.lastCases_castSucc j
      simp_rw [hy_cast] at hcj
      rw [← hcj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hmem_sdiff : p_common ∈ convexHull ℝ (f '' ((P k \ J : Finset ι) : Set ι)) := by
      rw [← hp_eq, ← Finset.centerMass_eq_of_sum_1 (P k \ J) f (hpart_sum k)]
      exact (P k \ J).centerMass_mem_convexHull
        (fun i hi ↦ mul_nonneg (by positivity)
          (hw0 i (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)))
        (by linarith [hpart_sum k])
        fun i hi ↦ Set.mem_image_of_mem f (Finset.mem_coe.mpr hi)
    simpa [Finset.coe_sdiff] using hmem_sdiff

private lemma toleratedTverbergNumber_le_soberon_strausz_of_two_le {d r : ℕ}
    (hd : 1 ≤ d) (hr : 2 ≤ r) (t : ℕ) :
    toleratedTverbergNumber d t r ≤ (r - 1) * (t + 1) * (d + 1) + 1 := by
  refine toleratedTverbergNumber_le_of_forall fun X hcard ↦ ?_
  have hr1 : 1 ≤ r := by omega
  have hr_ne : NeZero r := ⟨by omega⟩
  have hcard' : (r - 1) * (t + 1) * (d + 1) + 1 ≤ Fintype.card X := by
    simpa only [Fintype.card_coe] using hcard
  let emb : X ↪ EuclideanSpace ℝ (Fin d) := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Finset.univ.map emb ⊆ X := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, -, rfl⟩
    exact y.property
  have hpart := @hasIndexedTolerantPartition_soberon_strausz d r t hr_ne hd hr X _ hcard' emb
  exact hpart.hasTolerantPartition_of_subset hr1 hsub

/-- **Soberón–Strausz Prime-Power Tolerated Tverberg Theorem** (P. Soberón and R. Strausz,
*A generalisation of Tverberg's theorem*, Discrete & Computational Geometry 47 (2012), no. 3,
455–460, Theorem 1): for every dimension `1 ≤ d`, every prime power `r` (`IsPrimePow r`), and every
tolerance `t : ℕ`, the tolerated Tverberg number on `EuclideanSpace ℝ (Fin d)` satisfies
`toleratedTverbergNumber d t r ≤ (r - 1) * (t + 1) * (d + 1) + 1`. -/
theorem soberon_strausz_toleratedTverbergNumber_le {d r : ℕ} (hd : 1 ≤ d)
    (hr : IsPrimePow r) (t : ℕ) :
    toleratedTverbergNumber d t r ≤ (r - 1) * (t + 1) * (d + 1) + 1 :=
  toleratedTverbergNumber_le_soberon_strausz_of_two_le hd hr.two_le t

/-- **Soberón–Strausz Theorem (finite-dimensional vector-space form)**: in any finite-dimensional
real vector space `E` with `1 ≤ Module.finrank ℝ E`, for every prime power `r` (`IsPrimePow r`) and
every `t : ℕ`, any finite set `X : Finset E` with
`(r - 1) * (t + 1) * (Module.finrank ℝ E + 1) + 1 ≤ X.card` admits a `t`-tolerant `r`-partition. -/
theorem soberon_strausz_hasTolerantPartition {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {r t : ℕ} (hd : 1 ≤ Module.finrank ℝ E) (hr : IsPrimePow r)
    {X : Finset E}
    (hcard : (r - 1) * (t + 1) * (Module.finrank ℝ E + 1) + 1 ≤ X.card) :
    HasTolerantPartition X r t := by
  let d := Module.finrank ℝ E
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ E).equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  let X' : Finset (EuclideanSpace ℝ (Fin d)) := X.map e.toAffineEquiv.toEquiv.toEmbedding
  have hr1 : 1 ≤ r := Nat.le_of_lt hr.one_lt
  have hle : toleratedTverbergNumber d t r ≤ X'.card := by
    rw [Finset.card_map]
    exact (soberon_strausz_toleratedTverbergNumber_le hd hr t).trans hcard
  exact (hasTolerantPartition_map_affineEquiv_iff e.toAffineEquiv X).mp
    (hasTolerantPartition_of_toleratedTverbergNumber_le hr1 hle)

/-- **García-Colín two-part tolerated Radon bound (`r = 2`)**: for `1 ≤ d` and any `t : ℕ`,
`toleratedTverbergNumber d t 2 ≤ (t + 1) * (d + 1) + 1`. -/
theorem garcia_colin_toleratedTverbergNumber_two_le {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    toleratedTverbergNumber d t 2 ≤ (t + 1) * (d + 1) + 1 := by
  simpa using soberon_strausz_toleratedTverbergNumber_le hd Nat.prime_two.isPrimePow t

/-- **Larman's theorem (`r = 2, t = 1`)**: for `1 ≤ d`,
`toleratedTverbergNumber d 1 2 ≤ 2 * d + 3`. -/
theorem larman_toleratedTverbergNumber_one_two_le {d : ℕ} (hd : 1 ≤ d) :
    toleratedTverbergNumber d 1 2 ≤ 2 * d + 3 := by
  have h := garcia_colin_toleratedTverbergNumber_two_le hd 1
  omega

/-- **Unconditional composite-`r` tolerated Tverberg bound**: for every `1 ≤ d`, every `2 ≤ r`
(without assuming `r` is a prime power), and every `t : ℕ`,
`toleratedTverbergNumber d t r ≤ (2 * r - 2) * (t + 1) * (d + 1) + 1`. -/
theorem toleratedTverbergNumber_le_two_mul_sub_two {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) (t : ℕ) :
    toleratedTverbergNumber d t r ≤ (2 * r - 2) * (t + 1) * (d + 1) + 1 := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (r - 1) (by omega)
  have hr1 : 1 ≤ r := by omega
  have hrp : r ≤ p := by omega
  have hp_sub : p - 1 ≤ 2 * r - 2 := by omega
  calc toleratedTverbergNumber d t r
      ≤ toleratedTverbergNumber d t p := toleratedTverbergNumber_mono_right d t hr1 hrp
    _ ≤ (p - 1) * (t + 1) * (d + 1) + 1 :=
        soberon_strausz_toleratedTverbergNumber_le hd hp.isPrimePow t
    _ ≤ (2 * r - 2) * (t + 1) * (d + 1) + 1 := by
        gcongr

/-- **Soberón–Strausz integer-floor lower bound on `setTolerance`**: for `1 ≤ d`, any prime power
`r`, and any finite set `X : Finset (EuclideanSpace ℝ (Fin d))`,
`(X.card - 1) / ((r - 1) * (d + 1)) - 1 ≤ setTolerance X r`. -/
theorem soberon_strausz_div_sub_one_le_setTolerance {d r : ℕ} (hd : 1 ≤ d) (hr : IsPrimePow r)
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    (X.card - 1) / ((r - 1) * (d + 1)) - 1 ≤ setTolerance X r := by
  have hr2 : 2 ≤ r := hr.two_le
  let m := (r - 1) * (d + 1)
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  set q := (X.card - 1) / m
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq]
  · refine le_setTolerance (by omega)
      (hasTolerantPartition_of_toleratedTverbergNumber_le (by omega) (t := q - 1) ?_)
    have hstep := soberon_strausz_toleratedTverbergNumber_le hd hr (q - 1)
    rw [Nat.sub_add_cancel hq] at hstep
    have hmul : q * m ≤ X.card - 1 := (Nat.le_div_iff_mul_le hm).mp le_rfl
    have hpos : 1 ≤ X.card := by
      by_contra! hc0
      have hc : X.card = 0 := Nat.lt_one_iff.mp hc0
      simp [q, hc] at hq
    calc toleratedTverbergNumber d (q - 1) r
        ≤ (r - 1) * q * (d + 1) + 1 := hstep
      _ = q * m + 1 := by dsimp [m]; ring
      _ ≤ (X.card - 1) + 1 := Nat.add_le_add_right hmul 1
      _ = X.card := Nat.sub_add_cancel hpos

/-- **Soberón–Strausz integer-floor lower bound on `minTolerance`**: for `1 ≤ d`, any prime power
`r`, and any `n : ℕ`, `(n - 1) / ((r - 1) * (d + 1)) - 1 ≤ minTolerance n d r`. -/
theorem soberon_strausz_div_sub_one_le_minTolerance {d r : ℕ} (hd : 1 ≤ d) (hr : IsPrimePow r)
    (n : ℕ) :
    (n - 1) / ((r - 1) * (d + 1)) - 1 ≤ minTolerance n d r := by
  obtain ⟨X, hX, htol⟩ := exists_setTolerance_eq_minTolerance n hd r
  rw [← htol, ← hX]
  exact soberon_strausz_div_sub_one_le_setTolerance hd hr X

end Convex
