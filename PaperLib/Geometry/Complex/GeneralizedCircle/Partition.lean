/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.GeneralizedCircle.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Planar Generalized-Circle Arrangements and Component Finiteness

Topological consequences of generalized circles in `ℂ`: boundary infinitude of nonempty bounded
open planar sets, finiteness of connected components after removing finitely many points from a
generalized circle, nonemptiness and path-connectedness of local two-sided half-neighborhoods, and
the finite planar generalized-circle arrangement theorem (a bounded open set `U` whose boundary is
covered by finitely many generalized circles is partitioned into finitely many connected components
upon removing those circles or any open subset `V ⊆ U` with `U \ V` inside their union), together
with concrete positive and negative benchmark witnesses.

## Main declarations

- `Complex.infinite_frontier_of_isOpen_isBounded`
- `Complex.IsGeneralizedCircle.finite_connectedComponentIn_diff`
- `Complex.isPathConnected_ball_inter_genCircleNeg`
- `Complex.isPathConnected_ball_inter_genCirclePos`
- `Complex.finite_connectedComponentIn_diff_union_of_frontier_subset`
- `Complex.finite_connectedComponentIn_diff_of_frontier_subset`
- `Complex.finite_connectedComponents_subtype_of_frontier_subset`
- `Complex.isGeneralizedCircle_unitCircle`
- `Complex.isGeneralizedCircle_realAxis`
- `Complex.not_isGeneralizedCircle_empty`
- `Complex.not_isGeneralizedCircle_unitSquare_boundary`

## References

* Charlene Kalle, Fanni M. Sélley, Jörg M. Thuswaldner, *A finiteness condition for complex
  continued fraction algorithms*, arXiv:2406.18689 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Set Topology

/-! ### Planar boundary infinitude and components of punctured generalized circles -/

/-- For every nonempty bounded open planar set `C ⊆ ℂ`, the topological boundary `frontier C`
is infinite. -/
theorem infinite_frontier_of_isOpen_isBounded {C : Set ℂ} (hC_ne : C.Nonempty)
    (hC_bdd : Bornology.IsBounded C) (hC_open : IsOpen C) : (frontier C).Infinite := by
  intro hfin
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have hconn : IsConnected (frontier C)ᶜ :=
    hfin.countable.isConnected_compl_of_one_lt_rank hrank
  have hsplit : (frontier C)ᶜ = C ∪ (closure C)ᶜ := by
    ext z
    simp only [Set.mem_compl_iff, frontier_eq_closure_inter_closure, Set.mem_inter_iff,
      not_and_or, closure_compl, Set.mem_compl_iff, not_not, Set.mem_union]
    rw [hC_open.interior_eq]
    tauto
  have hdisj : Disjoint C (closure C)ᶜ :=
    Disjoint.mono_left subset_closure disjoint_compl_right
  have hne_right : (closure C)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    have hbdd_univ : Bornology.IsBounded (Set.univ : Set ℂ) := hemp ▸ hC_bdd.closure
    rcases hbdd_univ.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
    have hmem := hR (Set.mem_univ ((max R 0 + 1 : ℝ) : ℂ))
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_max_left R 0]
  have hinter := hconn.isPreconnected C (closure C)ᶜ hC_open isClosed_closure.isOpen_compl
    hsplit.subset ⟨hC_ne.some, hsplit.symm.subset (Or.inl hC_ne.some_mem), hC_ne.some_mem⟩
    ⟨hne_right.some, hsplit.symm.subset (Or.inr hne_right.some_mem), hne_right.some_mem⟩
  rcases hinter with ⟨z, _, hzC, hz_not⟩
  exact hdisj.le_bot ⟨hzC, hz_not⟩

private lemma convex_cut_piece {I K' : Set ℝ} (hI : Convex ℝ I) (hK : K'.Finite)
    (S : Finset ℝ) : Convex ℝ {t ∈ I \ K' | ∀ k ∈ hK.toFinset, k < t ↔ k ∈ S} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  have hlo : min t₁ t₂ ≤ a * t₁ + b * t₂ := calc
    min t₁ t₂ = (a + b) * min t₁ t₂ := by rw [hab, one_mul]
    _ = a * min t₁ t₂ + b * min t₁ t₂ := add_mul a b _
    _ ≤ a * t₁ + b * t₂ := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left t₁ t₂) ha)
        (mul_le_mul_of_nonneg_left (min_le_right t₁ t₂) hb)
  have hhi : a * t₁ + b * t₂ ≤ max t₁ t₂ := calc
    a * t₁ + b * t₂ ≤ a * max t₁ t₂ + b * max t₁ t₂ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left t₁ t₂) ha)
        (mul_le_mul_of_nonneg_left (le_max_right t₁ t₂) hb)
    _ = (a + b) * max t₁ t₂ := (add_mul a b _).symm
    _ = max t₁ t₂ := by rw [hab, one_mul]
  refine ⟨⟨hI ht₁.1.1 ht₂.1.1 ha hb hab, fun hkK ↦ ?_⟩, ?_⟩
  · simp only [smul_eq_mul] at hkK
    have hlt_or : t₁ ≤ a * t₁ + b * t₂ ∧ a * t₁ + b * t₂ ≤ t₂ ∨
        t₂ ≤ a * t₁ + b * t₂ ∧ a * t₁ + b * t₂ ≤ t₁ := by
      rcases le_total t₁ t₂ with h | h
      · exact Or.inl ⟨le_of_eq_of_le (min_eq_left h).symm hlo,
          le_of_le_of_eq hhi (max_eq_right h)⟩
      · exact Or.inr ⟨le_of_eq_of_le (min_eq_right h).symm hlo,
          le_of_le_of_eq hhi (max_eq_left h)⟩
    have hk_fin : a * t₁ + b * t₂ ∈ hK.toFinset := hK.mem_toFinset.mpr hkK
    have hne1 : a * t₁ + b * t₂ ≠ t₁ := fun heq ↦ ht₁.1.2 (heq ▸ hkK)
    have hne2 : a * t₁ + b * t₂ ≠ t₂ := fun heq ↦ ht₂.1.2 (heq ▸ hkK)
    rcases hlt_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt1 : a * t₁ + b * t₂ < t₂ := lt_of_le_of_ne h2 hne2
      have hlt2 : a * t₁ + b * t₂ < t₁ := by
        rw [(ht₁.2 _ hk_fin).trans (ht₂.2 _ hk_fin).symm]
        exact hlt1
      linarith
    · have hlt1 : a * t₁ + b * t₂ < t₁ := lt_of_le_of_ne h2 hne1
      have hlt2 : a * t₁ + b * t₂ < t₂ := by
        rw [(ht₂.2 _ hk_fin).trans (ht₁.2 _ hk_fin).symm]
        exact hlt1
      linarith
  · intro k hk
    simp only [smul_eq_mul]
    constructor
    · intro hlt
      by_contra hkS
      have h1 : ¬ k < t₁ := fun h ↦ hkS ((ht₁.2 k hk).mp h)
      have h2 : ¬ k < t₂ := fun h ↦ hkS ((ht₂.2 k hk).mp h)
      have hle : max t₁ t₂ ≤ k := max_le (le_of_not_gt h1) (le_of_not_gt h2)
      linarith
    · intro hkS
      have h1 : k < t₁ := (ht₁.2 k hk).mpr hkS
      have h2 : k < t₂ := (ht₂.2 k hk).mpr hkS
      exact lt_of_lt_of_le (lt_min h1 h2) hlo

private lemma finite_connectedComponentIn_of_convex_diff_finite {A : Set ℂ} {γ : ℝ → ℂ}
    {I K' : Set ℝ} (hI : Convex ℝ I) (hK : K'.Finite) (hγ_cont : ContinuousOn γ I)
    (hγ_eq : γ '' (I \ K') = A) :
    {C : Set ℂ | ∃ z ∈ A, C = connectedComponentIn A z}.Finite := by
  classical
  let piece : Finset ℝ → Set ℝ := fun S ↦ {t ∈ I \ K' | ∀ k ∈ hK.toFinset, k < t ↔ k ∈ S}
  have hcover : I \ K' = ⋃ S ∈ hK.toFinset.powerset, piece S := by
    ext t
    constructor
    · intro ht
      refine Set.mem_iUnion₂.mpr ⟨hK.toFinset.filter (fun k ↦ k < t),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _), ht, ?_⟩
      intro k hk
      simp [Finset.mem_filter, hk]
    · intro ht
      rcases Set.mem_iUnion₂.mp ht with ⟨_, _, ht_mem, _⟩
      exact ht_mem
  have hpiece_img_preconn : ∀ S, IsPreconnected (γ '' piece S) := fun S ↦
    (convex_cut_piece hI hK S).isPreconnected.image γ (hγ_cont.mono fun _ ht ↦ ht.1.1)
  have hpiece_img_sub : ∀ S, γ '' piece S ⊆ A := fun S ↦ by
    rw [← hγ_eq]
    exact Set.image_mono fun _ ht ↦ ht.1
  let pick : Finset ℝ → Set ℂ := fun S ↦
    if h : (γ '' piece S).Nonempty then connectedComponentIn A h.some else ∅
  refine Set.Finite.subset (s := pick '' (hK.toFinset.powerset : Set (Finset ℝ)))
    ((hK.toFinset.powerset : Finset (Finset ℝ)).finite_toSet.image pick) ?_
  rintro C ⟨z, hzA, rfl⟩
  have hz_im : z ∈ γ '' (I \ K') := hγ_eq.symm ▸ hzA
  rcases hz_im with ⟨t, ht, rfl⟩
  rw [hcover] at ht
  rcases Set.mem_iUnion₂.mp ht with ⟨S, hS_mem, htS⟩
  have hne : (γ '' piece S).Nonempty := ⟨γ t, t, htS, rfl⟩
  refine ⟨S, hS_mem, ?_⟩
  dsimp [pick]
  split_ifs
  have ht_comp := (hpiece_img_preconn S).subset_connectedComponentIn
    ⟨t, htS, rfl⟩ (hpiece_img_sub S)
  exact (connectedComponentIn_eq (ht_comp hne.some_mem)).symm

/-- For every generalized circle `G` and finite set `F ⊆ ℂ`, `G \ F` has finitely many connected
components in `ℂ`. -/
theorem IsGeneralizedCircle.finite_connectedComponentIn_diff {G F : Set ℂ}
    (hG : IsGeneralizedCircle G) (hF : F.Finite) :
    {C : Set ℂ | ∃ z ∈ G \ F, C = connectedComponentIn (G \ F) z}.Finite := by
  rcases isGeneralizedCircle_iff.mp hG with ⟨a, b, c, h, rfl⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b])
    let z₀ : ℂ := ((c / (2 * ‖b‖ ^ 2)) : ℝ) • b
    let v : ℂ := Complex.I * b
    let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℝ) • v
    have hv : v ≠ 0 := mul_ne_zero Complex.I_ne_zero hb
    have hγ_inj : Function.Injective γ := fun t₁ t₂ h12 ↦ by
      have hdiff : ((t₁ - t₂ : ℝ)) • v = 0 := by
        have hsub := sub_eq_zero.mpr h12
        rw [show z₀ + t₁ • v - (z₀ + t₂ • v) = (t₁ - t₂) • v by
          simp only [Complex.real_smul]; push_cast; ring] at hsub
        exact hsub
      rcases smul_eq_zero.mp hdiff with ht | hv0
      · linarith
      · exact absurd hv0 hv
    let K' : Set ℝ := γ ⁻¹' F
    have hK' : K'.Finite := hF.preimage hγ_inj.injOn
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ_eq : γ '' (Set.univ \ K') = genCircle 0 b c \ F := by
      ext z
      constructor
      · rintro ⟨t, ⟨_, htK⟩, rfl⟩
        exact ⟨(mem_genCircle_zero_iff_exists_add_smul hb c _).mpr ⟨t, rfl⟩, htK⟩
      · rintro ⟨hzG, hzF⟩
        rcases (mem_genCircle_zero_iff_exists_add_smul hb c z).mp hzG with ⟨t, hzt⟩
        have hγt : γ t = z := hzt.symm
        exact ⟨t, ⟨Set.mem_univ t, fun htF ↦ hzF (hγt ▸ htF)⟩, hγt⟩
    exact finite_connectedComponentIn_of_convex_diff_finite convex_univ hK'
      hγ_cont.continuousOn hγ_eq
  · let m := genCircleCenter a b
    let r := genCircleRadius a b c
    have hr : 0 < r := genCircleRadius_pos ha h
    let γ : ℝ → ℂ := fun θ ↦ m + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let I : Set ℝ := Set.Icc 0 (2 * Real.pi)
    have hI : Convex ℝ I := convex_Icc 0 (2 * Real.pi)
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    have hK'_w : ∀ w : ℂ, ({θ ∈ I | γ θ = w}).Finite := fun w ↦ by
      by_cases hne : ∃ θ₀ ∈ I, γ θ₀ = w
      · rcases hne with ⟨θ₀, hθ₀I, rfl⟩
        let S : Set ℝ := {θ₀ - 2 * Real.pi, θ₀, θ₀ + 2 * Real.pi}
        refine Set.Finite.subset (s := S) (by simp [S]) fun θ ⟨hθI, hθeq⟩ ↦ ?_
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
          have hsub := add_left_cancel hθeq
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hsub
        rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
        have hθ_eq : θ = θ₀ + k * (2 * Real.pi) := by
          have hk' := congrArg (· / Complex.I) hk
          have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
          rw [mul_div_cancel_right₀ _ hI0, add_div, mul_div_cancel_right₀ _ hI0,
            show ((k : ℂ) * (2 * ↑Real.pi * Complex.I)) / Complex.I = (k : ℂ) * (2 * ↑Real.pi)
              by field_simp [hI0]] at hk'
          simpa using congrArg Complex.re hk'
        have hpi : 0 < Real.pi := Real.pi_pos
        have hk_bound : -2 < k ∧ k < 2 := by
          have hdiff : (k : ℝ) * (2 * Real.pi) = θ - θ₀ := by linarith
          have hθ0_lo : 0 ≤ θ₀ := hθ₀I.1
          have hθ0_hi : θ₀ ≤ 2 * Real.pi := hθ₀I.2
          have hθ_lo : 0 ≤ θ := hθI.1
          have hθ_hi : θ ≤ 2 * Real.pi := hθI.2
          have hk_lo_R : (-2 : ℝ) < (k : ℝ) := by nlinarith
          have hk_hi_R : (k : ℝ) < 2 := by nlinarith
          exact ⟨by exact_mod_cast hk_lo_R, by exact_mod_cast hk_hi_R⟩
        rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl <;>
          simp [S, hθ_eq, sub_eq_add_neg]
      · push Not at hne
        have hemp : {θ ∈ I | γ θ = w} = ∅ := by
          ext θ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h1 h2 ↦ hne θ h1 h2
        rw [hemp]
        exact Set.finite_empty
    let K' : Set ℝ := I ∩ γ ⁻¹' F
    have hK' : K'.Finite := by
      have hsub : K' = ⋃ w ∈ F, {θ ∈ I | γ θ = w} := by
        ext θ
        simp [K', Set.mem_preimage]
      rw [hsub]
      exact hF.biUnion fun w _ ↦ hK'_w w
    have hγ_eq : γ '' (I \ K') = genCircle a b c \ F := by
      rw [genCircle_eq_sphere ha h]
      ext z
      constructor
      · rintro ⟨θ, ⟨hθI, hθK⟩, rfl⟩
        refine ⟨?_, fun hF ↦ hθK ⟨hθI, hF⟩⟩
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      · rintro ⟨hzS, hzF⟩
        rw [Metric.mem_sphere, dist_eq_norm] at hzS
        let u : ℂ := ((r⁻¹ : ℝ) : ℂ) * (z - m)
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
            hzS, inv_mul_cancel₀ hr.ne']
        let θ : ℝ := if 0 ≤ u.arg then u.arg else u.arg + 2 * Real.pi
        have hθI : θ ∈ I := by
          have hlo := Complex.neg_pi_lt_arg u
          have hhi := Complex.arg_le_pi u
          dsimp [θ]
          split_ifs with h0
          · exact ⟨h0, hhi.trans (by linarith [Real.pi_pos])⟩
          · push Not at h0
            exact ⟨by linarith, by linarith⟩
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) = u := by
          have hnorm_u := Complex.norm_mul_exp_arg_mul_I u
          rw [hu_norm, Complex.ofReal_one, one_mul] at hnorm_u
          have h2pi : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
            push_cast; ring
          dsimp [θ]
          split_ifs
          · exact hnorm_u
          · rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2pi,
              Complex.exp_two_pi_mul_I, mul_one, hnorm_u]
        have hγθ : γ θ = z := by
          dsimp [γ]
          rw [hexp]
          dsimp [u]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
            Complex.ofReal_one, one_mul, add_sub_cancel]
        exact ⟨θ, ⟨hθI, fun hθK ↦ hzF (hγθ ▸ hθK.2)⟩, hγθ⟩
    exact finite_connectedComponentIn_of_convex_diff_finite hI hK' hγ_cont.continuousOn hγ_eq

/-! ### Local two-sided path-connectedness -/

private lemma ball_inter_genCircleSigns_nonempty {a : ℝ} {b : ℂ} {c r : ℝ} {q : ℂ}
    (h : a * c < ‖b‖ ^ 2) (hq : q ∈ genCircle a b c) (hr : 0 < r) :
    (Metric.ball q r ∩ genCircleNeg a b c).Nonempty ∧
      (Metric.ball q r ∩ genCirclePos a b c).Nonempty := by
  let v : ℂ := (a : ℂ) * q - b
  have hv : v ≠ 0 := by
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b])
      simpa [v] using hb
    · intro hv0
      have hq_ctr : q = genCircleCenter a b := by
        rw [genCircleCenter_def, eq_div_iff (Complex.ofReal_ne_zero.mpr ha)]
        exact (mul_comm q _).trans (sub_eq_zero.mp hv0)
      have hsp := mem_genCircle_iff.mp hq
      rw [genCircleQuad_eq_mul_norm_sq_sub ha, hq_ctr, genCircleCenter_def, sub_self, norm_zero,
        sq, zero_mul, zero_sub, mul_neg] at hsp
      have hne : -(a * ((‖b‖ ^ 2 - a * c) / a ^ 2)) ≠ 0 := by
        simp only [neg_ne_zero, mul_ne_zero_iff, div_ne_zero_iff]
        exact ⟨ha, sub_ne_zero.mpr h.ne', pow_ne_zero 2 ha⟩
      exact hne hsp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hPhi : ∀ t : ℝ, genCircleQuad a b c (q + (t : ℂ) * v) =
      2 * t * ‖v‖ ^ 2 + a * t ^ 2 * ‖v‖ ^ 2 := fun t ↦ by
    have hq0 := mem_genCircle_iff.mp hq
    rw [genCircleQuad_apply] at hq0 ⊢
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [v]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linarith
  let ε : ℝ := min (r / (2 * ‖v‖)) (1 / (|a| + 1))
  have hε : 0 < ε := lt_min (div_pos hr (by positivity)) (by positivity)
  have haε : |a| * ε < 2 := by
    have hle : ε ≤ 1 / (|a| + 1) := min_le_right _ _
    have h1 : |a| * (1 / (|a| + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [abs_nonneg a]
    nlinarith [abs_nonneg a]
  have hnorm_ball : ∀ t : ℝ, |t| ≤ ε → q + (t : ℂ) * v ∈ Metric.ball q r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real]
    have hle : ε ≤ r / (2 * ‖v‖) := min_le_left _ _
    calc ‖t‖ * ‖v‖ = |t| * ‖v‖ := by simp [Real.norm_eq_abs]
      _ ≤ (r / (2 * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right (ht.trans hle) hv_pos.le
      _ = r / 2 := by field_simp [hv_pos.ne']
      _ < r := by linarith
  refine ⟨⟨q + ((-ε : ℝ) : ℂ) * v, hnorm_ball (-ε) (by simp [abs_of_pos hε]), ?_⟩,
    ⟨q + ((ε : ℝ) : ℂ) * v, hnorm_ball ε (by simp [abs_of_pos hε]), ?_⟩⟩
  · rw [mem_genCircleNeg_iff, hPhi (-ε)]
    have hmul : 2 * (-ε) * ‖v‖ ^ 2 + a * (-ε) ^ 2 * ‖v‖ ^ 2 =
        (-ε * (2 - a * ε)) * ‖v‖ ^ 2 := by ring
    rw [hmul]
    have h2 : 0 < 2 - a * ε := by
      linarith [le_abs_self a, mul_le_mul_of_nonneg_right (le_abs_self a) hε.le]
    nlinarith [mul_pos hε h2, pow_pos hv_pos 2]
  · rw [mem_genCirclePos_iff, hPhi ε]
    have h2 : 0 < 2 + a * ε := by
      have hneg : -|a| * ε ≤ a * ε := mul_le_mul_of_nonneg_right (neg_abs_le a) hε.le
      linarith
    have hmul : 2 * ε * ‖v‖ ^ 2 + a * ε ^ 2 * ‖v‖ ^ 2 = (ε * (2 + a * ε)) * ‖v‖ ^ 2 := by ring
    rw [hmul]
    nlinarith [mul_pos hε h2, pow_pos hv_pos 2]

private lemma convex_genCircleSigns_zero (b : ℂ) (c : ℝ) :
    Convex ℝ (genCircleNeg 0 b c) ∧ Convex ℝ (genCirclePos 0 b c) := by
  refine ⟨fun x hx y hy u v hu hv huv ↦ ?_, fun x hx y hy u v hu hv huv ↦ ?_⟩
  · rw [mem_genCircleNeg_iff, genCircleQuad_apply] at hx hy ⊢
    simp only [Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul, Complex.add_im,
      Complex.im_ofReal_mul, zero_mul, zero_sub] at hx hy ⊢
    have hlhs : -(2 * (b.re * (u * x.re + v * y.re) + b.im * (u * x.im + v * y.im))) + c =
        u * (-(2 * (b.re * x.re + b.im * x.im)) + c) +
          v * (-(2 * (b.re * y.re + b.im * y.im)) + c) := by
      linear_combination -c * huv
    rw [hlhs]
    have h2 : v * (-(2 * (b.re * y.re + b.im * y.im)) + c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hv hy.le
    rcases eq_or_lt_of_le hu with rfl | hu0
    · have hv1 : v = 1 := by linarith
      rw [hv1, zero_mul, zero_add, one_mul]; exact hy
    · linarith [mul_neg_of_pos_of_neg hu0 hx, h2]
  · rw [mem_genCirclePos_iff, genCircleQuad_apply] at hx hy ⊢
    simp only [Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul, Complex.add_im,
      Complex.im_ofReal_mul, zero_mul, zero_sub] at hx hy ⊢
    have hlhs : -(2 * (b.re * (u * x.re + v * y.re) + b.im * (u * x.im + v * y.im))) + c =
        u * (-(2 * (b.re * x.re + b.im * x.im)) + c) +
          v * (-(2 * (b.re * y.re + b.im * y.im)) + c) := by
      linear_combination -c * huv
    rw [hlhs]
    rcases eq_or_lt_of_le hu with rfl | hu0
    · have hv1 : v = 1 := by linarith
      rw [hv1, zero_mul, zero_add, one_mul]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hu0 hx) (mul_nonneg hv hy.le)

private lemma isPathConnected_ball_inter_compl_closedBall {q m : ℂ} {r R : ℝ}
    (hq : q ∈ Metric.sphere m R) (hR : 0 < R) (hr_pos : 0 < r) (hr_le : r ≤ R / 2) :
    IsPathConnected (Metric.ball q r ∩ (Metric.closedBall m R)ᶜ) := by
  let S : Set ℂ := Metric.ball q r ∩ (Metric.closedBall m R)ᶜ
  let e : ℂ := ((R⁻¹ : ℝ) : ℂ) * (q - m)
  have hqm_norm : ‖q - m‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hq
  have he_norm : ‖e‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      hqm_norm, inv_mul_cancel₀ hR.ne']
  have hqm : q - m = (R : ℂ) * e := by
    dsimp [e]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]
  have hcoord : ∀ a b : ℝ,
      ‖q + ((a : ℝ) + (b : ℝ) * Complex.I) * e - q‖ ^ 2 = a ^ 2 + b ^ 2 ∧
      ‖q + ((a : ℝ) + (b : ℝ) * Complex.I) * e - m‖ ^ 2 = (R + a) ^ 2 + b ^ 2 := fun a b ↦ by
    have hnorm_sum : ∀ α β : ℝ, ‖((α : ℂ) + (β : ℂ) * Complex.I) * e‖ ^ 2 = α ^ 2 + β ^ 2 :=
      fun α β ↦ by
        rw [norm_mul, he_norm, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact hnorm_sum a b
    · rw [show q + ((a : ℂ) + (b : ℂ) * Complex.I) * e - m =
          (((R + a : ℝ) : ℂ) + (b : ℂ) * Complex.I) * e by
        rw [add_sub_right_comm, hqm]; push_cast; ring]
      exact hnorm_sum (R + a) b
  let p₀ : ℂ := q + ((r / 2 : ℝ) : ℂ) * e
  have hp₀_ball : p₀ ∈ Metric.ball q r := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [p₀]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, he_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hp₀_out : p₀ ∈ (Metric.closedBall m R)ᶜ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
    dsimp [p₀]
    rw [show q + ((r / 2 : ℝ) : ℂ) * e - m = ((R + r / 2 : ℝ) : ℂ) * e by
      rw [add_sub_right_comm, hqm]; push_cast; ring,
      norm_mul, Complex.norm_real, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hjoin_pos : ∀ x₁ y₁ : ℝ, 0 < x₁ → x₁ ^ 2 + y₁ ^ 2 < r ^ 2 →
      JoinedIn S p₀ (q + ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) * e) := fun x₁ y₁ hx₁ hxy ↦ by
    let z₁ : ℂ := q + ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) * e
    have hz₁_ball : z₁ ∈ Metric.ball q r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h_eq := (hcoord x₁ y₁).1
      nlinarith [norm_nonneg (z₁ - q), h_eq]
    refine JoinedIn.of_segment_subset fun u hu ↦ ?_
    refine ⟨(convex_ball q r).segment_subset hp₀_ball hz₁_ball hu, ?_⟩
    rcases (segment_eq_image ℝ p₀ z₁).subset hu with ⟨t, ht, rfl⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
    let xt : ℝ := (1 - t) * (r / 2) + t * x₁
    let yt : ℝ := t * y₁
    have hline : (1 - t) • p₀ + t • z₁ = q + ((xt : ℂ) + (yt : ℂ) * Complex.I) * e := by
      dsimp [p₀, z₁, xt, yt]
      push_cast
      ring
    have hxt : 0 < xt := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · dsimp [xt]; linarith
      · have h1t : 0 ≤ (1 - t) * (r / 2) := mul_nonneg (by linarith [ht.2]) (by positivity)
        have htx : 0 < t * x₁ := mul_pos ht0 hx₁
        dsimp [xt]; linarith
    have h_eq := (hcoord xt yt).2
    have hnorm_sq : R ^ 2 < ‖((fun θ : ℝ ↦ (1 - θ) • p₀ + θ • z₁) t) - m‖ ^ 2 := by
      change R ^ 2 < ‖((1 - t) • p₀ + t • z₁) - m‖ ^ 2
      rw [hline, h_eq]
      nlinarith [sq_nonneg yt]
    nlinarith [norm_nonneg (((fun θ : ℝ ↦ (1 - θ) • p₀ + θ • z₁) t) - m)]
  refine ⟨p₀, ⟨hp₀_ball, hp₀_out⟩, fun z hz ↦ ?_⟩
  let w : ℂ := (z - q) * star e
  have hwe : w * e = z - q := by
    have hmul : (starRingEnd ℂ) e * e = 1 := by
      rw [← Complex.star_def]
      have hns : Complex.normSq e = 1 := by rw [Complex.normSq_eq_norm_sq, he_norm, one_pow]
      apply Complex.ext
      · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.one_re]
        rw [Complex.normSq_apply] at hns
        linarith
      · simp [Complex.mul_im]
        ring
    dsimp [w]
    rw [mul_assoc, hmul, mul_one]
  let x : ℝ := w.re
  let y : ℝ := w.im
  have hzw : z = q + ((x : ℂ) + (y : ℂ) * Complex.I) * e := by
    have hwx : (x : ℂ) + (y : ℂ) * Complex.I = w := Complex.re_add_im w
    rw [hwx, hwe]
    ring
  have hxq : x ^ 2 + y ^ 2 < r ^ 2 := by
    have hz1 := hz.1
    rw [Metric.mem_ball, dist_eq_norm] at hz1
    have h_eq := (hcoord x y).1
    rw [← hzw] at h_eq
    nlinarith [norm_nonneg (z - q), h_eq]
  have hxm : R ^ 2 < (R + x) ^ 2 + y ^ 2 := by
    have hz2 := hz.2
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hz2
    have h_eq := (hcoord x y).2
    rw [← hzw] at h_eq
    nlinarith [norm_nonneg (z - m), h_eq]
  by_cases hx_pos : 0 < x
  · exact hzw ▸ hjoin_pos x y hx_pos hxq
  · push Not at hx_pos
    have hx_gt : -r < x := by nlinarith [sq_nonneg y]
    have hRx_pos : 0 < R + x := by linarith
    have hy2_pos : 0 < y ^ 2 := by nlinarith [sq_nonneg x]
    have hry : 0 < r ^ 2 - y ^ 2 := by nlinarith [sq_nonneg x]
    let x₁ : ℝ := Real.sqrt (r ^ 2 - y ^ 2) / 2
    have hx₁_pos : 0 < x₁ := div_pos (Real.sqrt_pos.mpr hry) (by norm_num)
    have hx₁_sq : x₁ ^ 2 + y ^ 2 < r ^ 2 := by
      dsimp [x₁]; rw [div_pow, Real.sq_sqrt hry.le]; linarith
    let z₁ : ℂ := q + ((x₁ : ℂ) + (y : ℂ) * Complex.I) * e
    have hz₁_ball : z₁ ∈ Metric.ball q r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h_eq := (hcoord x₁ y).1
      nlinarith [norm_nonneg (z₁ - q), h_eq]
    have hseg_z_z₁ : JoinedIn S z₁ z := by
      refine (JoinedIn.of_segment_subset fun u hu ↦ ?_).symm
      refine ⟨(convex_ball q r).segment_subset hz.1 hz₁_ball hu, ?_⟩
      rcases (segment_eq_image ℝ z z₁).subset hu with ⟨t, ht, rfl⟩
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
      let xt : ℝ := (1 - t) * x + t * x₁
      have hline : (1 - t) • z + t • z₁ = q + ((xt : ℂ) + (y : ℂ) * Complex.I) * e := by
        conv_lhs => rw [hzw]
        dsimp [z₁, xt]
        push_cast
        ring
      have hxt_ge : x ≤ xt := by
        dsimp [xt]; nlinarith [ht.1, ht.2]
      have h_eq := (hcoord xt y).2
      have hnorm_sq : R ^ 2 < ‖((fun θ : ℝ ↦ (1 - θ) • z + θ • z₁) t) - m‖ ^ 2 := by
        change R ^ 2 < ‖((1 - t) • z + t • z₁) - m‖ ^ 2
        rw [hline, h_eq]
        nlinarith
      nlinarith [norm_nonneg (((fun θ : ℝ ↦ (1 - θ) • z + θ • z₁) t) - m)]
    exact (hjoin_pos x₁ y hx₁_pos hx₁_sq).trans hseg_z_z₁

/-- **Local two-sided path-connectedness (negative half-region)**: for `q ∈ genCircle a b c`,
`0 < r` (and `r ≤ genCircleRadius a b c / 2` when `a ≠ 0`), `Metric.ball q r ∩ genCircleNeg a b c`
is nonempty and path-connected. -/
theorem isPathConnected_ball_inter_genCircleNeg {a : ℝ} {b : ℂ} {c r : ℝ} {q : ℂ}
    (h : a * c < ‖b‖ ^ 2) (hq : q ∈ genCircle a b c) (hr_pos : 0 < r)
    (hr_le : a ≠ 0 → r ≤ genCircleRadius a b c / 2) :
    IsPathConnected (Metric.ball q r ∩ genCircleNeg a b c) := by
  have hne := (ball_inter_genCircleSigns_nonempty h hq hr_pos).1
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rw [genCircleNeg_eq_compl_closedBall_of_neg ha_neg h] at hne ⊢
    rw [genCircle_eq_sphere ha_neg.ne h] at hq
    exact isPathConnected_ball_inter_compl_closedBall hq (genCircleRadius_pos ha_neg.ne h)
      hr_pos (hr_le ha_neg.ne)
  · exact ((convex_ball q r).inter (convex_genCircleSigns_zero b c).1).isPathConnected hne
  · rw [genCircleNeg_eq_ball_of_pos ha_pos h] at hne ⊢
    exact ((convex_ball q r).inter (convex_ball _ _)).isPathConnected hne

/-- **Local two-sided path-connectedness (positive half-region)**: for `q ∈ genCircle a b c`,
`0 < r` (and `r ≤ genCircleRadius a b c / 2` when `a ≠ 0`), `Metric.ball q r ∩ genCirclePos a b c`
is nonempty and path-connected. -/
theorem isPathConnected_ball_inter_genCirclePos {a : ℝ} {b : ℂ} {c r : ℝ} {q : ℂ}
    (h : a * c < ‖b‖ ^ 2) (hq : q ∈ genCircle a b c) (hr_pos : 0 < r)
    (hr_le : a ≠ 0 → r ≤ genCircleRadius a b c / 2) :
    IsPathConnected (Metric.ball q r ∩ genCirclePos a b c) := by
  have hne := (ball_inter_genCircleSigns_nonempty h hq hr_pos).2
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rw [genCirclePos_eq_ball_of_neg ha_neg h] at hne ⊢
    exact ((convex_ball q r).inter (convex_ball _ _)).isPathConnected hne
  · exact ((convex_ball q r).inter (convex_genCircleSigns_zero b c).2).isPathConnected hne
  · rw [genCirclePos_eq_compl_closedBall_of_pos ha_pos h] at hne ⊢
    rw [genCircle_eq_sphere ha_pos.ne' h] at hq
    exact isPathConnected_ball_inter_compl_closedBall hq (genCircleRadius_pos ha_pos.ne' h)
      hr_pos (hr_le ha_pos.ne')

/-! ### Finite planar generalized-circle arrangement theorem -/

private lemma isConnected_subset_or_disjoint_of_disjoint_frontier {H U : Set ℂ}
    (hH : IsConnected H) (hU : IsOpen U) (hdisj : Disjoint H (frontier U)) :
    H ⊆ U ∨ Disjoint H U := by
  have hcov : H ⊆ U ∪ (closure U)ᶜ := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hcl
      exact hdisj.le_bot ⟨hz, by
        rw [← closure_sdiff_interior]; exact ⟨hcl, fun hint ↦ hzU (interior_subset hint)⟩⟩
  by_cases hHU : (H ∩ U).Nonempty
  · left
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨w, hwH, hwU⟩
    have hw_compl : w ∈ (closure U)ᶜ := (hcov hwH).resolve_left hwU
    have hinter := hH.isPreconnected U (closure U)ᶜ hU isClosed_closure.isOpen_compl
      hcov hHU ⟨w, hwH, hw_compl⟩
    rcases hinter with ⟨z, _, hzU, hz_compl⟩
    exact hz_compl (subset_closure hzU)
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hHU)

/-- Connected components of `U \ ⋃ G ∈ ℱ, G` are finite when `U` is bounded open and `ℱ` is a
finite family of generalized circles covering `frontier U`. -/
theorem finite_connectedComponentIn_diff_union_of_frontier_subset {U : Set ℂ}
    (hU_bdd : Bornology.IsBounded U) (hU_open : IsOpen U) {ℱ : Finset (Set ℂ)}
    (hℱ : ∀ G ∈ ℱ, IsGeneralizedCircle G) (hfront : frontier U ⊆ ⋃ G ∈ ℱ, G) :
    {C : Set ℂ | ∃ z ∈ U \ (⋃ G ∈ ℱ, G),
      C = connectedComponentIn (U \ (⋃ G ∈ ℱ, G)) z}.Finite := by
  classical
  let E : Set ℂ := ⋃ G ∈ ℱ, G
  have hE_closed : IsClosed E :=
    ℱ.finite_toSet.isClosed_biUnion fun G hG ↦ (hℱ G hG).isClosed
  have hUE_open : IsOpen (U \ E) := hU_open.sdiff hE_closed
  let I : Set ℂ := ⋃ G₁ ∈ ℱ, ⋃ G₂ ∈ ℱ, if G₁ = G₂ then ∅ else G₁ ∩ G₂
  have hI_fin : I.Finite := ℱ.finite_toSet.biUnion fun G₁ h₁ ↦
    ℱ.finite_toSet.biUnion fun G₂ h₂ ↦ by
      split_ifs with heq
      · exact Set.finite_empty
      · exact (hℱ G₁ h₁).finite_inter (hℱ G₂ h₂) heq
  let params : Set ℂ → ℝ × ℂ × ℝ := fun G ↦
    if hG : IsGeneralizedCircle G then
      (hG.choose, hG.choose_spec.choose, hG.choose_spec.choose_spec.choose)
    else (0, 0, 0)
  have hparams : ∀ G (hG : IsGeneralizedCircle G),
      (params G).1 * (params G).2.2 < ‖(params G).2.1‖ ^ 2 ∧
        G = genCircle (params G).1 (params G).2.1 (params G).2.2 := fun G hG ↦ by
    dsimp [params]
    split_ifs
    exact hG.choose_spec.choose_spec.choose_spec
  let rad : Set ℂ → ℂ → ℝ := fun G q ↦
    if h : ∃ r : ℝ, 0 < r ∧
        ((params G).1 ≠ 0 →
          r ≤ genCircleRadius (params G).1 (params G).2.1 (params G).2.2 / 2) ∧
        ∀ G' ∈ ℱ, G' ≠ G → Disjoint (Metric.ball q r) G' then h.choose else 1
  have hrad_spec : ∀ G ∈ ℱ, ∀ q ∈ G \ I,
      0 < rad G q ∧
      ((params G).1 ≠ 0 →
        rad G q ≤ genCircleRadius (params G).1 (params G).2.1 (params G).2.2 / 2) ∧
      ∀ G' ∈ ℱ, G' ≠ G → Disjoint (Metric.ball q (rad G q)) G' := fun G hG q ⟨hqG, hqI⟩ ↦ by
    have hex : ∃ r : ℝ, 0 < r ∧
        ((params G).1 ≠ 0 →
          r ≤ genCircleRadius (params G).1 (params G).2.1 (params G).2.2 / 2) ∧
        ∀ G' ∈ ℱ, G' ≠ G → Disjoint (Metric.ball q r) G' := by
      let S_other : Set ℂ := ⋂ G' ∈ ℱ.filter (· ≠ G), G'ᶜ
      have hS_open : IsOpen S_other := isOpen_biInter_finset fun G' hG' ↦
        (hℱ G' (Finset.mem_filter.mp hG').1).isClosed.isOpen_compl
      have hqS : q ∈ S_other := by
        simp only [S_other, Set.mem_iInter, Finset.mem_filter, Set.mem_compl_iff]
        rintro G' ⟨hG', hne⟩ hqG'
        have hq_piece : q ∈ if G = G' then (∅ : Set ℂ) else G ∩ G' := by
          split_ifs with heq
          · exact absurd heq.symm hne
          · exact ⟨hqG, hqG'⟩
        exact hqI (Set.mem_biUnion hG (Set.mem_biUnion hG' hq_piece))
      rcases Metric.isOpen_iff.mp hS_open q hqS with ⟨r₀, hr₀, hr₀_sub⟩
      let r : ℝ := if (params G).1 = 0 then r₀ else
        min r₀ (genCircleRadius (params G).1 (params G).2.1 (params G).2.2 / 2)
      refine ⟨r, ?_, ?_, ?_⟩
      · dsimp [r]
        split_ifs with h0
        · exact hr₀
        · exact lt_min hr₀ (div_pos (genCircleRadius_pos h0 (hparams G (hℱ G hG)).1) (by norm_num))
      · intro h0
        dsimp [r]
        split_ifs with h0'
        · exact absurd h0' h0
        · exact min_le_right _ _
      · intro G' hG' hne
        have hr_le : r ≤ r₀ := by
          dsimp [r]
          split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        have hball : Metric.ball q r ⊆ S_other :=
          (Metric.ball_subset_ball hr_le).trans hr₀_sub
        refine Set.disjoint_left.mpr fun z hzB hzG' ↦ ?_
        have hzS := hball hzB
        simp only [S_other, Set.mem_iInter, Finset.mem_filter, Set.mem_compl_iff] at hzS
        exact hzS G' ⟨hG', hne⟩ hzG'
    dsimp [rad]
    split_ifs with hrad
    · exact hrad.choose_spec
    · exact absurd hex hrad
  let halfRegion : Set ℂ → Bool → Set ℂ := fun G side ↦
    let p := params G
    if side then genCirclePos p.1 p.2.1 p.2.2 else genCircleNeg p.1 p.2.1 p.2.2
  let halfNbhd : Set ℂ → ℂ → Bool → Set ℂ := fun G q side ↦
    Metric.ball q (rad G q) ∩ halfRegion G side
  have hhalf_conn : ∀ G ∈ ℱ, ∀ q ∈ G \ I, ∀ side : Bool,
      IsConnected (halfNbhd G q side) := fun G hG q hq side ↦ by
    obtain ⟨hr_pos, hr_le, _⟩ := hrad_spec G hG q hq
    obtain ⟨hdisc, hG_eq⟩ := hparams G (hℱ G hG)
    have hq_gen : q ∈ genCircle (params G).1 (params G).2.1 (params G).2.2 := by
      rw [← hG_eq]; exact hq.1
    cases side
    · exact (isPathConnected_ball_inter_genCircleNeg hdisc hq_gen hr_pos hr_le).isConnected
    · exact (isPathConnected_ball_inter_genCirclePos hdisc hq_gen hr_pos hr_le).isConnected
  have hhalf_disj_E : ∀ G ∈ ℱ, ∀ q ∈ G \ I, ∀ side : Bool,
      Disjoint (halfNbhd G q side) E := fun G hG q hq side ↦ by
    obtain ⟨_, _, hdisj⟩ := hrad_spec G hG q hq
    obtain ⟨_, hG_eq⟩ := hparams G (hℱ G hG)
    refine Set.disjoint_left.mpr fun z hz hzE ↦ ?_
    rcases Set.mem_iUnion₂.mp hzE with ⟨G', hG', hzG'⟩
    by_cases heq : G' = G
    · subst heq
      rw [hG_eq, mem_genCircle_iff] at hzG'
      have hz_side := hz.2
      dsimp [halfRegion] at hz_side
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_genCircleNeg_iff] at hz_side
        linarith
      · simp only [↓reduceIte, mem_genCirclePos_iff] at hz_side
        linarith
    · exact (hdisj G' hG' heq).le_bot ⟨hz.1, hzG'⟩
  let sideComp : Set ℂ → ℂ → Bool → Set ℂ := fun G q side ↦
    if hsub : halfNbhd G q side ⊆ U then
      if hne : (halfNbhd G q side).Nonempty then
        connectedComponentIn (U \ E) hne.some
      else ∅
    else ∅
  have hsideComp_eq_of_mem : ∀ {G} (hG : G ∈ ℱ) {q} (hq : q ∈ G \ I) {side : Bool} {z : ℂ},
      z ∈ halfNbhd G q side → z ∈ U →
      sideComp G q side = connectedComponentIn (U \ E) z :=
    fun {G} hG {q} hq {side} {z} hzN hzU ↦ by
    have hconn := hhalf_conn G hG q hq side
    have hne : (halfNbhd G q side).Nonempty := hconn.nonempty
    have hdisj := (hhalf_disj_E G hG q hq side).mono_right hfront
    rcases isConnected_subset_or_disjoint_of_disjoint_frontier hconn hU_open hdisj with
        hsub | hdisjU
    · dsimp [sideComp]
      split_ifs
      have hsub_UE : halfNbhd G q side ⊆ U \ E :=
        Set.subset_sdiff.mpr ⟨hsub, hhalf_disj_E G hG q hq side⟩
      have hc2 := hconn.isPreconnected.subset_connectedComponentIn hzN hsub_UE
      exact (connectedComponentIn_eq (hc2 hne.some_mem)).symm
    · exact absurd hzU (hdisjU.notMem_of_mem_left hzN)
  have hsideComp_locConst : ∀ G ∈ ℱ,
      ∀ γ ∈ {γ : Set ℂ | ∃ x ∈ G \ I, γ = connectedComponentIn (G \ I) x},
      ∀ side : Bool, ∀ q₁ ∈ γ, ∀ q₂ ∈ γ, sideComp G q₁ side = sideComp G q₂ side := by
    rintro G hG γ ⟨x₀, hx₀, rfl⟩ side q₁ hq₁ q₂ hq₂
    let γ₀ := connectedComponentIn (G \ I) x₀
    have hγ₀_sub : γ₀ ⊆ G \ I := connectedComponentIn_subset _ _
    have hγ₀_pre : IsPreconnected γ₀ := isPreconnected_connectedComponentIn
    have hopen_fiber : ∀ v : Set ℂ, IsOpen {q : ↥γ₀ | sideComp G q.val side = v} := fun v ↦ by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨p, hp⟩ hp_eq
      have hpGI : p ∈ G \ I := hγ₀_sub hp
      refine ⟨(Subtype.val ⁻¹' Metric.ball p (rad G p)), ?_,
        Metric.isOpen_ball.preimage continuous_subtypeVal, ?_⟩
      · rintro ⟨q, hq⟩ hq_ball
        have hqGI : q ∈ G \ I := hγ₀_sub hq
        have hp_rad := (hrad_spec G hG p hpGI).1
        have hq_rad := (hrad_spec G hG q hqGI).1
        have hopen_inter : IsOpen (Metric.ball p (rad G p) ∩ Metric.ball q (rad G q)) :=
          Metric.isOpen_ball.inter Metric.isOpen_ball
        have hq_inter : q ∈ Metric.ball p (rad G p) ∩ Metric.ball q (rad G q) :=
          ⟨hq_ball, Metric.mem_ball_self hq_rad⟩
        rcases Metric.isOpen_iff.mp hopen_inter q hq_inter with ⟨ε, hε_pos, hε_sub⟩
        have hdisc := (hparams G (hℱ G hG)).1
        have hG_eq := (hparams G (hℱ G hG)).2
        have hq_gen : q ∈ genCircle (params G).1 (params G).2.1 (params G).2.2 :=
          hG_eq ▸ hqGI.1
        obtain ⟨z, hz_ballε, hz_side⟩ : ∃ z ∈ Metric.ball q ε, z ∈ halfRegion G side := by
          have hsigns := ball_inter_genCircleSigns_nonempty hdisc hq_gen hε_pos
          cases side
          · exact hsigns.1
          · exact hsigns.2
        have hz_inter := hε_sub hz_ballε
        have hz_p : z ∈ halfNbhd G p side := ⟨hz_inter.1, hz_side⟩
        have hz_q : z ∈ halfNbhd G q side := ⟨hz_inter.2, hz_side⟩
        have heq_pq : sideComp G q side = sideComp G p side := by
          by_cases hzU : z ∈ U
          · rw [hsideComp_eq_of_mem hG hqGI hz_q hzU, hsideComp_eq_of_mem hG hpGI hz_p hzU]
          · have hconn_p := hhalf_conn G hG p hpGI side
            have hconn_q := hhalf_conn G hG q hqGI side
            have hdisj_p : Disjoint (halfNbhd G p side) U :=
              (isConnected_subset_or_disjoint_of_disjoint_frontier hconn_p hU_open
                ((hhalf_disj_E G hG p hpGI side).mono_right hfront)).resolve_left
                fun hsub ↦ hzU (hsub hz_p)
            have hdisj_q : Disjoint (halfNbhd G q side) U :=
              (isConnected_subset_or_disjoint_of_disjoint_frontier hconn_q hU_open
                ((hhalf_disj_E G hG q hqGI side).mono_right hfront)).resolve_left
                fun hsub ↦ hzU (hsub hz_q)
            have hnot_sub_p : ¬ halfNbhd G p side ⊆ U := fun hsub ↦
              hdisj_p.le_bot ⟨hz_p, hsub hz_p⟩
            have hnot_sub_q : ¬ halfNbhd G q side ⊆ U := fun hsub ↦
              hdisj_q.le_bot ⟨hz_q, hsub hz_q⟩
            dsimp [sideComp]
            split_ifs
            rfl
        exact heq_pq.trans hp_eq
      · exact Metric.mem_ball_self (hrad_spec G hG p hpGI).1
    have hpre_sub : PreconnectedSpace ↥γ₀ := Subtype.preconnectedSpace hγ₀_pre
    let U₁ : Set ↥γ₀ := {q : ↥γ₀ | sideComp G q.val side = sideComp G q₁ side}
    let U₂ : Set ↥γ₀ := {q : ↥γ₀ | sideComp G q.val side ≠ sideComp G q₁ side}
    have hU₂_open : IsOpen U₂ := by
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨p, hp⟩ hp_ne
      exact ⟨{q : ↥γ₀ | sideComp G q.val side = sideComp G p side},
        fun q hq heq ↦ hp_ne (hq.symm.trans heq), hopen_fiber _, rfl⟩
    have hU₁_closed : IsClosed U₁ := by
      rw [show U₁ = U₂ᶜ from by ext q; simp [U₁, U₂]]
      exact hU₂_open.isClosed_compl
    have hU₁_clopen : IsClopen U₁ := ⟨hU₁_closed, hopen_fiber _⟩
    rcases isClopen_iff.mp hU₁_clopen with h_emp | h_univ
    · exfalso
      have hq₁_mem : (⟨q₁, hq₁⟩ : ↥γ₀) ∈ U₁ := rfl
      rw [h_emp] at hq₁_mem
      exact hq₁_mem
    · have hq₂_mem : (⟨q₂, hq₂⟩ : ↥γ₀) ∈ U₁ := by rw [h_univ]; exact Set.mem_univ _
      exact hq₂_mem.symm
  have hcomp_in_sideComp : ∀ C ∈ {C : Set ℂ | ∃ z ∈ U \ E, C = connectedComponentIn (U \ E) z},
      ∃ G ∈ ℱ, ∃ γ ∈ {γ : Set ℂ | ∃ x ∈ G \ I, γ = connectedComponentIn (G \ I) x},
        ∃ side : Bool, ∀ q ∈ γ, C = sideComp G q side := by
    rintro C ⟨z₀, hz₀, rfl⟩
    let C := connectedComponentIn (U \ E) z₀
    have hC_ne : C.Nonempty := ⟨z₀, mem_connectedComponentIn hz₀⟩
    have hC_open : IsOpen C := hUE_open.connectedComponentIn
    have hC_bdd : Bornology.IsBounded C :=
      hU_bdd.subset ((connectedComponentIn_subset (U \ E) z₀).trans Set.sdiff_subset)
    have hfront_inf := infinite_frontier_of_isOpen_isBounded hC_ne hC_bdd hC_open
    rcases (hfront_inf.sdiff hI_fin).nonempty with ⟨p, hp_front, hpI⟩
    have hp_cl : p ∈ closure C := frontier_subset_closure hp_front
    have hp_notC : p ∉ C := fun hpC ↦ hp_front.2 (hC_open.interior_eq.symm ▸ hpC)
    have hp_clU : p ∈ closure U :=
      closure_mono ((connectedComponentIn_subset _ _).trans Set.sdiff_subset) hp_cl
    have hpE : p ∈ E := by
      by_cases hpU : p ∈ U
      · by_contra hp_notE
        have hC_closed_sub : IsClosed ((Subtype.val : ↥(U \ E) → ℂ) ⁻¹' C) := by
          have hsub_eq : (Subtype.val : ↥(U \ E) → ℂ) ⁻¹' C =
              connectedComponent (⟨z₀, hz₀⟩ : ↥(U \ E)) := by
            change Subtype.val ⁻¹' connectedComponentIn (U \ E) z₀ = _
            rw [connectedComponentIn_eq_image hz₀, Set.preimage_image_eq _ Subtype.val_injective]
          rw [hsub_eq]
          exact isClosed_connectedComponent
        have hp_sub : (⟨p, hpU, hp_notE⟩ : ↥(U \ E)) ∈
            closure ((Subtype.val : ↥(U \ E) → ℂ) ⁻¹' C) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          rcases Metric.mem_closure_iff.mp hp_cl ε hε with ⟨w, hwC, hdw⟩
          exact ⟨⟨w, (connectedComponentIn_subset _ _) hwC⟩, hwC, hdw⟩
        have hp_in_pre : (⟨p, hpU, hp_notE⟩ : ↥(U \ E)) ∈
            (Subtype.val : ↥(U \ E) → ℂ) ⁻¹' C := hC_closed_sub.closure_eq ▸ hp_sub
        exact hp_notC hp_in_pre
      · exact hfront (by
          rw [← closure_sdiff_interior]; exact ⟨hp_clU, fun hint ↦ hpU (interior_subset hint)⟩)
    rcases Set.mem_iUnion₂.mp hpE with ⟨G, hG, hpG⟩
    have hpGI : p ∈ G \ I := ⟨hpG, hpI⟩
    let γ : Set ℂ := connectedComponentIn (G \ I) p
    have hγ_mem : γ ∈ {γ : Set ℂ | ∃ x ∈ G \ I, γ = connectedComponentIn (G \ I) x} :=
      ⟨p, hpGI, rfl⟩
    have hp_ball_meet : (Metric.ball p (rad G p) ∩ C).Nonempty :=
      Metric.mem_closure_iff.mp hp_cl (rad G p) (hrad_spec G hG p hpGI).1 |>
        fun ⟨w, hwC, hdw⟩ ↦ ⟨w, by simpa [Metric.mem_ball, dist_comm] using hdw, hwC⟩
    rcases hp_ball_meet with ⟨w, hw_ball, hwC⟩
    have hw_sub := connectedComponentIn_subset (U \ E) z₀ hwC
    have hw_notG : w ∉ G := fun hwG ↦ hw_sub.2 (Set.mem_biUnion hG hwG)
    have hG_eq := (hparams G (hℱ G hG)).2
    have hw_nonzero : genCircleQuad (params G).1 (params G).2.1 (params G).2.2 w ≠ 0 :=
      fun hq0 ↦ hw_notG (hG_eq.symm ▸ mem_genCircle_iff.mpr hq0)
    have hside_ex : ∃ side : Bool, w ∈ halfNbhd G p side := by
      rcases lt_or_gt_of_ne hw_nonzero with hneg | hpos
      · exact ⟨false, hw_ball, hneg⟩
      · exact ⟨true, hw_ball, hpos⟩
    rcases hside_ex with ⟨side, hw_half⟩
    refine ⟨G, hG, γ, hγ_mem, side, fun q hq ↦ ?_⟩
    rw [hsideComp_locConst G hG γ hγ_mem side q hq p (mem_connectedComponentIn hpGI),
      hsideComp_eq_of_mem hG hpGI hw_half hw_sub.1]
    exact connectedComponentIn_eq hwC
  have hfinite_pairs :
      ({p : Σ G : Set ℂ, Set ℂ |
        p.1 ∈ ℱ ∧ ∃ x ∈ p.1 \ I, p.2 = connectedComponentIn (p.1 \ I) x}).Finite :=
    Set.Finite.sigma (ℱ.finite_toSet) fun G hG ↦
      (hℱ G hG).finite_connectedComponentIn_diff hI_fin
  let pairFin : Finset (Σ G : Set ℂ, Set ℂ) := hfinite_pairs.toFinset
  let f : (Σ G : Set ℂ, Set ℂ) × Bool → Set ℂ := fun ⟨⟨G, γ⟩, side⟩ ↦
    if hγ : γ.Nonempty then sideComp G hγ.some side else ∅
  let allIdx : Set ((Σ G : Set ℂ, Set ℂ) × Bool) :=
    (pairFin.product (Finset.univ : Finset Bool) : Finset _)
  refine Set.Finite.subset (s := f '' allIdx)
    ((pairFin.product (Finset.univ : Finset Bool)).finite_toSet.image f) ?_
  rintro C hC
  rcases hcomp_in_sideComp C hC with ⟨G, hG, γ, ⟨x, hx, rfl⟩, side, hC_eq⟩
  let γ₀ := connectedComponentIn (G \ I) x
  have hγ₀_ne : γ₀.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hpair_mem : (⟨G, γ₀⟩ : Σ G : Set ℂ, Set ℂ) ∈ pairFin :=
    hfinite_pairs.mem_toFinset.mpr ⟨hG, x, hx, rfl⟩
  refine ⟨(⟨G, γ₀⟩, side),
    Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hpair_mem, Finset.mem_univ _⟩), ?_⟩
  dsimp [f]
  split_ifs
  exact (hC_eq hγ₀_ne.some hγ₀_ne.some_mem).symm

/-- **Finite planar generalized-circle arrangement theorem (`connectedComponentIn` form)**:
for any bounded open `U ⊆ ℂ`, finite collection `ℱ` of generalized circles with
`frontier U ⊆ ⋃ G ∈ ℱ, G`, and any open `V ⊆ U` with `U \ V ⊆ ⋃ G ∈ ℱ, G`, the set of
connected components of `V` is finite. -/
theorem finite_connectedComponentIn_diff_of_frontier_subset {U V : Set ℂ}
    (hU_bdd : Bornology.IsBounded U) (hU_open : IsOpen U) {ℱ : Finset (Set ℂ)}
    (hℱ : ∀ G ∈ ℱ, IsGeneralizedCircle G) (hfront : frontier U ⊆ ⋃ G ∈ ℱ, G)
    (hV_sub : V ⊆ U) (hV_open : IsOpen V) (hUV_sub : U \ V ⊆ ⋃ G ∈ ℱ, G) :
    {K : Set ℂ | ∃ z ∈ V, K = connectedComponentIn V z}.Finite := by
  classical
  let E : Set ℂ := ⋃ G ∈ ℱ, G
  have hE_vol : volume E = 0 :=
    (measure_biUnion_null_iff ℱ.finite_toSet.countable).mpr fun G hG ↦ (hℱ G hG).volume_eq_zero
  have hUE_fin := finite_connectedComponentIn_diff_union_of_frontier_subset hU_bdd hU_open hℱ hfront
  let pick : Set ℂ → Set ℂ := fun C ↦ if h : C.Nonempty then connectedComponentIn V h.some else ∅
  refine Set.Finite.subset (s := pick '' {C : Set ℂ | ∃ z ∈ U \ E,
      C = connectedComponentIn (U \ E) z}) (hUE_fin.image pick) ?_
  rintro K ⟨z₀, hz₀, rfl⟩
  let K := connectedComponentIn V z₀
  have hK_open : IsOpen K := hV_open.connectedComponentIn
  rcases Metric.isOpen_iff.mp hK_open z₀ (mem_connectedComponentIn hz₀) with ⟨r, hr, hball_sub⟩
  have hvol_K : 0 < volume K :=
    (Metric.measure_ball_pos volume z₀ hr).trans_le (measure_mono hball_sub)
  have hK_not_sub : ¬ K ⊆ E := fun hsub ↦ hvol_K.ne' (measure_mono_null hsub hE_vol)
  rw [Set.not_subset] at hK_not_sub
  rcases hK_not_sub with ⟨z, hzK, hzE⟩
  have hzV : z ∈ V := connectedComponentIn_subset V z₀ hzK
  have hzUE : z ∈ U \ E := ⟨hV_sub hzV, hzE⟩
  let C : Set ℂ := connectedComponentIn (U \ E) z
  have hC_sub_V : C ⊆ V := fun w hw ↦ by
    have hwUE := connectedComponentIn_subset (U \ E) z hw
    by_contra hwV
    exact hwUE.2 (hUV_sub ⟨hwUE.1, hwV⟩)
  have hC_sub_K : C ⊆ K := by
    have hK_eq : K = connectedComponentIn V z := connectedComponentIn_eq hzK
    rw [hK_eq]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hzUE) hC_sub_V
  have hC_ne : C.Nonempty := ⟨z, mem_connectedComponentIn hzUE⟩
  refine ⟨C, ⟨z, hzUE, rfl⟩, ?_⟩
  dsimp [pick]
  split_ifs
  exact (connectedComponentIn_eq (hC_sub_K hC_ne.some_mem)).symm

/-- **Finite planar generalized-circle arrangement theorem (`ConnectedComponents ↥V` form)**:
the type of connected components of `V` is finite. -/
theorem finite_connectedComponents_subtype_of_frontier_subset {U V : Set ℂ}
    (hU_bdd : Bornology.IsBounded U) (hU_open : IsOpen U) {ℱ : Finset (Set ℂ)}
    (hℱ : ∀ G ∈ ℱ, IsGeneralizedCircle G) (hfront : frontier U ⊆ ⋃ G ∈ ℱ, G)
    (hV_sub : V ⊆ U) (hV_open : IsOpen V) (hUV_sub : U \ V ⊆ ⋃ G ∈ ℱ, G) :
    Finite (ConnectedComponents ↥V) := by
  classical
  have hfin := finite_connectedComponentIn_diff_of_frontier_subset hU_bdd hU_open hℱ hfront
    hV_sub hV_open hUV_sub
  have hfin_sub : Finite {K : Set ℂ // ∃ z ∈ V, K = connectedComponentIn V z} := hfin.to_subtype
  let pick : ConnectedComponents ↥V → ↥V :=
    fun c ↦ Classical.choose (ConnectedComponents.surjective_coe c)
  have hpick : ∀ c : ConnectedComponents ↥V, ConnectedComponents.mk (pick c) = c :=
    fun c ↦ Classical.choose_spec (ConnectedComponents.surjective_coe c)
  let f : ConnectedComponents ↥V → {K : Set ℂ // ∃ z ∈ V, K = connectedComponentIn V z} :=
    fun c ↦ ⟨connectedComponentIn V (pick c).val, (pick c).val, (pick c).property, rfl⟩
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ by
    have h_eq : connectedComponentIn V (pick c₁).val =
        connectedComponentIn V (pick c₂).val := congrArg Subtype.val h
    have hx₁ : (pick c₁).val ∈ connectedComponentIn V (pick c₂).val := by
      rw [← h_eq]
      exact mem_connectedComponentIn (pick c₁).property
    rw [connectedComponentIn_eq_image (pick c₂).property] at hx₁
    rcases hx₁ with ⟨y, hy, hy_eq⟩
    have hy_sub : y = pick c₁ := Subtype.ext hy_eq
    subst hy_sub
    have hmk : (ConnectedComponents.mk (pick c₁) : ConnectedComponents ↥V) =
        ConnectedComponents.mk (pick c₂) :=
      ConnectedComponents.coe_eq_coe'.mpr hy
    rw [hpick c₁, hpick c₂] at hmk
    exact hmk
  exact Finite.of_injective f hf_inj

/-! ### Nontrivial positive and negative benchmark witnesses -/

/-- Positive witness: the unit circle `Metric.sphere 0 1` is the generalized circle
`genCircle 1 0 (-1)`. -/
theorem isGeneralizedCircle_unitCircle : IsGeneralizedCircle (Metric.sphere (0 : ℂ) 1) := by
  have heq : genCircle 1 0 (-1) = Metric.sphere (0 : ℂ) 1 := by
    rw [genCircle_eq_sphere one_ne_zero (by norm_num)]
    simp [genCircleCenter_def, genCircleRadius_def]
  rw [← heq]
  exact isGeneralizedCircle_genCircle (by norm_num)

/-- Positive witness: the real axis `{z : ℂ | z.im = 0}` is the generalized circle
`genCircle 0 Complex.I 0`. -/
theorem isGeneralizedCircle_realAxis : IsGeneralizedCircle {z : ℂ | z.im = 0} := by
  have heq : genCircle 0 Complex.I 0 = {z : ℂ | z.im = 0} := by
    ext z
    rw [mem_genCircle_zero_iff]
    simp [Complex.mul_re]
  rw [← heq]
  exact isGeneralizedCircle_genCircle (by norm_num)

/-- Negative witness: the empty set is not a generalized circle in `ℂ`. -/
theorem not_isGeneralizedCircle_empty : ¬ IsGeneralizedCircle (∅ : Set ℂ) :=
  fun h ↦ by rcases h.nonempty with ⟨z, hz⟩; exact hz

/-- Negative witness: the boundary of the unit square is not a single generalized circle. -/
theorem not_isGeneralizedCircle_unitSquare_boundary :
    ¬ IsGeneralizedCircle
      (frontier (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (0 : ℝ) 1)) := by
  intro hG
  rcases isGeneralizedCircle_iff.mp hG with ⟨a, b, c, h, heq⟩
  have hsq_mem : ∀ z : ℂ, z ∈ genCircle a b c ↔
      z ∈ frontier (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (0 : ℝ) 1) := fun z ↦ by
    rw [heq]
  have hfront_eq : frontier (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (0 : ℝ) 1) =
      (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) \
        (Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioo (0 : ℝ) 1) := by
    rw [← closure_sdiff_interior, Complex.closure_reProdIm, Complex.interior_reProdIm,
      closure_Ioo zero_ne_one, isOpen_Ioo.interior_eq]
  have h0 : (0 : ℂ) ∈ genCircle a b c := (hsq_mem 0).mpr <| by
    rw [hfront_eq]
    simp [Complex.mem_reProdIm]
  have h1 : (1 : ℂ) ∈ genCircle a b c := (hsq_mem 1).mpr <| by
    rw [hfront_eq]
    simp [Complex.mem_reProdIm]
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ genCircle a b c := (hsq_mem _).mpr <| by
    rw [hfront_eq]
    simp only [Set.mem_sdiff, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Ioo,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  rw [mem_genCircle_iff, genCircleQuad_apply] at h0 h1 hhalf
  simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im] at h0 h1 hhalf
  have ha0 : a = 0 := by linarith
  subst ha0
  have hb_re : b.re = 0 := by linarith
  have hi : Complex.I ∈ genCircle 0 b c := (hsq_mem Complex.I).mpr <| by
    rw [hfront_eq]
    simp [Complex.mem_reProdIm]
  rw [mem_genCircle_iff, genCircleQuad_apply] at hi
  simp only [Complex.I_re, Complex.I_im, hb_re] at hi
  have hb_im : b.im = 0 := by linarith
  have hb0 : b = 0 := Complex.ext hb_re hb_im
  simp [hb0] at h

end Complex
