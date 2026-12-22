module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Consequences
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Frostman

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Basic.Complex.BigOperators
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Finite Blaschke Interpolation, Montel Passage, and Carathéodory Approximation

This module establishes the first half of the elementary reduction of Treil's stable-rank theorem
to simple-zero finite Blaschke pairs:

1. **Simple-zero interpolation to bounded unit Bézout**
   (`Complex.hasBoundedUnitBezoutSolution_of_finiteBlaschke_interp`): dividing $G - B_1$ by
   $B_2$ via `dslope` induction and estimating the quotient norm by the maximum modulus principle.
2. **Normal-family passage to pointwise limits**
   (`Complex.hasBoundedUnitBezoutSolution_of_tendsto_pointwise`): via `TauCeti.montel`.
3. **Carathéodory approximation by simple-zero finite Blaschke products**
   (`Complex.exists_simpleFiniteBlaschke_approx`): Taylor polynomial + reciprocal-polynomial
   finite Blaschke quotient + Frostman shift avoiding critical values.
-/

@[expose] public section

open Set Metric Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Complex

/-! ### 1. Dividing out simple finite Blaschke zeros and boundary modulus -/

section FiniteBlaschkeInterpolation

/-- For a finite Blaschke product with zeros in $B(0, 1)$, its modulus tends uniformly to $1$ on
spheres $|z| = r$ as $r \to 1^-$. -/
theorem exists_radius_norm_blaschkeProduct_ge (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, r₀ ≤ ‖z‖ → 1 - ε ≤ ‖blaschkeProduct u A z‖ := by
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  have hcont : ContinuousOn (fun z ↦ ‖blaschkeProduct u A z‖) (closedBall (0 : ℂ) 1) :=
    ((analyticOnNhd_blaschkeProduct_closedBall u hA').continuousOn).norm
  have hunif :
      UniformContinuousOn (fun z ↦ ‖blaschkeProduct u A z‖) (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  let r₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r₀, hr₀_pos, hr₀_lt, fun z hz hzr ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := hr₀_pos.trans_le hzr
  let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
      inv_mul_cancel₀ hz_pos.ne']
  have hw_mem : w ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hw_norm]
  have hz_mem : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hdist : dist z w < δ := by
    rw [dist_eq_norm]
    have hsub : z - w = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
      dsimp only [w]
      push_cast
      field_simp [show (‖z‖ : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hz_pos.ne']
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz_pos,
      div_mul_cancel₀ _ hz_pos.ne', abs_of_nonpos (sub_nonpos.mpr (mem_ball_zero_iff.mp hz).le)]
    have h1 : 1 - δ / 2 ≤ ‖z‖ := (le_max_right _ _).trans hzr
    linarith
  have hdiff := hδ z hz_mem w hw_mem hdist
  have hw1 : ‖blaschkeProduct u A w‖ = 1 :=
    norm_blaschkeProduct_eq_one u hA' (mem_sphere_zero_iff_norm.mpr hw_norm)
  rw [Real.dist_eq, hw1] at hdiff
  linarith [(abs_lt.mp hdiff).1]

private lemma exists_differentiableOn_eq_mul_blaschkeProduct {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {s : Finset ℂ}
    (hs : ∀ a ∈ s, ‖a‖ < 1) (hzero : ∀ a ∈ s, f a = 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = blaschkeProduct 1 s.val z * q z := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f, hf, fun z _ ↦ by simp⟩
  | @insert a s has ih =>
    have ha : ‖a‖ < 1 := hs a (Finset.mem_insert_self a s)
    have ha_mem : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha
    have hdslope_diff : DifferentiableOn ℂ (dslope f a) (ball (0 : ℂ) 1) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds ha_mem)).mpr hf
    let g : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope f a z
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).mul
        hdslope_diff
    have hfactor : ∀ z ∈ ball (0 : ℂ) 1, f z = blaschkeFactor a z * g z := fun z hz ↦ by
      have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hz).le ha
      dsimp only [g, blaschkeFactor_def]
      rw [div_mul_eq_mul_div, mul_comm (z - a), mul_assoc, mul_div_cancel_left₀ _ hden]
      have hds := sub_smul_dslope f a z
      rw [hzero a (Finset.mem_insert_self a s), sub_zero, smul_eq_mul] at hds
      rw [mul_comm]
      exact hds.symm
    have hg_zero : ∀ b ∈ s, g b = 0 := fun b hb ↦ by
      have hb_mem : b ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (hs b (Finset.mem_insert_of_mem hb))
      have hfb : f b = 0 := hzero b (Finset.mem_insert_of_mem hb)
      rw [hfactor b hb_mem] at hfb
      have hba : blaschkeFactor a b ≠ 0 := by
        dsimp only [blaschkeFactor_def]
        refine div_ne_zero (sub_ne_zero.mpr fun h ↦ has (h ▸ hb)) ?_
        exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hb_mem).le ha
      exact (mul_eq_zero.mp hfb).resolve_left hba
    obtain ⟨q, hq_diff, hq_eq⟩ :=
      ih hg_diff (fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)) hg_zero
    refine ⟨q, hq_diff, fun z hz ↦ ?_⟩
    rw [Finset.insert_val_of_notMem has, blaschkeProduct_cons, mul_assoc, ← hq_eq z hz,
      hfactor z hz]

/-- Dividing a bounded holomorphic function $G - B_1$ that vanishes on the simple zero set $A_2$ of
a finite Blaschke product $B_2$ produces a bounded unit-Bézout solution for $(B_1, B_2)$. -/
theorem hasBoundedUnitBezoutSolution_of_finiteBlaschke_interp {C : ℝ} (hC : 1 ≤ C)
    (u₁ u₂ : Circle) {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1)
    {G : HInftyBanachAlg (ball (0 : ℂ) 1)} (hG_norm : ‖G‖ ≤ C)
    (hG_low : ∀ z : ball (0 : ℂ) 1, C⁻¹ ≤ ‖G.val z‖)
    (hinterp : ∀ (a : ℂ) (ha : a ∈ A₂),
      G.val ⟨a, mem_ball_zero_iff.mpr (hA₂ a ha)⟩ = blaschkeProduct u₁ A₁ a) :
    Ring.HasBoundedUnitBezoutSolution (C * (C + 1))
      (finiteBlaschkeHInfty u₁ hA₁)
      (finiteBlaschkeHInfty u₂ (fun a ha ↦ hA₂ a (Finset.mem_val.mp ha))) := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let B₁ := finiteBlaschkeHInfty u₁ hA₁
  let B₂ := finiteBlaschkeHInfty u₂ (fun a ha ↦ hA₂ a (Finset.mem_val.mp ha))
  let D : ℂ → ℂ := fun z ↦ bcfZeroExtend G.val z - blaschkeProduct u₁ A₁ z
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) :=
    G.property.sub (differentiableOn_blaschkeProduct_ball u₁ (isUnitDiscBlaschkeZeros_iff.mpr hA₁))
  have hD_zero : ∀ a ∈ A₂, D a = 0 := fun a ha ↦ by
    dsimp only [D]
    rw [bcfZeroExtend_of_mem G.val (mem_ball_zero_iff.mpr (hA₂ a ha)), hinterp a ha, sub_self]
  obtain ⟨q₀, hq₀_diff, hq₀_eq⟩ :=
    exists_differentiableOn_eq_mul_blaschkeProduct hD_diff hA₂ hD_zero
  let q : ℂ → ℂ := fun z ↦ ((u₂ : ℂ)⁻¹) * q₀ z
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul hq₀_diff
  have hq_eq : ∀ z ∈ ball (0 : ℂ) 1, D z = blaschkeProduct u₂ A₂.val z * q z :=
    fun z hz ↦ by
    have hu₂ : (u₂ : ℂ) ≠ 0 := Circle.coe_ne_zero u₂
    have hprod : blaschkeProduct u₂ A₂.val z = (u₂ : ℂ) * blaschkeProduct 1 A₂.val z := by
      simp [blaschkeProduct_def]
    dsimp only [q]
    calc D z = blaschkeProduct 1 A₂.val z * q₀ z := hq₀_eq z hz
      _ = ((u₂ : ℂ) * blaschkeProduct 1 A₂.val z) * ((u₂ : ℂ)⁻¹ * q₀ z) := by
          field_simp [hu₂]
      _ = blaschkeProduct u₂ A₂.val z * ((u₂ : ℂ)⁻¹ * q₀ z) := by rw [← hprod]
  have hq_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ C + 1 := fun z hz ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := min (1 / 2) (ε / (2 * (C + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    obtain ⟨r₀, _, hr₀_lt, hr₀⟩ := exists_radius_norm_blaschkeProduct_ge u₂
      (fun a ha ↦ hA₂ a (Finset.mem_val.mp ha)) hη_pos
    let r : ℝ := max ((‖z‖ + 1) / 2) ((r₀ + 1) / 2)
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith [norm_nonneg z]) (le_max_left _ _)
    have hz_lt_r : ‖z‖ < r :=
      lt_of_lt_of_le (by linarith [mem_ball_zero_iff.mp hz]) (le_max_left _ _)
    have hr₀_lt_r : r₀ < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hr_lt_one : r < 1 := max_lt (by linarith [mem_ball_zero_iff.mp hz]) (by linarith)
    have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr_lt_one
    have hq_diffCl : DiffContOnCl ℂ q (ball (0 : ℂ) r) :=
      ⟨hq_diff.mono (ball_subset_closedBall.trans hsub), by
        rw [closure_ball (0 : ℂ) hr_pos.ne']; exact hq_diff.continuousOn.mono hsub⟩
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) r) isBounded_ball hq_diffCl (C := (C + 1) / (1 - η))
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) hr_pos.ne'] at hw
        have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
        have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm.trans_lt hr_lt_one)
        have hB₂_low : 1 - η ≤ ‖blaschkeProduct u₂ A₂.val w‖ :=
          hr₀ w hw_ball (hw_norm.symm ▸ hr₀_lt_r.le)
        have hD_le : ‖D w‖ ≤ C + 1 := by
          dsimp only [D]
          calc ‖bcfZeroExtend G.val w - blaschkeProduct u₁ A₁ w‖
              ≤ ‖bcfZeroExtend G.val w‖ + ‖blaschkeProduct u₁ A₁ w‖ := norm_sub_le _ _
            _ ≤ ‖G‖ + 1 := add_le_add (norm_bcfZeroExtend_le_norm G w)
                (norm_blaschkeProduct_le_one u₁ (isUnitDiscBlaschkeZeros_iff.mpr hA₁) hw_ball)
            _ ≤ C + 1 := by linarith
        have hpos : 0 < 1 - η := by linarith
        rw [le_div_iff₀ hpos]
        calc ‖q w‖ * (1 - η) ≤ ‖q w‖ * ‖blaschkeProduct u₂ A₂.val w‖ :=
              mul_le_mul_of_nonneg_left hB₂_low (norm_nonneg _)
          _ = ‖blaschkeProduct u₂ A₂.val w * q w‖ := by rw [mul_comm, ← norm_mul]
          _ = ‖D w‖ := by rw [← hq_eq w hw_ball]
          _ ≤ C + 1 := hD_le)
      (by rw [closure_ball (0 : ℂ) hr_pos.ne']; exact mem_closedBall_zero_iff.mpr hz_lt_r.le)
    refine hmax.trans ?_
    have hη_bound : η ≤ ε / (2 * (C + 1)) := min_le_right _ _
    have h1 : 2 * η * (C + 1) ≤ ε := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).mp hη_bound
      linarith
    have hpos : 0 < 1 - η := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith
  have hq_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) q :=
    isBoundedHolomorphicOn_iff.mpr ⟨hq_diff, C + 1, by linarith, hq_bound⟩
  let h : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hq_hol
  have hh_norm : ‖h‖ ≤ C + 1 :=
    (BoundedContinuousFunction.norm_le (by linarith)).mpr fun z ↦ by
      change ‖h.val z‖ ≤ C + 1
      rw [coe_toHInftyBanachAlg_apply hq_hol z]
      exact hq_bound z.val z.property
  have hG_unit : IsUnit G :=
    (isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound G).mpr
      ⟨C⁻¹, inv_pos.mpr hC_pos, hG_low⟩
  obtain ⟨u, hu⟩ := hG_unit
  have hu_inv_norm : ‖((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ C := by
    refine (BoundedContinuousFunction.norm_le hC_pos.le).mpr fun z ↦ ?_
    have hmul : G.val z * (((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1)).val z) = 1 := by
      have h1 := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val z)
        (show G * ↑u⁻¹ = 1 by rw [← hu]; exact u.mul_inv)
      exact h1
    have hnorm_mul : ‖G.val z‖ * ‖(((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1)).val z)‖ = 1 := by rw [← norm_mul, hmul, norm_one]
    have hGz_pos : 0 < ‖G.val z‖ := (inv_pos.mpr hC_pos).trans_le (hG_low z)
    have hinv_eq : ‖(((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1)).val z)‖ = ‖G.val z‖⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right hnorm_mul]
    change ‖(((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1)).val z)‖ ≤ C
    rw [hinv_eq]
    exact (inv_le_comm₀ hC_pos hGz_pos).mp (hG_low z)
  have hG_eq : B₁ + B₂ * h = G := by
    apply Subtype.ext; ext z
    change B₁.val z + B₂.val z * h.val z = G.val z
    rw [coe_toHInftyBanachAlg_apply hq_hol z]
    have hqz := hq_eq z.val z.property
    dsimp only [D] at hqz
    rw [bcfZeroExtend_of_mem G.val z.property] at hqz
    change blaschkeProduct u₁ A₁ z.val + blaschkeProduct u₂ A₂.val z.val * q z.val = G.val z
    linear_combination -hqz
  rw [Ring.hasBoundedUnitBezoutSolution_iff]
  refine ⟨u⁻¹, h * ↑u⁻¹, ?_, ?_, ?_, ?_⟩
  · exact hu_inv_norm.trans (by nlinarith)
  · simp only [inv_inv, hu]
    exact hG_norm.trans (by nlinarith)
  · calc ‖h * (↑u⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1))‖
        ≤ ‖h‖ * ‖(↑u⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ := norm_mul_le _ _
      _ ≤ (C + 1) * C := mul_le_mul hh_norm hu_inv_norm (norm_nonneg _) (by linarith)
      _ = C * (C + 1) := mul_comm _ _
  · calc B₁ * (↑u⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) +
          B₂ * (h * (↑u⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)))
        = (B₁ + B₂ * h) * (↑u⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) := by ring
      _ = (u : HInftyBanachAlg (ball (0 : ℂ) 1)) *
            (↑u⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
          rw [hG_eq, ← hu]
      _ = 1 := u.mul_inv

end FiniteBlaschkeInterpolation

/-! ### 2. Normal-family compactness for bounded unit-Bézout solutions -/

section MontelLimit

private lemma isLocallyBoundedOn_of_norm_le
    {F : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {C : ℝ} (hF : ∀ n, ‖F n‖ ≤ C) :
    TauCeti.IsLocallyBoundedOn (fun n z ↦ bcfZeroExtend (F n).val z) (ball (0 : ℂ) 1) :=
  TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n z _ ↦
    (norm_bcfZeroExtend_le_norm (F n) z).trans (hF n)

/-- If sequences $f_{1, n} \to f_1$ and $f_{2, n} \to f_2$ converge pointwise on $B(0, 1)$ and each
pair $(f_{1, n}, f_{2, n})$ has a $C$-bounded unit-Bézout solution, then so does $(f_1, f_2)$. -/
theorem hasBoundedUnitBezoutSolution_of_tendsto_pointwise {C : ℝ} (hC : 0 ≤ C)
    {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {F₁ F₂ : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hF₁ : ∀ z : ball (0 : ℂ) 1, Tendsto (fun n ↦ (F₁ n).val z) atTop (𝓝 (f₁.val z)))
    (hF₂ : ∀ z : ball (0 : ℂ) 1, Tendsto (fun n ↦ (F₂ n).val z) atTop (𝓝 (f₂.val z)))
    (hsol : ∀ n, Ring.HasBoundedUnitBezoutSolution C (F₁ n) (F₂ n)) :
    Ring.HasBoundedUnitBezoutSolution C f₁ f₂ := by
  choose g₁ g₂ hg₁ hg₁_inv hg₂ hbez using
    fun n ↦ Ring.hasBoundedUnitBezoutSolution_iff.mp (hsol n)
  obtain ⟨φ₁, G₁, hφ₁_mono, hG₁_diff, hG₁_lim⟩ := TauCeti.montel isOpen_ball
    (fun n ↦ ((g₁ n : HInftyBanachAlg (ball (0 : ℂ) 1)).property))
    (isLocallyBoundedOn_of_norm_le hg₁)
  obtain ⟨φ₂, G₁_inv, hφ₂_mono, hG₁_inv_diff, hG₁_inv_lim⟩ :=
    TauCeti.montel isOpen_ball
      (fun n ↦ (((g₁ (φ₁ n))⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1)).property)
      (isLocallyBoundedOn_of_norm_le fun n ↦ hg₁_inv (φ₁ n))
  obtain ⟨φ₃, G₂, hφ₃_mono, hG₂_diff, hG₂_lim⟩ := TauCeti.montel isOpen_ball
    (fun n ↦ (g₂ (φ₁ (φ₂ n))).property)
    (isLocallyBoundedOn_of_norm_le fun n ↦ hg₂ (φ₁ (φ₂ n)))
  let ψ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ (φ₃ n))
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono)
  have hG₁_pt : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend ((g₁ (ψ n) : HInftyBanachAlg (ball (0 : ℂ) 1)).val) z)
        atTop (𝓝 (G₁ z)) := fun z hz ↦
    (hG₁_lim.tendsto_at hz).comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  have hG₁_inv_pt : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (((g₁ (ψ n))⁻¹ :
          (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ).val.val) z)
        atTop (𝓝 (G₁_inv z)) := fun z hz ↦
    (hG₁_inv_lim.tendsto_at hz).comp hφ₃_mono.tendsto_atTop
  have hG₂_pt : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (g₂ (ψ n)).val z) atTop (𝓝 (G₂ z)) := fun z hz ↦
    hG₂_lim.tendsto_at hz
  have hG₁_le : ∀ z ∈ ball (0 : ℂ) 1, ‖G₁ z‖ ≤ C := fun z hz ↦
    le_of_tendsto (tendsto_norm.comp (hG₁_pt z hz))
      (Eventually.of_forall fun n ↦ (norm_bcfZeroExtend_le_norm _ z).trans (hg₁ (ψ n)))
  have hG₁_inv_le : ∀ z ∈ ball (0 : ℂ) 1, ‖G₁_inv z‖ ≤ C := fun z hz ↦
    le_of_tendsto (tendsto_norm.comp (hG₁_inv_pt z hz))
      (Eventually.of_forall fun n ↦ (norm_bcfZeroExtend_le_norm _ z).trans (hg₁_inv (ψ n)))
  have hG₂_le : ∀ z ∈ ball (0 : ℂ) 1, ‖G₂ z‖ ≤ C := fun z hz ↦
    le_of_tendsto (tendsto_norm.comp (hG₂_pt z hz))
      (Eventually.of_forall fun n ↦ (norm_bcfZeroExtend_le_norm _ z).trans (hg₂ (ψ n)))
  have hG₁_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) G₁ :=
    isBoundedHolomorphicOn_iff.mpr ⟨hG₁_diff, C, hC, hG₁_le⟩
  have hG₁_inv_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) G₁_inv :=
    isBoundedHolomorphicOn_iff.mpr ⟨hG₁_inv_diff, C, hC, hG₁_inv_le⟩
  have hG₂_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) G₂ :=
    isBoundedHolomorphicOn_iff.mpr ⟨hG₂_diff, C, hC, hG₂_le⟩
  let H₁ := toHInftyBanachAlg hG₁_hol
  let H₁_inv := toHInftyBanachAlg hG₁_inv_hol
  let H₂ := toHInftyBanachAlg hG₂_hol
  have hH₁_mul : H₁ * H₁_inv = 1 := by
    apply Subtype.ext; ext z
    change G₁ z.val * G₁_inv z.val = 1
    have hprod := (hG₁_pt z.val z.property).mul (hG₁_inv_pt z.val z.property)
    have hconst :
        (fun n ↦ bcfZeroExtend ((g₁ (ψ n) : HInftyBanachAlg (ball (0 : ℂ) 1)).val) z.val *
          bcfZeroExtend (((g₁ (ψ n))⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ).val.val) z.val) =
        fun _ ↦ (1 : ℂ) := by
      ext n
      rw [bcfZeroExtend_of_mem _ z.property, bcfZeroExtend_of_mem _ z.property]
      exact congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val z) (g₁ (ψ n)).mul_inv
    rw [hconst] at hprod
    exact tendsto_nhds_unique hprod tendsto_const_nhds
  let U : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ :=
    { val := H₁
      inv := H₁_inv
      val_inv := hH₁_mul
      inv_val := by rw [mul_comm]; exact hH₁_mul }
  rw [Ring.hasBoundedUnitBezoutSolution_iff]
  refine ⟨U, H₂, ?_, ?_, ?_, ?_⟩
  · exact (BoundedContinuousFunction.norm_le hC).mpr fun z ↦ hG₁_le z.val z.property
  · exact (BoundedContinuousFunction.norm_le hC).mpr fun z ↦ hG₁_inv_le z.val z.property
  · exact (BoundedContinuousFunction.norm_le hC).mpr fun z ↦ hG₂_le z.val z.property
  · apply Subtype.ext; ext z
    change f₁.val z * G₁ z.val + f₂.val z * G₂ z.val = 1
    have hlim : Tendsto (fun n ↦ (F₁ (ψ n)).val z *
        bcfZeroExtend ((g₁ (ψ n) : HInftyBanachAlg (ball (0 : ℂ) 1)).val) z.val +
        (F₂ (ψ n)).val z * bcfZeroExtend (g₂ (ψ n)).val z.val) atTop
        (𝓝 (f₁.val z * G₁ z.val + f₂.val z * G₂ z.val)) :=
      (((hF₁ z).comp hψ_mono.tendsto_atTop).mul (hG₁_pt z.val z.property)).add
        (((hF₂ z).comp hψ_mono.tendsto_atTop).mul (hG₂_pt z.val z.property))
    have hconst : (fun n ↦ (F₁ (ψ n)).val z *
        bcfZeroExtend ((g₁ (ψ n) : HInftyBanachAlg (ball (0 : ℂ) 1)).val) z.val +
        (F₂ (ψ n)).val z * bcfZeroExtend (g₂ (ψ n)).val z.val) = fun _ ↦ (1 : ℂ) := by
      ext n
      rw [bcfZeroExtend_of_mem _ z.property, bcfZeroExtend_of_mem _ z.property]
      exact congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val z) (hbez (ψ n))
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

end MontelLimit

/-! ### 3. Carathéodory approximation by simple-zero finite Blaschke products -/

section CaratheodoryApprox

open Polynomial

private lemma exists_blaschkeProduct_eq_of_poly_div_norm_one {P Q : Polynomial ℂ}
    (hQ_ne : ∀ z ∈ closedBall (0 : ℂ) 1, Q.eval z ≠ 0)
    (hnorm_one : ∀ z ∈ sphere (0 : ℂ) 1, ‖P.eval z / Q.eval z‖ = 1) :
    ∃ (u : Circle) (A : Multiset ℂ), (∀ a ∈ A, ‖a‖ < 1) ∧
      (∀ a : ℂ, ‖a‖ < 1 → A.count a = P.rootMultiplicity a) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, P.eval z / Q.eval z = blaschkeProduct u A z := by
  classical
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := hnorm_one 1 (by simp)
    simp [h0] at h1
  let A : Multiset ℂ := P.roots.filter (fun a ↦ ‖a‖ < 1)
  have hA : ∀ a ∈ A, ‖a‖ < 1 := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  have hcount : ∀ a : ℂ, ‖a‖ < 1 → A.count a = P.rootMultiplicity a := fun a ha ↦ by
    simp [A, ha, Polynomial.count_roots]
  have hP_no_sph : ∀ z ∈ sphere (0 : ℂ) 1, P.eval z ≠ 0 := fun z hz h0 ↦ by
    have h1 := hnorm_one z hz
    rw [h0, zero_div, norm_zero] at h1
    exact zero_ne_one h1
  -- Factor out all roots in `A`: `P = (∏ (X - a)) * R` with `R` nonvanishing on `closedBall 0 1`.
  have hfactor_aux :
      ∀ (S : Multiset ℂ) (P₀ : Polynomial ℂ), P₀ ≠ 0 → S ≤ P₀.roots →
        ∃ R : Polynomial ℂ,
          P₀ = (S.map fun a ↦ Polynomial.X - Polynomial.C a).prod * R := by
    intro S
    induction S using Multiset.induction_on with
    | empty => exact fun P₀ _ _ ↦ ⟨P₀, by simp⟩
    | cons a S ih =>
      intro P₀ hP₀_ne hS
      have ha_root : a ∈ P₀.roots := Multiset.mem_of_le hS (Multiset.mem_cons_self a S)
      have hdiv : Polynomial.X - Polynomial.C a ∣ P₀ :=
        Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots ha_root)
      obtain ⟨P', hP'⟩ := hdiv
      have hP'_ne : P' ≠ 0 := fun h0 ↦ hP₀_ne (by rw [hP', h0, mul_zero])
      have hS_le : S ≤ P'.roots := by
        have hroots := Polynomial.roots_mul (show (Polynomial.X - Polynomial.C a) * P' ≠ 0 from
          hP' ▸ hP₀_ne)
        rw [← hP', Polynomial.roots_X_sub_C] at hroots
        rw [hroots] at hS
        exact (Multiset.cons_le_cons_iff a).mp (by simpa using hS)
      obtain ⟨R, hR⟩ := ih P' hP'_ne hS_le
      refine ⟨R, ?_⟩
      rw [hP', hR, Multiset.map_cons, Multiset.prod_cons, mul_assoc]
  obtain ⟨R, hPR⟩ := hfactor_aux A P hP_ne (Multiset.filter_le _ _)
  have hR_ne : ∀ z ∈ closedBall (0 : ℂ) 1, R.eval z ≠ 0 := fun z hz hRz ↦ by
    have hR0 : R ≠ 0 := fun h0 ↦ hP_ne (by rw [hPR, h0, mul_zero])
    have hz_lt : ‖z‖ < 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
      · exact hlt
      · exfalso
        have hPz : P.eval z = 0 := by rw [hPR, Polynomial.eval_mul, hRz, mul_zero]
        exact hP_no_sph z (mem_sphere_zero_iff_norm.mpr heq) hPz
    have hroots_eq : P.roots = A + R.roots := by
      have hne : (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod * R ≠ 0 := hPR ▸ hP_ne
      rw [hPR, Polynomial.roots_mul hne]
      congr 1
      clear hPR hne hR0 hRz
      induction A using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have hmul_ne : (Polynomial.X - Polynomial.C a) *
            (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod ≠ 0 := by
          refine mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Multiset.prod_ne_zero fun h0 ↦ ?_)
          obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h0
          exact Polynomial.X_sub_C_ne_zero b hb
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hmul_ne,
          Polynomial.roots_X_sub_C, ih]
        simp
    have hcnt := congrArg (Multiset.count z) hroots_eq
    rw [Multiset.count_add, Polynomial.count_roots, hcount z hz_lt] at hcnt
    have hpos : 0 < Multiset.count z R.roots :=
      Multiset.count_pos.mpr ((Polynomial.mem_roots hR0).mpr hRz)
    omega
  let q : ℂ → ℂ := fun z ↦
    ((A.map fun a ↦ (1 - starRingEnd ℂ a * z)).prod * R.eval z) / Q.eval z
  have hq_diff : DifferentiableOn ℂ q (closedBall (0 : ℂ) 1) := by
    have hnum : DifferentiableOn ℂ (fun z ↦ (A.map fun a ↦ (1 - starRingEnd ℂ a * z)).prod *
        R.eval z) (closedBall (0 : ℂ) 1) := by
      have hprod :
          DifferentiableOn ℂ (fun z ↦ (A.map fun a ↦ (1 - starRingEnd ℂ a * z)).prod)
            (closedBall (0 : ℂ) 1) := by
        clear hPR hR_ne
        induction A using Multiset.induction_on with
        | empty => simp [differentiableOn_const]
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          exact ((differentiableOn_const 1).sub
            ((differentiableOn_const _).mul differentiableOn_id)).mul ih
      exact hprod.mul R.differentiable.differentiableOn
    exact hnum.div Q.differentiable.differentiableOn hQ_ne
  have hq_ne : ∀ z ∈ closedBall (0 : ℂ) 1, q z ≠ 0 := fun z hz ↦ by
    dsimp only [q]
    refine div_ne_zero (mul_ne_zero (Multiset.prod_ne_zero fun h0 ↦ ?_) (hR_ne z hz)) (hQ_ne z hz)
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp h0
    exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA' ha hz ha0
  have hq_rel : ∀ z ∈ closedBall (0 : ℂ) 1,
      P.eval z / Q.eval z = blaschkeProduct 1 A z * q z := fun z hz ↦ by
    have hden_prod : (A.map fun a ↦ (1 - starRingEnd ℂ a * z)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp h0
      exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA' ha hz ha0
    have hbp : blaschkeProduct 1 A z =
        (A.map fun a ↦ z - a).prod / (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod := by
      rw [blaschkeProduct_def, Circle.coe_one, one_mul]
      clear hPR hR_ne hden_prod
      induction A using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, ih]
        exact div_mul_div_comm _ _ _ _
    have hPeval : P.eval z = (A.map fun a ↦ z - a).prod * R.eval z := by
      rw [hPR, Polynomial.eval_mul]
      congr 1
      clear hPR hR_ne hden_prod hbp
      induction A using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, ih]
    dsimp only [q]
    set X := (A.map fun a ↦ z - a).prod
    set Y := (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod
    rw [hbp, hPeval]
    have hY : Y ≠ 0 := hden_prod
    field_simp [hY, hQ_ne z hz]
  have hq_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖q z‖ = 1 := fun z hz ↦ by
    have h1 := hnorm_one z hz
    rw [hq_rel z (sphere_subset_closedBall hz), norm_mul,
      norm_blaschkeProduct_eq_one 1 hA' hz, one_mul] at h1
    exact h1
  have hq_diffCl : DiffContOnCl ℂ q (ball (0 : ℂ) 1) :=
    ⟨hq_diff.mono ball_subset_closedBall, by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact hq_diff.continuousOn⟩
  have hq_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖q z‖ ≤ 1 := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hq_diffCl
      (fun w hw ↦ by rw [frontier_ball (0 : ℂ) one_ne_zero] at hw; exact (hq_sph w hw).le)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  have hq_ge : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖q z‖ := fun z hz ↦ by
    have hinv_diff : DifferentiableOn ℂ (fun w ↦ (q w)⁻¹) (closedBall (0 : ℂ) 1) :=
      hq_diff.inv hq_ne
    have hinv_diffCl : DiffContOnCl ℂ (fun w ↦ (q w)⁻¹) (ball (0 : ℂ) 1) :=
      ⟨hinv_diff.mono ball_subset_closedBall, by
        rw [closure_ball (0 : ℂ) one_ne_zero]; exact hinv_diff.continuousOn⟩
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hinv_diffCl (C := 1)
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
        rw [norm_inv, hq_sph w hw, inv_one])
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [norm_inv] at hle
    exact (inv_le_one_iff₀.mp hle).resolve_left (not_le.mpr (norm_pos_iff.mpr (hq_ne z hz)))
  have hq0_norm : ‖q 0‖ = 1 :=
    le_antisymm (hq_le 0 (mem_closedBall_self zero_le_one))
      (hq_ge 0 (mem_closedBall_self zero_le_one))
  have hq_const_ball : EqOn q (fun _ ↦ q 0) (ball (0 : ℂ) 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball (hq_diff.mono ball_subset_closedBall) (mem_ball_self zero_lt_one)
      fun z hz ↦ show ‖q z‖ ≤ ‖q 0‖ by
        rw [hq0_norm]; exact hq_le z (ball_subset_closedBall hz)
  have hq_const : EqOn q (fun _ ↦ q 0) (closedBall (0 : ℂ) 1) :=
    hq_const_ball.of_subset_closure hq_diff.continuousOn continuousOn_const
      ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
  let u : Circle := ⟨q 0, mem_sphere_zero_iff_norm.mpr hq0_norm⟩
  refine ⟨u, A, hA, hcount, fun z hz ↦ ?_⟩
  rw [hq_rel z hz, hq_const hz]
  rw [blaschkeProduct_def, blaschkeProduct_def, Circle.coe_one, one_mul, mul_comm]

private lemma exists_poly_approx_lt_one
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (hf : ‖f‖ ≤ 1)
    {R ε : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, (∀ z ∈ closedBall (0 : ℂ) 1, ‖P.eval z‖ < 1) ∧
      ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R),
        ‖P.eval z - f.val ⟨z, mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)⟩‖ < ε := by
  have hf_cont : ContinuousOn (bcfZeroExtend f.val) (closedBall (0 : ℂ) R) :=
    (f.property.continuousOn).mono (closedBall_subset_ball hR1)
  have hf_unif := (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous hf_cont
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp hf_unif (ε / 3) (by positivity)
  let t : ℝ := max (1 / 2) (max (1 - δ / 2) (1 - ε / 3))
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt : t < 1 := max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  let g : ℂ → ℂ := fun z ↦ (t : ℂ) * bcfZeroExtend f.val ((t : ℂ) * z)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) t⁻¹) := by
    refine (differentiableOn_const (t : ℂ)).mul (f.property.comp ((differentiableOn_const
        (t : ℂ)).mul
      differentiableOn_id) fun z hz ↦ ?_)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) ht_pos).trans_eq
      (mul_inv_cancel₀ ht_pos.ne')
  have h1_lt : (1 : ℝ) < t⁻¹ := (one_lt_inv₀ ht_pos).mpr ht_lt
  let r₁ : ℝ := (1 + t⁻¹) / 2
  have hr_pos : 0 < r₁ := by positivity
  have hrad_le : (1 : ℝ) < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < t⁻¹ := by dsimp [r₁]; linarith
  let c : ℕ → ℂ := fun n ↦ ((Nat.factorial n : ℂ)⁻¹) * iteratedDeriv n g 0
  have hsum_ball : ∀ z ∈ ball (0 : ℂ) t⁻¹, HasSum (fun n : ℕ ↦ c n * z ^ n) (g z) :=
    fun z hz ↦ by
      have hts := Complex.hasSum_taylorSeries_on_ball hg_diff hz
      refine hts.congr_fun fun n ↦ ?_
      simp only [c, sub_zero, smul_eq_mul]
      ring
  have hsum_coeff : Summable (fun n : ℕ ↦ ‖c n‖) := by
    have hr₁_mem : (r₁ : ℂ) ∈ ball (0 : ℂ) t⁻¹ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr₁_lt
    have h0 : Tendsto (fun n : ℕ ↦ c n * (r₁ : ℂ) ^ n) atTop (𝓝 0) :=
      (hsum_ball (r₁ : ℂ) hr₁_mem).summable.tendsto_atTop_zero
    obtain ⟨B, hB⟩ := (tendsto_norm.comp h0).isBoundedUnder_le
    rw [Filter.eventually_map] at hB
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB
    have hgeom : Summable (fun n : ℕ ↦ max B 0 * (r₁⁻¹) ^ n) :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr hr_pos.le)
        ((inv_lt_one₀ hr_pos).mpr hrad_le)).mul_left _
    refine (summable_nat_add_iff N₀).mp (hgeom.comp_injective (add_left_injective N₀)
      |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hle : ‖c (n + N₀) * (r₁ : ℂ) ^ (n + N₀)‖ ≤ B :=
      hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hnorm_eq : ‖c (n + N₀) * (r₁ : ℂ) ^ (n + N₀)‖ =
        ‖c (n + N₀)‖ * r₁ ^ (n + N₀) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    rw [hnorm_eq] at hle
    calc ‖c (n + N₀)‖
        = (‖c (n + N₀)‖ * r₁ ^ (n + N₀)) * (r₁⁻¹) ^ (n + N₀) := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, mul_one]
      _ ≤ max B 0 * (r₁⁻¹) ^ (n + N₀) :=
          mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _))
            (pow_nonneg (inv_nonneg.mpr hr_pos.le) _)
  let η : ℝ := min ((1 - t) / 2) (ε / 3)
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have htail : Tendsto (fun N ↦ ∑' n : ℕ, ‖c (n + N)‖) atTop (𝓝 0) := by
    have heq : (fun N ↦ ∑' n : ℕ, ‖c (n + N)‖) =
        fun N ↦ (∑' n : ℕ, ‖c n‖) - ∑ n ∈ Finset.range N, ‖c n‖ := by
      ext N
      exact eq_sub_of_add_eq' (hsum_coeff.sum_add_tsum_nat_add N)
    rw [heq, ← sub_self (∑' n : ℕ, ‖c n‖)]
    exact tendsto_const_nhds.sub hsum_coeff.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds hη_pos)).exists
  let P : Polynomial ℂ := ∑ n ∈ Finset.range N, Polynomial.C (c n) * Polynomial.X ^ n
  have hP_eval : ∀ z : ℂ, P.eval z = ∑ n ∈ Finset.range N, c n * z ^ n := fun z ↦ by
    dsimp only [P]
    change Polynomial.evalRingHom z
      (∑ n ∈ Finset.range N, Polynomial.C (c n) * Polynomial.X ^ n) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (Polynomial.C (c n) * Polynomial.X ^ n).eval z = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hP_close : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P.eval z - g z‖ < η := fun z hz ↦ by
    have hz_le1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hz_ball : z ∈ ball (0 : ℂ) t⁻¹ := mem_ball_zero_iff.mpr (hz_le1.trans_lt h1_lt)
    have hsum_z : HasSum (fun n ↦ c n * z ^ n) (g z) := hsum_ball z hz_ball
    have hdiff_eq : g z - P.eval z = ∑' n : ℕ, c (n + N) * z ^ (n + N) := by
      rw [hP_eval z]
      have h1 := hsum_z.summable.sum_add_tsum_nat_add N
      rw [hsum_z.tsum_eq] at h1
      exact (eq_sub_of_add_eq' h1).symm
    rw [norm_sub_rev, hdiff_eq]
    have hnorm_le : ∀ n : ℕ, ‖c (n + N) * z ^ (n + N)‖ ≤ ‖c (n + N)‖ := fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz_le1)
    have hsum_tail : Summable (fun n : ℕ ↦ ‖c (n + N)‖) :=
      (summable_nat_add_iff N).mpr hsum_coeff
    have hsum_norm : Summable (fun n : ℕ ↦ ‖c (n + N) * z ^ (n + N)‖) :=
      hsum_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
    exact (norm_tsum_le_tsum_norm hsum_norm).trans_lt
      ((Summable.tsum_le_tsum hnorm_le hsum_norm hsum_tail).trans_lt hN)
  refine ⟨P, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hgz : ‖g z‖ ≤ t := by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_of_le_one_right ht_pos.le ((norm_bcfZeroExtend_le_norm f _).trans hf)
    have h1 := hP_close z hz
    have h2 : η ≤ (1 - t) / 2 := min_le_left _ _
    calc ‖P.eval z‖ ≤ ‖P.eval z - g z‖ + ‖g z‖ := norm_le_norm_sub_add _ _
      _ < η + t := by linarith
      _ < 1 := by linarith
  · have hz_ball : z ∈ closedBall (0 : ℂ) 1 :=
      closedBall_subset_closedBall hR1.le hz
    have htz_mem : (t : ℂ) * z ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) ht_pos.le).trans
        (mul_le_of_le_one_left hR0 ht_lt.le)
    have hdist : dist ((t : ℂ) * z) z < δ := by
      rw [dist_eq_norm, show (t : ℂ) * z - z = ((t - 1 : ℝ) : ℂ) * z by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have h1 : 1 - δ / 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
      have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans hR1.le
      nlinarith
    have hstep1 := hδ _ htz_mem z hz hdist
    rw [dist_eq_norm] at hstep1
    have hstep2 : ‖g z - bcfZeroExtend f.val ((t : ℂ) * z)‖ ≤ ε / 3 := by
      dsimp only [g]
      rw [show (t : ℂ) * bcfZeroExtend f.val ((t : ℂ) * z) - bcfZeroExtend f.val ((t : ℂ) * z) =
          ((t - 1 : ℝ) : ℂ) * bcfZeroExtend f.val ((t : ℂ) * z) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have h1 : 1 - ε / 3 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
      have h2 := (norm_bcfZeroExtend_le_norm f ((t : ℂ) * z)).trans hf
      nlinarith
    have hstep3 : ‖P.eval z - g z‖ < ε / 3 := (hP_close z hz_ball).trans_le (min_le_right _ _)
    have hz_mem : z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)
    rw [← bcfZeroExtend_of_mem f.val hz_mem]
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (P.eval z) (g z) (bcfZeroExtend f.val z)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (g z) (bcfZeroExtend f.val ((t : ℂ) * z))
      (bcfZeroExtend f.val z)
    linarith

/-- **Carathéodory approximation by simple-zero finite Blaschke products**: for any
$f \in H^\infty_b(B(0, 1))$ with $\|f\| \le 1$, any $R \in [0, 1)$, and any $\varepsilon > 0$,
there exists a finite Blaschke product with **simple** zeros (`A : Finset ℂ`) within $\varepsilon$
of $f$ on $\overline{B}(0, R)$. -/
theorem exists_simpleFiniteBlaschke_approx
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (hf : ‖f‖ ≤ 1)
    {R ε : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hε : 0 < ε) :
    ∃ (u : Circle) (A : Finset ℂ), (∀ a ∈ A, ‖a‖ < 1) ∧
      ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R),
        ‖blaschkeProduct u A.val z - f.val ⟨z, mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)⟩‖ < ε := by
  classical
  obtain ⟨P, hP_lt1, hP_close⟩ :=
    exists_poly_approx_lt_one f hf hR0 hR1 (ε := ε / 3) (by positivity)
  have hP_max_lt1 : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖P.eval z‖ ≤ M := by
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ P.continuous.continuousOn.norm
    exact ⟨‖P.eval z₀‖, norm_nonneg _, hP_lt1 z₀ hz₀, fun z hz ↦ hmax hz⟩
  obtain ⟨M, hM0, hM1, hPM⟩ := hP_max_lt1
  let d : ℕ := P.natDegree
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (starRingEnd ℂ (P.coeff j)) * Polynomial.X ^ (d - j)
  have hQ_sph : ∀ z ∈ sphere (0 : ℂ) 1, Q.eval z = z ^ d * starRingEnd ℂ (P.eval z) :=
    fun z hz ↦ by
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
    have hconj_z : starRingEnd ℂ z = z⁻¹ := by
      have hmul : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one]
      exact eq_inv_of_mul_eq_one_right hmul
    dsimp only [Q]
    change Polynomial.evalRingHom z (∑ j ∈ Finset.range (d + 1),
      Polynomial.C (starRingEnd ℂ (P.coeff j)) * Polynomial.X ^ (d - j)) = _
    rw [map_sum, Polynomial.eval_eq_sum_range, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    change (Polynomial.C (starRingEnd ℂ (P.coeff j)) * Polynomial.X ^ (d - j)).eval z = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_mul, map_pow, hconj_z, inv_pow]
    have hpow : z ^ d * (z ^ j)⁻¹ = z ^ (d - j) := by
      rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero j hz_ne), ← pow_add,
        Nat.sub_add_cancel hjd]
    calc starRingEnd ℂ (P.coeff j) * z ^ (d - j)
        = starRingEnd ℂ (P.coeff j) * (z ^ d * (z ^ j)⁻¹) := by rw [hpow]
      _ = z ^ d * (starRingEnd ℂ (P.coeff j) * (z ^ j)⁻¹) := by ring
  have hQ_bound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Q.eval z‖ ≤ M := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      Q.differentiable.differentiableOn.diffContOnCl
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
        rw [hQ_sph w hw, norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hw, one_pow, one_mul,
          RCLike.norm_conj]
        exact hPM w (sphere_subset_closedBall hw))
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  have hRpow : Tendsto (fun k : ℕ ↦ R ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1
  obtain ⟨k, hk⟩ := (hRpow.eventually (gt_mem_nhds
    (show (0 : ℝ) < min (1 / 2) ((1 - M) * ε / 12) by positivity))).exists
  let m : ℕ := d + k + 1
  let Npoly : Polynomial ℂ := P + Polynomial.X ^ m
  let Dpoly : Polynomial ℂ := 1 + Polynomial.X ^ (m - d) * Q
  have hD_low : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - M ≤ ‖Dpoly.eval z‖ := fun z hz ↦ by
    dsimp only [Dpoly]
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hle : ‖z ^ (m - d) * Q.eval z‖ ≤ M := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (mem_closedBall_zero_iff.mp hz))).trans (hQ_bound z hz)
    have htri := norm_sub_norm_le (1 : ℂ) (-(z ^ (m - d) * Q.eval z))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  have hD_ne : ∀ z ∈ closedBall (0 : ℂ) 1, Dpoly.eval z ≠ 0 := fun z hz h0 ↦ by
    have := hD_low z hz; rw [h0, norm_zero] at this; linarith
  have hND_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖Npoly.eval z / Dpoly.eval z‖ = 1 :=
    fun z hz ↦ by
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
      have hconj_z : starRingEnd ℂ z = z⁻¹ := by
        have hmul : z * starRingEnd ℂ z = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one]
        exact eq_inv_of_mul_eq_one_right hmul
      have hDeq : Dpoly.eval z = z ^ m * starRingEnd ℂ (Npoly.eval z) := by
        dsimp only [Dpoly, Npoly]
        rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, hQ_sph z hz, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, map_add, map_pow, hconj_z, inv_pow]
        have hpow : z ^ (m - d) * z ^ d = z ^ m := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc 1 + z ^ (m - d) * (z ^ d * starRingEnd ℂ (P.eval z))
            = z ^ m * (z ^ m)⁻¹ + (z ^ (m - d) * z ^ d) * starRingEnd ℂ (P.eval z) := by
              rw [mul_inv_cancel₀ (pow_ne_zero m hz_ne), mul_assoc]
          _ = z ^ m * (starRingEnd ℂ (P.eval z) + (z ^ m)⁻¹) := by rw [hpow]; ring
      rw [hDeq, norm_div, norm_mul, norm_pow, hz1, one_pow, one_mul, RCLike.norm_conj]
      refine div_self (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
      have hD0 : Dpoly.eval z = 0 := by rw [hDeq, h0, map_zero, mul_zero]
      exact hD_ne z (sphere_subset_closedBall hz) hD0
  -- Perturb by a tiny Frostman shift `a` avoiding the critical values of `Npoly/Dpoly`.
  let W : Polynomial ℂ :=
    Polynomial.derivative Npoly * Dpoly - Npoly * Polynomial.derivative Dpoly
  have hW_ne : W ≠ 0 := by
    intro hW0
    have hderiv0 : ∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun w ↦ Npoly.eval w / Dpoly.eval w) z = 0 :=
      fun z hz ↦ by
        have hhd : HasDerivAt (fun w ↦ Npoly.eval w / Dpoly.eval w)
            (W.eval z / (Dpoly.eval z) ^ 2) z := by
          have h1 := HasDerivAt.div (Npoly.hasDerivAt z) (Dpoly.hasDerivAt z)
            (hD_ne z (ball_subset_closedBall hz))
          have hW_eq : W.eval z = (Polynomial.derivative Npoly).eval z * Dpoly.eval z -
              Npoly.eval z * (Polynomial.derivative Dpoly).eval z := by
            simp [W]
          rw [hW_eq]
          exact h1
        rw [hhd.deriv, hW0, Polynomial.eval_zero, zero_div]
    have hconst : ∀ z ∈ ball (0 : ℂ) 1,
        Npoly.eval z / Dpoly.eval z = Npoly.eval 0 / Dpoly.eval 0 := fun z hz ↦
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        ((Npoly.differentiable.differentiableOn).div Dpoly.differentiable.differentiableOn
          fun w hw ↦ hD_ne w (ball_subset_closedBall hw)) hderiv0 hz (mem_ball_self zero_lt_one)
    have hcont : ContinuousOn (fun w ↦ Npoly.eval w / Dpoly.eval w) (closedBall (0 : ℂ) 1) :=
      Npoly.continuous.continuousOn.div Dpoly.continuous.continuousOn hD_ne
    have hconst_cl : EqOn (fun w ↦ Npoly.eval w / Dpoly.eval w)
        (fun _ ↦ Npoly.eval 0 / Dpoly.eval 0) (closedBall (0 : ℂ) 1) :=
      (show EqOn (fun w ↦ Npoly.eval w / Dpoly.eval w)
          (fun _ ↦ Npoly.eval 0 / Dpoly.eval 0) (ball (0 : ℂ) 1) from hconst)
        |>.of_subset_closure hcont continuousOn_const
          ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
    have h1 := hND_sph 1 (by simp)
    have h1_eq : Npoly.eval 1 / Dpoly.eval 1 = Npoly.eval 0 / Dpoly.eval 0 :=
      hconst_cl (by simp)
    rw [h1_eq] at h1
    have h0_eval : Npoly.eval 0 / Dpoly.eval 0 = P.eval 0 := by
      dsimp only [Npoly, Dpoly]
      have hm_pos : m ≠ 0 := by omega
      have hmd_pos : m - d ≠ 0 := by omega
      simp [hm_pos, hmd_pos]
    rw [h0_eval] at h1
    linarith [hP_lt1 0 (mem_closedBall_self zero_le_one)]
  let critVals : Finset ℂ := W.roots.toFinset.image (fun z ↦ Npoly.eval z / Dpoly.eval z)
  let η : ℝ := min (1 / 2) (ε / 12)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_inf : (ball (0 : ℂ) η).Infinite := by
    have hinj : Function.Injective (fun n : ℕ ↦ ((η / (n + 2 : ℝ) : ℝ) : ℂ)) :=
      fun a b hab ↦ by
        have h1 : η / (a + 2 : ℝ) = η / (b + 2 : ℝ) := Complex.ofReal_injective hab
        have ha_ne : (a + 2 : ℝ) ≠ 0 := by positivity
        have hb_ne : (b + 2 : ℝ) ≠ 0 := by positivity
        have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
          have := (div_eq_div_iff ha_ne hb_ne).mp h1
          exact mul_left_cancel₀ hη_pos.ne' this.symm
        exact_mod_cast add_right_cancel h3
    exact Set.infinite_of_injective_forall_mem hinj fun n ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨a, ha_ball, ha_not_crit⟩ := (hball_inf.sdiff critVals.finite_toSet).nonempty
  have ha_lt : ‖a‖ < η := mem_ball_zero_iff.mp ha_ball
  have ha_lt1 : ‖a‖ < 1 := ha_lt.trans_le ((min_le_left _ _).trans (by norm_num))
  let Pa : Polynomial ℂ := Npoly - Polynomial.C a * Dpoly
  let Qa : Polynomial ℂ := Dpoly - Polynomial.C (starRingEnd ℂ a) * Npoly
  have hND_diffCl :
      DiffContOnCl ℂ (fun z ↦ Npoly.eval z / Dpoly.eval z) (ball (0 : ℂ) 1) := by
    have hdiff :
        DifferentiableOn ℂ (fun z ↦ Npoly.eval z / Dpoly.eval z) (closedBall (0 : ℂ) 1) :=
      Npoly.differentiable.differentiableOn.div Dpoly.differentiable.differentiableOn hD_ne
    exact ⟨hdiff.mono ball_subset_closedBall, by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact hdiff.continuousOn⟩
  have hND_le1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Npoly.eval z / Dpoly.eval z‖ ≤ 1 :=
    fun z hz ↦
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hND_diffCl
        (fun w hw ↦ by rw [frontier_ball (0 : ℂ) one_ne_zero] at hw; exact (hND_sph w hw).le)
        (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  have hQa_ne : ∀ z ∈ closedBall (0 : ℂ) 1, Qa.eval z ≠ 0 := fun z hz h0 ↦ by
    dsimp only [Qa] at h0
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h0
    have hDnz := hD_ne z hz
    have hdiv : 1 - starRingEnd ℂ a * (Npoly.eval z / Dpoly.eval z) = 0 := by
      have : (Dpoly.eval z - starRingEnd ℂ a * Npoly.eval z) / Dpoly.eval z = 0 := by
        rw [h0, zero_div]
      rw [sub_div, div_self hDnz, mul_div_assoc] at this
      exact this
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (hND_le1 z hz) ha_lt1 hdiv
  have hPaQa_eq : ∀ z ∈ closedBall (0 : ℂ) 1,
      Pa.eval z / Qa.eval z =
        (Npoly.eval z / Dpoly.eval z - a) /
          (1 - starRingEnd ℂ a * (Npoly.eval z / Dpoly.eval z)) := fun z hz ↦ by
    dsimp only [Pa, Qa]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have hDnz := hD_ne z hz
    field_simp [hDnz]
  have hPaQa_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖Pa.eval z / Qa.eval z‖ = 1 := fun z hz ↦ by
    rw [hPaQa_eq z (sphere_subset_closedBall hz)]
    exact norm_blaschkeFactor_eq_one ha_lt1
      (mem_sphere_zero_iff_norm.mpr (hND_sph z hz))
  obtain ⟨u, A_ms, hA_ms, hA_cnt, hB_eq⟩ := exists_blaschkeProduct_eq_of_poly_div_norm_one
    hQa_ne hPaQa_sph
  -- Show `A_ms` has no duplicates because `a` is not a critical value of `Npoly / Dpoly`.
  have hnodup : A_ms.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_cases hz : ‖z‖ < 1
    · rw [hA_cnt z hz]
      by_contra hgt
      push Not at hgt
      have hroot1 : Pa.eval z = 0 := by
        refine Polynomial.isRoot_of_mem_roots ?_
        rw [← Multiset.count_pos, Polynomial.count_roots]
        omega
      have hroot2 : (Polynomial.derivative Pa).eval z = 0 := by
        have hdvd : (Polynomial.X - Polynomial.C z) ^ 2 ∣ Pa :=
          (pow_dvd_pow _ hgt).trans (Polynomial.pow_rootMultiplicity_dvd Pa z)
        obtain ⟨S, hS⟩ := hdvd
        have hderiv : Polynomial.derivative Pa =
            2 * (Polynomial.X - Polynomial.C z) * S +
              (Polynomial.X - Polynomial.C z) ^ 2 * Polynomial.derivative S := by
          rw [hS, Polynomial.derivative_mul, Polynomial.derivative_pow,
            Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
            mul_one]
          simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
          ring
        rw [hderiv]
        simp
      have hDnz := hD_ne z (mem_closedBall_zero_iff.mpr hz.le)
      have hNeq : Npoly.eval z = a * Dpoly.eval z := by
        dsimp only [Pa] at hroot1
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] at hroot1
        exact hroot1
      have hN'eq : (Polynomial.derivative Npoly).eval z =
          a * (Polynomial.derivative Dpoly).eval z := by
        have hdp : Polynomial.derivative Pa =
            Polynomial.derivative Npoly - Polynomial.C a * Polynomial.derivative Dpoly := by
          simp [Pa]
        rw [hdp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] at hroot2
        exact hroot2
      have hWz : W.eval z = 0 := by
        dsimp only [W]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, hNeq, hN'eq]
        ring
      have hz_mem : z ∈ W.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr hWz)
      have ha_eq : Npoly.eval z / Dpoly.eval z = a := by rw [hNeq, mul_div_cancel_right₀ _ hDnz]
      exact ha_not_crit (Finset.mem_image.mpr ⟨z, hz_mem, ha_eq⟩)
    · have hnot : z ∉ A_ms := fun h ↦ hz (hA_ms z h)
      rw [Multiset.count_eq_zero_of_notMem hnot]
      exact zero_le_one
  let A : Finset ℂ := ⟨A_ms, hnodup⟩
  refine ⟨u, A, fun z hz ↦ hA_ms z hz, fun z hz ↦ ?_⟩
  have hz_cl : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall hR1.le hz
  have hz_R : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hB_z : blaschkeProduct u A.val z = Pa.eval z / Qa.eval z := (hB_eq z hz_cl).symm
  rw [hB_z, hPaQa_eq z hz_cl]
  -- Bound `|(w - a)/(1 - conj a * w) - w| ≤ 2|a|/(1 - |a|) < ε/3`
  let w : ℂ := Npoly.eval z / Dpoly.eval z
  have hw_le1 : ‖w‖ ≤ 1 := hND_le1 z hz_cl
  have hshift : ‖(w - a) / (1 - starRingEnd ℂ a * w) - w‖ < ε / 3 := by
    have hden_ne : 1 - starRingEnd ℂ a * w ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw_le1 ha_lt1
    have hden_low : 1 / 2 ≤ ‖1 - starRingEnd ℂ a * w‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * w)
      rw [norm_one, norm_mul, RCLike.norm_conj] at h1
      have ha2 : ‖a‖ ≤ 1 / 2 := ha_lt.le.trans (min_le_left _ _)
      have hmul : ‖a‖ * ‖w‖ ≤ 1 / 2 :=
        (mul_le_mul ha2 hw_le1 (norm_nonneg w) (by norm_num)).trans (by norm_num)
      linarith
    have hnum : (w - a) / (1 - starRingEnd ℂ a * w) - w =
        (starRingEnd ℂ a * w ^ 2 - a) / (1 - starRingEnd ℂ a * w) := by
      rw [div_sub' hden_ne]; congr 1; ring
    rw [hnum, norm_div]
    have hnum_le : ‖starRingEnd ℂ a * w ^ 2 - a‖ ≤ 2 * ‖a‖ := by
      calc ‖starRingEnd ℂ a * w ^ 2 - a‖
          ≤ ‖starRingEnd ℂ a * w ^ 2‖ + ‖a‖ := norm_sub_le _ _
        _ = ‖a‖ * ‖w‖ ^ 2 + ‖a‖ := by rw [norm_mul, RCLike.norm_conj, norm_pow]
        _ ≤ ‖a‖ * 1 + ‖a‖ := by
          linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) (norm_nonneg w) hw_le1)
            (norm_nonneg a)]
        _ = 2 * ‖a‖ := by ring
    have ha_eps : ‖a‖ < ε / 12 := ha_lt.trans_le (min_le_right _ _)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  -- Bound `|w - P(z)| < ε/3`
  have hwP : ‖w - P.eval z‖ < ε / 3 := by
    have hDnz := hD_ne z hz_cl
    have hdiff : w - P.eval z =
        (z ^ m - P.eval z * (z ^ (m - d) * Q.eval z)) / Dpoly.eval z := by
      have hDnz' : 1 + z ^ (m - d) * Q.eval z ≠ 0 := by
        simpa [Dpoly] using hDnz
      dsimp only [w, Npoly, Dpoly]
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]
      field_simp [hDnz']; ring
    rw [hdiff, norm_div]
    have hzm : ‖z ^ m‖ ≤ R ^ k := by
      rw [norm_pow]
      calc ‖z‖ ^ m ≤ R ^ m := pow_le_pow_left₀ (norm_nonneg z) hz_R m
        _ ≤ R ^ k := pow_le_pow_of_le_one hR0 hR1.le (by omega)
    have hzmd : ‖z ^ (m - d)‖ ≤ R ^ k := by
      rw [norm_pow]
      calc ‖z‖ ^ (m - d) ≤ R ^ (m - d) := pow_le_pow_left₀ (norm_nonneg z) hz_R (m - d)
        _ ≤ R ^ k := pow_le_pow_of_le_one hR0 hR1.le (by omega)
    have hnum_le : ‖z ^ m - P.eval z * (z ^ (m - d) * Q.eval z)‖ ≤ 2 * R ^ k := by
      calc ‖z ^ m - P.eval z * (z ^ (m - d) * Q.eval z)‖
          ≤ ‖z ^ m‖ + ‖P.eval z * (z ^ (m - d) * Q.eval z)‖ := norm_sub_le _ _
        _ ≤ R ^ k + M * (R ^ k * M) := by
          rw [norm_mul, norm_mul]
          have h1 := hPM z hz_cl
          have h2 := hQ_bound z hz_cl
          have h3 : ‖z ^ (m - d)‖ * ‖Q.eval z‖ ≤ R ^ k * M :=
            mul_le_mul hzmd h2 (norm_nonneg _) (pow_nonneg hR0 k)
          exact add_le_add hzm (mul_le_mul h1 h3 (by positivity) hM0)
        _ ≤ 2 * R ^ k := by
          have hM2 : M * M ≤ 1 := by nlinarith
          have hmul : M * (R ^ k * M) ≤ R ^ k := by
            calc M * (R ^ k * M) = (M * M) * R ^ k := by ring
              _ ≤ 1 * R ^ k := mul_le_mul_of_nonneg_right hM2 (pow_nonneg hR0 k)
              _ = R ^ k := one_mul _
          linarith
    have hRk : R ^ k < (1 - M) * ε / 12 := hk.trans_le (min_le_right _ _)
    have hD_pos : 0 < ‖Dpoly.eval z‖ := lt_of_lt_of_le (by linarith) (hD_low z hz_cl)
    rw [div_lt_iff₀ hD_pos]
    nlinarith [hD_low z hz_cl]
  have hPf := hP_close z hz
  let z' : ball (0 : ℂ) 1 :=
    ⟨z, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)⟩
  let u_a : ℂ := (w - a) / (1 - starRingEnd ℂ a * w)
  calc ‖u_a - f.val z'‖
      = ‖(u_a - w) + (w - P.eval z) + (P.eval z - f.val z')‖ := by ring_nf
    _ ≤ ‖u_a - w‖ + ‖w - P.eval z‖ + ‖P.eval z - f.val z'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end CaratheodoryApprox

end Complex
