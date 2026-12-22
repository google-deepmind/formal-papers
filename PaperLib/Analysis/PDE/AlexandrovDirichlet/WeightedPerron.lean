/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.Solutions

import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.Convex.Extrema

/-!
# Weighted Perron Existence for Finite Atomic Sources

Let `E` be a nontrivial finite-dimensional real inner product space equipped with its Borel
σ-algebra and Lebesgue measure `volume`, and let `Ω ⊆ E` be a nonempty bounded open convex domain
with strict supporting hyperplanes (`HasStrictSupportingHyperplanes Ω`). Given a locally integrable
slope weight `ϑ : E → ℝ` bounded below a.e. by `c_ϑ > 0`, a continuous boundary datum `φ` on
`frontier Ω`, and a finite atomic Borel measure `ν = ∑ i, ENNReal.ofReal (α i) • δ_{x i}` with
`x i ∈ Ω` and `0 < α i`, this module proves existence of a gradient-weighted Alexandrov Dirichlet
solution via the Perron method:

1. **Lower barrier**: `h + L * ∑ z ∈ S, boundaryCone Ω z` lies in the weighted Perron subsolution
   family `S_ϑ[ν]` for a sufficiently large `L > 0`.
2. **Perron supremum**: stability of `S_ϑ[ν]` under pointwise maxima, countable dense exhaustion,
   Dini's theorem, and weak continuity of `weightedMongeAmpereMeasure` show that the pointwise
   supremum `u = sup S_ϑ[ν]` belongs to `S_ϑ[ν]` and attains `φ` continuously on `frontier Ω`.
3. **Measure identification**: off-atom affine bump modifications show that `μ_u^ϑ (Ω \ S) = 0`,
   and radial subdifferential shrinkage at each atom `z₀ ∈ S` shows that `μ_u^ϑ {z₀} = ν {z₀}`.

## Main declarations

* `TauCeti.exists_isWeightedAlexandrovDirichletSolution_of_atomic`: weighted Perron existence for
  finite atomic sources supported in `Ω`.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Metric Module Bornology
open scoped Topology ENNReal NNReal CompactlySupported InnerProductSpace Pointwise

namespace TauCeti

section DiracHelpers

variable {E : Type*} [MeasurableSpace E]

/-- Evaluation of a finite weighted sum of Dirac measures on a measurable set `A`. -/
private lemma finset_sum_smul_dirac_apply (S : Finset E) (β : E → ℝ)
    {A : Set E} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) A =
      ∑ z ∈ S.filter (· ∈ A), ENNReal.ofReal (β z) := by
  rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_filter_add_sum_filter_not S (· ∈ A)]
  have h0 : ∑ z ∈ S.filter (fun z ↦ z ∉ A), (ENNReal.ofReal (β z) • Measure.dirac z) A = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [_root_.smul_apply, Measure.dirac_apply' _ hA,
        indicator_of_notMem (Finset.mem_filter.1 hz).2, smul_eq_mul, mul_zero]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun z hz ↦ by
    rw [_root_.smul_apply, Measure.dirac_apply' _ hA,
      indicator_of_mem (Finset.mem_filter.1 hz).2, Pi.one_apply, smul_eq_mul, mul_one]

/-- A finite sum of Dirac masses is bounded above by a measure `μ` once each singleton atom is
bounded above by `μ {z}`. -/
private lemma finset_sum_smul_dirac_le_of_atoms [MeasurableSingletonClass E] (S : Finset E)
    (β : E → ℝ) {μ : Measure E} (hAtom : ∀ z ∈ S, ENNReal.ofReal (β z) ≤ μ {z}) :
    (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ μ := by
  classical
  rw [Measure.le_iff]
  intro A hA
  rw [finset_sum_smul_dirac_apply S β hA]
  calc ∑ z ∈ S.filter (· ∈ A), ENNReal.ofReal (β z)
      ≤ ∑ z ∈ S.filter (· ∈ A), μ {z} :=
        Finset.sum_le_sum fun z hz ↦ hAtom z (Finset.mem_filter.1 hz).1
    _ = μ (⋃ z ∈ S.filter (· ∈ A), {z}) := by
        rw [measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ disjoint_singleton.2 hne)
          (fun z _ ↦ measurableSet_singleton z)]
    _ ≤ μ A :=
        measure_mono (iUnion₂_subset fun z hz ↦ singleton_subset_iff.2 (Finset.mem_filter.1 hz).2)

/-- Lower bound on a single atom from a measure inequality against a finite Dirac sum. -/
private lemma ofReal_le_of_finset_sum_smul_dirac_le [MeasurableSingletonClass E] (S : Finset E)
    (β : E → ℝ) {μ : Measure E}
    (hle : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ μ) {z : E} (hz : z ∈ S) :
    ENNReal.ofReal (β z) ≤ μ {z} := by
  have h1 := hle {z}
  rw [FunLike.coe_sum, Finset.sum_apply] at h1
  refine le_trans ?_ h1
  calc ENNReal.ofReal (β z) = (ENNReal.ofReal (β z) • Measure.dirac z) {z} := by simp
    _ ≤ ∑ w ∈ S, (ENNReal.ofReal (β w) • Measure.dirac w) {z} :=
        Finset.single_le_sum (f := fun w ↦ (ENNReal.ofReal (β w) • Measure.dirac w) {z})
          (fun _ _ ↦ zero_le) hz

end DiracHelpers

section RadialShrink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial shrinkage exhaustion of the interior of a convex set `K` containing `p ∈ interior K`:
`⋃ n, (p + (1 - 1/(n+2)) • (K - p)) = interior K`, increasing monotonically in `n`. -/
private lemma iUnion_radial_shrink_eq_interior {K : Set E} (hKc : Convex ℝ K)
    {p : E} (hp : p ∈ interior K) :
    (⋃ n : ℕ, (fun q : E ↦ p + (1 - 1 / ((n : ℝ) + 2)) • (q - p)) '' K) = interior K ∧
      Monotone (fun n : ℕ ↦ (fun q : E ↦ p + (1 - 1 / ((n : ℝ) + 2)) • (q - p)) '' K) := by
  have hpK : p ∈ K := interior_subset hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  have ht_mem : ∀ n : ℕ, 0 < 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor
    · rw [sub_pos, div_lt_one (by linarith)]; linarith
    · linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hsub_int : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ q ∈ K, p + t • (q - p) ∈ interior K := by
    intro t ht0 ht1 q hq
    have hball_sub : ball (p + t • (q - p)) ((1 - t) * ε) ⊆ K := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      set w : E := p + (1 - t)⁻¹ • (z - (p + t • (q - p)))
      have hw : w ∈ ball p ε := by
        rw [mem_ball, dist_eq_norm, show w - p = (1 - t)⁻¹ • (z - (p + t • (q - p))) by simp [w],
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sub_pos.2 ht1)),
          inv_mul_lt_iff₀ (sub_pos.2 ht1)]
        linarith
      have hcomb : z = (1 - t) • w + t • q := by
        have h1t : (1 - t) ≠ 0 := (sub_pos.2 ht1).ne'
        dsimp only [w]
        rw [smul_add, smul_smul, mul_inv_cancel₀ h1t, one_smul]
        module
      rw [hcomb]
      exact hKc (hball hw) hq (sub_nonneg.2 ht1.le) ht0 (by ring)
    exact mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (mul_pos (sub_pos.2 ht1) hε)))
        hball_sub)
  constructor
  · refine Subset.antisymm (iUnion_subset fun n ↦ ?_) fun q hq ↦ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact hsub_int _ (ht_mem n).1.le (ht_mem n).2 q hq
    · rcases eq_or_ne q p with rfl | hqp
      · exact mem_iUnion.2 ⟨0, q, hpK, by simp⟩
      · obtain ⟨η, hη, hqball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hq)
        have hnorm : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
        set x : E := q + ((η / 2) / ‖q - p‖) • (q - p)
        have hxK : x ∈ K := hqball <| by
          rw [mem_ball, dist_eq_norm, show x - q = ((η / 2) / ‖q - p‖) • (q - p) by simp [x],
            norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_mul_cancel₀ _ hnorm.ne']
          linarith
        set t : ℝ := ‖q - p‖ / (‖q - p‖ + η / 2)
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := (div_lt_one (by positivity)).2 (by linarith)
        have hq_eq : q = p + t • (x - p) := by
          have hx_sub : x - p = (1 + (η / 2) / ‖q - p‖) • (q - p) := by
            simp only [x, add_sub_assoc, add_smul, one_smul]; abel
          rw [hx_sub, smul_smul]
          have hmul : t * (1 + (η / 2) / ‖q - p‖) = 1 := by dsimp only [t]; field_simp
          rw [hmul, one_smul, add_sub_cancel]
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - t))
        have htn : t ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have h1t : 0 < 1 - t := sub_pos.2 ht1
          have hn2 : 1 / (1 - t) < (n : ℝ) + 2 := by linarith
          have hinv : 1 / ((n : ℝ) + 2) < 1 - t := by
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ h1t] at hn2
            linarith
          linarith
        set s : ℝ := 1 - 1 / ((n : ℝ) + 2)
        have hs0 : 0 < s := (ht_mem n).1
        set y : E := (1 - t / s) • p + (t / s) • x
        have hyK : y ∈ K := hKc hpK hxK (sub_nonneg.2 ((div_le_one hs0).2 htn)) (by positivity)
          (by ring)
        refine mem_iUnion.2 ⟨n, y, hyK, ?_⟩
        have hy_sub : y - p = (t / s) • (x - p) := by
          simp only [y, sub_smul, one_smul, smul_sub]; abel
        dsimp only
        rw [hy_sub, smul_smul, mul_div_cancel₀ _ hs0.ne', ← hq_eq]
  · intro m n hmn
    rintro _ ⟨q, hq, rfl⟩
    set s₁ : ℝ := 1 - 1 / ((m : ℝ) + 2)
    set s₂ : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hs₁0 : 0 < s₁ := (ht_mem m).1
    have hs₂0 : 0 < s₂ := (ht_mem n).1
    have hs₁₂ : s₁ ≤ s₂ := by dsimp only [s₁, s₂]; gcongr
    set y : E := (1 - s₁ / s₂) • p + (s₁ / s₂) • q
    have hyK : y ∈ K := hKc hpK hq (sub_nonneg.2 ((div_le_one hs₂0).2 hs₁₂)) (by positivity)
      (by ring)
    refine ⟨y, hyK, ?_⟩
    have hy_sub : y - p = (s₁ / s₂) • (q - p) := by
      simp only [y, sub_smul, one_smul, smul_sub]; abel
    dsimp only
    rw [hy_sub, smul_smul, mul_div_cancel₀ _ hs₂0.ne']

end RadialShrink

/-! ### Weighted Perron Construction for Finite Atomic Sources -/

section AtomicWeightedPerron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Explicit lower barrier in the weighted Perron family for a finite atomic source on `S ⊆ Ω`. -/
private lemma exists_atomic_weightedPerron_lowerBarrier
    {ϑ : E → ℝ} {cϑ : ℝ} (hcϑ : 0 < cϑ) (hϑlb : ∀ᵐ p ∂(volume : Measure E), cϑ ≤ ϑ p)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    (S : Finset E) (hSΩ : ∀ z ∈ S, z ∈ Ω) (β : E → ℝ) (hβpos : ∀ z ∈ S, 0 < β z) :
    ∃ vL : E → ℝ, ConvexOn ℝ (closure Ω) vL ∧ ContinuousOn vL (closure Ω) ∧
      EqOn vL φ (frontier Ω) ∧
      (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω vL := by
  classical
  set h : E → ℝ := boundaryConvexEnvelope Ω φ
  have hhconv : ConvexOn ℝ (closure Ω) h := convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ
  have hhcont : ContinuousOn h (closure Ω) :=
    continuousOn_boundaryConvexEnvelope hΩo hΩc hb hne hstrict hφ
  have hhfr : EqOn h φ (frontier Ω) :=
    boundaryConvexEnvelope_eqOn_frontier hΩo hΩc hb hne hstrict hφ
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hCone_pos : ∀ z ∈ S, 0 < (volume : Measure E)
      (subdifferential (innerₗ E)
        (fun y ↦ if y ∈ Ω then (boundaryCone Ω z y : EReal) else ⊤) z) := fun z hz ↦
    volume_subdifferential_ite_boundaryCone_self_pos hΩo hb (hSΩ z hz)
  have hCone_fin : ∀ z ∈ S, (volume : Measure E)
      (subdifferential (innerₗ E)
        (fun y ↦ if y ∈ Ω then (boundaryCone Ω z y : EReal) else ⊤) z) ≠ ⊤ := fun z hz ↦ by
    have hkc : IsCompact (subdifferential (innerₗ E)
        (fun y ↦ if y ∈ Ω then (boundaryCone Ω z y : EReal) else ⊤) z) := by
      rw [← subgradientImage_singleton]
      exact isCompact_subgradientImage
        (convexOn_iff_convex_epigraph_ite.1 ((convexOn_boundaryCone hΩo hΩc (hSΩ z hz)).subset
          (subset_univ Ω) hΩc))
        ite_ne_bot isCompact_singleton
        (by rw [setOf_ite_ne_top, hΩo.interior_eq, singleton_subset_iff]; exact hSΩ z hz)
    exact hkc.measure_lt_top.ne
  let term : E → ℝ := fun z ↦ (β z / (cϑ * ((volume : Measure E)
      (subdifferential (innerₗ E)
        (fun y ↦ if y ∈ Ω then (boundaryCone Ω z y : EReal) else ⊤) z)).toReal)) ^
          ((finrank ℝ E : ℝ)⁻¹)
  have hterm_nn : ∀ z ∈ S, 0 ≤ term z := fun z hz ↦ Real.rpow_nonneg (by
    have hvol := ENNReal.toReal_pos (hCone_pos z hz).ne' (hCone_fin z hz)
    exact div_nonneg (hβpos z hz).le (mul_pos hcϑ hvol).le) _
  let L : ℝ := 1 + ∑ z ∈ S, term z
  have hLpos : 0 < L := by linarith [Finset.sum_nonneg hterm_nn]
  let vL : E → ℝ := fun y ↦ h y + L * ∑ z ∈ S, boundaryCone Ω z y
  have hvL_conv : ConvexOn ℝ (closure Ω) vL := by
    have hsum_conv : ∀ (T : Finset E), (∀ z ∈ T, z ∈ Ω) →
        ConvexOn ℝ (closure Ω) (fun y ↦ ∑ z ∈ T, boundaryCone Ω z y) := fun T hT ↦ by
      induction T using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) hΩc.closure
      | insert a T ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((convexOn_boundaryCone hΩo hΩc (hT a (Finset.mem_insert_self a T))).subset
          (subset_univ _) hΩc.closure).add (ih fun z hz ↦ hT z (Finset.mem_insert_of_mem hz))
    exact hhconv.add (((hsum_conv S hSΩ).smul hLpos.le).congr fun _ _ ↦ rfl)
  have hvL_cont : ContinuousOn vL (closure Ω) :=
    hhcont.add (continuousOn_const.mul (by
      have hsum_cont : ∀ (T : Finset E), (∀ z ∈ T, z ∈ Ω) →
          ContinuousOn (fun y ↦ ∑ z ∈ T, boundaryCone Ω z y) (closure Ω) := fun T hT ↦ by
        induction T using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a T ha ih =>
          simp_rw [Finset.sum_insert ha]
          have ha_c : ContinuousOn (boundaryCone Ω a) (closure Ω) :=
            (continuous_boundaryCone hΩo hΩc (hT a (Finset.mem_insert_self a T))).continuousOn
          exact ha_c.add (ih fun z hz ↦ hT z (Finset.mem_insert_of_mem hz))
      exact hsum_cont S hSΩ))
  have hvL_fr : EqOn vL φ (frontier Ω) := fun y hy ↦ by
    simp only [vL, hhfr hy, Finset.sum_eq_zero fun z hz ↦
      boundaryCone_eq_zero_of_mem_frontier hΩo hΩc (hSΩ z hz) hy, mul_zero, add_zero]
  refine ⟨vL, hvL_conv, hvL_cont, hvL_fr, finset_sum_smul_dirac_le_of_atoms S β fun z hz ↦ ?_⟩
  have hzΩ : z ∈ Ω := hSΩ z hz
  rw [weightedMongeAmpereMeasure_apply hΩo (hvL_conv.subset subset_closure hΩc)
    (measurableSet_singleton z), inter_eq_left.2 (singleton_subset_iff.2 hzΩ), biUnion_singleton]
  obtain ⟨ph, hph⟩ := (hhconv.subset subset_closure hΩc).exists_forall_add_inner_le hΩo hzΩ
  have hex_c : ∀ w ∈ S, ∃ pw : E, ∀ y ∈ Ω,
      boundaryCone Ω w z + ⟪y - z, pw⟫_ℝ ≤ boundaryCone Ω w y := fun w hw ↦
    ((convexOn_boundaryCone hΩo hΩc (hSΩ w hw)).subset
      (subset_univ Ω) hΩc).exists_forall_add_inner_le hΩo hzΩ
  choose pc hpc using hex_c
  let pc' : E → E := fun w ↦ if hw : w ∈ S then pc w hw else 0
  let a₀ : E := ph + L • ∑ w ∈ S.erase z, pc' w
  set D_z : Set E := subdifferential (innerₗ E)
    (fun y ↦ if y ∈ Ω then (boundaryCone Ω z y : EReal) else ⊤) z
  have hsub : (fun q ↦ a₀ + L • q) '' D_z ⊆ {p | ∀ y ∈ Ω, vL z + ⟪y - z, p⟫_ℝ ≤ vL y} := by
    rintro _ ⟨q, hq, rfl⟩ y hy
    have hq' : ∀ y' ∈ Ω, boundaryCone Ω z z + ⟪y' - z, q⟫_ℝ ≤ boundaryCone Ω z y' := by
      simpa only [innerₗ_apply_apply] using (mem_subdifferential_ite_iff (innerₗ E) hzΩ).1 hq
    have hsum_split (y' : E) : ∑ w ∈ S, boundaryCone Ω w y' =
        boundaryCone Ω z y' + ∑ w ∈ S.erase z, boundaryCone Ω w y' :=
      (Finset.add_sum_erase S (fun w ↦ boundaryCone Ω w y') hz).symm
    have hsum_ineq : ∑ w ∈ S.erase z, boundaryCone Ω w z +
        ⟪y - z, ∑ w ∈ S.erase z, pc' w⟫_ℝ ≤ ∑ w ∈ S.erase z, boundaryCone Ω w y := by
      rw [inner_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hwS : w ∈ S := Finset.mem_of_mem_erase hw
      simp only [pc', hwS, dite_true]
      exact hpc w hwS y hy
    have hinner : ⟪y - z, a₀ + L • q⟫_ℝ =
        ⟪y - z, ph⟫_ℝ + L * ⟪y - z, ∑ w ∈ S.erase z, pc' w⟫_ℝ + L * ⟪y - z, q⟫_ℝ := by
      simp only [a₀, inner_add_right, real_inner_smul_right]
    dsimp only [vL]
    rw [hsum_split z, hsum_split y, hinner]
    nlinarith [hph y hy, hq' y hy, hLpos]
  have hlower : ENNReal.ofReal cϑ * (volume : Measure E) ((fun q ↦ a₀ + L • q) '' D_z) ≤
      μϑ {p | ∀ y ∈ Ω, vL z + ⟪y - z, p⟫_ℝ ≤ vL y} := by
    have hmono : ENNReal.ofReal cϑ • (volume : Measure E) ≤ μϑ := by
      rw [← withDensity_const]
      exact withDensity_mono (hϑlb.mono fun p hp ↦
        (ENNReal.ofReal_le_ofReal_iff (hcϑ.le.trans hp)).2 hp)
    calc ENNReal.ofReal cϑ * volume ((fun q ↦ a₀ + L • q) '' D_z)
        = (ENNReal.ofReal cϑ • volume) ((fun q ↦ a₀ + L • q) '' D_z) := by
          rw [_root_.smul_apply, smul_eq_mul]
      _ ≤ μϑ ((fun q ↦ a₀ + L • q) '' D_z) := hmono _
      _ ≤ μϑ {p | ∀ y ∈ Ω, vL z + ⟪y - z, p⟫_ℝ ≤ vL y} := measure_mono hsub
  have hvol_scale : (volume : Measure E) ((fun q ↦ a₀ + L • q) '' D_z) =
      ENNReal.ofReal (L ^ finrank ℝ E) * volume D_z := by
    have himg : (fun q ↦ a₀ + L • q) '' D_z = a₀ +ᵥ (L • D_z) := by
      ext p; simp [Set.mem_vadd_set, Set.mem_smul_set]
    rw [himg, measure_vadd, addHaar_smul, abs_of_pos (pow_pos hLpos _)]
  refine le_trans ?_ hlower
  rw [hvol_scale, ← mul_assoc, ← ENNReal.ofReal_mul hcϑ.le,
    ← ENNReal.ofReal_toReal (hCone_fin z hz),
    ← ENNReal.ofReal_mul (mul_nonneg hcϑ.le (pow_nonneg hLpos.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hvol_pos : 0 < (volume D_z).toReal :=
    ENNReal.toReal_pos (hCone_pos z hz).ne' (hCone_fin z hz)
  have hterm_le : term z ≤ L := by linarith [Finset.single_le_sum hterm_nn hz]
  have hpow : β z / (cϑ * (volume D_z).toReal) ≤ L ^ finrank ℝ E := by
    have hq_nn : 0 ≤ β z / (cϑ * (volume D_z).toReal) :=
      div_nonneg (hβpos z hz).le (mul_pos hcϑ hvol_pos).le
    have hfn : (finrank ℝ E : ℕ) ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
    calc β z / (cϑ * (volume D_z).toReal)
        = (term z) ^ finrank ℝ E := (Real.rpow_inv_natCast_pow hq_nn hfn).symm
      _ ≤ L ^ finrank ℝ E := pow_le_pow_left₀ (hterm_nn z hz) hterm_le _
  have := (div_le_iff₀ (mul_pos hcϑ hvol_pos)).1 hpow
  linarith

/-- Given a lower barrier `vL` in the weighted Perron family for a source `ν`, the pointwise
supremum `u` belongs to the Perron family and agrees with `φ` on `frontier Ω`. -/
private lemma weightedPerron_sup_mem
    {ϑ : E → ℝ} (hϑloc : LocallyIntegrable ϑ volume)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {ν : Measure E} (hνK : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤) (hνc : ν Ωᶜ = 0)
    {vL : E → ℝ} (hvL_conv : ConvexOn ℝ (closure Ω) vL) (hvL_cont : ContinuousOn vL (closure Ω))
    (hvL_fr : EqOn vL φ (frontier Ω)) (hvL_MA : ν ≤ weightedMongeAmpereMeasure ϑ Ω vL) :
    let Perron : Set (E → ℝ) :=
      {v | ConvexOn ℝ (closure Ω) v ∧ ContinuousOn v (closure Ω) ∧
        (∀ z ∈ frontier Ω, v z ≤ φ z) ∧ ν ≤ weightedMongeAmpereMeasure ϑ Ω v}
    let u : E → ℝ := fun y ↦ sSup ((fun v : E → ℝ ↦ v y) '' Perron)
    u ∈ Perron ∧ EqOn u φ (frontier Ω) ∧ ∀ v ∈ Perron, ∀ y ∈ closure Ω, v y ≤ u y := by
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hμϑ_ac : μϑ ≪ (volume : Measure E) := withDensity_absolutelyContinuous volume _
  have : IsLocallyFiniteMeasure μϑ := isLocallyFiniteMeasure_withDensity_ofReal hϑloc
  set h : E → ℝ := boundaryConvexEnvelope Ω φ
  have hhcont : ContinuousOn h (closure Ω) :=
    continuousOn_boundaryConvexEnvelope hΩo hΩc hb hne hstrict hφ
  have hhfr : EqOn h φ (frontier Ω) :=
    boundaryConvexEnvelope_eqOn_frontier hΩo hΩc hb hne hstrict hφ
  set Perron : Set (E → ℝ) :=
    {v | ConvexOn ℝ (closure Ω) v ∧ ContinuousOn v (closure Ω) ∧
      (∀ z ∈ frontier Ω, v z ≤ φ z) ∧ ν ≤ weightedMongeAmpereMeasure ϑ Ω v}
  have hvL_mem : vL ∈ Perron := ⟨hvL_conv, hvL_cont, fun z hz ↦ (hvL_fr hz).le, hvL_MA⟩
  have hPerron_sup : ∀ {v₁ v₂}, v₁ ∈ Perron → v₂ ∈ Perron → (fun y ↦ max (v₁ y) (v₂ y)) ∈ Perron :=
    fun hv₁ hv₂ ↦ ⟨hv₁.1.sup hv₂.1, hv₁.2.1.sup hv₂.2.1,
      fun z hz ↦ max_le (hv₁.2.2.1 z hz) (hv₂.2.2.1 z hz),
      le_mongeAmpereMeasure_ite_sup hμϑ_ac hΩo (hv₁.1.subset subset_closure hΩc)
        (hv₂.1.subset subset_closure hΩc) hv₁.2.2.2 hv₂.2.2.2⟩
  set u : E → ℝ := fun y ↦ sSup ((fun v : E → ℝ ↦ v y) '' Perron)
  have hPerron_le_h : ∀ v ∈ Perron, ∀ y ∈ closure Ω, v y ≤ h y := fun v hv y hy ↦
    le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hv.1 hv.2.1 hv.2.2.1 hy
  have hbdd : ∀ y ∈ closure Ω, BddAbove ((fun v : E → ℝ ↦ v y) '' Perron) := fun y hy ↦
    ⟨h y, by rintro _ ⟨v, hv, rfl⟩; exact hPerron_le_h v hv y hy⟩
  have hle_u : ∀ v ∈ Perron, ∀ y ∈ closure Ω, v y ≤ u y := fun v hv y hy ↦
    le_csSup (hbdd y hy) ⟨v, hv, rfl⟩
  have hu_le_h : ∀ y ∈ closure Ω, u y ≤ h y := fun y hy ↦
    csSup_le ⟨vL y, vL, hvL_mem, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hPerron_le_h v hv y hy)
  have hvL_le_u : ∀ y ∈ closure Ω, vL y ≤ u y := fun y hy ↦ hle_u vL hvL_mem y hy
  have hu_conv : ConvexOn ℝ (closure Ω) u := by
    refine ⟨hΩc.closure, fun y₁ hy₁ y₂ hy₂ a b ha hb' hab ↦ ?_⟩
    refine csSup_le ⟨vL _, vL, hvL_mem, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    calc v (a • y₁ + b • y₂) ≤ a • v y₁ + b • v y₂ := hv.1.2 hy₁ hy₂ ha hb' hab
      _ ≤ a • u y₁ + b • u y₂ :=
          add_le_add (smul_le_smul_of_nonneg_left (hle_u v hv y₁ hy₁) ha)
            (smul_le_smul_of_nonneg_left (hle_u v hv y₂ hy₂) hb')
  have hu_fr : EqOn u φ (frontier Ω) := fun y hy ↦
    le_antisymm ((hu_le_h y (frontier_subset_closure hy)).trans_eq (hhfr hy))
      ((hvL_fr hy).ge.trans (hvL_le_u y (frontier_subset_closure hy)))
  have hu_cont : ContinuousOn u (closure Ω) := by
    have hu_int : ContinuousOn u Ω := (hu_conv.subset subset_closure hΩc).continuousOn hΩo
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · exact (hu_int.continuousAt (hΩo.mem_nhds hyΩ)).continuousWithinAt
    · have hyfr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
      have hvL_t : Tendsto vL (𝓝[closure Ω] y) (𝓝 (u y)) := by
        rw [hu_fr hyfr, ← hvL_fr hyfr]; exact hvL_cont y hy
      have hh_t : Tendsto h (𝓝[closure Ω] y) (𝓝 (u y)) := by
        rw [hu_fr hyfr, ← hhfr hyfr]; exact hhcont y hy
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hvL_t hh_t
        (eventually_nhdsWithin_of_forall fun z hz ↦ hvL_le_u z hz)
        (eventually_nhdsWithin_of_forall fun z hz ↦ hu_le_h z hz)
  refine ⟨⟨hu_conv, hu_cont, fun z hz ↦ (hu_fr hz).le, ?_⟩, hu_fr, hle_u⟩
  have : Nonempty (closure Ω) := ⟨⟨hne.some, subset_closure hne.some_mem⟩⟩
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq (closure Ω)
  have hex_seq : ∀ m k : ℕ, ∃ v ∈ Perron, u (d m : E) - 1 / ((k : ℝ) + 1) < v (d m : E) := by
    intro m k
    have hlt : u (d m : E) - 1 / ((k : ℝ) + 1) < sSup ((fun v : E → ℝ ↦ v (d m : E)) '' Perron) :=
      sub_lt_self _ Nat.one_div_pos_of_nat
    have hne_img : ((fun v : E → ℝ ↦ v (d m : E)) '' Perron).Nonempty := ⟨vL _, vL, hvL_mem, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_img hlt
    exact ⟨v, hv, hgt⟩
  choose seq hseq_mem hseq_gt using hex_seq
  let g : ℕ → E → ℝ := fun n ↦ seq (Nat.unpair n).1 (Nat.unpair n).2
  let w : ℕ → E → ℝ := Nat.rec (g 0) fun n prev y ↦ max (prev y) (g (n + 1) y)
  have hw_mem : ∀ n, w n ∈ Perron := fun n ↦ by
    induction n with
    | zero => exact hseq_mem _ _
    | succ n ih => exact hPerron_sup ih (hseq_mem _ _)
  have hw_mono : ∀ y, Monotone (fun n ↦ w n y) := fun y ↦
    monotone_nat_of_le_succ fun n ↦ le_max_left (w n y) (g (n + 1) y)
  have hg_le_w : ∀ n y, g n y ≤ w n y := fun n y ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right (w n y) (g (n + 1) y)
  have hw_tendsto_dense : ∀ m : ℕ, Tendsto (fun n ↦ w n (d m : E)) atTop (𝓝 (u (d m : E))) := by
    intro m
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨Nat.pair m k, fun n hn ↦ ?_⟩
    have h1 : u (d m : E) - 1 / ((k : ℝ) + 1) < g (Nat.pair m k) (d m : E) := by
      simpa only [g, Nat.unpair_pair] using hseq_gt m k
    have h2 : g (Nat.pair m k) (d m : E) ≤ w n (d m : E) := (hg_le_w _ _).trans (hw_mono _ hn)
    have h3 : w n (d m : E) ≤ u (d m : E) := hle_u (w n) (hw_mem n) _ (d m).property
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 h3)]
    linarith
  have hw_tendsto : ∀ y ∈ Ω, Tendsto (fun n ↦ w n y) atTop (𝓝 (u y)) := by
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo y hy
    obtain ⟨M₁, hM₁⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hhcont
    obtain ⟨M₀, hM₀⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hw_mem 0).2.1
    set M : ℝ := max M₀ M₁
    have hw_bdd : ∀ n, ∀ z ∈ ball y r, |w n z| ≤ M := fun n z hz ↦ by
      have hzcl : z ∈ closure Ω := subset_closure (hball hz)
      have h0 : -M₀ ≤ w 0 z := (abs_le.1 (by simpa only [Real.norm_eq_abs] using hM₀ z hzcl)).1
      have h1 : h z ≤ M₁ := (abs_le.1 (by simpa only [Real.norm_eq_abs] using hM₁ z hzcl)).2
      exact abs_le.2 ⟨by linarith [le_max_left M₀ M₁, hw_mono z (Nat.zero_le n)],
        by linarith [le_max_right M₀ M₁, hle_u (w n) (hw_mem n) z hzcl, hu_le_h z hzcl]⟩
    have hr2 : 0 < r / 2 := half_pos hr
    set Ly : ℝ≥0 := (2 * M / (r / 2)).toNNReal
    have hLip_w : ∀ n, LipschitzOnWith Ly (w n) (ball y (r / 2)) := fun n ↦ by
      have hL := ((hw_mem n).1.subset (hball.trans subset_closure)
        (convex_ball y r)).lipschitzOnWith_of_abs_le hr2 (hw_bdd n)
      rwa [show r - r / 2 = r / 2 by ring] at hL
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hu_osc⟩ := Metric.continuousWithinAt_iff.1 (hu_cont y (subset_closure hy))
      (ε / 3) (by positivity)
    set δ : ℝ := min (min δ₁ (r / 2)) (ε / (3 * ((Ly : ℝ) + 1)))
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hr2) (by positivity)
    obtain ⟨m, hm⟩ := (Metric.denseRange_iff.1 hd_dense) ⟨y, subset_closure hy⟩ δ hδ
    have hdm_dist : dist (d m : E) y < δ := by rwa [Subtype.dist_eq, dist_comm] at hm
    have hdm_ball : (d m : E) ∈ ball y (r / 2) :=
      mem_ball.2 (hdm_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hw_tendsto_dense m) (ε / 3) (by positivity)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have h1 : dist (w n y) (w n (d m : E)) < ε / 3 := by
      have hL := (hLip_w n).dist_le_mul y (mem_ball_self hr2) (d m : E) hdm_ball
      have hd_lt : dist (d m : E) y < ε / (3 * ((Ly : ℝ) + 1)) :=
        hdm_dist.trans_le (min_le_right _ _)
      have hpos : (0 : ℝ) < (Ly : ℝ) + 1 := by positivity
      calc dist (w n y) (w n (d m : E)) ≤ (Ly : ℝ) * dist y (d m : E) := by simpa using hL
        _ = (Ly : ℝ) * dist (d m : E) y := by rw [dist_comm]
        _ ≤ ((Ly : ℝ) + 1) * dist (d m : E) y :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
        _ < ((Ly : ℝ) + 1) * (ε / (3 * ((Ly : ℝ) + 1))) := mul_lt_mul_of_pos_left hd_lt hpos
        _ = ε / 3 := by field_simp
    have h2 : dist (w n (d m : E)) (u (d m : E)) < ε / 3 := hN₀ n hn
    have h3 : dist (u (d m : E)) (u y) < ε / 3 :=
      hu_osc (d m).property (hdm_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    linarith [dist_triangle (w n y) (w n (d m : E)) (u y),
      dist_triangle (w n (d m : E)) (u (d m : E)) (u y)]
  have hw_loc : TendstoLocallyUniformlyOn w u atTop Ω :=
    Monotone.tendstoLocallyUniformlyOn_of_forall_tendsto
      (fun n ↦ (hw_mem n).2.1.mono subset_closure) (fun y _ ↦ hw_mono y)
      (hu_cont.mono subset_closure) hw_tendsto
  have hfin_u : ∀ K, IsCompact K → K ⊆ Ω → weightedMongeAmpereMeasure ϑ Ω u K < ⊤ :=
    fun K hKc hKΩ ↦ mongeAmpereMeasure_lt_top μϑ
      (convexOn_iff_convex_epigraph_ite.1 (hu_conv.subset subset_closure hΩc)) ite_ne_bot hμϑ_ac
      hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq])
  refine measure_le_of_forall_integral_nonneg_le_on hΩo hνK hfin_u hνc fun ψ hψ0 hψΩ ↦ ?_
  have hlim_int := tendsto_integral_weightedMongeAmpereMeasure_of_tendstoLocallyUniformlyOn hϑloc
    hΩo (fun n ↦ (hw_mem n).1.subset subset_closure hΩc) hw_loc ψ hψΩ
  refine ge_of_tendsto hlim_int (Eventually.of_forall fun n ↦ ?_)
  have hfin_wn : ∀ K, IsCompact K → K ⊆ Ω → weightedMongeAmpereMeasure ϑ Ω (w n) K < ⊤ :=
    fun K hKc hKΩ ↦ mongeAmpereMeasure_lt_top μϑ
      (convexOn_iff_convex_epigraph_ite.1 ((hw_mem n).1.subset subset_closure hΩc)) ite_ne_bot
      hμϑ_ac hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq])
  have hint_wn : Integrable ψ (weightedMongeAmpereMeasure ϑ Ω (w n)) :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).mp <|
      ψ.continuous.continuousOn.integrableOn_of_subset_isCompact ψ.hasCompactSupport
        (isClosed_tsupport ψ).measurableSet Subset.rfl (hfin_wn _ ψ.hasCompactSupport hψΩ).ne
  exact integral_mono_measure (hw_mem n).2.2.2 (Eventually.of_forall hψ0) hint_wn

/-- Off-atom bump modification: for a maximal weighted Perron subsolution `u`, the weighted
Monge–Ampère measure vanishes on `Ω \ S`. -/
private lemma weightedMongeAmpereMeasure_off_atoms_eq_zero
    {ϑ : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) (hne : Ω.Nonempty) {φ u : E → ℝ}
    (S : Finset E) (hSΩ : ∀ z ∈ S, z ∈ Ω) (β : E → ℝ)
    (hu_conv : ConvexOn ℝ (closure Ω) u) (hu_cont : ContinuousOn u (closure Ω))
    (hu_fr : EqOn u φ (frontier Ω))
    (hu_MA : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω u)
    (hu_max : ∀ v : E → ℝ, ConvexOn ℝ (closure Ω) v → ContinuousOn v (closure Ω) →
      (∀ z ∈ frontier Ω, v z ≤ φ z) →
      (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω v →
      ∀ y ∈ closure Ω, v y ≤ u y) :
    weightedMongeAmpereMeasure ϑ Ω u (Ω \ (S : Set E)) = 0 := by
  classical
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hμϑ_ac : μϑ ≪ (volume : Measure E) := withDensity_absolutelyContinuous volume _
  by_contra hne0
  have hSm : MeasurableSet (Ω \ (S : Set E)) :=
    hΩo.measurableSet.diff S.finite_toSet.measurableSet
  rw [weightedMongeAmpereMeasure_apply hΩo (hu_conv.subset subset_closure hΩc) hSm,
    inter_eq_left.2 sdiff_subset] at hne0
  let uBar : E → EReal := fun y ↦ if y ∈ closure Ω then (u y : EReal) else ⊤
  let Z : Set E := {p | ∃ x₁ x₂, x₁ ≠ x₂ ∧
    p ∈ subdifferential (innerₗ E) uBar x₁ ∧ p ∈ subdifferential (innerₗ E) uBar x₂}
  have hZ0 : μϑ Z = 0 := hμϑ_ac (measure_setOf_exists_ne_mem_subdifferential_eq_zero volume uBar)
  have hnot_sub : ¬ (⋃ y ∈ Ω \ (S : Set E), {p : E | ∀ y' ∈ Ω, u y + ⟪y' - y, p⟫_ℝ ≤ u y'}) ⊆ Z :=
    fun hsub ↦ hne0 (measure_mono_null hsub hZ0)
  obtain ⟨p, hpU, hpZ⟩ := not_subset.mp hnot_sub
  obtain ⟨x₀, hx₀, hp⟩ := mem_iUnion₂.1 hpU
  have hp_cl : ∀ y ∈ closure Ω, u x₀ + ⟪y - x₀, p⟫_ℝ ≤ u y := fun y hy ↦
    le_on_closure hp (by fun_prop) hu_cont hy
  have hp_uBar : p ∈ subdifferential (innerₗ E) uBar x₀ :=
    (mem_subdifferential_ite_iff (innerₗ E) (subset_closure hx₀.1)).2 fun y hy ↦ by
      simpa only [innerₗ_apply_apply] using hp_cl y hy
  let F : Set E := (S : Set E) ∪ frontier Ω
  have hFc : IsCompact F := S.finite_toSet.isCompact.union
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hFcl : F ⊆ closure Ω :=
    union_subset (fun z hz ↦ subset_closure (hSΩ z hz)) frontier_subset_closure
  have hFne : F.Nonempty :=
    (nonempty_frontier_iff.2 ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩).mono
      subset_union_right
  have hstrict_F : ∀ y ∈ F, 0 < u y - (u x₀ + ⟪y - x₀, p⟫_ℝ) := fun y hy ↦ by
    refine (sub_nonneg.2 (hp_cl y (hFcl hy))).lt_of_ne' fun heq0 ↦ hpZ ?_
    have hne_yx : x₀ ≠ y := by
      rintro rfl
      rcases hy with hyS | hyfr
      · exact hx₀.2 hyS
      · exact (hΩo.frontier_eq ▸ hyfr).2 hx₀.1
    refine ⟨x₀, y, hne_yx, hp_uBar,
      (mem_subdifferential_ite_iff (innerₗ E) (hFcl hy)).2 fun z hz ↦ ?_⟩
    simp only [innerₗ_apply_apply]
    have hlin : ⟪z - x₀, p⟫_ℝ = ⟪y - x₀, p⟫_ℝ + ⟪z - y, p⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    linarith [hp_cl z hz]
  have hgap_cont : ContinuousOn (fun y : E ↦ u y - (u x₀ + ⟪y - x₀, p⟫_ℝ)) F :=
    (hu_cont.mono hFcl).sub (by fun_prop)
  obtain ⟨y₀, hy₀, hmin⟩ := hFc.exists_isMinOn hFne hgap_cont
  set ε : ℝ := (u y₀ - (u x₀ + ⟪y₀ - x₀, p⟫_ℝ)) / 2
  have hε : 0 < ε := half_pos (hstrict_F y₀ hy₀)
  let ℓ : E → ℝ := fun y ↦ u x₀ + ⟪y - x₀, p⟫_ℝ + ε
  let u' : E → ℝ := fun y ↦ max (u y) (ℓ y)
  have hℓ_conv : ConvexOn ℝ (closure Ω) ℓ :=
    (((innerSL ℝ p).toLinearMap.convexOn hΩc.closure).add_const (u x₀ - ⟪p, x₀⟫_ℝ + ε)).congr
      fun y _ ↦ by
        simp only [ℓ, Pi.add_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_sub_left]
        rw [real_inner_comm p y, real_inner_comm p x₀]; ring
  have hu'_conv : ConvexOn ℝ (closure Ω) u' := hu_conv.sup hℓ_conv
  have hu'_eq_F : ∀ y ∈ F, ℓ y < u y := fun y hy ↦ by
    have hm := isMinOn_iff.1 hmin y hy
    dsimp only [ℓ, ε]; linarith [hstrict_F y₀ hy₀]
  have hu'_MA : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤
      weightedMongeAmpereMeasure ϑ Ω u' := by
    refine finset_sum_smul_dirac_le_of_atoms S β fun z hz ↦ ?_
    refine (ofReal_le_of_finset_sum_smul_dirac_le S β hu_MA hz).trans ?_
    rw [weightedMongeAmpereMeasure_apply hΩo (hu_conv.subset subset_closure hΩc)
      (measurableSet_singleton z),
      weightedMongeAmpereMeasure_apply hΩo (hu'_conv.subset subset_closure hΩc)
      (measurableSet_singleton z),
      inter_eq_left.2 (singleton_subset_iff.2 (hSΩ z hz)), biUnion_singleton, biUnion_singleton]
    refine measure_mono fun q hq y' hy' ↦ ?_
    rw [show u' z = u z from max_eq_left (hu'_eq_F z (Or.inl hz)).le]
    exact (hq y' hy').trans (le_max_left _ _)
  have hcontra : u' x₀ ≤ u x₀ := hu_max u' hu'_conv (hu_cont.sup (by fun_prop))
    (fun y hy ↦ by
      rw [show u' y = u y from max_eq_left (hu'_eq_F y (Or.inr hy)).le]
      exact (hu_fr hy).le)
    hu'_MA x₀ (subset_closure hx₀.1)
  have hgt : u x₀ + ε ≤ u' x₀ := by
    rw [show u x₀ + ε = ℓ x₀ by simp [ℓ]]; exact le_max_right _ _
  linarith

/-- Radial subdifferential shrinkage at an atom `z₀ ∈ S`: for a maximal weighted Perron subsolution
`u`, the weighted Monge–Ampère mass at `z₀` equals `ENNReal.ofReal (β z₀)`. -/
private lemma weightedMongeAmpereMeasure_atom_eq
    {ϑ : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : IsBounded Ω) (hne : Ω.Nonempty) {φ u : E → ℝ}
    (S : Finset E) (hSΩ : ∀ z ∈ S, z ∈ Ω) (β : E → ℝ) (hβpos : ∀ z ∈ S, 0 < β z)
    (hu_conv : ConvexOn ℝ (closure Ω) u) (hu_cont : ContinuousOn u (closure Ω))
    (hu_fr : EqOn u φ (frontier Ω))
    (hu_MA : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω u)
    (hu_max : ∀ v : E → ℝ, ConvexOn ℝ (closure Ω) v → ContinuousOn v (closure Ω) →
      (∀ z ∈ frontier Ω, v z ≤ φ z) →
      (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω v →
      ∀ y ∈ closure Ω, v y ≤ u y)
    {z₀ : E} (hz₀ : z₀ ∈ S) :
    weightedMongeAmpereMeasure ϑ Ω u {z₀} = ENNReal.ofReal (β z₀) := by
  classical
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hμϑ_ac : μϑ ≪ (volume : Measure E) := withDensity_absolutelyContinuous volume _
  refine le_antisymm ?_ (ofReal_le_of_finset_sum_smul_dirac_le S β hu_MA hz₀)
  by_contra hnotle
  have hstrict_gt : ENNReal.ofReal (β z₀) < weightedMongeAmpereMeasure ϑ Ω u {z₀} :=
    lt_of_not_ge hnotle
  have hz₀Ω : z₀ ∈ Ω := hSΩ z₀ hz₀
  set K : Set E := subdifferential (innerₗ E) (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) z₀
  have hK_eq : {q : E | ∀ y' ∈ Ω, u z₀ + ⟪y' - z₀, q⟫_ℝ ≤ u y'} = K := by
    ext q; simp only [K, mem_subdifferential_ite_iff (innerₗ E) hz₀Ω, innerₗ_apply_apply,
      mem_ofPred_eq]
  have hμu_z₀ : weightedMongeAmpereMeasure ϑ Ω u {z₀} = μϑ K := by
    rw [weightedMongeAmpereMeasure_apply hΩo (hu_conv.subset subset_closure hΩc)
      (measurableSet_singleton z₀),
      inter_eq_left.2 (singleton_subset_iff.2 hz₀Ω), biUnion_singleton, hK_eq]
  have hKc : Convex ℝ K := convex_subdifferential (innerₗ E) _ z₀
  have hμϑK_pos : 0 < μϑ K := by
    rw [← hμu_z₀]; exact (ENNReal.ofReal_pos.2 (hβpos z₀ hz₀)).trans hstrict_gt
  have hvolK_pos : 0 < (volume : Measure E) K := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    exact hμϑK_pos.ne' (hμϑ_ac h0)
  obtain ⟨p, hp⟩ : (interior K).Nonempty := hKc.addHaar_pos_iff_interior_nonempty.1 hvolK_pos
  obtain ⟨r, hr, hballK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  let ℓ : E → ℝ := fun y ↦ u z₀ + ⟪y - z₀, p⟫_ℝ
  let U : E → ℝ := fun y ↦ u y - ℓ y
  have hℓ_conc : ConcaveOn ℝ (closure Ω) ℓ :=
    (((innerSL ℝ p).toLinearMap.concaveOn hΩc.closure).add_const (u z₀ - ⟪p, z₀⟫_ℝ)).congr
      fun y _ ↦ by
        simp only [ℓ, Pi.add_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_sub_left]
        rw [real_inner_comm p y, real_inner_comm p z₀]; ring
  have hU_conv : ConvexOn ℝ (closure Ω) U := hu_conv.sub hℓ_conc
  have hU_cont : ContinuousOn U (closure Ω) := hu_cont.sub (by fun_prop)
  have hU_z₀ : U z₀ = 0 := by simp [U, ℓ]
  have hU_pos : ∀ z ∈ closure Ω, z ≠ z₀ → 0 < U z := fun z hz hne_z ↦ by
    have hnorm : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne_z)
    set q : E := p + ((r / 2) / ‖z - z₀‖) • (z - z₀)
    have hqK : q ∈ K := hballK <| by
      rw [mem_ball, dist_eq_norm, show q - p = ((r / 2) / ‖z - z₀‖) • (z - z₀) by simp [q],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hnorm.ne']
      exact half_lt_self hr
    have hq_cl : ∀ y ∈ closure Ω, u z₀ + ⟪y - z₀, q⟫_ℝ ≤ u y :=
      fun y hy ↦ le_on_closure (fun y' hy' ↦ by
        simpa only [innerₗ_apply_apply] using
          (mem_subdifferential_ite_iff (innerₗ E) hz₀Ω).1 hqK y' hy')
        (by fun_prop) hu_cont hy
    have hqz := hq_cl z hz
    have hinner : ⟪z - z₀, q⟫_ℝ = ⟪z - z₀, p⟫_ℝ + (r / 2) * ‖z - z₀‖ := by
      simp only [q, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    dsimp only [U, ℓ]
    nlinarith [mul_pos (half_pos hr) hnorm]
  let F₀ : Set E := ((S.erase z₀ : Finset E) : Set E) ∪ frontier Ω
  have hF₀c : IsCompact F₀ := (S.erase z₀).finite_toSet.isCompact.union
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hF₀cl : F₀ ⊆ closure Ω :=
    union_subset (fun z hz ↦ subset_closure (hSΩ z (Finset.mem_of_mem_erase hz)))
      frontier_subset_closure
  have hF₀ne : F₀.Nonempty :=
    (nonempty_frontier_iff.2 ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩).mono
      subset_union_right
  obtain ⟨y₁, hy₁, hminU⟩ := hF₀c.exists_isMinOn hF₀ne (hU_cont.mono hF₀cl)
  have hy₁ne : y₁ ≠ z₀ := by
    rintro rfl
    rcases hy₁ with hyS | hyfr
    · exact (Finset.mem_erase.1 hyS).1 rfl
    · exact (hΩo.frontier_eq ▸ hyfr).2 hz₀Ω
  set a : ℝ := U y₁ / 2
  have ha_pos : 0 < a := half_pos (hU_pos y₁ (hF₀cl hy₁) hy₁ne)
  have ha_lt_F₀ : ∀ z ∈ F₀, a < U z := fun z hz ↦ by
    have hm := isMinOn_iff.1 hminU z hz
    dsimp only [a]; linarith [hU_pos y₁ (hF₀cl hy₁) hy₁ne]
  set Kn : ℕ → Set E := fun n ↦ (fun q : E ↦ p + (1 - 1 / ((n : ℝ) + 2)) • (q - p)) '' K
  obtain ⟨hKn_union, hKn_mono⟩ := iUnion_radial_shrink_eq_interior hKc hp
  have hμϑ_int : μϑ (interior K) = μϑ K := by
    have hfr0 : μϑ (frontier K) = 0 := hμϑ_ac (hKc.addHaar_frontier volume)
    have hdiff0 : μϑ (K \ interior K) = 0 :=
      measure_mono_null
        (fun x (hx : x ∈ K \ interior K) ↦ (⟨subset_closure hx.1, hx.2⟩ : x ∈ frontier K)) hfr0
    rw [← measure_sdiff_add_inter K isOpen_interior.measurableSet, inter_eq_right.2 interior_subset,
      hdiff0, zero_add]
  have hlt_sup : ENNReal.ofReal (β z₀) < ⨆ n : ℕ, μϑ (Kn n) := by
    rw [← hKn_mono.measure_iUnion, hKn_union, hμϑ_int, ← hμu_z₀]; exact hstrict_gt
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt_sup
  set δ : ℝ := 1 / ((n : ℝ) + 2)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let Uhat : E → ℝ := fun y ↦ max (U y) ((1 - δ) * U y + δ * a)
  let uhat : E → ℝ := fun y ↦ Uhat y + ℓ y
  have hU_sc : ConvexOn ℝ (closure Ω) (fun y ↦ (1 - δ) * U y) :=
    (hU_conv.smul (sub_nonneg.2 hδ1.le)).congr fun _ _ ↦ rfl
  have hℓ_conv : ConvexOn ℝ (closure Ω) ℓ :=
    (((innerSL ℝ p).toLinearMap.convexOn hΩc.closure).add_const (u z₀ - ⟪p, z₀⟫_ℝ)).congr
      fun y _ ↦ by
        simp only [ℓ, Pi.add_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_sub_left]
        rw [real_inner_comm p y, real_inner_comm p z₀]; ring
  have huhat_conv : ConvexOn ℝ (closure Ω) uhat :=
    (hU_conv.sup (hU_sc.add_const (δ * a))).add hℓ_conv
  have huhat_cont : ContinuousOn uhat (closure Ω) :=
    (hU_cont.sup ((continuousOn_const.mul hU_cont).add continuousOn_const)).add (by fun_prop)
  have huhat_eq_F₀ : ∀ z ∈ F₀, uhat z = u z := fun z hz ↦ by
    have hlt : (1 - δ) * U z + δ * a < U z := by nlinarith [ha_lt_F₀ z hz]
    simp only [uhat, Uhat, max_eq_left hlt.le, U, sub_add_cancel]
  have huhat_ge_u : ∀ y, u y ≤ uhat y := fun y ↦ by
    have : U y ≤ Uhat y := le_max_left _ _
    dsimp only [uhat, U] at this ⊢; linarith
  have hUhat_z₀ : Uhat z₀ = δ * a := by
    simp only [Uhat, hU_z₀, mul_zero, zero_add]
    exact max_eq_right (mul_pos hδ0 ha_pos).le
  have hKn_sub : Kn n ⊆ {q : E | ∀ y' ∈ Ω, uhat z₀ + ⟪y' - z₀, q⟫_ℝ ≤ uhat y'} := by
    rintro _ ⟨q, hqK, rfl⟩ y' hy'
    have hq' : u z₀ + ⟪y' - z₀, q⟫_ℝ ≤ u y' := by
      simpa only [innerₗ_apply_apply] using
        (mem_subdifferential_ite_iff (innerₗ E) hz₀Ω).1 hqK y' hy'
    have hU_le : ⟪y' - z₀, q - p⟫_ℝ ≤ U y' := by
      dsimp only [U, ℓ]; rw [inner_sub_right]; linarith
    have hUhat_y' : (1 - δ) * U y' + δ * a ≤ Uhat y' := le_max_right _ _
    have hinner : ⟪y' - z₀, p + (1 - δ) • (q - p)⟫_ℝ =
        ⟪y' - z₀, p⟫_ℝ + (1 - δ) * ⟪y' - z₀, q - p⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]
    dsimp only [uhat, ℓ]
    rw [hUhat_z₀, sub_self, inner_zero_left, add_zero, hinner]
    nlinarith [sub_nonneg.2 hδ1.le]
  have huhat_MA : (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤
      weightedMongeAmpereMeasure ϑ Ω uhat := by
    refine finset_sum_smul_dirac_le_of_atoms S β fun z hz ↦ ?_
    rw [weightedMongeAmpereMeasure_apply hΩo (huhat_conv.subset subset_closure hΩc)
      (measurableSet_singleton z),
      inter_eq_left.2 (singleton_subset_iff.2 (hSΩ z hz)), biUnion_singleton]
    rcases eq_or_ne z z₀ with rfl | hne_z
    · exact hn.le.trans (measure_mono hKn_sub)
    · have hzF₀ : z ∈ F₀ := Or.inl (Finset.mem_erase.2 ⟨hne_z, hz⟩)
      have hle_u := ofReal_le_of_finset_sum_smul_dirac_le S β hu_MA hz
      rw [weightedMongeAmpereMeasure_apply hΩo (hu_conv.subset subset_closure hΩc)
        (measurableSet_singleton z),
        inter_eq_left.2 (singleton_subset_iff.2 (hSΩ z hz)), biUnion_singleton] at hle_u
      refine hle_u.trans (measure_mono fun q hq y' hy' ↦ ?_)
      rw [huhat_eq_F₀ z hzF₀]
      exact (hq y' hy').trans (huhat_ge_u y')
  have hle_z₀ : uhat z₀ ≤ u z₀ := hu_max uhat huhat_conv huhat_cont
    (fun z hz ↦ by rw [huhat_eq_F₀ z (Or.inr hz)]; exact (hu_fr hz).le)
    huhat_MA z₀ (subset_closure hz₀Ω)
  have hgt_z₀ : u z₀ < uhat z₀ := by
    have hℓ_z₀ : ℓ z₀ = u z₀ := by simp [ℓ]
    dsimp only [uhat]; rw [hUhat_z₀, hℓ_z₀]; linarith [mul_pos hδ0 ha_pos]
  linarith

/-- **Weighted Perron existence for finite atomic sources.** Let `Ω ⊆ E` (`[Nontrivial E]`) be a
nonempty bounded open convex domain with strict supporting hyperplanes, let `ϑ : E → ℝ` be locally
integrable with `c_ϑ > 0` such that `c_ϑ ≤ ϑ` a.e., and let
`ν = ∑ i, ENNReal.ofReal (α i) • δ_{x i}` with `x i ∈ Ω` and `0 < α i`. Then for every `φ`
continuous on `frontier Ω`, there exists a gradient-weighted Alexandrov Dirichlet solution `u` for
`(ϑ, Ω, ν, φ)`. -/
theorem exists_isWeightedAlexandrovDirichletSolution_of_atomic
    {ϑ : E → ℝ} (hϑloc : LocallyIntegrable ϑ volume)
    {cϑ : ℝ} (hcϑ : 0 < cϑ) (hϑlb : ∀ᵐ p ∂(volume : Measure E), cϑ ≤ ϑ p)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {N : ℕ} (x : Fin N → E) (hx : ∀ i, x i ∈ Ω) (α : Fin N → ℝ) (hα : ∀ i, 0 < α i) :
    ∃ u : E → ℝ, IsWeightedAlexandrovDirichletSolution ϑ Ω
      (∑ i : Fin N, ENNReal.ofReal (α i) • Measure.dirac (x i)) φ u := by
  classical
  let μϑ : Measure E := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have hμϑ_ac : μϑ ≪ (volume : Measure E) := withDensity_absolutelyContinuous volume _
  set ν : Measure E := ∑ i : Fin N, ENNReal.ofReal (α i) • Measure.dirac (x i)
  have hν_compl : ν Ωᶜ = 0 := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [_root_.smul_apply, Measure.dirac_apply' _ hΩo.measurableSet.compl,
        indicator_of_notMem (not_not.2 (hx i)), smul_eq_mul, mul_zero]
  have hν_rest : ν.restrict Ω = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hν_compl)
  rcases Nat.eq_zero_or_pos N with rfl | _
  · set h : E → ℝ := boundaryConvexEnvelope Ω φ
    have hhconv : ConvexOn ℝ (closure Ω) h := convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ
    refine ⟨h, isWeightedAlexandrovDirichletSolution_iff.2
      ⟨hhconv, continuousOn_boundaryConvexEnvelope hΩo hΩc hb hne hstrict hφ,
        boundaryConvexEnvelope_eqOn_frontier hΩo hΩc hb hne hstrict hφ, ?_⟩⟩
    rw [hν_rest, show ν = 0 by simp [ν]]
    ext s hs
    have hMA0 := mongeAmpereMeasure_ite_boundaryConvexEnvelope_eq_zero hΩo hΩc hb hne hstrict hφ
    rw [weightedMongeAmpereMeasure_apply hΩo (hhconv.subset subset_closure hΩc) hs,
      FunLike.coe_zero, Pi.zero_apply]
    have hvol0 : (volume : Measure E)
        (⋃ z ∈ s ∩ Ω, {p | ∀ x' ∈ Ω, h z + ⟪x' - z, p⟫_ℝ ≤ h x'}) = 0 := by
      rw [← mongeAmpereMeasure_ite_apply volume hΩo (hhconv.subset subset_closure hΩc)
        AbsolutelyContinuous.rfl hs, hMA0]
      simp
    exact hμϑ_ac hvol0
  let S : Finset E := Finset.univ.image x
  have hSΩ : ∀ z ∈ S, z ∈ Ω := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz; exact hx i
  let β : E → ℝ := fun z ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i = z), α i
  have hβpos : ∀ z ∈ S, 0 < β z := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.sum_pos (fun j _ ↦ hα j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  have hν_eq : ν = ∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z := by
    calc ν = ∑ z ∈ S, ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z),
          ENNReal.ofReal (α i) • Measure.dirac (x i) :=
        (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
          _).symm
      _ = ∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z),
            ENNReal.ofReal (α i) • Measure.dirac (x i) =
            (∑ i ∈ Finset.univ.filter (fun i ↦ x i = z), ENNReal.ofReal (α i)) •
              Measure.dirac z := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
        rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hα i).le]
  have hfin_ν : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤ := fun K _ _ ↦ by
    rw [hν_eq, FunLike.coe_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun z _ ↦ by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono (subset_univ K)).trans_lt (by simp))
  obtain ⟨vL, hvL_conv, hvL_cont, hvL_fr, hvL_MA⟩ :=
    exists_atomic_weightedPerron_lowerBarrier hcϑ hϑlb hΩo hΩc hb hne hstrict hφ S hSΩ β hβpos
  obtain ⟨hu_mem, hu_fr, hle_u⟩ := weightedPerron_sup_mem hϑloc hΩo hΩc hb hne hstrict hφ
    hfin_ν hν_compl hvL_conv hvL_cont hvL_fr (hν_eq.symm ▸ hvL_MA)
  set Perron : Set (E → ℝ) :=
    {v | ConvexOn ℝ (closure Ω) v ∧ ContinuousOn v (closure Ω) ∧
      (∀ z ∈ frontier Ω, v z ≤ φ z) ∧ ν ≤ weightedMongeAmpereMeasure ϑ Ω v}
  set u : E → ℝ := fun y ↦ sSup ((fun v : E → ℝ ↦ v y) '' Perron)
  have hu_max : ∀ v : E → ℝ, ConvexOn ℝ (closure Ω) v → ContinuousOn v (closure Ω) →
      (∀ z ∈ frontier Ω, v z ≤ φ z) →
      (∑ z ∈ S, ENNReal.ofReal (β z) • Measure.dirac z) ≤ weightedMongeAmpereMeasure ϑ Ω v →
      ∀ y ∈ closure Ω, v y ≤ u y :=
    fun v hvc hvct hvfr hvMA ↦ hle_u v ⟨hvc, hvct, hvfr, hν_eq.symm ▸ hvMA⟩
  have hμu_off := weightedMongeAmpereMeasure_off_atoms_eq_zero hΩo hΩc hb hne S hSΩ β
    hu_mem.1 hu_mem.2.1 hu_fr (hν_eq ▸ hu_mem.2.2.2) hu_max
  have hμu_atom : ∀ z₀ ∈ S, weightedMongeAmpereMeasure ϑ Ω u {z₀} = ENNReal.ofReal (β z₀) :=
    fun z₀ hz₀ ↦ weightedMongeAmpereMeasure_atom_eq hΩo hΩc hb hne S hSΩ β hβpos
      hu_mem.1 hu_mem.2.1 hu_fr (hν_eq ▸ hu_mem.2.2.2) hu_max hz₀
  refine ⟨u, isWeightedAlexandrovDirichletSolution_iff.2 ⟨hu_mem.1, hu_mem.2.1, hu_fr, ?_⟩⟩
  rw [hν_rest, hν_eq]
  ext A hA
  have hA_split : weightedMongeAmpereMeasure ϑ Ω u A =
      weightedMongeAmpereMeasure ϑ Ω u (A ∩ (S : Set E)) := by
    have h1 : weightedMongeAmpereMeasure ϑ Ω u (A \ Ω) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (weightedMongeAmpereMeasure_compl hΩo)
    have h2 : weightedMongeAmpereMeasure ϑ Ω u ((A ∩ Ω) \ (S : Set E)) = 0 :=
      measure_mono_null
        (fun _ (hx : _ ∈ (A ∩ Ω) \ (S : Set E)) ↦ (⟨hx.1.2, hx.2⟩ : _ ∈ Ω \ (S : Set E))) hμu_off
    have hSsub : A ∩ (S : Set E) = (A ∩ Ω) ∩ (S : Set E) := by
      ext z; simp only [mem_inter_iff]
      exact ⟨fun ⟨ha, hs⟩ ↦ ⟨⟨ha, hSΩ z hs⟩, hs⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [← measure_inter_add_sdiff A hΩo.measurableSet, h1, add_zero,
      ← measure_inter_add_sdiff (A ∩ Ω) S.finite_toSet.measurableSet, h2, add_zero, hSsub]
  rw [hA_split, finset_sum_smul_dirac_apply S β hA]
  have hAS_eq : A ∩ (S : Set E) = ⋃ z ∈ S.filter (· ∈ A), {z} := by
    ext z; simp [and_comm]
  rw [hAS_eq, measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ disjoint_singleton.2 hne)
    (fun z _ ↦ measurableSet_singleton z)]
  exact Finset.sum_congr rfl fun z hz ↦ hμu_atom z (Finset.mem_filter.1 hz).1

end AtomicWeightedPerron

end TauCeti

end
