/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.RealSymmetricSpectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.ConnectedComponents

/-!
# Exponential Surjectivity in Complex and Real Banach Algebras

This module proves the Mortini–Rupp elementary characterizations of membership in the exponential
image `Set.range NormedSpace.exp` for complex and real Banach algebras without holomorphic
functional calculus.

## Main declarations

* `Complex.exists_continuousOn_ray_avoiding_of_notMem_filledHull`,
  `Complex.exists_continuousOn_Ico_ray_avoiding_of_notMem_filledHull`: continuous rays in `ℂ`
  escaping to infinity inside the complement of a closed bounded set `K` from any point outside
  `TauCeti.filledHull K`.
* `Complex.exists_continuousOn_ray_sq_avoiding_of_notMem_filledHull`: square-root lifting of an
  escaping ray starting at `0` via a continuous logarithm branch on `(0, ∞)`.
* `Complex.notMem_filledHull_of_finite`: any point outside a finite subset `K ⊆ ℂ` escapes to
  infinity along a straight ray outside `K`.
* `NormedSpace.mem_range_exp_of_isPreconnected`,
  `NormedSpace.mem_range_exp_of_isPreconnected_of_isometry`: clopenness path-continuation along a
  preconnected parameter set for unit-valued curves in a commutative Banach algebra or an
  isometrically embedded commutative Banach subalgebra.
* `NormedSpace.mem_range_exp_of_notMem_filledHull_spectrum_via_component`,
  `NormedSpace.mem_range_exp_of_notMem_filledHull_spectrum_via_clopen`,
  `NormedSpace.mem_range_exp_of_notMem_filledHull_spectrum`: two independent proofs (via the
  identity component of the elemental subalgebra and via direct clopen path continuation) that
  `0 ∉ TauCeti.filledHull (spectrum ℂ a)` implies `a ∈ Set.range exp`.
* `NormedSpace.mem_range_exp_of_finite_spectrum_of_isUnit`, `Matrix.mem_range_exp_of_isUnit`:
  exponential surjectivity onto units with finite spectrum and invertible complex matrices.
* `NormedSpace.sq_mem_range_exp_of_notMem_filledHull_realSymmSpectrum`,
  `NormedSpace.mem_range_exp_of_forall_nonpos_notMem_realSymmSpectrum`,
  `NormedSpace.Iic_subset_compl_filledHull_realSymmSpectrum_iff`,
  `NormedSpace.mem_range_exp_of_Iic_subset_compl_filledHull_realSymmSpectrum`: real Banach-algebra
  exponential criteria via the Kaplansky real-symmetric spectrum `realSymmSpectrum x`.
* `NormedSpace.mem_range_exp_iff_exists_sq_of_notMem_filledHull_realSymmSpectrum`,
  `Matrix.sq_mem_range_exp_of_isUnit`, `Matrix.mem_range_exp_iff_exists_sq_of_isUnit`,
  `NormedSpace.neg_one_sq_mem_range_exp_and_notMem`: square equivalence for real Banach-algebra
  elements whose real-symmetric spectrum does not separate `0` from infinity, invertible real
  matrix specialization, and separation witness
  `(-1 : ℝ) ^ 2 ∈ Set.range exp` vs `-1 ∉ Set.range exp`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

/-! ### Planar unbounded-component rays and square-root lifting -/

namespace Complex

/-- Any point `z` outside `TauCeti.filledHull K` for a closed bounded subset `K ⊆ ℂ` can be
joined to infinity by a continuous ray on `[0, ∞)` avoiding `K`. -/
theorem exists_continuousOn_ray_avoiding_of_notMem_filledHull {K : Set ℂ} (hKc : IsClosed K)
    (hKb : Bornology.IsBounded K) {z : ℂ} (hz : z ∉ TauCeti.filledHull K) :
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Set.Ici 0) ∧ φ 0 = z ∧ (∀ t ≥ 0, φ t ∉ K) ∧
      Filter.Tendsto φ Filter.atTop (Bornology.cobounded ℂ) := by
  obtain ⟨R, hR⟩ := hKb.subset_closedBall (0 : ℂ)
  let R' : ℝ := max R 0
  have hKR' : K ⊆ closedBall (0 : ℂ) R' := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hnot : ¬ connectedComponentIn Kᶜ z ⊆ closedBall (0 : ℂ) R' := fun hsub ↦
    hz (TauCeti.mem_filledHull_iff.mpr (isBounded_closedBall.subset hsub))
  obtain ⟨w, hwC, hwR⟩ := not_subset.mp hnot
  have hw_norm : R' < ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hwR
  have hw_pos : 0 < ‖w‖ := (le_max_right R 0).trans_lt hw_norm
  obtain ⟨γ, hγ⟩ := hKc.isOpen_compl.joinedIn_of_mem_connectedComponentIn hwC
  let φ : ℝ → ℂ := fun t ↦ if t ≤ 1 then γ.extend t else t • w
  have hφ_cont : Continuous φ := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · exact γ.continuous_extend.continuousOn.congr fun t ht ↦ by simp [φ, mem_Iic.mp ht]
    · have hray : Continuous (fun t : ℝ ↦ t • w) := continuous_id.smul continuous_const
      refine hray.continuousOn.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht1
      · simp [φ]
      · simp [φ, not_le.mpr ht1]
  refine ⟨φ, hφ_cont.continuousOn, by simp [φ], fun t ht ↦ ?_, ?_⟩
  · by_cases ht1 : t ≤ 1
    · have hmem : γ ⟨t, ht, ht1⟩ ∈ connectedComponentIn Kᶜ z := hγ ⟨t, ht, ht1⟩
      have hsub : γ ⟨t, ht, ht1⟩ ∈ Kᶜ := connectedComponentIn_subset Kᶜ z hmem
      have hext : φ t = γ ⟨t, ht, ht1⟩ := by
        simpa [φ, ht1] using γ.extend_apply (⟨ht, ht1⟩ : t ∈ Icc (0 : ℝ) 1)
      rwa [hext]
    · have htgt : 1 < t := not_le.mp ht1
      have hnorm : R' < ‖φ t‖ := by
        have heq : φ t = t • w := by simp [φ, ht1]
        rw [heq, norm_smul, Real.norm_of_nonneg ht]
        exact hw_norm.trans_le (le_mul_of_one_le_left hw_pos.le htgt.le)
      intro hK
      exact (mem_closedBall_zero_iff.mp (hKR' hK)).not_gt hnorm
  · rw [← tendsto_norm_atTop_iff_cobounded]
    have hev : (fun t : ℝ ↦ ‖φ t‖) =ᶠ[atTop] fun t ↦ t * ‖w‖ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : 0 ≤ t := zero_le_one.trans ht.le
      have heq : φ t = t • w := by simp [φ, not_le.mpr ht]
      rw [heq, norm_smul, Real.norm_of_nonneg ht0]
    exact (tendsto_id.atTop_mul_const hw_pos).congr' hev.symm

/-- Reparameterization of `Complex.exists_continuousOn_ray_avoiding_of_notMem_filledHull` onto
`Set.Ico (0 : ℝ) 1`, tending to `Bornology.cobounded ℂ` along `𝓝[<] 1`. -/
theorem exists_continuousOn_Ico_ray_avoiding_of_notMem_filledHull {K : Set ℂ} (hKc : IsClosed K)
    (hKb : Bornology.IsBounded K) {z : ℂ} (hz : z ∉ TauCeti.filledHull K) :
    ∃ φ : ℝ → ℂ, ContinuousOn φ (Set.Ico 0 1) ∧ φ 0 = z ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, φ t ∉ K) ∧
      Filter.Tendsto φ (𝓝[<] 1) (Bornology.cobounded ℂ) := by
  obtain ⟨φ₀, hφc, hφ0, hφK, hφ_lim⟩ :=
    exists_continuousOn_ray_avoiding_of_notMem_filledHull hKc hKb hz
  let g : ℝ → ℝ := fun t ↦ t / (1 - t)
  have hg_maps : MapsTo g (Ico 0 1) (Ici 0) := fun t ht ↦
    div_nonneg ht.1 (sub_nonneg.mpr ht.2.le)
  have hg_cont : ContinuousOn g (Ico 0 1) :=
    (continuousOn_id (s := Ico (0 : ℝ) 1)).div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  have hg_lim : Tendsto g (𝓝[<] 1) atTop := by
    have hnum : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) - t) := continuous_const.sub continuous_id
        simpa using (hcont.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht
    exact (hnum.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hden)).congr fun t ↦
      (div_eq_mul_inv t (1 - t)).symm
  refine ⟨φ₀ ∘ g, hφc.comp hg_cont hg_maps, by simp [g, hφ0], fun t ht ↦ hφK _ (hg_maps ht),
    hφ_lim.comp hg_lim⟩

/-- Given a closed bounded set `K ⊆ ℂ` with `0 ∉ TauCeti.filledHull K`, there exists a continuous
ray `ψ : [0, ∞) → ℂ` starting at `ψ 0 = 0`, tending to infinity, and satisfying `ψ t ^ 2 ∉ K`
for all `t ≥ 0`. -/
theorem exists_continuousOn_ray_sq_avoiding_of_notMem_filledHull {K : Set ℂ} (hKc : IsClosed K)
    (hKb : Bornology.IsBounded K) (h0 : (0 : ℂ) ∉ TauCeti.filledHull K) :
    ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Set.Ici 0) ∧ ψ 0 = 0 ∧ (∀ t ≥ 0, ψ t ^ 2 ∉ K) ∧
      Filter.Tendsto ψ Filter.atTop (Bornology.cobounded ℂ) := by
  have h0K : (0 : ℂ) ∈ Kᶜ := fun h ↦ h0 (TauCeti.subset_filledHull h)
  obtain ⟨r', hr'pos, hr'ball⟩ := Metric.isOpen_iff.mp hKc.isOpen_compl 0 h0K
  let r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'pos
  have hr_ball : closedBall (0 : ℂ) r ⊆ Kᶜ :=
    (closedBall_subset_ball (half_lt_self hr'pos)).trans hr'ball
  obtain ⟨φ, hφc, hφ0, hφK, hφ_lim⟩ :=
    exists_continuousOn_ray_avoiding_of_notMem_filledHull hKc hKb h0
  rw [← tendsto_norm_atTop_iff_cobounded] at hφ_lim
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hφ_lim.eventually_gt_atTop r)
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right T₀ 1)
  have hT_norm : ∀ t ≥ T, r < ‖φ t‖ := fun t ht ↦ hT₀ t ((le_max_left T₀ 1).trans ht)
  let S : Set ℝ := {t ∈ Icc 0 T | ‖φ t‖ ≤ r}
  have hS0 : 0 ∈ S := ⟨⟨le_rfl, hT_pos.le⟩, by simp [hφ0, hr_pos.le]⟩
  have hS_closed : IsClosed S := by
    have hcont_norm : ContinuousOn (fun t ↦ ‖φ t‖) (Icc 0 T) :=
      hφc.norm.mono Icc_subset_Ici_self
    have hS_eq : S = Icc 0 T ∩ (fun t ↦ ‖φ t‖) ⁻¹' Iic r := rfl
    rw [hS_eq]
    exact hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem ⟨0, hS0⟩ hS_bdd
  have ht₁_lt_T : t₁ < T := lt_of_le_of_ne ht₁_mem.1.2 fun h ↦
    (hT_norm T le_rfl).not_ge (h ▸ ht₁_mem.2)
  have ht₁_pos : 0 < t₁ := by
    have hcont0 : Tendsto (fun t ↦ ‖φ t‖) (𝓝[Ici 0] 0) (𝓝 0) := by
      have h := (hφc 0 self_mem_Ici).norm.tendsto
      simpa [hφ0] using h
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont0 r hr_pos
    let t' : ℝ := min (δ / 2) (T / 2)
    have ht'_pos : 0 < t' := lt_min (half_pos hδ_pos) (half_pos hT_pos)
    have ht'_S : t' ∈ S := by
      refine ⟨⟨ht'_pos.le, (min_le_right _ _).trans (half_le_self hT_pos.le)⟩, ?_⟩
      have hlt : ‖φ t'‖ < r := by
        have hd : dist t' 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht'_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hδ ht'_pos.le hd
      exact hlt.le
    exact ht'_pos.trans_le (le_csSup hS_bdd ht'_S)
  have hgt_t₁ : ∀ t > t₁, r < ‖φ t‖ := by
    intro t ht
    by_cases htT : t < T
    · by_contra hle
      rw [not_lt] at hle
      have htS : t ∈ S := ⟨⟨(ht₁_pos.trans ht).le, htT.le⟩, hle⟩
      exact ht.not_ge (le_csSup hS_bdd htS)
    · exact hT_norm t (not_lt.mp htT)
  let φ₀ : ℝ → ℂ := fun t ↦ if t ≤ t₁ then (t / t₁) • φ t₁ else φ t
  have hφ₀_cont : ContinuousOn φ₀ (Ici 0) := by
    have hunion : Ici (0 : ℝ) = Icc 0 t₁ ∪ Ici t₁ := by
      ext t
      simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro ht0
        rcases le_or_gt t t₁ with htt₁ | htt₁
        · exact Or.inl ⟨ht0, htt₁⟩
        · exact Or.inr htt₁.le
      · rintro (⟨ht0, _⟩ | htt₁)
        · exact ht0
        · exact ht₁_pos.le.trans htt₁
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · have hlin : Continuous (fun t : ℝ ↦ (t / t₁) • φ t₁) :=
        (continuous_id.div_const t₁).smul continuous_const
      exact hlin.continuousOn.congr fun t ht ↦ by simp [φ₀, ht.2]
    · refine (hφc.mono (Ici_subset_Ici.mpr ht₁_pos.le)).congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htt₁
      · simp [φ₀, ht₁_pos.ne']
      · simp [φ₀, not_le.mpr htt₁]
  have hφ₀_0 : φ₀ 0 = 0 := by simp [φ₀, ht₁_pos.le]
  have hφ₀_K : ∀ t ≥ 0, φ₀ t ∉ K := by
    intro t ht
    by_cases htt₁ : t ≤ t₁
    · have hnorm : ‖φ₀ t‖ ≤ r := by
        have heq : φ₀ t = (t / t₁) • φ t₁ := by simp [φ₀, htt₁]
        rw [heq, norm_smul, Real.norm_of_nonneg (div_nonneg ht ht₁_pos.le)]
        calc
          t / t₁ * ‖φ t₁‖ ≤ 1 * r := mul_le_mul ((div_le_one ht₁_pos).mpr htt₁) ht₁_mem.2
            (norm_nonneg _) zero_le_one
          _ = r := one_mul r
      exact hr_ball (mem_closedBall_zero_iff.mpr hnorm)
    · simpa [φ₀, htt₁] using hφK t ht
  have hφ₀_ne : 0 ∉ φ₀ '' Ioi 0 := by
    rintro ⟨t, ht, hzero⟩
    have ht0 : 0 < t := mem_Ioi.mp ht
    by_cases htt₁ : t ≤ t₁
    · have hφt₁_ne : φ t₁ ≠ 0 := by
        intro hzero₁
        have hlim : Tendsto (fun s ↦ ‖φ s‖) (𝓝[>] t₁) (𝓝 0) := by
          have h := ((hφc t₁ ht₁_mem.1.1).mono (Ioi_subset_Ici ht₁_pos.le)).norm.tendsto
          simpa [hzero₁] using h
        obtain ⟨u, hu_lt, hu_gt⟩ :=
          (hlim.eventually (gt_mem_nhds hr_pos)).and self_mem_nhdsWithin |>.exists
        exact (hgt_t₁ u hu_gt).not_gt hu_lt
      simp [φ₀, htt₁, ht0.ne', ht₁_pos.ne', hφt₁_ne] at hzero
    · have hnorm : r < ‖φ t‖ := hgt_t₁ t (not_le.mp htt₁)
      have hzero' : φ t = 0 := by simpa [φ₀, htt₁] using hzero
      rw [hzero', norm_zero] at hnorm
      exact hr_pos.not_gt hnorm
  have hIoi_sc : IsSimplyConnected (Ioi (0 : ℝ)) := by
    have : ContractibleSpace (Ioi (0 : ℝ)) :=
      (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨ψ, hψ_cont_Ioi, hψ_sq⟩ :=
    Complex.exists_continuousOn_pow_eq hIoi_sc isOpen_Ioi
      (hφ₀_cont.mono Ioi_subset_Ici_self) hφ₀_ne (n := 2) two_ne_zero
  have hψ_cont : ContinuousOn ψ (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht0
    · refine (continuousWithinAt_iff_continuousAt_domRestrict ψ
        (self_mem_Ici (a := (0 : ℝ)))).mpr ?_
      rw [ContinuousAt, Set.domRestrict_apply]
      have hψ0 : ψ 0 = 0 := by simpa [hφ₀_0] using hψ_sq 0
      rw [hψ0, tendsto_zero_iff_norm_tendsto_zero]
      have hsq_eq : ∀ s : Ici (0 : ℝ), ‖(Ici 0).domRestrict ψ s‖ = Real.sqrt ‖φ₀ s‖ := fun s ↦ by
        rw [Set.domRestrict_apply, ← Real.sqrt_sq (norm_nonneg (ψ s)), ← norm_pow, hψ_sq s]
      simp_rw [hsq_eq]
      have hcont0 : Tendsto (fun s : Ici (0 : ℝ) ↦ ‖φ₀ s‖) (𝓝 ⟨0, self_mem_Ici⟩) (𝓝 0) := by
        simpa [hφ₀_0] using
          ((continuousOn_iff_continuous_domRestrict.mp hφ₀_cont).norm.continuousAt
            (x := ⟨0, self_mem_Ici⟩)).tendsto
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hcont0
    · exact (hψ_cont_Ioi.continuousAt (isOpen_Ioi.mem_nhds ht0)).continuousWithinAt
  have hψ_0 : ψ 0 = 0 := by simpa [hφ₀_0] using hψ_sq 0
  have hψ_lim : Tendsto ψ atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm_eq : (fun t ↦ ‖ψ t‖) =ᶠ[atTop] fun t ↦ Real.sqrt ‖φ t‖ := by
      filter_upwards [eventually_gt_atTop t₁] with t ht
      rw [← Real.sqrt_sq (norm_nonneg (ψ t)), ← norm_pow, hψ_sq t]
      simp [φ₀, not_le.mpr ht]
    exact (Real.tendsto_sqrt_atTop.comp hφ_lim).congr' hnorm_eq.symm
  exact ⟨ψ, hψ_cont, hψ_0, fun t ht ↦ by simpa [hψ_sq t] using hφ₀_K t ht, hψ_lim⟩

/-- Any point outside a finite subset `K ⊆ ℂ` lies outside `TauCeti.filledHull K`, since a
half-ray in a direction missing the finitely many directions toward `K` avoids `K`. -/
theorem notMem_filledHull_of_finite {K : Set ℂ} (hKf : K.Finite) {z : ℂ} (hz : z ∉ K) :
    z ∉ TauCeti.filledHull K := by
  have hS : (sphere (0 : ℂ) 1).Infinite :=
    IsPreconnected.infinite_of_nontrivial
      (isConnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0
        zero_le_one).isPreconnected ⟨1, by simp, -1, by simp, by norm_num⟩
  let D : Set ℂ := (fun w : ℂ ↦ (w - z) / (‖w - z‖ : ℂ)) '' (K \ {z})
  have hDf : D.Finite := (hKf.subset sdiff_subset).image _
  obtain ⟨u, huS, huD⟩ := (hS.sdiff hDf).nonempty
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huS
  let ray : Set ℂ := (fun t : ℝ ↦ z + t • u) '' Ici 0
  have hray_conn : IsPreconnected ray :=
    isPreconnected_Ici.image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hray_sub : ray ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hK
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht0
    · simp only [zero_smul, add_zero] at hK
      exact hz hK
    · have hne : z + t • u ≠ z := by
        intro heq
        have htu : t • u = 0 := add_eq_left.mp heq
        have hnorm : ‖t • u‖ = 0 := by rw [htu, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hu_norm, mul_one] at hnorm
        exact ht0.ne' hnorm
      apply huD
      refine ⟨z + t • u, ⟨hK, hne⟩, ?_⟩
      change (z + t • u - z) / (‖z + t • u - z‖ : ℂ) = u
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, hu_norm, mul_one,
        Complex.real_smul, mul_div_cancel_left₀ u (Complex.ofReal_ne_zero.mpr ht0.ne')]
  have hsub_comp : ray ⊆ connectedComponentIn Kᶜ z :=
    hray_conn.subset_connectedComponentIn ⟨0, self_mem_Ici, by simp⟩ hray_sub
  intro hbdd
  obtain ⟨C, hC⟩ :=
    (TauCeti.mem_filledHull_iff.mp hbdd).subset hsub_comp |>.subset_closedBall (0 : ℂ)
  let t : ℝ := max (|C| + ‖z‖ + 1) 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have hmem := mem_closedBall_zero_iff.mp (hC ⟨t, ht0, rfl⟩)
  have hnorm_ge : t - ‖z‖ ≤ ‖z + t • u‖ := by
    have h := norm_sub_le (z + t • u) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, hu_norm, mul_one] at h
    linarith
  have ht_ge : |C| + ‖z‖ + 1 ≤ t := le_max_left _ _
  linarith [le_abs_self C]

end Complex

/-! ### Clopen path-continuation and complex Banach-algebra surjectivity -/

namespace NormedSpace

section PathContinuation

/-- If `Φ` is a continuous curve on a preconnected set `s` taking unit values in a commutative
Banach `ℚ`-algebra `B` and meeting `Set.range (exp : B → B)` at `t₁ ∈ s`, then
`Φ t₀ ∈ Set.range exp` for every `t₀ ∈ s`. -/
theorem mem_range_exp_of_isPreconnected {B : Type*} [NormedCommRing B] [NormedAlgebra ℚ B]
    [CompleteSpace B] {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {Φ : X → B} (hΦc : ContinuousOn Φ s) (hΦu : ∀ t ∈ s, IsUnit (Φ t))
    {t₀ t₁ : X} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) (hΦ₁ : Φ t₁ ∈ Set.range (exp : B → B)) :
    Φ t₀ ∈ Set.range (exp : B → B) := by
  let u : ↥s → Bˣ := fun p ↦ (hΦu p.val p.property).unit
  have hu_cont : Continuous u := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · exact continuousOn_iff_continuous_domRestrict.mp hΦc
    · rw [continuous_iff_continuousAt]
      intro p
      have hinv : ContinuousAt (fun b : B ↦ Ring.inverse b) (Φ p.val) :=
        (hΦu p.val p.property).unit_spec ▸ NormedRing.inverse_continuousAt
            (hΦu p.val p.property).unit
      have hΦp : ContinuousAt (fun q : ↥s ↦ Φ q.val) p :=
        (continuousOn_iff_continuous_domRestrict.mp hΦc).continuousAt
      have heq : (fun q : ↥s ↦ ((u q)⁻¹ : Bˣ).val) = fun q : ↥s ↦ Ring.inverse (Φ q.val) := by
        ext q
        rw [← Ring.inverse_unit (u q), IsUnit.unit_spec]
      change ContinuousAt (fun q : ↥s ↦ ((u q)⁻¹ : Bˣ).val) p
      rw [heq]
      exact ContinuousAt.comp (f := fun q : ↥s ↦ Φ q.val) (g := Ring.inverse) hinv hΦp
  have hclopen : IsClopen {p : ↥s | Φ p.val ∈ Set.range (exp : B → B)} := by
    have hpre : {p : ↥s | Φ p.val ∈ Set.range (exp : B → B)} =
        u ⁻¹' {v : Bˣ | (v : B) ∈ Set.range (exp : B → B)} := by
      ext p
      simp [u]
    rw [hpre]
    exact isClopen_preimage_coe_range_exp.preimage hu_cont
  have : PreconnectedSpace ↥s := isPreconnected_iff_preconnectedSpace.mp hs
  have huniv : {p : ↥s | Φ p.val ∈ Set.range (exp : B → B)} = Set.univ :=
    hclopen.eq_univ ⟨⟨t₁, ht₁⟩, hΦ₁⟩
  exact (Set.eq_univ_iff_forall.mp huniv) ⟨t₀, ht₀⟩

/-- Mortini–Rupp clopen path-continuation lemma: if `f : B →+* A` is an isometry from a commutative
Banach `ℚ`-algebra `B` into a complete normed ring `A`, `Φ : X → B` is continuous on a
preconnected set `s` with `f (Φ t)` invertible in `A` for all `t ∈ s`, and
`Φ t₁ ∈ Set.range (exp : B → B)` for some `t₁ ∈ s`, then `Φ t₀ ∈ Set.range (exp : B → B)` for
every `t₀ ∈ s`. -/
theorem mem_range_exp_of_isPreconnected_of_isometry {A B : Type*} [NormedRing A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra ℚ B] [CompleteSpace B] {f : B →+* A} (hf : Isometry f)
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {Φ : X → B} (hΦc : ContinuousOn Φ s) (hΦu : ∀ t ∈ s, IsUnit (f (Φ t)))
    {t₀ t₁ : X} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) (hΦ₁ : Φ t₁ ∈ Set.range (exp : B → B)) :
    Φ t₀ ∈ Set.range (exp : B → B) := by
  let E : Set ↥s := {p : ↥s | Φ p.val ∈ Set.range (exp : B → B)}
  have hΦ_res : Continuous (fun p : ↥s ↦ Φ p.val) := continuousOn_iff_continuous_domRestrict.mp hΦc
  have hE_open : IsOpen E := isOpen_range_exp.preimage hΦ_res
  have hE_closed : IsClosed E := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    have hu := hΦu p.val p.property
    let u : Aˣ := hu.unit
    let M : ℝ := ‖((u⁻¹ : Aˣ) : A)‖ + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    have hnorm_u : ‖Ring.inverse (f (Φ p.val))‖ < M := by
      rw [← hu.unit_spec, Ring.inverse_unit]
      exact lt_add_one _
    have hinv_cont : ContinuousAt (fun q : ↥s ↦ Ring.inverse (f (Φ q.val))) p := by
      have h1 : ContinuousAt (fun a : A ↦ Ring.inverse a) (f (Φ p.val)) :=
        hu.unit_spec ▸ NormedRing.inverse_continuousAt u
      have hfΦ : ContinuousAt (fun q : ↥s ↦ f (Φ q.val)) p :=
        (hf.continuous.comp hΦ_res).continuousAt
      exact ContinuousAt.comp (f := fun q : ↥s ↦ f (Φ q.val)) (g := Ring.inverse) h1 hfΦ
    have hnhds1 : {q : ↥s | ‖Ring.inverse (f (Φ q.val))‖ < M} ∈ 𝓝 p :=
      hinv_cont.norm.eventually (gt_mem_nhds hnorm_u)
    have hnhds2 : {q : ↥s | ‖Φ p.val - Φ q.val‖ < 1 / M} ∈ 𝓝 p := by
      have hsub : ContinuousAt (fun q : ↥s ↦ ‖Φ p.val - Φ q.val‖) p :=
        (continuousAt_const.sub hΦ_res.continuousAt).norm
      refine hsub.eventually (gt_mem_nhds ?_)
      simpa using one_div_pos.mpr hM_pos
    obtain ⟨q, ⟨hqM, hq_dist⟩, hqE⟩ := mem_closure_iff_nhds.mp hp _ (inter_mem hnhds1 hnhds2)
    obtain ⟨h, hh⟩ := hqE
    have hinv_q : Ring.inverse (f (Φ q.val)) = f (exp (-h)) := by
      have hmul1 : f (Φ q.val) * f (exp (-h)) = 1 := by
        rw [← hh, ← map_mul, ← exp_add, add_neg_cancel, exp_zero, map_one]
      have hmul2 : f (exp (-h)) * f (Φ q.val) = 1 := by
        rw [← hh, ← map_mul, ← exp_add, neg_add_cancel, exp_zero, map_one]
      exact Ring.inverse_unit ⟨f (Φ q.val), f (exp (-h)), hmul1, hmul2⟩
    have hnorm_exp_neg : ‖exp (-h)‖ < M := by
      have heq : ‖f (exp (-h))‖ = ‖exp (-h)‖ := hf.norm_map_of_map_zero (map_zero f) (exp (-h))
      rw [← heq, ← hinv_q]
      exact hqM
    have hball : exp (-h) * Φ p.val ∈ ball (1 : B) 1 := by
      rw [mem_ball_iff_norm]
      have hid : exp (-h) * Φ p.val - 1 = exp (-h) * (Φ p.val - Φ q.val) := by
        rw [mul_sub, ← hh, ← exp_add, neg_add_cancel, exp_zero]
      rw [hid]
      calc
        ‖exp (-h) * (Φ p.val - Φ q.val)‖ ≤ ‖exp (-h)‖ * ‖Φ p.val - Φ q.val‖ := norm_mul_le _ _
        _ < M * (1 / M) :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hnorm_exp_neg.le hq_dist (norm_nonneg _) hM_pos
        _ = 1 := mul_one_div_cancel hM_pos.ne'
    refine ⟨h + log (exp (-h) * Φ p.val), ?_⟩
    rw [exp_add, exp_log_of_mem_ball hball, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
      one_mul]
  have : PreconnectedSpace ↥s := isPreconnected_iff_preconnectedSpace.mp hs
  have huniv : E = Set.univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨⟨t₁, ht₁⟩, hΦ₁⟩
  exact (Set.eq_univ_iff_forall.mp huniv) ⟨t₀, ht₀⟩

end PathContinuation

section ComplexBanach

/-- **First proof of complex Banach-algebra exponential surjectivity** (via the closed
commutative subalgebra `Algebra.elemental ℂ a`,
`Subalgebra.spectrum_isBounded_connectedComponentIn`, and
`NormedSpace.connectedComponent_one_eq_preimage_range_exp`). -/
theorem mem_range_exp_of_notMem_filledHull_spectrum_via_component {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A}
    (ha : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ a)) :
    a ∈ Set.range (exp : A → A) := by
  let B := Algebra.elemental ℂ a
  let : NormedCommRing B :=
    open scoped IsMulCommutative in { Subalgebra.normedRing B with mul_comm := mul_comm }
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let aB : B := ⟨a, Algebra.elemental.self_mem ℂ a⟩
  have haB_hull : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ aB) := by
    let C : Set ℂ := connectedComponentIn (spectrum ℂ a)ᶜ 0
    have h0K : (0 : ℂ) ∉ spectrum ℂ a := fun h ↦ ha (TauCeti.subset_filledHull h)
    have hC_unbdd : ¬ Bornology.IsBounded C := by
      simpa [C, TauCeti.mem_filledHull_iff] using ha
    have hC_disj : C ⊆ (spectrum ℂ aB)ᶜ := by
      intro w hwC hwB
      have hbdd : Bornology.IsBounded (connectedComponentIn (spectrum ℂ a)ᶜ w) :=
        Subalgebra.isBounded_connectedComponentIn_spectrum_compl B aB hwB
      rw [← connectedComponentIn_eq hwC] at hbdd
      exact hC_unbdd hbdd
    have hC_sub : C ⊆ connectedComponentIn (spectrum ℂ aB)ᶜ 0 :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn h0K) hC_disj
    intro hmem
    exact hC_unbdd ((TauCeti.mem_filledHull_iff.mp hmem).subset hC_sub)
  obtain ⟨φ, hφc, hφ0, hφK, hφ_lim⟩ :=
    Complex.exists_continuousOn_Ico_ray_avoiding_of_notMem_filledHull
      (spectrum.isClosed ℂ aB) (spectrum.isBounded ℂ aB) haB_hull
  let Φ : ℝ → B := fun t ↦ aB - φ t • (1 : B)
  have hΦ_cont : ContinuousOn Φ (Ico 0 1) :=
    continuousOn_const.sub (hφc.smul continuousOn_const)
  have hΦ_unit : ∀ t ∈ Ico (0 : ℝ) 1, IsUnit (Φ t) := fun t ht ↦ by
    have hnot := (spectrum.notMem_iff (R := ℂ)).mp (hφK t ht)
    rw [Algebra.algebraMap_eq_smul_one, ← IsUnit.neg_iff, neg_sub] at hnot
    exact hnot
  let u : ↥(Ico (0 : ℝ) 1) → Bˣ := fun p ↦ (hΦ_unit p.val p.property).unit
  have hu_cont : Continuous u := by
    rw [Units.continuous_iff]
    refine ⟨continuousOn_iff_continuous_domRestrict.mp hΦ_cont,
      continuous_iff_continuousAt.mpr fun p ↦ ?_⟩
    have hinv : ContinuousAt (fun b : B ↦ Ring.inverse b) (Φ p.val) :=
      (hΦ_unit p.val p.property).unit_spec ▸ NormedRing.inverse_continuousAt
          (hΦ_unit p.val p.property).unit
    have hΦp : ContinuousAt (fun q : ↥(Ico (0 : ℝ) 1) ↦ Φ q.val) p :=
      (continuousOn_iff_continuous_domRestrict.mp hΦ_cont).continuousAt
    have heq : (fun q : ↥(Ico (0 : ℝ) 1) ↦ ((u q)⁻¹ : Bˣ).val) =
        fun q ↦ Ring.inverse (Φ q.val) := by
      ext q
      rw [← Ring.inverse_unit (u q), IsUnit.unit_spec]
    change ContinuousAt (fun q : ↥(Ico (0 : ℝ) 1) ↦ ((u q)⁻¹ : Bˣ).val) p
    rw [heq]
    exact ContinuousAt.comp (f := fun q : ↥(Ico (0 : ℝ) 1) ↦ Φ q.val) (g := Ring.inverse) hinv hΦp
  rw [← tendsto_norm_atTop_iff_cobounded] at hφ_lim
  obtain ⟨t₁, ht₁_norm, ht₁_mem⟩ :=
    (hφ_lim.eventually_gt_atTop ‖aB‖).and (Ico_mem_nhdsLT zero_lt_one) |>.exists
  have ht₁_Ico : t₁ ∈ Ico (0 : ℝ) 1 := ht₁_mem
  have h0_Ico : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hΦ₁ : Φ t₁ ∈ Set.range (exp : B → B) := sub_smul_one_mem_range_exp ht₁_norm
  have hu₁_comp : u ⟨t₁, ht₁_Ico⟩ ∈ connectedComponent (1 : Bˣ) := by
    rw [connectedComponent_one_eq_preimage_range_exp]
    exact hΦ₁
  have hconn_img : IsPreconnected (Set.range u) := by
    rw [← image_univ]
    exact (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico).isPreconnected_univ.image u
      hu_cont.continuousOn
  have hu₀_comp : u ⟨0, h0_Ico⟩ ∈ connectedComponent (1 : Bˣ) := by
    rw [connectedComponent_eq hu₁_comp]
    exact hconn_img.subset_connectedComponent ⟨⟨t₁, ht₁_Ico⟩, rfl⟩ ⟨⟨0, h0_Ico⟩, rfl⟩
  rw [connectedComponent_one_eq_preimage_range_exp] at hu₀_comp
  obtain ⟨b, hb⟩ := hu₀_comp
  refine ⟨(b : A), ?_⟩
  have hmap : ((exp b : B) : A) = exp (b : A) := map_exp B.val continuous_subtypeVal b
  have hval : (Φ 0 : A) = a := by simp [Φ, hφ0, aB]
  rw [← hval, ← hmap]
  exact congrArg Subtype.val hb

/-- **Second proof of complex Banach-algebra exponential surjectivity** (avoiding spectral
comparisons with `Algebra.elemental ℂ a`, using direct clopen path continuation on
`(spectrum ℂ a)ᶜ`). -/
theorem mem_range_exp_of_notMem_filledHull_spectrum_via_clopen {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A}
    (ha : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ a)) :
    a ∈ Set.range (exp : A → A) := by
  let B := Algebra.elemental ℂ a
  let : NormedCommRing B :=
    open scoped IsMulCommutative in { Subalgebra.normedRing B with mul_comm := mul_comm }
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let aB : B := ⟨a, Algebra.elemental.self_mem ℂ a⟩
  obtain ⟨φ, hφc, hφ0, hφK, hφ_lim⟩ :=
    Complex.exists_continuousOn_Ico_ray_avoiding_of_notMem_filledHull
      (spectrum.isClosed ℂ a) (spectrum.isBounded ℂ a) ha
  let Φ : ℝ → B := fun t ↦ aB - φ t • (1 : B)
  have hΦ_cont : ContinuousOn Φ (Ico 0 1) :=
    continuousOn_const.sub (hφc.smul continuousOn_const)
  have hΦ_unit : ∀ t ∈ Ico (0 : ℝ) 1, IsUnit (B.val.toRingHom (Φ t)) := fun t ht ↦ by
    have hnot := (spectrum.notMem_iff (R := ℂ)).mp (hφK t ht)
    rw [Algebra.algebraMap_eq_smul_one, ← IsUnit.neg_iff, neg_sub] at hnot
    simpa [Φ, aB] using hnot
  rw [← tendsto_norm_atTop_iff_cobounded] at hφ_lim
  obtain ⟨t₁, ht₁_norm, ht₁_mem⟩ :=
    (hφ_lim.eventually_gt_atTop ‖aB‖).and (Ico_mem_nhdsLT zero_lt_one) |>.exists
  have hΦ₁ : Φ t₁ ∈ Set.range (exp : B → B) := sub_smul_one_mem_range_exp ht₁_norm
  have hΦ₀ : Φ 0 ∈ Set.range (exp : B → B) :=
    mem_range_exp_of_isPreconnected_of_isometry isometry_subtypeVal isPreconnected_Ico
      hΦ_cont hΦ_unit ⟨le_rfl, zero_lt_one⟩ ht₁_mem hΦ₁
  obtain ⟨b, hb⟩ := hΦ₀
  refine ⟨(b : A), ?_⟩
  have hmap : ((exp b : B) : A) = exp (b : A) := map_exp B.val continuous_subtypeVal b
  have hval : (Φ 0 : A) = a := by simp [Φ, hφ0, aB]
  rw [← hval, ← hmap]
  exact congrArg Subtype.val hb

/-- In a complex Banach algebra `A`, any element `a` whose spectrum does not separate `0` from
infinity (`0 ∉ TauCeti.filledHull (spectrum ℂ a)`) lies in `Set.range (exp : A → A)`. -/
theorem mem_range_exp_of_notMem_filledHull_spectrum {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A}
    (ha : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ a)) :
    a ∈ Set.range (exp : A → A) :=
  mem_range_exp_of_notMem_filledHull_spectrum_via_clopen ha

/-- In a complex Banach algebra `A`, any unit with finite spectrum lies in `Set.range exp`. -/
theorem mem_range_exp_of_finite_spectrum_of_isUnit {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} (hfin : (spectrum ℂ a).Finite)
    (ha : IsUnit a) : a ∈ Set.range (exp : A → A) := by
  have h0 : (0 : ℂ) ∉ spectrum ℂ a := by
    rw [spectrum.notMem_iff, map_zero, zero_sub, IsUnit.neg_iff]
    exact ha
  exact mem_range_exp_of_notMem_filledHull_spectrum (Complex.notMem_filledHull_of_finite hfin h0)

end ComplexBanach

end NormedSpace

namespace Matrix

/-- Every invertible complex square matrix is the exponential of a complex matrix. -/
theorem mem_range_exp_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M) : M ∈ Set.range (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  have hfin : (spectrum ℂ M).Finite := Matrix.finite_spectrum M
  open scoped Norms.Operator in
  exact NormedSpace.mem_range_exp_of_finite_spectrum_of_isUnit hfin hM

end Matrix

/-! ### Exponential surjectivity in real Banach algebras -/

namespace NormedSpace

section RealBanach

attribute [local instance] TauCeti.normedAlgebraRatOfReal

private lemma realQuadPoly_mem_range_exp_of_norm_gt {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (x : R) {z : ℂ} (hz : 2 * ‖x‖ + ‖x‖ ^ 2 + 1 < ‖z‖) :
    realQuadPoly x z ∈ Set.range (exp : R → R) := by
  have hz1 : 1 < ‖z‖ := lt_of_le_of_lt (by linarith [norm_nonneg x, sq_nonneg ‖x‖]) hz
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz1
  have hbound : ‖(2 * z.re) • x - x ^ 2‖ < ‖z‖ ^ 2 := by
    have h1 : ‖(2 * z.re) • x‖ ≤ ‖z‖ * (2 * ‖x‖) := by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      nlinarith [norm_nonneg x]
    have h2 : ‖x ^ 2‖ ≤ ‖z‖ * ‖x‖ ^ 2 := by
      calc
        ‖x ^ 2‖ ≤ ‖x‖ ^ 2 := norm_pow_le' x two_pos
        _ = 1 * ‖x‖ ^ 2 := (one_mul _).symm
        _ ≤ ‖z‖ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hz1.le (sq_nonneg _)
    calc
      ‖(2 * z.re) • x - x ^ 2‖ ≤ ‖(2 * z.re) • x‖ + ‖x ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖z‖ * (2 * ‖x‖) + ‖z‖ * ‖x‖ ^ 2 := add_le_add h1 h2
      _ = ‖z‖ * (2 * ‖x‖ + ‖x‖ ^ 2) := by ring
      _ < ‖z‖ * ‖z‖ := mul_lt_mul_of_pos_left (by linarith) hz0
      _ = ‖z‖ ^ 2 := (sq ‖z‖).symm
  have hexp := smul_one_sub_mem_range_exp hbound
  have heq : ‖z‖ ^ 2 • (1 : R) - ((2 * z.re) • x - x ^ 2) = realQuadPoly x z := by
    rw [realQuadPoly_eq_norm_sq]
    abel
  rwa [heq] at hexp

/-- If `0 ∉ TauCeti.filledHull (realSymmSpectrum x)` in a real Banach algebra `R`, then
`x ^ 2 ∈ Set.range (exp : R → R)`. -/
theorem sq_mem_range_exp_of_notMem_filledHull_realSymmSpectrum {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] {x : R}
    (hx : (0 : ℂ) ∉ TauCeti.filledHull (realSymmSpectrum x)) :
    x ^ 2 ∈ Set.range (exp : R → R) := by
  let B := Algebra.elemental ℝ x
  let : NormedCommRing B :=
    open scoped IsMulCommutative in { Subalgebra.normedRing B with mul_comm := mul_comm }
  let +nondep : NormedAlgebra ℚ B := TauCeti.normedAlgebraRatOfReal
  let xB : B := ⟨x, Algebra.elemental.self_mem ℝ x⟩
  obtain ⟨φ, hφc, hφ0, hφK, hφ_lim⟩ :=
    Complex.exists_continuousOn_ray_avoiding_of_notMem_filledHull
      (isClosed_realSymmSpectrum x) (isBounded_realSymmSpectrum x) hx
  let Φ : ℝ → B := fun t ↦ realQuadPoly xB (φ t)
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    (continuous_realQuadPoly xB).comp_continuousOn hφc
  have hΦ_unit : ∀ t ∈ Ici (0 : ℝ), IsUnit (B.val.toRingHom (Φ t)) := fun t ht ↦ by
    have hu : IsUnit (realQuadPoly x (φ t)) := notMem_realSymmSpectrum_iff.mp (hφK t ht)
    simpa [Φ, xB, map_realQuadPoly_algHom] using hu
  rw [← tendsto_norm_atTop_iff_cobounded] at hφ_lim
  obtain ⟨t₁, ht₁_norm, ht₁_ge⟩ :=
    ((hφ_lim.eventually_gt_atTop (2 * ‖xB‖ + ‖xB‖ ^ 2 + 1)).and
      (eventually_ge_atTop (0 : ℝ))).exists
  have hΦ₁ : Φ t₁ ∈ Set.range (exp : B → B) := realQuadPoly_mem_range_exp_of_norm_gt xB ht₁_norm
  have hΦ₀ : Φ 0 ∈ Set.range (exp : B → B) :=
    mem_range_exp_of_isPreconnected_of_isometry isometry_subtypeVal isPreconnected_Ici
      hΦ_cont hΦ_unit self_mem_Ici ht₁_ge hΦ₁
  obtain ⟨b, hb⟩ := hΦ₀
  refine ⟨(b : R), ?_⟩
  have hmap : ((exp b : B) : R) = exp (b : R) := map_exp B.val continuous_subtypeVal b
  have hval : (Φ 0 : R) = x ^ 2 := by
    simp [Φ, hφ0, realQuadPoly_zero, xB]
  rw [← hval, ← hmap]
  exact congrArg Subtype.val hb

/-- If no nonpositive real number lies in `realSymmSpectrum x`, then
`x ∈ Set.range (exp : R → R)`. -/
theorem mem_range_exp_of_forall_nonpos_notMem_realSymmSpectrum {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] {x : R}
    (hx : ∀ s : ℝ, s ≤ 0 → (s : ℂ) ∉ realSymmSpectrum x) :
    x ∈ Set.range (exp : R → R) := by
  let B := Algebra.elemental ℝ x
  let : NormedCommRing B :=
    open scoped IsMulCommutative in { Subalgebra.normedRing B with mul_comm := mul_comm }
  let +nondep : NormedAlgebra ℚ B := TauCeti.normedAlgebraRatOfReal
  let xB : B := ⟨x, Algebra.elemental.self_mem ℝ x⟩
  let Φ : ℝ → B := fun t ↦ xB + t • (1 : B)
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  have hΦ_unit : ∀ t ∈ Ici (0 : ℝ), IsUnit (B.val.toRingHom (Φ t)) := fun t ht ↦ by
    have hnot : ((-t : ℝ) : ℂ) ∉ realSymmSpectrum x := hx (-t) (neg_nonpos.mpr ht)
    rw [ofReal_mem_realSymmSpectrum_iff, not_not, neg_smul, sub_neg_eq_add] at hnot
    simpa [Φ, xB] using hnot
  let t₁ : ℝ := ‖xB‖ + 1
  have ht₁_mem : t₁ ∈ Ici (0 : ℝ) := add_nonneg (norm_nonneg xB) zero_le_one
  have hΦ₁ : Φ t₁ ∈ Set.range (exp : B → B) :=
    add_smul_one_mem_range_exp (lt_add_one ‖xB‖)
  have hΦ₀ : Φ 0 ∈ Set.range (exp : B → B) :=
    mem_range_exp_of_isPreconnected_of_isometry isometry_subtypeVal isPreconnected_Ici
      hΦ_cont hΦ_unit self_mem_Ici ht₁_mem hΦ₁
  obtain ⟨b, hb⟩ := hΦ₀
  refine ⟨(b : R), ?_⟩
  have hmap : ((exp b : B) : R) = exp (b : R) := map_exp B.val continuous_subtypeVal b
  have hval : (Φ 0 : R) = x := by simp [Φ, xB]
  rw [← hval, ← hmap]
  exact congrArg Subtype.val hb

/-- The closed negative half-line `(-∞, 0]` avoids `TauCeti.filledHull (realSymmSpectrum x)` if
and only if it avoids `realSymmSpectrum x`. -/
theorem Iic_subset_compl_filledHull_realSymmSpectrum_iff {R : Type*} [Ring R] [Algebra ℝ R]
    (x : R) :
    Complex.ofReal '' Set.Iic 0 ⊆ (TauCeti.filledHull (realSymmSpectrum x))ᶜ ↔
      ∀ s : ℝ, s ≤ 0 → (s : ℂ) ∉ realSymmSpectrum x := by
  constructor
  · intro h s hs hmem
    exact h (mem_image_of_mem _ hs) (TauCeti.subset_filledHull hmem)
  · rintro h _ ⟨s, hs, rfl⟩ hmem
    let ray : Set ℂ := Complex.ofReal '' Set.Iic 0
    have hray_conn : IsPreconnected ray :=
      isPreconnected_Iic.image _ Complex.continuous_ofReal.continuousOn
    have hray_sub : ray ⊆ (realSymmSpectrum x)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    have hsub_comp : ray ⊆ connectedComponentIn (realSymmSpectrum x)ᶜ (s : ℂ) :=
      hray_conn.subset_connectedComponentIn ⟨s, hs, rfl⟩ hray_sub
    obtain ⟨C, hC⟩ :=
      (TauCeti.mem_filledHull_iff.mp hmem).subset hsub_comp |>.subset_closedBall (0 : ℂ)
    let t : ℝ := -(|C| + 1)
    have ht0 : t ≤ 0 := by linarith [abs_nonneg C]
    have hnorm := mem_closedBall_zero_iff.mp (hC ⟨t, ht0, rfl⟩)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ht0] at hnorm
    linarith [le_abs_self C]

/-- Equivalent half-line formulation: if `(-∞, 0]` lies outside
`TauCeti.filledHull (realSymmSpectrum x)`, then `x ∈ Set.range (exp : R → R)`. -/
theorem mem_range_exp_of_Iic_subset_compl_filledHull_realSymmSpectrum {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] {x : R}
    (hx : Complex.ofReal '' Set.Iic 0 ⊆ (TauCeti.filledHull (realSymmSpectrum x))ᶜ) :
    x ∈ Set.range (exp : R → R) :=
  mem_range_exp_of_forall_nonpos_notMem_realSymmSpectrum
    ((Iic_subset_compl_filledHull_realSymmSpectrum_iff x).mp hx)

/-- If `0 ∉ TauCeti.filledHull (realSymmSpectrum x)` in a real Banach algebra `R`, then `x` has a
real logarithm if and only if `x` is a square in `R`. -/
theorem mem_range_exp_iff_exists_sq_of_notMem_filledHull_realSymmSpectrum {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] {x : R}
    (hx : (0 : ℂ) ∉ TauCeti.filledHull (realSymmSpectrum x)) :
    x ∈ Set.range (exp : R → R) ↔ ∃ y : R, x = y ^ 2 := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨exp ((2⁻¹ : ℝ) • b), ?_⟩
    rw [sq, ← exp_add_smul (𝕂 := ℝ)]
    norm_num
  · rintro ⟨y, rfl⟩
    obtain ⟨ψ, hψc, hψ0, hψK, hψ_lim⟩ :=
      Complex.exists_continuousOn_ray_sq_avoiding_of_notMem_filledHull
        (isClosed_realSymmSpectrum (y ^ 2)) (isBounded_realSymmSpectrum (y ^ 2)) hx
    have hy_hull : (0 : ℂ) ∉ TauCeti.filledHull (realSymmSpectrum y) := by
      let ray : Set ℂ := ψ '' Ici 0
      have hray_conn : IsPreconnected ray := isPreconnected_Ici.image _ hψc
      have hray_sub : ray ⊆ (realSymmSpectrum y)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hmem
        exact hψK t ht (realSymmSpectrum_sq y ▸ ⟨ψ t, hmem, rfl⟩)
      have hsub_comp : ray ⊆ connectedComponentIn (realSymmSpectrum y)ᶜ 0 :=
        hray_conn.subset_connectedComponentIn ⟨0, self_mem_Ici, hψ0⟩ hray_sub
      intro hbdd
      rw [← tendsto_norm_atTop_iff_cobounded] at hψ_lim
      obtain ⟨C, hC⟩ :=
        (TauCeti.mem_filledHull_iff.mp hbdd).subset hsub_comp |>.subset_closedBall (0 : ℂ)
      obtain ⟨t, ht_norm, ht_ge⟩ :=
        (hψ_lim.eventually_gt_atTop C).and (eventually_ge_atTop (0 : ℝ)) |>.exists
      exact ht_norm.not_ge (mem_closedBall_zero_iff.mp (hC ⟨t, ht_ge, rfl⟩))
    exact sq_mem_range_exp_of_notMem_filledHull_realSymmSpectrum hy_hull

/-- Separation witness for real Banach-algebra exponential surjectivity: `(-1 : ℝ) ^ 2` lies in
`Set.range (exp : ℝ → ℝ)`, whereas `-1` does not. -/
theorem neg_one_sq_mem_range_exp_and_notMem :
    (-1 : ℝ) ^ 2 ∈ Set.range (exp : ℝ → ℝ) ∧ (-1 : ℝ) ∉ Set.range (exp : ℝ → ℝ) :=
  ⟨⟨0, by simp⟩, neg_one_notMem_range_exp_real⟩

end RealBanach

end NormedSpace

namespace Matrix

/-- For every invertible real square matrix `M`, `M ^ 2` is the exponential of a real matrix. -/
theorem sq_mem_range_exp_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : IsUnit M) : M ^ 2 ∈ Set.range (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ) := by
  have h0 : (0 : ℂ) ∉ realSymmSpectrum M := by
    rw [zero_mem_realSymmSpectrum_iff, not_not]
    exact hM
  have hM_hull : (0 : ℂ) ∉ TauCeti.filledHull (realSymmSpectrum M) :=
    Complex.notMem_filledHull_of_finite M.finite_realSymmSpectrum h0
  open scoped Norms.Operator in
  exact NormedSpace.sq_mem_range_exp_of_notMem_filledHull_realSymmSpectrum hM_hull

/-- An invertible real square matrix `M` has a real matrix logarithm if and only if `M = N ^ 2`
for some real square matrix `N`. -/
theorem mem_range_exp_iff_exists_sq_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) :
    M ∈ Set.range (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ) ↔
      ∃ N : Matrix n n ℝ, M = N ^ 2 := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨NormedSpace.exp ((2⁻¹ : ℝ) • B), ?_⟩
    have hcomm : Commute ((2⁻¹ : ℝ) • B) ((2⁻¹ : ℝ) • B) := Commute.refl _
    rw [sq, ← exp_add_of_commute _ _ hcomm, ← add_smul]
    norm_num
  · rintro ⟨N, rfl⟩
    have hN : IsUnit N := by
      rw [sq, IsUnit.mul_iff] at hM
      exact hM.1
    exact sq_mem_range_exp_of_isUnit hN

end Matrix
