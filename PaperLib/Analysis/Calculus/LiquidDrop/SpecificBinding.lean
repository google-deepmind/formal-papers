module

public import PaperLib.Analysis.Calculus.LiquidDrop.Variational

import PaperLib.Analysis.Calculus.LiquidDrop.VolumeSplitting
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Truncation
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.Multiplication
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff

/-!
# Lattice-Ball Nucleation and Global Attainment of the Specific Binding Energy

Unconditional proof (under standard Lean axioms) of Frank and Lieb's theorem (*SIAM J. Math. Anal.*
**47** (2015), 4436–4450, Theorem 1.1) that Gamow's three-dimensional liquid-drop functional
attains its minimal energy per unit volume `specificBindingEnergyENNReal` at a Borel subset
`Ω ⊆ ℝ³` of finite positive Lebesgue measure:

1. **Three-dimensional lattice-ball nucleation**: `exists_center_volume_inter_ball_ge` combines
   smooth radial cutoffs, the coarea formula, three-dimensional isoperimetry, and `(8ℤ)³` coset
   disjointness to locate a ball of radius `2` capturing a definite volume fraction.
2. **Global specific-binding attainment**: `exists_specificBindingEnergy_minimizer` reduces
   minimizing sequences to volume at most `192` via `exists_volume_le_specificEnergy_le`, extracts
   a nontrivial `L¹_loc(ℝ³)` limit via `BV` compactness, and passes to the whole-space limit across
   smooth radial sublevel cuts using Fatou's lemma and perimeter lower semicontinuity.

## Main declarations

- `PaperLib.LiquidDrop.exists_center_volume_inter_ball_ge`
- `PaperLib.LiquidDrop.exists_specificBindingEnergy_minimizer`

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.LiquidDrop

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology symmDiff

/-! ### 1. Three-Dimensional Lattice-Ball Nucleation Lemma -/

section LatticeNucleation

private def latticePt (m : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (m i : ℝ)

private def unitCube (m : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, (m i : ℝ) ≤ x i ∧ x i < (m i : ℝ) + 1}

private def mod8Class (m : Fin 3 → ℤ) : Fin 3 → Fin 8 :=
  fun i ↦ ⟨(m i % 8).toNat,
    (Int.toNat_lt (Int.emod_nonneg (m i) (by norm_num))).mpr
      (Int.emod_lt_of_pos (m i) (by norm_num))⟩

private lemma disjoint_ball_four_of_mod8Class_eq {m₁ m₂ : Fin 3 → ℤ}
    (hmod : mod8Class m₁ = mod8Class m₂) (hne : m₁ ≠ m₂) :
    Disjoint (ball (latticePt m₁) 4) (ball (latticePt m₂) 4) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hcongr := congrArg (fun f : Fin 3 → Fin 8 ↦ ((f i : ℕ) : ℤ)) hmod
  simp only [mod8Class] at hcongr
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))] at hcongr
  obtain ⟨k, hk⟩ : (8 : ℤ) ∣ (m₁ i - m₂ i) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, hcongr, sub_self, Int.zero_emod]
  have hk0 : k ≠ 0 := fun h0 ↦ hi (sub_eq_zero.mp (by rw [hk, h0, mul_zero]))
  have habs_ge : (8 : ℝ) ≤ |(m₁ i : ℝ) - (m₂ i : ℝ)| := by
    have hk_abs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have h8 : (8 : ℤ) ≤ |m₁ i - m₂ i| := by
      rw [hk, abs_mul, show |(8 : ℤ)| = 8 by decide]; omega
    have hcast : (8 : ℝ) ≤ ((|m₁ i - m₂ i| : ℤ) : ℝ) := by exact_mod_cast h8
    simpa only [Int.cast_abs, Int.cast_sub] using hcast
  have hdist_sq : (8 : ℝ) ^ 2 ≤ dist (latticePt m₁) (latticePt m₂) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hsq : (8 : ℝ) ^ 2 ≤ ‖(latticePt m₁ - latticePt m₂) i‖ ^ 2 := by
      simp only [latticePt, PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by norm_num) habs_ge 2
    exact hsq.trans (Finset.single_le_sum
      (f := fun j : Fin 3 ↦ ‖(latticePt m₁ - latticePt m₂) j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hdist : (8 : ℝ) ≤ dist (latticePt m₁) (latticePt m₂) :=
    (pow_le_pow_iff_left₀ (by norm_num) dist_nonneg (by norm_num : 2 ≠ 0)).mp hdist_sq
  exact Metric.ball_disjoint_ball (by linarith)

private lemma tsum_ball_four_volume_and_perimeter_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) :
    (∑' m : Fin 3 → ℤ, volume (Ω ∩ ball (latticePt m) 4)) ≤ 512 * volume Ω ∧
      (∑' m : Fin 3 → ℤ, perimeter volume ⟨ball (latticePt m) 4, isOpen_ball⟩ Ω) ≤
        512 * perimeter volume ⊤ Ω := by
  let U : (Fin 3 → ℤ) → Opens (EuclideanSpace ℝ (Fin 3)) :=
    fun m ↦ ⟨ball (latticePt m) 4, isOpen_ball⟩
  let indΩ : EuclideanSpace ℝ (Fin 3) → ℝ := Ω.indicator 1
  have hind_li : LocallyIntegrable indΩ volume :=
    (locallyIntegrable_const (1 : ℝ) :
      LocallyIntegrable (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) volume).indicator hΩ
  have hfin_vol (t : Finset (Fin 3 → ℤ)) (r : Fin 3 → Fin 8)
      (ht : ∀ m ∈ t, mod8Class m = r) :
      (∑ m ∈ t, volume (Ω ∩ ball (latticePt m) 4)) ≤ volume Ω := by
    have hdisj : (t : Set (Fin 3 → ℤ)).PairwiseDisjoint
        (fun m ↦ Ω ∩ ball (latticePt m) 4) := fun m₁ hm₁ m₂ hm₂ hne ↦
      (disjoint_ball_four_of_mod8Class_eq ((ht m₁ hm₁).trans (ht m₂ hm₂).symm) hne).inter_left'
        Ω |>.inter_right' Ω
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ hΩ.inter measurableSet_ball]
    exact measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)
  have hfin_per (t : Finset (Fin 3 → ℤ)) (r : Fin 3 → Fin 8)
      (ht : ∀ m ∈ t, mod8Class m = r) :
      (∑ m ∈ t, perimeter volume (U m) Ω) ≤ perimeter volume ⊤ Ω := by
    have hsup_eq : ∀ s : Finset (Fin 3 → ℤ), (∀ m ∈ s, mod8Class m = r) →
        (∑ m ∈ s, perimeter volume (U m) Ω) = perimeter volume (s.sup U) Ω := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.sum_empty, Finset.sup_empty]
        symm
        rw [perimeter_congr_of_inter_eq (t := ∅) (by simp), perimeter_empty]
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha, Finset.sup_insert,
          ih (fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))]
        have hdisj_open : Disjoint (U a) (s.sup U) := by
          refine Finset.disjoint_sup_right.mpr fun b hb ↦ Opens.coe_disjoint.mp ?_
          have hne : a ≠ b := fun h ↦ ha (h ▸ hb)
          exact disjoint_ball_four_of_mod8Class_eq
            ((hs a (Finset.mem_insert_self a s)).trans
              (hs b (Finset.mem_insert_of_mem hb)).symm) hne
        have hli : LocallyIntegrableOn indΩ
            ((U a ⊔ s.sup U : Opens (EuclideanSpace ℝ (Fin 3))) : Set _) volume :=
          hind_li.locallyIntegrableOn _
        rw [perimeter_def, perimeter_def, perimeter_def]
        exact (totalVariationOn_sup_of_disjoint hli hdisj_open).symm
    rw [hsup_eq t ht]
    exact perimeter_mono le_top
  refine ⟨?_, ?_⟩
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := mod8Class) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    calc (∑ r ∈ (Finset.univ : Finset (Fin 3 → Fin 8)),
            ∑ m ∈ s with mod8Class m = r, volume (Ω ∩ ball (latticePt m) 4))
        ≤ ∑ _ ∈ (Finset.univ : Finset (Fin 3 → Fin 8)), volume Ω :=
          Finset.sum_le_sum fun r _ ↦ hfin_vol _ r fun _ hm ↦ (Finset.mem_filter.mp hm).2
      _ = 512 * volume Ω := by rw [Finset.sum_const, nsmul_eq_mul]; norm_num
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := mod8Class) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    calc (∑ r ∈ (Finset.univ : Finset (Fin 3 → Fin 8)),
            ∑ m ∈ s with mod8Class m = r, perimeter volume (U m) Ω)
        ≤ ∑ _ ∈ (Finset.univ : Finset (Fin 3 → Fin 8)), perimeter volume ⊤ Ω :=
          Finset.sum_le_sum fun r _ ↦ hfin_per _ r fun _ hm ↦ (Finset.mem_filter.mp hm).2
      _ = 512 * perimeter volume ⊤ Ω := by rw [Finset.sum_const, nsmul_eq_mul]; norm_num

private lemma ball_two_isoperimetric_local_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (c : EuclideanSpace ℝ (Fin 3)) :
    ENNReal.ofReal ((36 * Real.pi) ^ (1 / 3 : ℝ) * volume.real (Ω ∩ ball c 2) ^ (2 / 3 : ℝ)) ≤
      perimeter volume ⟨ball c 4, isOpen_ball⟩ Ω + 2 * volume (Ω ∩ ball c 4) := by
  obtain ⟨ψ, hψ_cd, hψ_01, hψ_1, hψ_supp, hψ_lip⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith c (r := 2) (R := 3)
      (by norm_num) (K := 2) (by norm_num)
  let U4 : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball c 4, isOpen_ball⟩
  have htsupp : tsupport ψ ⊆ (U4 : Set (EuclideanSpace ℝ (Fin 3))) :=
    (closure_mono hψ_supp).trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  have hψ_abs (x : EuclideanSpace ℝ (Fin 3)) : |ψ x| ≤ 1 := by
    obtain ⟨h0, h1⟩ := hψ_01 (mem_range_self x)
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hψ_grad (x : EuclideanSpace ℝ (Fin 3)) : ‖fderiv ℝ ψ x‖ ≤ 2 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ hψ_lip (x₀ := x)
  let indΩ : EuclideanSpace ℝ (Fin 3) → ℝ := Ω.indicator 1
  have hind_li : LocallyIntegrable indΩ volume :=
    (locallyIntegrable_const (1 : ℝ) :
      LocallyIntegrable (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) volume).indicator hΩ
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := ψ * indΩ
  have hu_li : LocallyIntegrableOn u (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) volume :=
    (hind_li.continuous_mul hψ_cd.continuous).locallyIntegrableOn _
  have htv_ub : totalVariationOn volume ⊤ u ≤
      perimeter volume U4 Ω + 2 * volume (Ω ∩ ball c 4) := by
    have h1 := totalVariationOn_top_mul_le hψ_cd hψ_abs htsupp hψ_grad
      (hind_li.locallyIntegrableOn (U4 : Set (EuclideanSpace ℝ (Fin 3))))
    rw [ENNReal.ofReal_one, one_mul, ENNReal.ofReal_ofNat, ← perimeter_def] at h1
    refine h1.trans (add_le_add le_rfl (mul_le_mul_right ?_ 2))
    have heq : (∫⁻ x in (U4 : Set _), ‖indΩ x‖ₑ) = volume (Ω ∩ ball c 4) := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖indΩ x‖ₑ) = Ω.indicator 1 by
          ext x; by_cases hx : x ∈ Ω <;> simp [indΩ, hx],
        lintegral_indicator_one hΩ, Measure.restrict_apply hΩ]
      rfl
    exact heq.le
  have hcoarea : (∫⁻ t in Ioo (0 : ℝ) 1, perimeter volume ⊤ {x | t < u x}) ≤
      totalVariationOn volume ⊤ u :=
    (setLIntegral_le_lintegral _ _).trans (totalVariationOn_eq_lintegral_perimeter hu_li).symm.le
  have hlevel (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal ((36 * Real.pi) ^ (1 / 3 : ℝ) * volume.real (Ω ∩ ball c 2) ^ (2 / 3 : ℝ)) ≤
        perimeter volume ⊤ {x | t < u x} := by
    have hsub_in : Ω ∩ ball c 2 ⊆ {x | t < u x} := fun x ⟨hxΩ, hxb⟩ ↦ by
      change t < ψ x * Ω.indicator 1 x
      have hψx : ψ x = 1 := hψ_1 (ball_subset_closedBall hxb)
      simp [hψx, hxΩ, ht.2]
    have hsub_out : {x | t < u x} ⊆ ball c 3 := fun x hx ↦ by
      change t < ψ x * Ω.indicator 1 x at hx
      refine hψ_supp fun h0 ↦ ?_
      rw [h0, zero_mul] at hx
      exact (ht.1.trans hx).false
    have hm_lvl : MeasurableSet {x | t < u x} :=
      measurableSet_lt measurable_const
        (hψ_cd.continuous.measurable.mul (measurable_const.indicator hΩ))
    have hfin_lvl : volume {x | t < u x} ≠ ⊤ :=
      ((measure_mono hsub_out).trans_lt measure_ball_lt_top).ne
    have hv_mono : volume.real (Ω ∩ ball c 2) ≤ volume.real {x | t < u x} :=
      measureReal_mono hsub_in hfin_lvl
    have hbp_mono : ballPerimeterOfVolume (volume.real (Ω ∩ ball c 2)) ≤
        ballPerimeterOfVolume (volume.real {x | t < u x}) := by
      rw [ballPerimeterOfVolume_def, ballPerimeterOfVolume_def]; gcongr
    calc ENNReal.ofReal
          ((36 * Real.pi) ^ (1 / 3 : ℝ) * volume.real (Ω ∩ ball c 2) ^ (2 / 3 : ℝ))
        = ENNReal.ofReal (ballPerimeterOfVolume (volume.real (Ω ∩ ball c 2))) := by
          rw [ballPerimeterOfVolume_def, max_eq_left measureReal_nonneg]
      _ ≤ ENNReal.ofReal (ballPerimeterOfVolume (volume.real {x | t < u x})) :=
          ENNReal.ofReal_le_ofReal hbp_mono
      _ ≤ perimeter volume ⊤ {x | t < u x} :=
          ballPerimeterOfVolume_le_perimeter hm_lvl.nullMeasurableSet hfin_lvl
  calc ENNReal.ofReal ((36 * Real.pi) ^ (1 / 3 : ℝ) * volume.real (Ω ∩ ball c 2) ^ (2 / 3 : ℝ))
      = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal
          ((36 * Real.pi) ^ (1 / 3 : ℝ) * volume.real (Ω ∩ ball c 2) ^ (2 / 3 : ℝ)) := by
        simp [Real.volume_Ioo]
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, perimeter volume ⊤ {x | t < u x} :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hlevel)
    _ ≤ perimeter volume U4 Ω + 2 * volume (Ω ∩ ball c 4) := hcoarea.trans htv_ub

/-- **Three-Dimensional Lattice-Ball Nucleation Lemma** (Lieb 1983; Frank–Lieb 2015): for every
Borel set `Ω ⊆ ℝ³` of finite positive volume and finite perimeter, there exists a center
`c ∈ ℝ³` such that `volume.real (Ω ∩ ball c 2)` is bounded below purely in terms of
`volume.real Ω` and `(perimeter volume ⊤ Ω).toReal`. -/
theorem exists_center_volume_inter_ball_ge
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    ∃ c : EuclideanSpace ℝ (Fin 3),
      ((36 * Real.pi) ^ (1 / 3 : ℝ) * volume.real Ω /
          (1024 * ((perimeter volume ⊤ Ω).toReal + 2 * volume.real Ω))) ^ 3 ≤
        volume.real (Ω ∩ ball c 2) := by
  set V := volume.real Ω
  set P := (perimeter volume ⊤ Ω).toReal
  set cP := (36 * Real.pi) ^ (1 / 3 : ℝ)
  have hV_pos : 0 < V := ENNReal.toReal_pos hpos.ne' hfin
  have hcP_pos : 0 < cP := by positivity
  set b := cP * V / (1024 * (P + 2 * V))
  have hb_pos : 0 < b := div_pos (by positivity) (mul_pos (by norm_num) (by positivity))
  by_contra! hall
  have hcov_vol : volume Ω ≤ ∑' m : Fin 3 → ℤ, volume (Ω ∩ ball (latticePt m) 2) := by
    have hcube_meas (m : Fin 3 → ℤ) : MeasurableSet (unitCube m) := by
      have heq : unitCube m = ⋂ i : Fin 3,
          ({x : EuclideanSpace ℝ (Fin 3) | (m i : ℝ) ≤ x i} ∩ {x | x i < (m i : ℝ) + 1}) := by
        ext x; simp [unitCube]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
          (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)
    have hcube_disj : Pairwise fun m₁ m₂ ↦ Disjoint (Ω ∩ unitCube m₁) (Ω ∩ unitCube m₂) := by
      intro m₁ m₂ hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      refine Set.disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ ?_
      have h1 := hx1 i; have h2 := hx2 i
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (m₁ i : ℝ) + 1 ≤ (m₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        linarith
      · have hle : (m₂ i : ℝ) + 1 ≤ (m₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith
    have hcube_union : (⋃ m : Fin 3 → ℤ, Ω ∩ unitCube m) = Ω := by
      ext x; simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx,
        fun hx ↦ ⟨fun i ↦ ⌊x i⌋, hx, fun i ↦ ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩⟩
    have hcube_sub (m : Fin 3 → ℤ) : unitCube m ⊆ ball (latticePt m) 2 := fun x hx ↦ by
      rw [mem_ball, dist_eq_norm]
      refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [latticePt, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      nlinarith
    calc volume Ω = volume (⋃ m : Fin 3 → ℤ, Ω ∩ unitCube m) := by rw [hcube_union]
      _ = ∑' m : Fin 3 → ℤ, volume (Ω ∩ unitCube m) :=
          measure_iUnion hcube_disj fun m ↦ hΩ.inter (hcube_meas m)
      _ ≤ ∑' m : Fin 3 → ℤ, volume (Ω ∩ ball (latticePt m) 2) :=
          tsum_le_tsum fun m ↦ measure_mono (inter_subset_inter_right Ω (hcube_sub m))
  have hterm (m : Fin 3 → ℤ) :
      ENNReal.ofReal cP * volume (Ω ∩ ball (latticePt m) 2) ≤
        ENNReal.ofReal b *
          (perimeter volume ⟨ball (latticePt m) 4, isOpen_ball⟩ Ω +
            2 * volume (Ω ∩ ball (latticePt m) 4)) := by
    let vm := volume.real (Ω ∩ ball (latticePt m) 2)
    have hfin_m : volume (Ω ∩ ball (latticePt m) 2) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hvm_lt : vm < b ^ 3 := hall (latticePt m)
    have hvm_nn : 0 ≤ vm := measureReal_nonneg
    have hvm_le : cP * vm ≤ b * (cP * vm ^ (2 / 3 : ℝ)) := by
      rcases eq_or_lt_of_le hvm_nn with h0 | hvm_pos
      · rw [← h0]; simp
      have h13 : vm ^ (1 / 3 : ℝ) ≤ b := by
        have hlt := Real.rpow_lt_rpow hvm_pos.le hvm_lt (by norm_num : (0 : ℝ) < 1 / 3)
        rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hb_pos.le] at hlt
        norm_num at hlt; exact hlt.le
      have hsplit_v : vm ^ (1 / 3 : ℝ) * vm ^ (2 / 3 : ℝ) = vm := by
        rw [← Real.rpow_add hvm_pos]; norm_num
      calc cP * vm = cP * (vm ^ (1 / 3 : ℝ) * vm ^ (2 / 3 : ℝ)) := by rw [hsplit_v]
        _ = vm ^ (1 / 3 : ℝ) * (cP * vm ^ (2 / 3 : ℝ)) := by ring
        _ ≤ b * (cP * vm ^ (2 / 3 : ℝ)) := by gcongr
    calc ENNReal.ofReal cP * volume (Ω ∩ ball (latticePt m) 2)
        = ENNReal.ofReal (cP * vm) := by
          rw [← ofReal_measureReal hfin_m, ← ENNReal.ofReal_mul hcP_pos.le]
      _ ≤ ENNReal.ofReal b * ENNReal.ofReal (cP * vm ^ (2 / 3 : ℝ)) := by
          rw [← ENNReal.ofReal_mul hb_pos.le]
          exact ENNReal.ofReal_le_ofReal hvm_le
      _ ≤ ENNReal.ofReal b *
            (perimeter volume ⟨ball (latticePt m) 4, isOpen_ball⟩ Ω +
              2 * volume (Ω ∩ ball (latticePt m) 4)) :=
          mul_le_mul_right (ball_two_isoperimetric_local_bound hΩ (latticePt m)) _
  obtain ⟨hsum_vol, hsum_per⟩ := tsum_ball_four_volume_and_perimeter_le hΩ
  have hcontra_enn : ENNReal.ofReal (cP * V) ≤ ENNReal.ofReal (cP * V / 2) := by
    have hP_eq : 512 * perimeter volume ⊤ Ω = ENNReal.ofReal (512 * P) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hP]
      congr 1; norm_num
    have hV_eq : 2 * (512 * volume Ω) = ENNReal.ofReal (1024 * V) := by
      rw [← mul_assoc, show (2 : ℝ≥0∞) * 512 = ENNReal.ofReal 1024 by norm_num,
        ENNReal.ofReal_mul (by norm_num), ofReal_measureReal hfin]
    calc ENNReal.ofReal (cP * V)
        = ENNReal.ofReal cP * volume Ω := by
          rw [ENNReal.ofReal_mul hcP_pos.le, ofReal_measureReal hfin]
      _ ≤ ENNReal.ofReal cP * ∑' m : Fin 3 → ℤ, volume (Ω ∩ ball (latticePt m) 2) :=
          mul_le_mul_right hcov_vol _
      _ = ∑' m : Fin 3 → ℤ, ENNReal.ofReal cP * volume (Ω ∩ ball (latticePt m) 2) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' m : Fin 3 → ℤ, ENNReal.ofReal b *
            (perimeter volume ⟨ball (latticePt m) 4, isOpen_ball⟩ Ω +
              2 * volume (Ω ∩ ball (latticePt m) 4)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal b *
            ((∑' m : Fin 3 → ℤ, perimeter volume ⟨ball (latticePt m) 4, isOpen_ball⟩ Ω) +
              2 * ∑' m : Fin 3 → ℤ, volume (Ω ∩ ball (latticePt m) 4)) := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          rw [tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal b * (512 * perimeter volume ⊤ Ω + 2 * (512 * volume Ω)) := by gcongr
      _ = ENNReal.ofReal (cP * V / 2) := by
          rw [hP_eq, hV_eq, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hb_pos.le]
          congr 1
          have hden : 1024 * (P + 2 * V) ≠ 0 := by positivity
          dsimp only [b]
          rw [div_mul_eq_mul_div, div_eq_iff hden]
          ring
  have hcontra := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcontra_enn
  linarith [mul_pos hcP_pos hV_pos]

end LatticeNucleation

/-! ### 2. Global Attainment of the Specific Binding Energy -/

section GlobalAttainment

private lemma abs_volume_real_sub_le_symmDiff
    {s t : Set (EuclideanSpace ℝ (Fin 3))} (hs_fin : volume s ≠ ⊤) (ht_fin : volume t ≠ ⊤) :
    |volume.real s - volume.real t| ≤ volume.real (s ∆ t) := by
  have hsd_fin : volume (s ∆ t) ≠ ⊤ :=
    ((measure_mono symmDiff_subset_union).trans_lt
      ((measure_union_le s t).trans_lt (ENNReal.add_lt_top.mpr ⟨hs_fin.lt_top, ht_fin.lt_top⟩))).ne
  have hside : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3))},
      volume A ≠ ⊤ → volume B ≠ ⊤ → volume (A ∆ B) ≠ ⊤ →
      volume.real A - volume.real B ≤ volume.real (A ∆ B) := fun {A B} hA hB hAB ↦ by
    have hAB_sub : volume (A \ B) ≤ volume (A ∆ B) := measure_mono subset_union_left
    have hd_fin : volume (A \ B) ≠ ⊤ := (hAB_sub.trans_lt hAB.lt_top).ne
    have h1 : volume A ≤ volume B + volume (A \ B) :=
      (measure_mono fun x hx ↦ by by_cases hxB : x ∈ B <;> simp [hx, hxB]).trans
        (measure_union_le B (A \ B))
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hd_fin⟩) h1
    rw [ENNReal.toReal_add hB hd_fin] at hr
    have hm := ENNReal.toReal_mono hAB hAB_sub
    simp only [measureReal_def] at *; linarith
  rw [abs_sub_le_iff]
  exact ⟨hside hs_fin ht_fin hsd_fin,
    symmDiff_comm s t ▸ hside ht_fin hs_fin (symmDiff_comm s t ▸ hsd_fin)⟩

private def radialSmoothWeight (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + 1)

private lemma radialSmoothWeight_props :
    ContDiff ℝ (⊤ : ℕ∞) radialSmoothWeight ∧
      (∀ x, ‖fderiv ℝ radialSmoothWeight x‖ ≤ 1) ∧
      (∀ t : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 3) | radialSmoothWeight x ≤ t}) ∧
      (∀ k : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin 3)) k ⊆
        {x | radialSmoothWeight x ≤ (k : ℝ) + 2}) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) radialSmoothWeight := by
    change ContDiff ℝ (⊤ : ℕ∞) fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖x‖ ^ 2 + 1)
    exact ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x ↦
      (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + 1).ne'
  have h1d_lip : LipschitzWith 1 (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) := by
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1))
        (s / Real.sqrt (s ^ 2 + 1)) s := by
      have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
      exact (hpoly.sqrt (by positivity : (0 : ℝ) < s ^ 2 + 1).ne').congr_deriv (by field_simp)
    refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hd s).differentiableAt) fun s ↦ ?_
    rw [(hd s).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    refine (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr ?_
    calc |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ ≤ Real.sqrt (s ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  have hnorm_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le x y
  have hlip : LipschitzWith 1 radialSmoothWeight := by
    change LipschitzWith 1 ((fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) ∘ fun x ↦ ‖x‖)
    simpa only [one_mul] using h1d_lip.comp hnorm_lip
  have hgrad (x : EuclideanSpace ℝ (Fin 3)) : ‖fderiv ℝ radialSmoothWeight x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  have hcpt (t : ℝ) : IsCompact {x : EuclideanSpace ℝ (Fin 3) | radialSmoothWeight x ≤ t} := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max t 0)).of_isClosed_subset
      (isClosed_le hcd.continuous continuous_const) fun x hx ↦ ?_
    change Real.sqrt (‖x‖ ^ 2 + 1) ≤ t at hx
    have ht_nn : 0 ≤ t := (Real.sqrt_nonneg _).trans hx
    have hsq : ‖x‖ ^ 2 + 1 ≤ t ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2)
    have hnorm : ‖x‖ ≤ t := (sq_le_sq₀ (norm_nonneg x) ht_nn).mp (by linarith)
    rw [mem_closedBall, dist_zero_right]
    exact hnorm.trans (le_max_left t 0)
  have hcb (k : ℕ) : closedBall (0 : EuclideanSpace ℝ (Fin 3)) k ⊆
      {x | radialSmoothWeight x ≤ (k : ℝ) + 2} := fun x hx ↦ by
    rw [mem_closedBall, dist_zero_right] at hx
    change Real.sqrt (‖x‖ ^ 2 + 1) ≤ (k : ℝ) + 2
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)]
    refine Real.sqrt_le_sqrt ?_
    have hxk : ‖x‖ ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact ⟨hcd, hgrad, hcpt, hcb⟩

private lemma liminf_add_le_of_tendsto_ennreal {c G : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞}
    (hc : Tendsto c atTop (𝓝 c₀)) (hc₀ : c₀ ≠ ⊤) :
    liminf (fun j ↦ c j + G j) atTop ≤ c₀ + liminf G atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hlt : c₀ < c₀ + δ := ENNReal.lt_add_right hc₀ (ENNReal.coe_pos.mpr hδ).ne'
  have hev : ∀ᶠ j in atTop, c j + G j ≤ (c₀ + δ) + G j :=
    (hc.eventually (Iio_mem_nhds hlt)).mono fun j hj ↦ add_le_add_left hj.le _
  have hmap : liminf (fun j ↦ (c₀ + δ) + G j) atTop = (c₀ + δ) + liminf G atTop :=
    (Monotone.map_limsInf_of_continuousAt
      (F := atTop.map G) (f := fun x : ℝ≥0∞ ↦ (c₀ + δ) + x)
      (fun _ _ h ↦ add_le_add_right h _) (continuous_const_add (c₀ + δ)).continuousAt
      (by isBoundedDefault) (by isBoundedDefault)).symm
  calc liminf (fun j ↦ c j + G j) atTop
      ≤ liminf (fun j ↦ (c₀ + δ) + G j) atTop := liminf_le_liminf hev
    _ = (c₀ + δ) + liminf G atTop := hmap
    _ = c₀ + liminf G atTop + δ := by ac_rfl

private lemma add_le_liminf_of_tendsto_ennreal {a b : ℕ → ℝ≥0∞} {b₀ : ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 b₀)) (hb₀ : b₀ ≠ ⊤) :
    liminf a atTop + b₀ ≤ liminf (fun j ↦ a j + b j) atTop := by
  rcases eq_or_ne b₀ 0 with rfl | hb₀_pos
  · simp only [add_zero]
    exact liminf_le_liminf (Eventually.of_forall fun _ ↦ le_self_add)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  by_cases hδ_ge : b₀ ≤ δ
  · calc liminf a atTop + b₀ ≤ liminf a atTop + δ := add_le_add_right hδ_ge _
      _ ≤ liminf (fun j ↦ a j + b j) atTop + δ :=
          add_le_add_left (liminf_le_liminf (Eventually.of_forall fun _ ↦ le_self_add)) _
  push Not at hδ_ge
  have hlt : b₀ - δ < b₀ := ENNReal.sub_lt_self hb₀ hb₀_pos (ENNReal.coe_pos.mpr hδ).ne'
  have hev : ∀ᶠ j in atTop, (b₀ - δ) + a j ≤ a j + b j :=
    (hb.eventually (Ioi_mem_nhds hlt)).mono fun j hj ↦ by
      rw [add_comm]; exact add_le_add_right hj.le _
  have hmap : (b₀ - δ) + liminf a atTop = liminf (fun j ↦ (b₀ - δ) + a j) atTop :=
    Monotone.map_limsInf_of_continuousAt
      (F := atTop.map a) (f := fun x : ℝ≥0∞ ↦ (b₀ - δ) + x)
      (fun _ _ h ↦ add_le_add_right h _) (continuous_const_add (b₀ - δ)).continuousAt
      (by isBoundedDefault) (by isBoundedDefault)
  calc liminf a atTop + b₀
      = liminf a atTop + ((b₀ - δ) + δ) := by rw [tsub_add_cancel_of_le hδ_ge.le]
    _ = ((b₀ - δ) + liminf a atTop) + δ := by ac_rfl
    _ = liminf (fun j ↦ (b₀ - δ) + a j) atTop + δ := by rw [hmap]
    _ ≤ liminf (fun j ↦ a j + b j) atTop + δ := add_le_add_left (liminf_le_liminf hev) _

private lemma liquidDropEnergy_le_liminf_add_of_symmDiff_tendsto
    {B : ℕ → Set (EuclideanSpace ℝ (Fin 3))} {B₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {G : ℕ → ℝ≥0∞}
    (hBm : ∀ j, MeasurableSet (B j)) (hB₀m : MeasurableSet B₀)
    (hB_vol : ∀ j, volume (B j) ≤ ENNReal.ofReal 192)
    (hB₀_vol : volume B₀ ≤ ENNReal.ofReal 192)
    (hconv : Tendsto (fun j ↦ volume (B j ∆ B₀)) atTop (𝓝 0))
    (hbound : ∀ j, liquidDropEnergy (B j) ≤ specificBindingEnergyENNReal * volume (B j) + G j) :
    liquidDropEnergy B₀ ≤ specificBindingEnergyENNReal * volume B₀ + liminf G atTop := by
  have hB_fin (j : ℕ) : volume (B j) ≠ ⊤ := (hB_vol j |>.trans_lt ENNReal.ofReal_lt_top).ne
  have hB₀_fin : volume B₀ ≠ ⊤ := (hB₀_vol.trans_lt ENNReal.ofReal_lt_top).ne
  have hsd_real : Tendsto (fun j ↦ volume.real (B j ∆ B₀)) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    rw [ENNReal.toReal_zero] at h1
    exact h1.congr fun _ ↦ rfl
  have hvol_real : Tendsto (fun j ↦ volume.real (B j)) atTop (𝓝 (volume.real B₀)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hsd_real)
    rw [Real.dist_eq]
    exact abs_volume_real_sub_le_symmDiff (hB_fin j) hB₀_fin
  have hvol_enn : Tendsto (fun j ↦ volume (B j)) atTop (𝓝 (volume B₀)) := by
    have h1 := ENNReal.tendsto_ofReal hvol_real
    rwa [ofReal_measureReal hB₀_fin, funext fun j ↦ ofReal_measureReal (hB_fin j)] at h1
  have hcoul_real : Tendsto (fun j ↦ coulombEnergyReal (B j)) atTop (𝓝 (coulombEnergyReal B₀)) := by
    let C := 2 * Real.pi * ballRadiusOfVolume 384 ^ 2
    have hC_lim : Tendsto (fun j ↦ C * volume.real (B j ∆ B₀)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsd_real.const_mul C
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hC_lim)
    rw [Real.dist_eq]
    have hvj : volume.real (B j) ≤ 192 := by
      simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB_vol j)
    have hv0 : volume.real B₀ ≤ 192 := by
      simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hB₀_vol
    have hR : ballRadiusOfVolume (volume.real (B j) + volume.real B₀) ≤
        ballRadiusOfVolume 384 := by
      rw [ballRadiusOfVolume_def, ballRadiusOfVolume_def]; gcongr; linarith
    refine (abs_coulombEnergyReal_sub_le (hBm j).nullMeasurableSet (hB_fin j)
      hB₀m.nullMeasurableSet hB₀_fin).trans ?_
    dsimp only [C]
    have := ballRadiusOfVolume_nonneg (volume.real (B j) + volume.real B₀)
    gcongr
  have hD₀_fin : coulombEnergy B₀ ≠ ⊤ := coulombEnergy_ne_top hB₀m.nullMeasurableSet hB₀_fin
  have hcoul_enn : Tendsto (fun j ↦ coulombEnergy (B j)) atTop (𝓝 (coulombEnergy B₀)) := by
    have h1 := ENNReal.tendsto_ofReal hcoul_real
    rwa [ofReal_coulombEnergyReal hD₀_fin,
      funext fun j ↦ ofReal_coulombEnergyReal
        (coulombEnergy_ne_top (hBm j).nullMeasurableSet (hB_fin j))] at h1
  have hP_lsc : perimeter volume ⊤ B₀ ≤ liminf (fun j ↦ perimeter volume ⊤ (B j)) atTop := by
    refine perimeter_le_liminf (Eventually.of_forall fun j ↦ (hBm j).nullMeasurableSet)
      hB₀m.nullMeasurableSet fun K _ _ ↦ ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ ↦ by positivity) (fun _ ↦ measure_mono inter_subset_left)
  have hE_lsc : liquidDropEnergy B₀ ≤ liminf (fun j ↦ liquidDropEnergy (B j)) atTop := by
    rw [liquidDropEnergy_def]
    exact (add_le_add_left hP_lsc _).trans (add_le_liminf_of_tendsto_ennreal hcoul_enn hD₀_fin)
  have hc_tendsto : Tendsto (fun j ↦ specificBindingEnergyENNReal * volume (B j)) atTop
      (𝓝 (specificBindingEnergyENNReal * volume B₀)) :=
    ENNReal.Tendsto.const_mul hvol_enn (Or.inr specificBindingEnergyENNReal_ne_top)
  have hc_fin : specificBindingEnergyENNReal * volume B₀ ≠ ⊤ :=
    ENNReal.mul_ne_top specificBindingEnergyENNReal_ne_top hB₀_fin
  calc liquidDropEnergy B₀
      ≤ liminf (fun j ↦ liquidDropEnergy (B j)) atTop := hE_lsc
    _ ≤ liminf (fun j ↦ specificBindingEnergyENNReal * volume (B j) + G j) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ ≤ specificBindingEnergyENNReal * volume B₀ + liminf G atTop :=
        liminf_add_le_of_tendsto_ennreal hc_tendsto hc_fin

/-- **Global Attainment of the Specific Binding Energy** (Frank–Lieb 2015, Theorem 1.1): there
exists a Borel subset `Ω ⊆ ℝ³` of positive finite Lebesgue measure minimizing specific liquid-drop
energy per unit volume: `liquidDropEnergy Ω = specificBindingEnergyENNReal * volume Ω`. -/
theorem exists_specificBindingEnergy_minimizer :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω ≠ ⊤ ∧
        liquidDropEnergy Ω = specificBindingEnergyENNReal * volume Ω := by
  have he_pos : 0 < specificBindingEnergy := specificBindingEnergy_pos
  set m₀ : ℝ := ((36 * Real.pi) ^ (1 / 3 : ℝ) / (1024 * (specificBindingEnergy + 3))) ^ 3
  have hm₀_pos : 0 < m₀ := by positivity
  have hmin_seq (n : ℕ) : ∃ A : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet A ∧ volume A ≤ ENNReal.ofReal 192 ∧ m₀ ≤ volume.real (A ∩ ball 0 2) ∧
        liquidDropEnergy A ≠ ⊤ ∧
        liquidDropEnergyReal A ≤
          specificBindingEnergy * volume.real A + 1 / ((n : ℝ) + 1) := by
    let δ : ℝ := 1 / (200 * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hδ_le_one : δ ≤ 1 := by
      dsimp only [δ]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hlt_inf : specificBindingEnergyENNReal <
        specificBindingEnergyENNReal + ENNReal.ofReal δ :=
      ENNReal.lt_add_right specificBindingEnergyENNReal_ne_top (ENNReal.ofReal_pos.mpr hδ).ne'
    rw [specificBindingEnergyENNReal_def] at hlt_inf
    obtain ⟨A₀, hlt1⟩ := iInf_lt_iff.mp hlt_inf
    obtain ⟨hA₀, hlt2⟩ := iInf_lt_iff.mp hlt1
    obtain ⟨hpos₀, hlt3⟩ := iInf_lt_iff.mp hlt2
    obtain ⟨hfin₀, hdiv_lt⟩ := iInf_lt_iff.mp hlt3
    have hrhs_fin : specificBindingEnergyENNReal + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨specificBindingEnergyENNReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hE₀_fin : liquidDropEnergy A₀ ≠ ⊤ := fun htop ↦
      hrhs_fin (top_le_iff.mp ((by rw [htop, ENNReal.top_div_of_ne_top hfin₀] :
        (⊤ : ℝ≥0∞) = liquidDropEnergy A₀ / volume A₀).trans_lt hdiv_lt).le)
    have hquot_real : liquidDropEnergyReal A₀ / volume.real A₀ ≤ specificBindingEnergy + δ := by
      have hto := ENNReal.toReal_mono hrhs_fin hdiv_lt.le
      rwa [ENNReal.toReal_div, ENNReal.toReal_add specificBindingEnergyENNReal_ne_top
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le, ← liquidDropEnergyReal_def,
        ← measureReal_def, ← specificBindingEnergy_def] at hto
    obtain ⟨A₁, hA₁, hpos₁, hv₁_enn, hE₁_fin, hle₁⟩ :=
      exists_volume_le_specificEnergy_le hA₀ hpos₀ hfin₀ hE₀_fin
    have hfin₁ : volume A₁ ≠ ⊤ := (hv₁_enn.trans_lt ENNReal.ofReal_lt_top).ne
    have hV₁_pos : 0 < volume.real A₁ := ENNReal.toReal_pos hpos₁.ne' hfin₁
    have hV₁_le : volume.real A₁ ≤ 192 := by
      simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hv₁_enn
    have hquot₁ : liquidDropEnergyReal A₁ / volume.real A₁ ≤ specificBindingEnergy + δ :=
      hle₁.trans hquot_real
    have hE₁_bound : liquidDropEnergyReal A₁ ≤
        specificBindingEnergy * volume.real A₁ + 1 / ((n : ℝ) + 1) := by
      have hmul := (div_le_iff₀ hV₁_pos).mp hquot₁
      have hδV : δ * volume.real A₁ ≤ 1 / ((n : ℝ) + 1) := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hP₁_fin : perimeter volume ⊤ A₁ ≠ ⊤ := fun htop ↦
      hE₁_fin (by rw [liquidDropEnergy_def, htop, top_add])
    have hP₁_le : (perimeter volume ⊤ A₁).toReal ≤
        (specificBindingEnergy + 1) * volume.real A₁ := by
      have h1 : (perimeter volume ⊤ A₁).toReal ≤ liquidDropEnergyReal A₁ := by
        rw [liquidDropEnergyReal_eq_add hP₁_fin
          (coulombEnergy_ne_top hA₁.nullMeasurableSet hfin₁)]
        linarith [coulombEnergyReal_nonneg A₁]
      have hmul := (div_le_iff₀ hV₁_pos).mp hquot₁
      linarith [mul_le_mul_of_nonneg_right hδ_le_one hV₁_pos.le]
    obtain ⟨c, hc⟩ := exists_center_volume_inter_ball_ge hA₁ hpos₁ hfin₁ hP₁_fin
    have hm₀_le_c : m₀ ≤ volume.real (A₁ ∩ ball c 2) := by
      have hbase : (36 * Real.pi) ^ (1 / 3 : ℝ) / (1024 * (specificBindingEnergy + 3)) ≤
          (36 * Real.pi) ^ (1 / 3 : ℝ) * volume.real A₁ /
            (1024 * ((perimeter volume ⊤ A₁).toReal + 2 * volume.real A₁)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hcP_nn : (0 : ℝ) ≤ (36 * Real.pi) ^ (1 / 3 : ℝ) := by positivity
        nlinarith
      exact (pow_le_pow_left₀ (by positivity) hbase 3).trans hc
    let A : Set (EuclideanSpace ℝ (Fin 3)) := (-c + ·) '' A₁
    have hA_meas : MeasurableSet A := by
      dsimp only [A]; rw [Set.image_add_left, neg_neg]
      exact hA₁.preimage (measurable_const_add c)
    have hA_vol : volume A = volume A₁ := by
      dsimp only [A]; rw [Set.image_add_left, neg_neg]
      exact measure_preimage_add volume c A₁
    have hA_E : liquidDropEnergy A = liquidDropEnergy A₁ :=
      liquidDropEnergy_image_add_left A₁ (-c)
    have hA_ball : volume.real (A ∩ ball 0 2) = volume.real (A₁ ∩ ball c 2) := by
      have himg : A ∩ ball 0 2 = (-c + ·) '' (A₁ ∩ ball c 2) := by
        ext x; simp only [A, mem_inter_iff, mem_image, mem_ball, dist_eq_norm, sub_zero]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hnorm⟩
          exact ⟨y, ⟨hy, by simpa [sub_eq_add_neg, add_comm] using hnorm⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hnorm⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, by simpa [sub_eq_add_neg, add_comm] using hnorm⟩
      rw [himg, Set.image_add_left, neg_neg, measureReal_def, measure_preimage_add volume c,
        ← measureReal_def]
    refine ⟨A, hA_meas, hA_vol ▸ hv₁_enn, hA_ball ▸ hm₀_le_c, hA_E ▸ hE₁_fin, ?_⟩
    simpa only [liquidDropEnergyReal_def, hA_E, measureReal_def, hA_vol] using hE₁_bound
  choose Bseq hB_meas hB_vol hB_ball hB_Efin hB_Ebound using hmin_seq
  let M_per : ℝ≥0 := ⟨192 * specificBindingEnergy + 1, by positivity⟩
  have hB_Pbound (n : ℕ) : perimeter volume ⊤ (Bseq n) ≤ (M_per : ℝ≥0∞) := by
    have hPfin : perimeter volume ⊤ (Bseq n) ≠ ⊤ := fun htop ↦
      hB_Efin n (by rw [liquidDropEnergy_def, htop, top_add])
    have hfin_n : volume (Bseq n) ≠ ⊤ := (hB_vol n |>.trans_lt ENNReal.ofReal_lt_top).ne
    have hv_n : volume.real (Bseq n) ≤ 192 := by
      simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB_vol n)
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1n : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hP_le : (perimeter volume ⊤ (Bseq n)).toReal ≤ 192 * specificBindingEnergy + 1 := by
      have hE_add := liquidDropEnergyReal_eq_add hPfin
        (coulombEnergy_ne_top (hB_meas n).nullMeasurableSet hfin_n)
      have hD_nn := coulombEnergyReal_nonneg (Bseq n)
      have := hB_Ebound n
      nlinarith
    rw [← ENNReal.ofReal_toReal hPfin, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hP_le
  obtain ⟨Ωlim, hΩlim_meas, φ, hφ_mono, hloc_conv⟩ :=
    exists_subseq_tendsto_measure_symmDiff_inter_of_perimeter_le (μ := volume) (Ω := ⊤)
      (fun n ↦ (hB_meas n).nullMeasurableSet)
      (fun K _ _ ↦ ⟨⊤, subset_univ K, le_rfl, M_per, hB_Pbound⟩)
  set A : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦ Bseq (φ j)
  set ε : ℕ → ℝ := fun j ↦ 1 / ((φ j : ℝ) + 1)
  have hε_pos (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp hφ_mono.tendsto_atTop
  have hsymm_inter (S : Set (EuclideanSpace ℝ (Fin 3))) (j : ℕ) :
      (A j ∩ S) ∆ (Ωlim ∩ S) = (A j ∆ Ωlim) ∩ S := by
    ext x; by_cases h1 : x ∈ A j <;> by_cases h2 : x ∈ Ωlim <;> by_cases h3 : x ∈ S <;>
      simp [mem_symmDiff, h1, h2, h3]
  have hvol_K_tendsto (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K) :
      Tendsto (fun j ↦ volume.real (A j ∩ K)) atTop (𝓝 (volume.real (Ωlim ∩ K))) := by
    have hconvK := hloc_conv K hK (subset_univ K)
    have hrealK : Tendsto (fun j ↦ volume.real ((A j ∩ K) ∆ (Ωlim ∩ K))) atTop (𝓝 0) := by
      simp_rw [hsymm_inter]
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconvK
      rw [ENNReal.toReal_zero] at h1
      exact h1.congr fun _ ↦ rfl
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hrealK)
    rw [Real.dist_eq]
    exact abs_volume_real_sub_le_symmDiff
      ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
      ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne
  have hΩlim_pos : 0 < volume Ωlim := by
    have hlim2 := hvol_K_tendsto (closedBall 0 2) (isCompact_closedBall 0 2)
    have hge : m₀ ≤ volume.real (Ωlim ∩ closedBall 0 2) :=
      ge_of_tendsto hlim2 <| Eventually.of_forall fun j ↦
        (hB_ball (φ j)).trans <| measureReal_mono
          (inter_subset_inter_right (A j) ball_subset_closedBall)
          ((measure_mono inter_subset_right).trans_lt
            (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).measure_lt_top).ne
    have hpos_cb : 0 < volume (Ωlim ∩ closedBall 0 2) :=
      pos_iff_ne_zero.mpr fun h0 ↦ (hm₀_pos.trans_le hge).ne' (by simp [measureReal_def, h0])
    exact hpos_cb.trans_le (measure_mono inter_subset_left)
  have hΩlim_vol_le : volume Ωlim ≤ ENNReal.ofReal 192 := by
    have hk_le (k : ℕ) : volume (Ωlim ∩ closedBall 0 k) ≤ ENNReal.ofReal 192 := by
      have hlimk := hvol_K_tendsto (closedBall 0 k) (isCompact_closedBall 0 k)
      have hr : volume.real (Ωlim ∩ closedBall 0 k) ≤ 192 :=
        le_of_tendsto hlimk <| Eventually.of_forall fun j ↦
          (measureReal_mono inter_subset_left
            (hB_vol (φ j) |>.trans_lt ENNReal.ofReal_lt_top).ne).trans
            (by simpa [measureReal_def] using
              ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB_vol (φ j)))
      rw [← ofReal_measureReal
        ((measure_mono inter_subset_right).trans_lt
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) k).measure_lt_top).ne]
      exact ENNReal.ofReal_le_ofReal hr
    have hunion : (⋃ k : ℕ, Ωlim ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) k) = Ωlim := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
        let ⟨k, hk⟩ := exists_nat_ge ‖x‖; ⟨k, hx, hk⟩⟩
    have hmono_k : Monotone fun k : ℕ ↦ Ωlim ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) k :=
      fun k₁ k₂ hle ↦ inter_subset_inter_right Ωlim
        (closedBall_subset_closedBall (Nat.cast_le.mpr hle))
    rw [← hunion]
    exact le_of_tendsto (tendsto_measure_iUnion_atTop hmono_k) (Eventually.of_forall hk_le)
  have hΩlim_fin : volume Ωlim ≠ ⊤ := (hΩlim_vol_le.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hg_cd, hg_grad, hg_cpt, hg_cb⟩ := radialSmoothWeight_props
  let S : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun t ↦ {x | radialSmoothWeight x ≤ t}
  have hS_meas (t : ℝ) : MeasurableSet (S t) := (hg_cpt t).measurableSet
  have hrad_cut (j : ℕ) : ∃ m : ℝ → ℝ,
      Measurable m ∧ (∀ t, 0 ≤ m t) ∧ Integrable m volume ∧ ∫ t, m t ≤ 384 ∧
      ∀ᵐ t : ℝ, liquidDropEnergy (A j ∩ S t) ≤
        specificBindingEnergyENNReal * volume (A j ∩ S t) +
          ENNReal.ofReal (ε j + m t) := by
    have hAj_fin : volume (A j) ≠ ⊤ := (hB_vol (φ j) |>.trans_lt ENNReal.ofReal_lt_top).ne
    have hAj_P : perimeter volume ⊤ (A j) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hB_Efin (φ j) (by rw [liquidDropEnergy_def, htop, top_add])
    have hg_int : IntegrableOn (fun x ↦ ‖fderiv ℝ radialSmoothWeight x‖) (A j) volume :=
      (integrableOn_const hAj_fin (C := (1 : ℝ))).mono'
        (hg_cd.continuous_fderiv (by simp)).norm.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg_grad x)
    obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ :=
      PaperLib.Geometry.MeasureTheory.exists_integrable_perimeter_sublevel_add_superlevel_le
        (hB_meas (φ j)).nullMeasurableSet hAj_P hg_cd hg_int
    have hint_le : 2 * ∫ x in A j, ‖fderiv ℝ radialSmoothWeight x‖ ≤ 384 := by
      have h1 : ∫ x in A j, ‖fderiv ℝ radialSmoothWeight x‖ ≤ volume.real (A j) := by
        calc ∫ x in A j, ‖fderiv ℝ radialSmoothWeight x‖
            ≤ ∫ _ in A j, (1 : ℝ) := setIntegral_mono_ae_restrict hg_int
              (integrableOn_const hAj_fin) (Eventually.of_forall hg_grad)
          _ = volume.real (A j) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      have hvj : volume.real (A j) ≤ 192 := by
        simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB_vol (φ j))
      linarith
    refine ⟨m, hm1, hm2, hm3, hm4.trans hint_le, hm5.mono fun t ⟨hP_in, hP_out, hP_add⟩ ↦ ?_⟩
    set Ain := A j ∩ S t
    set Aout := A j ∩ {x | t < radialSmoothWeight x}
    have hm_in : MeasurableSet Ain := (hB_meas (φ j)).inter (hS_meas t)
    have hm_out : MeasurableSet Aout :=
      (hB_meas (φ j)).inter (measurableSet_lt measurable_const hg_cd.continuous.measurable)
    have hfin_in : volume Ain ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hAj_fin.lt_top).ne
    have hfin_out : volume Aout ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hAj_fin.lt_top).ne
    have hd_io : Disjoint Ain Aout :=
      disjoint_left.mpr fun x h1 h2 ↦
        not_lt_of_ge (show radialSmoothWeight x ≤ t from h1.2)
          (show t < radialSmoothWeight x from h2.2)
    have hu_io : Ain ∪ Aout = A j := by
      ext x; simp only [Ain, Aout, S, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ (le_or_gt (radialSmoothWeight x) t).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
    have hv_sum : volume.real Ain + volume.real Aout = volume.real (A j) := by
      rw [← measureReal_union hd_io hm_out hfin_in hfin_out, hu_io]
    have hD_in : coulombEnergy Ain ≠ ⊤ := coulombEnergy_ne_top hm_in.nullMeasurableSet hfin_in
    have hD_out : coulombEnergy Aout ≠ ⊤ := coulombEnergy_ne_top hm_out.nullMeasurableSet hfin_out
    have hD_Aj : coulombEnergy (A j) ≠ ⊤ :=
      coulombEnergy_ne_top (hB_meas (φ j)).nullMeasurableSet hAj_fin
    have hD_le : coulombEnergyReal Ain + coulombEnergyReal Aout ≤ coulombEnergyReal (A j) := by
      have hinter0 : volume (Ain ∩ Aout) = 0 := by
        rw [hd_io.eq_bot, bot_eq_empty, measure_empty]
      have hJ_fin := coulombInteraction_ne_top hm_in.nullMeasurableSet hfin_in
        hm_out.nullMeasurableSet hfin_out
      have hsplit : coulombEnergyReal (A j) =
          coulombEnergyReal Ain + coulombEnergyReal Aout +
            (coulombInteraction Ain Aout).toReal := by
        rw [coulombEnergyReal_def, ← hu_io, coulombEnergy_union hm_out.nullMeasurableSet hinter0,
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hD_in, hD_out⟩) hJ_fin,
          ENNReal.toReal_add hD_in hD_out, ← coulombEnergyReal_def, ← coulombEnergyReal_def]
      linarith [ENNReal.toReal_nonneg (a := coulombInteraction Ain Aout)]
    have hE_out_lb : specificBindingEnergy * volume.real Aout ≤ liquidDropEnergyReal Aout :=
      specificBindingEnergy_mul_volume_real_le hm_out hfin_out hP_out.ne
    have hE_in_real : liquidDropEnergyReal Ain ≤
        specificBindingEnergy * volume.real Ain + (ε j + m t) := by
      have h1 := liquidDropEnergyReal_eq_add hP_in.ne hD_in
      have h2 := liquidDropEnergyReal_eq_add hP_out.ne hD_out
      have h3 := liquidDropEnergyReal_eq_add hAj_P.ne hD_Aj
      have h4 := hB_Ebound (φ j)
      change liquidDropEnergyReal (A j) ≤
        specificBindingEnergy * volume.real (A j) + ε j at h4
      change (perimeter volume ⊤ Ain).toReal + (perimeter volume ⊤ Aout).toReal ≤
        (perimeter volume ⊤ (A j)).toReal + m t at hP_add
      rw [← hv_sum, mul_add] at h4
      linarith
    have hE_in_fin : liquidDropEnergy Ain ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hP_in.ne, hD_in⟩
    rw [← ofReal_liquidDropEnergyReal hE_in_fin, ← ofReal_specificBindingEnergy,
      ← ofReal_measureReal hfin_in, ← ENNReal.ofReal_mul he_pos.le,
      ← ENNReal.ofReal_add (by positivity) (add_nonneg (hε_pos j).le (hm2 t))]
    exact ENNReal.ofReal_le_ofReal hE_in_real
  choose m hm_meas hm_nn hm_int hm_le hae_cut using hrad_cut
  have hae_all : ∀ᵐ t : ℝ, ∀ j : ℕ, liquidDropEnergy (A j ∩ S t) ≤
      specificBindingEnergyENNReal * volume (A j ∩ S t) + ENNReal.ofReal (ε j + m j t) :=
    ae_all_iff.mpr hae_cut
  have hex_tk (k : ℕ) : ∃ t : ℝ, (k : ℝ) + 2 < t ∧
      liquidDropEnergy (Ωlim ∩ S t) ≤
        specificBindingEnergyENNReal * volume (Ωlim ∩ S t) +
          ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    set T : ℝ := (k : ℝ) + 2
    set L : ℝ := 800 * ((k : ℝ) + 1)
    have hL_pos : 0 < L := by positivity
    let G : ℕ → ℝ → ℝ≥0∞ := fun j t ↦ ENNReal.ofReal (ε j + m j t)
    have hG_meas (j : ℕ) : Measurable (G j) :=
      ENNReal.measurable_ofReal.comp ((hm_meas j).const_add (ε j))
    have hG_int_ub (j : ℕ) :
        ∫⁻ t in Ioo T (T + L), G j t ≤ ENNReal.ofReal (L * ε j + 384) := by
      have hsplit_t (t : ℝ) : G j t = ENNReal.ofReal (ε j) + ENNReal.ofReal (m j t) :=
        ENNReal.ofReal_add (hε_pos j).le (hm_nn j t)
      simp_rw [hsplit_t]
      rw [lintegral_add_left measurable_const]
      have h1 : (∫⁻ _ in Ioo T (T + L), ENNReal.ofReal (ε j)) = ENNReal.ofReal (L * ε j) := by
        rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left,
          ← ENNReal.ofReal_mul (hε_pos j).le, mul_comm]
      have h2 : (∫⁻ t in Ioo T (T + L), ENNReal.ofReal (m j t)) ≤ ENNReal.ofReal 384 := by
        calc ∫⁻ t in Ioo T (T + L), ENNReal.ofReal (m j t)
            ≤ ∫⁻ t, ENNReal.ofReal (m j t) := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (∫ t, m j t) :=
              (ofReal_integral_eq_lintegral_ofReal (hm_int j) (ae_of_all _ (hm_nn j))).symm
          _ ≤ ENNReal.ofReal 384 := ENNReal.ofReal_le_ofReal (hm_le j)
      rw [h1, ENNReal.ofReal_add (by positivity) (by norm_num)]
      exact add_le_add le_rfl h2
    have hrhs_lim : Tendsto (fun j ↦ ENNReal.ofReal (L * ε j + 384)) atTop
        (𝓝 (ENNReal.ofReal 384)) := by
      refine ENNReal.tendsto_ofReal ?_
      simpa only [mul_zero, zero_add] using (hε_tendsto.const_mul L).add_const (384 : ℝ)
    have hfatou : (∫⁻ t in Ioo T (T + L), liminf (fun j ↦ G j t) atTop) ≤
        ENNReal.ofReal 384 :=
      (lintegral_liminf_le hG_meas).trans
        ((liminf_le_liminf (Eventually.of_forall hG_int_ub)).trans_eq hrhs_lim.liminf_eq)
    have hnot_big : ¬ ∀ᵐ t ∂volume.restrict (Ioo T (T + L)),
        ENNReal.ofReal (800 / L) < liminf (fun j ↦ G j t) atTop := by
      intro hall_big
      have hlb : ENNReal.ofReal 800 ≤
          ∫⁻ t in Ioo T (T + L), liminf (fun j ↦ G j t) atTop := by
        calc ENNReal.ofReal 800
            = ENNReal.ofReal (800 / L) * volume (Ioo T (T + L)) := by
              rw [Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity),
                div_mul_cancel₀ _ hL_pos.ne']
          _ = ∫⁻ _ in Ioo T (T + L), ENNReal.ofReal (800 / L) := by rw [setLIntegral_const]
          _ ≤ ∫⁻ t in Ioo T (T + L), liminf (fun j ↦ G j t) atTop :=
              lintegral_mono_ae (hall_big.mono fun _ h ↦ h.le)
      have hcontra := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hlb.trans hfatou)
      norm_num at hcontra
    have hex_good : ∃ t ∈ Ioo T (T + L),
        liminf (fun j ↦ G j t) atTop ≤ ENNReal.ofReal (800 / L) ∧
        ∀ j : ℕ, liquidDropEnergy (A j ∩ S t) ≤
          specificBindingEnergyENNReal * volume (A j ∩ S t) + G j t := by
      by_contra! hall_bad
      refine hnot_big ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_all]
        with t htIoo htall
      by_contra! hle
      obtain ⟨j, hj⟩ := hall_bad t htIoo hle
      exact not_le_of_gt hj (htall j)
    obtain ⟨t, htIoo, hliminf_t, hbound_t⟩ := hex_good
    have h800L : 800 / L = 1 / ((k : ℝ) + 1) := by
      dsimp only [L]; field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
    rw [h800L] at hliminf_t
    have hconv_t : Tendsto (fun j ↦ volume ((A j ∩ S t) ∆ (Ωlim ∩ S t))) atTop (𝓝 0) := by
      simp_rw [hsymm_inter]
      exact hloc_conv (S t) (hg_cpt t) (subset_univ _)
    have hpass := liquidDropEnergy_le_liminf_add_of_symmDiff_tendsto
      (fun j ↦ (hB_meas (φ j)).inter (hS_meas t)) (hΩlim_meas.inter (hS_meas t))
      (fun j ↦ (measure_mono inter_subset_left).trans (hB_vol (φ j)))
      ((measure_mono inter_subset_left).trans hΩlim_vol_le)
      hconv_t hbound_t
    exact ⟨t, htIoo.1, hpass.trans (add_le_add_right hliminf_t _)⟩
  choose tseq ht_gt ht_bound using hex_tk
  have hconv_final : Tendsto (fun k ↦ volume ((Ωlim ∩ S (tseq k)) ∆ Ωlim)) atTop (𝓝 0) := by
    have hsub_k (k : ℕ) : (Ωlim ∩ S (tseq k)) ∆ Ωlim ⊆ Ωlim \ closedBall 0 k := by
      intro x hx
      have hxs : x ∈ Ωlim \ S (tseq k) := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact False.elim (h2 h1.1)
        · exact ⟨h1, fun hs ↦ h2 ⟨h1, hs⟩⟩
      exact ⟨hxs.1, fun hcb ↦ hxs.2 ((hg_cb k hcb).trans (ht_gt k).le)⟩
    have hrem_tendsto : Tendsto (fun k : ℕ ↦ volume (Ωlim \ closedBall 0 k)) atTop (𝓝 0) := by
      have hanti : Antitone fun k : ℕ ↦ Ωlim \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) k :=
        fun k₁ k₂ hle ↦ sdiff_subset_sdiff Subset.rfl
          (closedBall_subset_closedBall (Nat.cast_le.mpr hle))
      have hempty : (⋂ k : ℕ, Ωlim \ closedBall (0 : EuclideanSpace ℝ (Fin 3)) k) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        rw [mem_iInter] at hx
        obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
        exact (hx k).2 (by rwa [mem_closedBall, dist_zero_right])
      have hlim := tendsto_measure_iInter_atTop
        (fun k ↦ (hΩlim_meas.diff measurableSet_closedBall).nullMeasurableSet) hanti
        ⟨0, ((measure_mono sdiff_subset).trans_lt hΩlim_fin.lt_top).ne⟩
      rwa [hempty, measure_empty] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem_tendsto
      (fun _ ↦ by positivity) fun k ↦ measure_mono (hsub_k k)
  have hlim_zero : liminf (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop = 0 := by
    have ht0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact ht0.liminf_eq
  have hfinal_le : liquidDropEnergy Ωlim ≤ specificBindingEnergyENNReal * volume Ωlim := by
    have h1 := liquidDropEnergy_le_liminf_add_of_symmDiff_tendsto
      (fun k ↦ hΩlim_meas.inter (hS_meas (tseq k))) hΩlim_meas
      (fun k ↦ (measure_mono inter_subset_left).trans hΩlim_vol_le)
      hΩlim_vol_le hconv_final ht_bound
    rwa [hlim_zero, add_zero] at h1
  exact ⟨Ωlim, hΩlim_meas, hΩlim_pos, hΩlim_fin,
    le_antisymm hfinal_le (specificBindingEnergyENNReal_mul_volume_le hΩlim_meas hΩlim_fin)⟩

end GlobalAttainment

end PaperLib.LiquidDrop
