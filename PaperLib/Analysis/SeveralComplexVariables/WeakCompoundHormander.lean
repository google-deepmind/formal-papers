module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundApriori
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundMollifier
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProjection
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import PaperLib.Analysis.SeveralComplexVariablesDbar.SmoothExhaustion
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeakCompactness
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Unweighted `L²` Distributional `∂̄`-Solvability on Bounded Pseudoconvex Domains

This module establishes unweighted square-integrable distributional `∂̄`-solvability on bounded
pseudoconvex open sets `D ⊆ EuclideanSpace ℂ (Fin n)` for arbitrary weakly `∂̄`-closed `L²`
`(0, q + 1)`-forms, without any smoothness or continuity hypothesis on the data form
(Hörmander 1965, *Acta Math.* 113; Chen–Shaw 2001, Theorem 4.3.4; Straube 2010, Theorem 2.9).

On `U = piEquiv n '' D` with `D ⊆ Metric.ball c R`, choosing the nonnegative shifted quadratic
base weight `ρ̃(z) = ‖(piEquiv n).symm z - c‖²` ensures that for every nonnegative smooth convex
ramp `r` of a strictly plurisubharmonic exhaustion `Ψ̃`, the middle weight `φ₂ = ρ̃ + r ∘ Ψ̃` is
nonnegative on `U`, so `exp(-φ₂) ≤ 1` and every `L²(U)` form belongs directly to `L²(U, φ₂)`
without continuous local growth bounds. Combining orthogonal projection onto weakly `∂̄`-closed
forms, the fixed-level three-weight compound curvature inequality with exact slice multiplicity
`q + 1`, Riesz representation, and diagonal weak `L²_loc` extraction yields a distributional
solution in `L²(U)` with energy bounded by `(2 * exp(R²) / (q + 1))` times the `L²(U)` norm
squared of the data.

## Main declarations

* `Complex.exists_weak_dbar_l2_of_subset_ball_of_isPseudoconvex`: unweighted `L²` distributional
  `∂̄`-existence on `U = piEquiv n '' D` for a pseudoconvex open set `D ⊆ Metric.ball c R`
  with explicit constant `2 * Real.exp (R ^ 2) / (q + 1 : ℝ)`.
* `Complex.exists_weak_dbar_l2_of_isBounded_of_isPseudoconvex`: uniform unweighted `L²`
  distributional `∂̄`-solvability on any bounded pseudoconvex open set
  `D ⊆ EuclideanSpace ℂ (Fin n)` with a domain-dependent constant `C > 0` independent of the data.
* `Complex.exists_nonzero_weak_dbar_l2_unitBall_fin_two`: concrete witness on the unit ball in
  `EuclideanSpace ℂ (Fin 2)` producing a genuinely nonzero `L²` distributional `∂̄`-solution.

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace Complex

private abbrev FormIdxW (n k : ℕ) :=
  {I : Finset (Fin n) // I ∈ powersetCard k (Finset.univ : Finset (Fin n))}

/-! ### Exact Multiplicity Identity for Quadratic Compound Curvature -/

private lemma sum_norm_sq_signedFormSlice {n q : ℕ}
    (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2 =
      (q + 1 : ℝ) *
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 := by
  classical
  have hterm (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n)))
      (j : Fin n) :
      ‖signedFormSlice g K z j‖ ^ 2 =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          if j ∉ K ∧ insert j K = I then ‖g I z‖ ^ 2 else 0 := by
    by_cases hj : j ∈ K
    · rw [signedFormSlice_of_mem _ _ hj]
      simp [hj]
    · rw [signedFormSlice_of_notMem _ _ hj, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul]
      have hImem : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem hj, (Finset.mem_powersetCard.1 hK).2]⟩
      rw [Finset.sum_eq_single (insert j K)
        (fun I _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd hImem h)]
      simp [hj]
  calc ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∑ j : Fin n, ‖signedFormSlice g K z j‖ ^ 2
      = ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∑ j : Fin n, ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            if j ∉ K ∧ insert j K = I then ‖g I z‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun K hK ↦ Finset.sum_congr rfl fun j _ ↦ hterm K hK j
    _ = ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∑ j : Fin n, ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            if j ∉ K ∧ insert j K = I then ‖g I z‖ ^ 2 else 0 := by
        simp_rw [Finset.sum_comm (s := Finset.univ)
          (t := powersetCard (q + 1) (Finset.univ : Finset (Fin n)))]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          (q + 1 : ℝ) * ‖g I z‖ ^ 2 := by
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hI_card : I.card = q + 1 := (Finset.mem_powersetCard.1 hI).2
        have hj_eval (j : Fin n) :
            (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
              if j ∉ K ∧ insert j K = I then ‖g I z‖ ^ 2 else 0) =
              if j ∈ I then ‖g I z‖ ^ 2 else 0 := by
          by_cases hjI : j ∈ I
          · have hKmem : I.erase j ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_erase_of_mem hjI, hI_card]; rfl⟩
            rw [Finset.sum_eq_single (I.erase j)
              (fun K _ hne ↦ by
                split_ifs with hc
                · exact absurd (by rw [← hc.2, Finset.erase_insert hc.1] : K = I.erase j) hne
                · rfl)
              (fun h ↦ absurd hKmem h)]
            simp [hjI, Finset.insert_erase hjI]
          · simp only [hjI, ↓reduceIte]
            refine Finset.sum_eq_zero fun K _ ↦ ?_
            split_ifs with hc
            · exact absurd (hc.2 ▸ Finset.mem_insert_self j K) hjI
            · rfl
        simp_rw [hj_eval, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, hI_card, Nat.cast_add, Nat.cast_one]
    _ = (q + 1 : ℝ) *
          ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 := by
        rw [Finset.mul_sum]

private lemma shiftedNormSq_c2_and_levi {n : ℕ} (c : EuclideanSpace ℂ (Fin n)) :
    let ρt : (Fin n → ℂ) → ℝ := fun z ↦ ‖(piEquiv n).symm z - c‖ ^ 2
    ContDiff ℝ ∞ ρt ∧
      (∀ z : Fin n → ℂ, 0 ≤ ρt z) ∧
      ∀ z w : Fin n → ℂ, (leviForm ρt z w w).re = ∑ j : Fin n, ‖w j‖ ^ 2 := by
  intro ρt
  let g : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := fun z ↦ (piEquiv n).symm z - c
  let f : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hg_sm : ContDiff ℂ ∞ g :=
    (piEquiv n).symm.toContinuousLinearMap.contDiff.sub contDiff_const
  have hf_sm : ContDiff ℝ ∞ f := contDiff_norm_sq ℂ
  have hρt_sm : ContDiff ℝ ∞ ρt := hf_sm.comp (hg_sm.restrict_scalars ℝ)
  refine ⟨hρt_sm, fun _ ↦ sq_nonneg _, fun z w ↦ ?_⟩
  have hfg : HasFDerivAt g (piEquiv n).symm.toContinuousLinearMap z :=
    (piEquiv n).symm.toContinuousLinearMap.hasFDerivAt.sub_const c
  have hcomp := TauCeti.leviForm_comp_apply (f := f) (g := g) (b := z)
    (hf_sm.contDiffAt.of_le (by simp)) (hg_sm.contDiffAt.of_le (by simp)) w w
  rw [hfg.fderiv, TauCeti.leviForm_norm_sq] at hcomp
  change (leviForm (f ∘ g) z w w).re = ∑ j : Fin n, ‖w j‖ ^ 2
  rw [hcomp]
  change RCLike.re ⟪(piEquiv n).symm w, (piEquiv n).symm w⟫_ℂ = ∑ j : Fin n, ‖w j‖ ^ 2
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.norm_sq_eq]
  rfl

/-! ### Fixed-Threshold Three-Weight Solvability for `L²` Data with Shifted Quadratic Weight -/

private lemma exists_weak_dbar_three_weight_quadratic {n q : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {Ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hΨ_sm : ContDiffOn ℝ ∞ Ψ D)
    (hΨ_levi : ∀ z ∈ D, ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ ^ 2 ≤ (leviForm Ψ z w w).re)
    (hΨ_cpt : ∀ s : ℝ, IsCompact {z ∈ D | Ψ z ≤ s})
    (c : EuclideanSpace ℂ (Fin n))
    {vt : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hvt_mem : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (vt I) 2 ((piMeasure n).restrict (piEquiv n '' D)))
    (hvt_cl : HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' D) (q + 1) vt 0)
    (k : ℕ) :
    let U : Set (Fin n → ℂ) := piEquiv n '' D
    let ρt : (Fin n → ℂ) → ℝ := fun z ↦ ‖(piEquiv n).symm z - c‖ ^ 2
    let Ψt : (Fin n → ℂ) → ℝ := Ψ ∘ (piEquiv n).symm
    ∃ (φ₁ : (Fin n → ℂ) → ℝ) (u : Finset (Fin n) → (Fin n → ℂ) → ℂ),
      ContinuousOn φ₁ U ∧
      (∀ z ∈ U, ρt z ≤ φ₁ z) ∧
      (∀ z ∈ U, Ψt z ≤ (k : ℝ) → φ₁ z = ρt z) ∧
      HasWeakDelBarFormOn (piMeasure n) U q u vt ∧
      (∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-φ₁ z)) U (piMeasure n)) ∧
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂(piMeasure n) ≤
        (2 / (q + 1 : ℝ)) *
          ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            ∫ z in U, ‖vt I z‖ ^ 2 ∂(piMeasure n) := by
  classical
  intro U ρt Ψt
  let μ := piMeasure n
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD
  have hmap_symm : MapsTo (piEquiv n).symm U D := by
    rintro z ⟨w, hw, rfl⟩; simpa using hw
  have hΨt_sm : ContDiffOn ℝ ∞ Ψt U :=
    hΨ_sm.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
      hmap_symm
  obtain ⟨hρt_sm, hρt_nn, hρt_levi⟩ := shiftedNormSq_c2_and_levi c
  have hρt_c2 : ContDiffOn ℝ 2 ρt U := (hρt_sm.of_le (by simp)).contDiffOn
  have hΨt_levi (z : Fin n → ℂ) (hz : z ∈ U) (w : Fin n → ℂ) :
      ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (leviForm Ψt z w w).re := by
    have hzD : (piEquiv n).symm z ∈ D := hmap_symm hz
    have hcomp := TauCeti.leviForm_comp_apply (f := Ψ) (g := (piEquiv n).symm) (b := z)
      ((hΨ_sm.contDiffAt (hD.mem_nhds hzD)).of_le (by simp))
      ((piEquiv n).symm.toContinuousLinearMap.contDiff.contDiffAt) w w
    rw [show fderiv ℂ (⇑(piEquiv n).symm) z = (piEquiv n).symm.toContinuousLinearMap from
      (piEquiv n).symm.toContinuousLinearMap.fderiv] at hcomp
    have hnorm : ‖(piEquiv n).symm w‖ ^ 2 = ∑ j : Fin n, ‖w j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hle := hΨ_levi ((piEquiv n).symm z) hzD ((piEquiv n).symm w)
    rw [hnorm] at hle
    change ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (leviForm (Ψ ∘ (piEquiv n).symm) z w w).re
    rwa [hcomp]
  let Kset (m : ℕ) : Set (Fin n → ℂ) := {z ∈ U | Ψt z ≤ (m : ℝ)}
  let Oset (m : ℕ) : Set (Fin n → ℂ) := {z ∈ U | Ψt z < (m : ℝ)}
  have hK_cpt (m : ℕ) : IsCompact (Kset m) := by
    have heq : Kset m = piEquiv n '' {w ∈ D | Ψ w ≤ (m : ℝ)} := by
      ext z
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hle⟩
        exact ⟨w, ⟨hw, by simpa [Ψt] using hle⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hle⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by simpa [Ψt] using hle⟩
    rw [heq]
    exact (hΨ_cpt m).image (piEquiv n).continuous
  have hK_sub (m : ℕ) : Kset m ⊆ U := fun _ hz ↦ hz.1
  have hO_open (m : ℕ) : IsOpen (Oset m) :=
    hΨt_sm.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hK_sub_O (m : ℕ) : Kset m ⊆ Oset (m + 1) := fun z ⟨hzU, hle⟩ ↦
    ⟨hzU, by push_cast; linarith⟩
  have hη_ex (m : ℕ) : ∃ η : (Fin n → ℂ) → ℝ,
      ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ z ∈ Kset m, η =ᶠ[𝓝 z] 1) ∧ HasCompactSupport η ∧ tsupport η ⊆ Oset (m + 1) := by
    obtain ⟨η, hsm, h01, hone, hcpt, hts⟩ :=
      (hK_cpt m).exists_contDiff_cutoff_eventuallyEq_one (hO_open (m + 1)) (hK_sub_O m)
    exact ⟨η, hsm, fun z ↦ h01 (mem_range_self z), hone, hcpt, hts⟩
  choose η hη_sm hη_01 hη_one hη_cpt hη_ts using hη_ex
  let ηC (m : ℕ) (z : Fin n → ℂ) : ℂ := (η m z : ℂ)
  have hSη_ex (m : ℕ) : ∃ S : ℝ, 0 ≤ S ∧
      ∀ z : Fin n → ℂ,
        ∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2) ≤ S := by
    let F (z : Fin n → ℂ) : ℝ :=
      ∑ j : Fin n, (‖dbarC (ηC m) j z‖ ^ 2 + ‖wderivC (ηC m) j z‖ ^ 2)
    have hηC_sm : ContDiff ℝ ∞ (ηC m) := Complex.ofRealCLM.contDiff.comp (hη_sm m)
    have hF_cont : Continuous F := by
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have d := (hηC_sm.of_le (by simp)).continuous_fderiv one_ne_zero
      have hc1 : Continuous fun z ↦ dbarC (ηC m) j z := by
        simp only [dbarC_def, conjWirtingerDeriv_apply]
        exact (((d.clm_apply continuous_const).add
          ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
      have hc2 : Continuous fun z ↦ wderivC (ηC m) j z := by
        simp only [wderivC_def, wirtingerDeriv_apply]
        exact (((d.clm_apply continuous_const).sub
          ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
      exact (hc1.norm.pow 2).add (hc2.norm.pow 2)
    obtain ⟨B, hB⟩ := (hη_cpt m).exists_bound_of_continuousOn hF_cont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ tsupport (η m)
    · have hnn : 0 ≤ F z := Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact (Real.norm_of_nonneg hnn ▸ hB z hz).trans (le_max_left _ _)
    · have h0 : ηC m =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 hz).mono fun y hy ↦ by simp [ηC, hy]
      have hFz0 : F z = 0 := Finset.sum_eq_zero fun j _ ↦ by
        simp [dbarC_def, wderivC_def, h0.conjWirtingerDeriv_eq, h0.wirtingerDeriv_eq]
      change F z ≤ max B 0
      rw [hFz0]; exact le_max_right _ _
  choose Sη hSη_nn hSη_bound using hSη_ex
  let Mγ (j : ℕ) : ℝ := Real.log ((Sη (k + j + 2) + 1) * (((k + j + 2 : ℕ) : ℝ) + 1))
  obtain ⟨γ, hγ_sm, hγ_zero, hγ_pos, hγ_ge⟩ :=
    exists_smooth_convex_ramp_ge ((k : ℝ) + 1) Mγ
  have hγ_mono : Monotone γ :=
    monotone_of_deriv_nonneg (hγ_sm.differentiable (by simp)) fun t ↦ (hγ_pos t).2.1
  have hdγ_mono : Monotone (deriv γ) := by
    have hdd : ∀ t, 0 ≤ deriv (deriv γ) t := fun t ↦ by
      have h2 := (hγ_pos t).2.2
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
    have hd_diff : Differentiable ℝ (deriv γ) := by
      have h1 := hγ_sm.differentiable_iteratedDeriv 1 (by simp)
      rwa [iteratedDeriv_one] at h1
    exact monotone_of_deriv_nonneg hd_diff hdd
  have hGΨ_ex (m : ℕ) : ∃ G : ℝ, 0 ≤ G ∧
      ∀ z ∈ Kset m, ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) j z‖ ^ 2 ≤ G := by
    have hc : ContinuousOn (fun z ↦ ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) j z‖ ^ 2) U := by
      refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
      have hdf := ((Complex.ofRealCLM.contDiff.comp_contDiffOn hΨt_sm).fderiv_of_isOpen hU
        (m := 0) (by simp)).continuousOn
      have hw : ContinuousOn (fun z ↦ wderivC (fun y ↦ (Ψt y : ℂ)) j z) U := by
        simp only [wderivC_def, wirtingerDeriv_apply]
        exact (((hdf.clm_apply continuousOn_const).sub
          ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
      exact hw.norm.pow 2
    obtain ⟨G, hG⟩ := (hK_cpt m).exists_bound_of_continuousOn (hc.mono (hK_sub m))
    refine ⟨max G 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have hnn : 0 ≤ ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) j z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (Real.norm_of_nonneg hnn ▸ hG z hz).trans (le_max_left _ _)
  choose GΨ hGΨ_nn hGΨ_bound using hGΨ_ex
  let Mr (j : ℕ) : ℝ :=
    max (γ ((k + j + 2 : ℕ) : ℝ)) (4 * (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 * GΨ (k + j + 2))
  obtain ⟨r, hr_sm, hr_zero, hr_pos, hr_ge⟩ := exists_smooth_convex_ramp_ge (k : ℝ) Mr
  let ψk : (Fin n → ℂ) → ℝ := γ ∘ Ψt
  let χk : (Fin n → ℂ) → ℝ := r ∘ Ψt
  let φ₁ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + χk z - ψk z
  let φ₂ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + χk z
  let φ₃ : (Fin n → ℂ) → ℝ := fun z ↦ ρt z + χk z + ψk z
  have hψk_sm : ContDiffOn ℝ ∞ ψk U := hγ_sm.comp_contDiffOn hΨt_sm
  have hχk_sm : ContDiffOn ℝ ∞ χk U := hr_sm.comp_contDiffOn hΨt_sm
  have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ U :=
    (hρt_c2.add (hχk_sm.of_le (by simp))).sub (hψk_sm.of_le (by simp))
  have hφ₂_c2 : ContDiffOn ℝ 2 φ₂ U := hρt_c2.add (hχk_sm.of_le (by simp))
  have hφ₃_c2 : ContDiffOn ℝ 2 φ₃ U := hφ₂_c2.add (hψk_sm.of_le (by simp))
  have hdγ_zero_le {t : ℝ} (ht : t ≤ (k : ℝ) + 1) : deriv γ t = 0 := by
    have hneg : deriv γ t ≤ 0 := by
      have hhas := (hγ_sm.differentiable (by simp) t).hasDerivAt
      have hlim : Tendsto (fun s : ℝ ↦ (γ s - γ t) / (s - t)) (𝓝[<] t) (𝓝 (deriv γ t)) :=
        ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (lt_irrefl t)).1
          hhas.hasDerivWithinAt).congr fun s ↦ slope_def_field γ t s
      have hev : ∀ᶠ s in 𝓝[<] t, (γ s - γ t) / (s - t) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        rw [hγ_zero s (hs.le.trans ht), hγ_zero t ht, sub_self, zero_div]
      exact (tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (hev.mono fun _ hs ↦ hs.symm))).le
    exact le_antisymm hneg (hγ_pos t).2.1
  have hψk_le_χk (z : Fin n → ℂ) : ψk z ≤ χk z := by
    by_cases hle : Ψt z ≤ (k : ℝ) + 1
    · rw [show ψk z = γ (Ψt z) from rfl, hγ_zero _ hle]
      exact (hr_pos (Ψt z)).1
    · push Not at hle
      let j : ℕ := Nat.floor (Ψt z - ((k : ℝ) + 1))
      have hj_lo : (k : ℝ) + (j : ℝ) + 1 ≤ Ψt z := by
        have hfl := Nat.floor_le (show 0 ≤ Ψt z - ((k : ℝ) + 1) by linarith)
        dsimp only [j]; linarith
      have hj_hi : Ψt z ≤ ((k + j + 2 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Ψt z - ((k : ℝ) + 1))
        dsimp only [j]; push_cast; linarith
      calc ψk z = γ (Ψt z) := rfl
        _ ≤ γ ((k + j + 2 : ℕ) : ℝ) := hγ_mono hj_hi
        _ ≤ Mr j := le_max_left _ _
        _ ≤ r (Ψt z) := (hr_ge j (Ψt z) hj_lo).1
  have hφ₁_ge : ∀ z ∈ U, ρt z ≤ φ₁ z := fun z _ ↦ by
    dsimp only [φ₁]; linarith [hψk_le_χk z]
  have hφ₁_eq_Kk : ∀ z ∈ U, Ψt z ≤ (k : ℝ) → φ₁ z = ρt z := fun z _ hle ↦ by
    have h1 : χk z = 0 := hr_zero (Ψt z) hle
    have h2 : ψk z = 0 := hγ_zero (Ψt z) (by linarith)
    simp [φ₁, h1, h2]
  have hgrad_dom (z : Fin n → ℂ) (hz : z ∈ U) :
      4 * ∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ ^ 2 ≤ deriv r (Ψt z) := by
    have hchain (j : Fin n) :
        wderivC (fun y ↦ (ψk y : ℂ)) j z =
          ((deriv γ (Ψt z) : ℝ) : ℂ) * wderivC (fun y ↦ (Ψt y : ℂ)) j z :=
      wderivC_ofReal_comp_real ((hγ_sm.differentiable (by simp)) (Ψt z))
        ((hΨt_sm.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) j
    have hsum_eq : ∑ j : Fin n, ‖wderivC (fun y ↦ (ψk y : ℂ)) j z‖ ^ 2 =
        (deriv γ (Ψt z)) ^ 2 * ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) j z‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hchain j, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    by_cases hle : Ψt z ≤ (k : ℝ) + 1
    · rw [hdγ_zero_le hle]; simp [(hr_pos (Ψt z)).2.1]
    · push Not at hle
      let j : ℕ := Nat.floor (Ψt z - ((k : ℝ) + 1))
      have hj_lo : (k : ℝ) + (j : ℝ) + 1 ≤ Ψt z := by
        have hfl := Nat.floor_le (show 0 ≤ Ψt z - ((k : ℝ) + 1) by linarith)
        dsimp only [j]; linarith
      have hj_hi : Ψt z ≤ ((k + j + 2 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Ψt z - ((k : ℝ) + 1))
        dsimp only [j]; push_cast; linarith
      have hdg_le : (deriv γ (Ψt z)) ^ 2 ≤ (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (hγ_pos (Ψt z)).2.1 (hdγ_mono hj_hi) 2
      have hG_le := hGΨ_bound (k + j + 2) z ⟨hz, hj_hi⟩
      have h1 : 4 * ((deriv γ (Ψt z)) ^ 2 *
            ∑ i : Fin n, ‖wderivC (fun y ↦ (Ψt y : ℂ)) i z‖ ^ 2) ≤
          4 * (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 * GΨ (k + j + 2) := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdg_le (by norm_num)) hG_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      exact h1.trans ((le_max_right _ _).trans (hr_ge j (Ψt z) hj_lo).2)
  -- Since `0 ≤ φ₂` on `U`, `vt I ∈ L²(U)` directly implies `vt I ∈ L²(U, φ₂)`!
  let ν₁ : Measure (Fin n → ℂ) := expWeightMeasure (μ.restrict U) (U.indicator φ₁)
  let ν₂ : Measure (Fin n → ℂ) := expWeightMeasure (μ.restrict U) (U.indicator φ₂)
  have hφ₁_meas : Measurable (U.indicator φ₁) :=
    measurable_indicator_of_continuousOn_open hU hφ₁_c2.continuousOn
  have hφ₂_meas : Measurable (U.indicator φ₂) :=
    measurable_indicator_of_continuousOn_open hU hφ₂_c2.continuousOn
  have hvt_sq_int (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖vt I z‖ ^ 2) U μ :=
    (memLp_two_iff_integrable_sq_norm (hvt_mem I hI).aestronglyMeasurable).1 (hvt_mem I hI)
  have hvt_mem₂ (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) : MemLp (vt I) 2 ν₂ := by
    rw [memLp_two_expWeightMeasure_iff hφ₂_meas, ← integrableOn_exp_neg_iff_indicator_open hU]
    refine ⟨(hvt_mem I hI).aestronglyMeasurable, ?_⟩
    have hmeas : AEStronglyMeasurable (fun z ↦ ‖vt I z‖ ^ 2 * Real.exp (-φ₂ z)) (μ.restrict U) :=
      ((hvt_mem I hI).aestronglyMeasurable.norm.pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ₂_c2.continuousOn.neg |>.aestronglyMeasurable
          hU.measurableSet)
    refine (hvt_sq_int I hI).mono' hmeas ?_
    refine (ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z _ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hφ₂_nn : 0 ≤ φ₂ z := add_nonneg (hρt_nn z) (hr_pos (Ψt z)).1
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  let E_v : ℝ := ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖vt I z‖ ^ 2 ∂μ
  have hEv_nn : 0 ≤ E_v := Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg hU.measurableSet fun _ _ ↦ sq_nonneg _
  let I₀ : ℝ := E_v / (q + 1 : ℝ)
  have hI₀_nn : 0 ≤ I₀ := div_nonneg hEv_nn (by positivity)
  let θ₁ (ψ : Finset (Fin n) → (Fin n → ℂ) → ℂ) (K : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
    (Real.exp (-ψk z) : ℂ) * weightedDelBarAdj φ₂ ψ K z
  have hθ₁_prop (ψ : c2CompactFormsOn U (q + 1)) (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      Continuous (θ₁ ψ.val K) ∧ HasCompactSupport (θ₁ ψ.val K) ∧ tsupport (θ₁ ψ.val K) ⊆ U ∧
        MemLp (θ₁ ψ.val K) 2 ν₁ := by
    let S : Set (Fin n → ℂ) :=
      ⋃ j ∈ Finset.univ \ K, tsupport (ψ.val (insert j K))
    have hS_cpt : IsCompact S := (Finset.univ \ K).isCompact_biUnion fun j hj ↦ by
      have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact (ψ.property _ hI).2.1
    have hS_sub : S ⊆ U := iUnion₂_subset fun j hj ↦ by
      have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact (ψ.property _ hI).2.2
    have hts : tsupport (θ₁ ψ.val K) ⊆ S :=
      closure_minimal (fun z hz ↦ by
        by_contra hnot
        have hadj0 : weightedDelBarAdj φ₂ ψ.val K z = 0 := by
          rw [weightedDelBarAdj_def, neg_eq_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjnot : z ∉ tsupport (ψ.val (insert j K)) := fun hm ↦
            hnot (mem_iUnion₂.2 ⟨j, hj, hm⟩)
          have h0 : ψ.val (insert j K) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hjnot
          rw [twistedWirtingerDeriv_def, h0.wirtingerDeriv_eq, h0.self_of_nhds,
            wirtingerDeriv_apply]; simp
        exact hz (by simp [θ₁, hadj0])) hS_cpt.isClosed
    have hcpt : HasCompactSupport (θ₁ ψ.val K) :=
        hS_cpt.of_isClosed_subset (isClosed_tsupport _) hts
    have hcontOn : ContinuousOn (θ₁ ψ.val K) U := by
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hψk_sm.continuousOn.neg)).mul ?_
      rw [funext (weightedDelBarAdj_def φ₂ ψ.val K)]
      refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
      have hI : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact continuousOn_const.mul
        ((contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hφ₂_c2
          ((ψ.property _ hI).1.contDiffOn.of_le (by norm_num)) (by norm_num) j).continuousOn)
    have hcont : Continuous (θ₁ ψ.val K) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ S
      · exact hcontOn.continuousAt (hU.mem_nhds (hS_sub hz))
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun hm ↦ hz (hts hm))] with y hy
        exact hy.symm
    exact ⟨hcont, hcpt, hts.trans hS_sub,
      memLp_two_open_of_continuous_compact hU hφ₁_c2.continuousOn hcont hcpt (hts.trans hS_sub)⟩
  have hlevi_ρt_nn : ∀ z ∈ U, ∀ w : Fin n → ℂ, 0 ≤ (leviForm ρt z w w).re := fun z _ w ↦ by
    rw [hρt_levi z w]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hduality (ψ : c2CompactFormsOn U (q + 1)) :
      ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z) ∂μ‖ ≤
        √(2 * I₀) * √(∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ) := by
    obtain ⟨g, hg_mem₂, hpair_eq, hg_cl, hg_adj₂⟩ :=
      exists_projected_closed_form hU hφ₂_c2 hvt_mem₂ hvt_cl ψ
    let Eθ : ℝ := ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      ∫ z in U, ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ
    let Q (z : Fin n → ℂ) : ℝ :=
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (leviForm ρt z (signedFormSlice g K z) (signedFormSlice g K z)).re
    have hQ_eq (z : Fin n → ℂ) :
        Q z = (q + 1 : ℝ) *
          ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 :=
      (Finset.sum_congr rfl fun _ _ ↦ hρt_levi z _).trans (sum_norm_sq_signedFormSlice g z)
    have hQ_nn (z : Fin n → ℂ) : 0 ≤ Q z := by
      rw [hQ_eq z]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    obtain ⟨hQ_intU, hQ_bound⟩ := compound_three_weight_curvature_est hU hΨt_sm hΨt_levi
      hK_cpt hρt_c2 hlevi_ρt_nn hη_sm hη_01 hη_one hη_cpt hη_ts hSη_nn hSη_bound k
      hγ_sm hγ_pos (fun j t ht ↦ (hγ_ge j t ht).1) hr_sm hr_pos hgrad_dom
      hg_mem₂ hg_cl hg_adj₂ (hθ₁_prop ψ)
    rw [hpair_eq]
    have hpair_int (I : Finset (Fin n))
        (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
        IntegrableOn (fun z ↦ conj (vt I z) * g I z * Real.exp (-φ₂ z)) U μ := by
      have hi := L2.integrable_inner (𝕜 := ℂ) ((hvt_mem₂ I hI).toLp (vt I))
        ((hg_mem₂ I hI).toLp (g I))
      have hi_eq : Integrable (fun z ↦ conj (vt I z) * g I z) ν₂ :=
        hi.congr ((hvt_mem₂ I hI).coeFn_toLp.and (hg_mem₂ I hI).coeFn_toLp |>.mono
          fun z ⟨h1, h2⟩ ↦ by
            dsimp only; rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm])
      have hi' : Integrable (fun z ↦ conj (vt I z) * g I z * Real.exp (-U.indicator φ₂ z))
          (μ.restrict U) := by
        have h1 := (integrable_expWeightMeasure_iff hφ₂_meas).1 hi_eq
        refine h1.congr (.of_forall fun z ↦ ?_)
        change (Real.exp (-U.indicator φ₂ z) : ℝ) • (conj (vt I z) * g I z) = _
        rw [Complex.real_smul]; ring
      exact hi'.congr ((ae_restrict_iff' hU.measurableSet).2
        (.of_forall fun z hz ↦ by simp [Set.indicator_of_mem hz]))
    rw [← integral_finsetSum _ hpair_int]
    let f1 (z : Fin n → ℂ) : ℝ :=
      if z ∈ U then
        (q + 1 : ℝ)⁻¹ *
          ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2
      else 0
    let f2 (z : Fin n → ℂ) : ℝ :=
      if z ∈ U then Q z * Real.exp (-φ₃ z) else 0
    have hf1_nn (z : Fin n → ℂ) : 0 ≤ f1 z := by
      dsimp only [f1]; split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      · exact le_rfl
    have hf2_nn (z : Fin n → ℂ) : 0 ≤ f2 z := by
      dsimp only [f2]; split_ifs
      · exact mul_nonneg (hQ_nn z) (Real.exp_nonneg _)
      · exact le_rfl
    have hf1_int : IntegrableOn f1 U μ :=
      IntegrableOn.congr_fun
        ((integrable_finsetSum _ fun I hI ↦ hvt_sq_int I hI).const_mul (q + 1 : ℝ)⁻¹)
        (fun z hz ↦ by simp [f1, hz]) hU.measurableSet
    have hf2_int : IntegrableOn f2 U μ :=
      hQ_intU.congr_fun (fun z hz ↦ by
        dsimp only [f2, Q, φ₃, χk, ψk, Function.comp_apply]; simp only [hz, ↓reduceIte])
        hU.measurableSet
    have hcs_int := integral_sqrt_mul_sqrt_le (μ := μ.restrict U) hf1_nn hf2_nn hf1_int hf2_int
    have hpt_norm (z : Fin n → ℂ) (hz : z ∈ U) :
        ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z * Real.exp (-φ₂ z)‖ ≤ √(f1 z) * √(f2 z) := by
      rw [← Finset.sum_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hcs_fin :
          ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              conj (vt I z) * g I z‖ ^ 2 ≤
            (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2) *
              (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) := by
        have h1 : ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              conj (vt I z) * g I z‖ ≤
            ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              ‖vt I z‖ * ‖g I z‖ :=
          (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun I _ ↦ by
            rw [norm_mul, RCLike.norm_conj]
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      have hexp_le : (Real.exp (-φ₂ z)) ^ 2 ≤ Real.exp (-φ₃ z) := by
        rw [sq, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := hφ₁_ge z hz
        have h2 := hρt_nn z
        dsimp only [φ₁, φ₂, φ₃] at h1 ⊢
        linarith
      have hsq : (‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z‖ * Real.exp (-φ₂ z)) ^ 2 ≤ f1 z * f2 z := by
        rw [mul_pow]
        simp only [f1, f2, hz, ↓reduceIte, hQ_eq z]
        have hq_ne : (q + 1 : ℝ) ≠ 0 := by positivity
        calc _ ≤ ((∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2) *
              (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2)) *
              Real.exp (-φ₃ z) :=
            mul_le_mul hcs_fin hexp_le (sq_nonneg _)
              (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          _ = (q + 1 : ℝ)⁻¹ *
              (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2) *
              ((q + 1 : ℝ) *
                (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) *
                Real.exp (-φ₃ z)) := by
            field_simp [hq_ne]
      rw [← Real.sqrt_mul (hf1_nn z)]
      exact (Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hf1_eq : ∫ z in U, f1 z ∂μ = I₀ := by
      have hcongr : ∫ z in U, f1 z ∂μ =
          ∫ z in U, (q + 1 : ℝ)⁻¹ *
            ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2 ∂μ :=
        setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [f1, hz]
      rw [hcongr, integral_const_mul, integral_finsetSum _ fun I hI ↦ hvt_sq_int I hI]
      dsimp only [I₀, E_v]
      ring
    have hf2_eq : ∫ z in U, f2 z ∂μ = ∫ z in U, Q z * Real.exp (-φ₃ z) ∂μ :=
      setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [f2, hz]
    calc ‖∫ z in U, ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z * Real.exp (-φ₂ z) ∂μ‖
        ≤ ∫ z in U, ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z * Real.exp (-φ₂ z)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in U, √(f1 z) * √(f2 z) ∂μ :=
          setIntegral_mono_on (integrable_finsetSum _ hpair_int).norm hcs_int.1 hU.measurableSet
            hpt_norm
      _ ≤ √(∫ z in U, f1 z ∂μ) * √(∫ z in U, f2 z ∂μ) := hcs_int.2
      _ ≤ √I₀ * √(2 * Eθ) := by
          rw [hf1_eq, hf2_eq]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ_bound) (Real.sqrt_nonneg _)
      _ = √(2 * I₀) * √Eθ := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]; ring
  let T : c2CompactFormsOn U (q + 1) →ₗ[ℂ] PiLp 2 (fun _ : FormIdxW n q ↦ Lp ℂ 2 ν₁) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun K : FormIdxW n q ↦
        (hθ₁_prop ψ K.val K.property).2.2.2.toLp (θ₁ ψ.val K.val)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext1 K
        refine Lp.ext ?_
        filter_upwards [(hθ₁_prop (ψ₁ + ψ₂) K.val K.property).2.2.2.coeFn_toLp,
          Lp.coeFn_add ((hθ₁_prop ψ₁ K.val K.property).2.2.2.toLp (θ₁ ψ₁.val K.val))
            ((hθ₁_prop ψ₂ K.val K.property).2.2.2.toLp (θ₁ ψ₂.val K.val)),
          (hθ₁_prop ψ₁ K.val K.property).2.2.2.coeFn_toLp,
          (hθ₁_prop ψ₂ K.val K.property).2.2.2.coeFn_toLp] with z hz had h1 h2
        rw [hz, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
          had, Pi.add_apply, h1, h2]
        dsimp only [θ₁]
        rw [← mul_add]
        congr 1
        rw [weightedDelBarAdj_def, weightedDelBarAdj_def, weightedDelBarAdj_def, ← neg_add,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hI : insert j K.val ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
              (Finset.mem_powersetCard.1 K.property).2]⟩
        rw [← mul_add]
        congr 1
        exact twistedWirtingerDeriv_add (φ :=
            φ₂) ((ψ₁.property _ hI).1.differentiable (by norm_num) z)
          ((ψ₂.property _ hI).1.differentiable (by norm_num) z) j
      map_smul' := fun s ψ ↦ by
        ext1 K
        refine Lp.ext ?_
        filter_upwards [(hθ₁_prop (s • ψ) K.val K.property).2.2.2.coeFn_toLp,
          Lp.coeFn_smul s ((hθ₁_prop ψ K.val K.property).2.2.2.toLp (θ₁ ψ.val K.val)),
          (hθ₁_prop ψ K.val K.property).2.2.2.coeFn_toLp] with z hz hsm h1
        rw [hz, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp,
          hsm, Pi.smul_apply, h1, smul_eq_mul]
        dsimp only [θ₁]
        have htw : weightedDelBarAdj φ₂ (s • ψ).val K.val z =
            s * weightedDelBarAdj φ₂ ψ.val K.val z := by
          rw [weightedDelBarAdj_def, weightedDelBarAdj_def, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1' : twistedWirtingerDeriv φ₂ j (fun y ↦ s * ψ.val (insert j K.val) y) z =
              s * twistedWirtingerDeriv φ₂ j (ψ.val (insert j K.val)) z :=
            twistedWirtingerDeriv_const_mul φ₂ j s (ψ.val (insert j K.val)) z
          change (-1 : ℂ) ^ #{i ∈ K.val | i < j} *
              twistedWirtingerDeriv φ₂ j (fun y ↦ s * ψ.val (insert j K.val) y) z = _
          rw [h1']; ring
        rw [htw]; ring }
  have hψ_mem₂ (ψ : c2CompactFormsOn U (q + 1)) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) : MemLp (ψ.val I) 2 ν₂ :=
    memLp_two_open_of_continuous_compact hU hφ₂_c2.continuousOn (ψ.property I hI).1.continuous
      (ψ.property I hI).2.1 (ψ.property I hI).2.2
  let L : c2CompactFormsOn U (q + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
        ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z) ∂μ
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hi (ψ : c2CompactFormsOn U (q + 1)) :
            IntegrableOn (fun z ↦ conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z)) U μ := by
          have hi_eq : Integrable (fun z ↦ conj (vt I z) * ψ.val I z) ν₂ :=
            (L2.integrable_inner (𝕜 := ℂ) ((hvt_mem₂ I hI).toLp (vt I))
              ((hψ_mem₂ ψ I hI).toLp (ψ.val I))).congr
              ((hvt_mem₂ I hI).coeFn_toLp.and (hψ_mem₂ ψ I hI).coeFn_toLp |>.mono
                fun z ⟨h1, h2⟩ ↦ by
                  dsimp only; rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm])
          have h' : Integrable (fun z ↦ conj (vt I z) * ψ.val I z * Real.exp (-U.indicator φ₂ z))
              (μ.restrict U) :=
            ((integrable_expWeightMeasure_iff hφ₂_meas).1 hi_eq).congr (.of_forall fun z ↦ by
              change (Real.exp (-U.indicator φ₂ z) : ℝ) • (conj (vt I z) * ψ.val I z) = _
              rw [Complex.real_smul]; ring)
          exact h'.congr ((ae_restrict_iff' hU.measurableSet).2
            (.of_forall fun z hz ↦ by simp [Set.indicator_of_mem hz]))
        rw [← integral_add (hi ψ₁) (hi ψ₂)]
        exact setIntegral_congr_fun hU.measurableSet fun z _ ↦ by
          change conj (vt I z) * (ψ₁.val I z + ψ₂.val I z) * _ = _; ring
      map_smul' := fun s ψ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← integral_const_mul]
        exact setIntegral_congr_fun hU.measurableSet fun z _ ↦ by
          change conj (vt I z) * (s * ψ.val I z) * _ = _; ring }
  let V := LinearMap.range T
  let Vbar := V.topologicalClosure
  let e : c2CompactFormsOn U (q + 1) →ₗ[ℂ] Vbar :=
    T.codRestrict Vbar fun ψ ↦ V.le_topologicalClosure (LinearMap.mem_range_self T ψ)
  have he_dense : DenseRange e := fun y ↦ mem_closure_iff_nhds.2 fun W hW ↦ by
    rw [nhds_induced] at hW
    obtain ⟨W', hW'_nhds, hW'W⟩ := hW
    obtain ⟨_, hw', ψ, rfl⟩ := mem_closure_iff_nhds.1 y.property W' hW'_nhds
    exact ⟨e ψ, hW'W hw', ⟨ψ, rfl⟩⟩
  have he_norm_sq (ψ : c2CompactFormsOn U (q + 1)) :
      ‖e ψ‖ ^ 2 = ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∫ z in U, ‖θ₁ ψ.val K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ := by
    change ‖T ψ‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach (powersetCard q Finset.univ)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    change ‖(hθ₁_prop ψ K.val K.property).2.2.2.toLp (θ₁ ψ.val K.val)‖ ^ 2 = _
    rw [norm_toLp_expWeightMeasure_sq hφ₁_meas (hθ₁_prop ψ K.val K.property).2.2.2]
    exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [Set.indicator_of_mem hz]
  have hL_bound (ψ : c2CompactFormsOn U (q + 1)) : ‖L ψ‖ ≤ √(2 * I₀) * ‖e ψ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (e ψ)), he_norm_sq ψ]
    exact hduality ψ
  let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
  have hℓ_norm : ‖ℓ‖ ≤ √(2 * I₀) :=
    LinearMap.opNorm_extendOfNorm_le he_dense (Real.sqrt_nonneg _) hL_bound
  let U_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
  let U_H₁ : PiLp 2 (fun _ : FormIdxW n q ↦ Lp ℂ 2 ν₁) := U_sub.val
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
    fun K ↦ if h : K ∈ powersetCard q (Finset.univ : Finset (Fin n)) then
      (U_H₁ ⟨K, h⟩ : (Fin n → ℂ) → ℂ) else 0
  have hu_mem₁ (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) : MemLp (u K) 2 ν₁ := by
    simp only [u, hK, ↓reduceDIte]; exact Lp.memLp (U_H₁ ⟨K, hK⟩)
  have hu_int (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-φ₁ z)) U μ :=
    (integrableOn_exp_neg_iff_indicator_open hU).2
      ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K hK)).2
  have hu_norm_sq :
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ ≤ (2 / (q + 1 : ℝ)) * E_v := by
    have heq : ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ = ‖U_H₁‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach (powersetCard q Finset.univ)]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have hK_eq : U_H₁ K = (hu_mem₁ K.val K.property).toLp (u K.val) := by
        rcases K with ⟨K, hK⟩
        refine Lp.ext ?_
        filter_upwards [(hu_mem₁ K hK).coeFn_toLp] with z hz
        simpa only [u, hK, ↓reduceDIte] using hz.symm
      rw [hK_eq, norm_toLp_expWeightMeasure_sq hφ₁_meas (hu_mem₁ K.val K.property)]
      exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [Set.indicator_of_mem hz]
    rw [heq]
    have hnorm : ‖U_H₁‖ ≤ √(2 * I₀) :=
      (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ Vbar).symm ℓ).trans_le hℓ_norm
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt (by linarith))
    have h2I₀ : 2 * I₀ = (2 / (q + 1 : ℝ)) * E_v := by dsimp only [I₀]; ring
    rwa [h2I₀] at hsq
  have hpair_u (ψ : c2CompactFormsOn U (q + 1)) :
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ.val K z * Real.exp (-φ₂ z) ∂μ =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z) ∂μ := by
    have h1 : ⟪U_sub, e ψ⟫_ℂ = L ψ :=
      InnerProductSpace.toDual_symm_apply.trans
        (LinearMap.extendOfNorm_eq he_dense ⟨√(2 * I₀), hL_bound⟩ ψ)
    have hLHS : ⟪U_sub, e ψ⟫_ℂ =
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ.val K z * Real.exp (-φ₂ z) ∂μ := by
      change ⟪U_H₁, T ψ⟫_ℂ = _
      rw [PiLp.inner_apply, ← Finset.sum_attach (powersetCard q Finset.univ)]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have hK_eq : U_H₁ K = (hu_mem₁ K.val K.property).toLp (u K.val) := by
        rcases K with ⟨K, hK⟩
        refine Lp.ext ?_
        filter_upwards [(hu_mem₁ K hK).coeFn_toLp] with z hz
        simpa only [u, hK, ↓reduceDIte] using hz.symm
      change ⟪U_H₁ K, (hθ₁_prop ψ K.val K.property).2.2.2.toLp (θ₁ ψ.val K.val)⟫_ℂ = _
      rw [hK_eq, inner_toLp_expWeightMeasure hφ₁_meas]
      refine setIntegral_congr_fun hU.measurableSet fun z hz ↦ ?_
      simp only [Set.indicator_of_mem hz, θ₁]
      have he : (Real.exp (-ψk z) : ℂ) * (Real.exp (-φ₁ z) : ℂ) = (Real.exp (-φ₂ z) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; simp only [φ₁, φ₂]; ring
      linear_combination conj (u K.val z) * weightedDelBarAdj φ₂ ψ.val K.val z * he
    exact hLHS.symm.trans h1
  have hu_weak : HasWeakDelBarFormOn μ U q u vt := by
    refine ⟨fun K hK ↦ locallyIntegrableOn_of_weighted_l2_open hU hφ₁_c2.continuousOn
      ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K hK)).1 (hu_int K hK),
      fun I hI ↦ hvt_cl.1 I hI,
      fun η hη hηc hηs I_idx hI_idx ↦ ?_⟩
    let ψ_fn : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
      fun I y ↦ if I = I_idx then (Real.exp (φ₂ y) : ℂ) * conj (η y) else 0
    have hψ_mem : ψ_fn ∈ c2CompactFormsOn U (q + 1) := fun I _ ↦ by
      by_cases hI : I = I_idx
      · subst hI
        simp only [ψ_fn, ↓reduceIte]
        have he_c2 : ContDiffOn ℝ 2 (fun y ↦ (Real.exp (φ₂ y) : ℂ)) U :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hφ₂_c2)
        have hη_conj_c2 : ContDiff ℝ 2 (fun y ↦ conj (η y)) :=
          conjCLE.contDiff.comp (hη.of_le (by simp))
        have hc2 : ContDiff ℝ 2 (fun y ↦ (Real.exp (φ₂ y) : ℂ) * conj (η y)) := by
          rw [contDiff_iff_contDiffAt]
          intro y
          by_cases hy : y ∈ U
          · exact (he_c2.contDiffAt (hU.mem_nhds hy)).mul hη_conj_c2.contDiffAt
          · have h0 : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hy (hηs hm)
            exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
              (h0.mono fun w hw ↦ by simp [hw])
        have hts : tsupport (fun y ↦ (Real.exp (φ₂ y) : ℂ) * conj (η y)) ⊆ tsupport η :=
          closure_minimal (fun y hy ↦ by
            by_contra hnot
            exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport η)
        exact ⟨hc2, hηc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hηs⟩
      · simp only [ψ_fn, hI, ↓reduceIte]
        exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
    have hid := congrArg conj (hpair_u ⟨ψ_fn, hψ_mem⟩)
    have hR_conj :
        conj (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ_fn I z * Real.exp (-φ₂ z) ∂μ) =
        ∫ z, vt I_idx z * η z ∂μ := by
      rw [Finset.sum_eq_single I_idx (fun I _ hne ↦ by simp [ψ_fn, hne])
          (fun h ↦ absurd hI_idx h), ← integral_conj]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (f := fun z ↦ vt I_idx z * η z)
        fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hηs hm)]]
      refine setIntegral_congr_fun hU.measurableSet fun z _ ↦ ?_
      simp only [ψ_fn, ↓reduceIte, map_mul, conj_conj, conj_ofReal]
      have hexp : (Real.exp (φ₂ z) : ℂ) * (Real.exp (-φ₂ z) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      linear_combination vt I_idx z * η z * hexp
    have hL_conj :
        conj (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ_fn K z * Real.exp (-φ₂ z) ∂μ) =
        -∑ j ∈ I_idx, (-1 : ℂ) ^ #{i ∈ I_idx | i < j} *
          ∫ z, u (I_idx.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
      rw [map_sum]
      have hK_eval (K : Finset (Fin n))
          (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
          conj (∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ_fn K z * Real.exp (-φ₂ z) ∂μ) =
            -∑ j ∈ I_idx, if I_idx.erase j = K then
              (-1 : ℂ) ^ #{i ∈ I_idx | i < j} *
                ∫ z, u K z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ
            else 0 := by
        rw [← integral_conj]
        have hpt (z : Fin n → ℂ) (hz : z ∈ U) :
            conj (conj (u K z) * weightedDelBarAdj φ₂ ψ_fn K z * Real.exp (-φ₂ z)) =
              -∑ j ∈ I_idx, if I_idx.erase j = K then
                (-1 : ℂ) ^ #{i ∈ I_idx | i < j} *
                  (u K z * conjWirtingerDeriv η z (Pi.single j 1))
              else 0 := by
          have hw := weightedDelBarAdj_single_exp_mul_conj_of_mem hU hφ₂_c2 hη hI_idx hK hz
          dsimp only at hw
          simp only [map_mul, conj_conj, conj_ofReal]
          rw [mul_assoc, hw, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        rw [setIntegral_congr_fun hU.measurableSet hpt, integral_neg]
        congr 1
        have hint_j (j : Fin n) :
            IntegrableOn (fun z ↦ if I_idx.erase j = K then
              (-1 : ℂ) ^ #{i ∈ I_idx | i < j} * (u K z * conjWirtingerDeriv η z (Pi.single j 1))
            else 0) U μ := by
          split_ifs
          · have hd_c : Continuous fun z ↦ conjWirtingerDeriv η z (Pi.single j 1) := by
              have d := (hη.of_le (by simp)).continuous_fderiv one_ne_zero
              simp only [conjWirtingerDeriv_apply]
              exact (((d.clm_apply continuous_const).add
                ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
            have hd_ts : tsupport (fun z ↦ conjWirtingerDeriv η z (Pi.single j 1)) ⊆ tsupport η :=
              closure_minimal (fun z hz ↦ by
                by_contra hnot
                have h0 := notMem_tsupport_iff_eventuallyEq.1 hnot
                exact hz (by simp [h0.conjWirtingerDeriv_eq]))
                (isClosed_tsupport η)
            have hd_cpt := hηc.of_isClosed_subset (isClosed_tsupport _) hd_ts
            have hu_loc := locallyIntegrableOn_of_weighted_l2_open hU hφ₁_c2.continuousOn
              ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K hK)).1 (hu_int K hK)
            exact ((locallyIntegrableOn_integrable_mul_right hu_loc hd_c hd_cpt
              (hd_ts.trans hηs)).const_mul _).integrableOn
          · exact integrableOn_zero
        rw [integral_finsetSum _ fun j _ ↦ hint_j j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [integral_const_mul]
          congr 1
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
            have h0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hηs hm)
            simp [h0.conjWirtingerDeriv_eq]
        · exact integral_zero _ _
      rw [Finset.sum_congr rfl hK_eval, Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hKm : I_idx.erase j ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hI_idx).2]; rfl⟩
      rw [Finset.sum_eq_single (I_idx.erase j) (fun K _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd hKm h)]
      simp
    rw [hL_conj, hR_conj] at hid
    exact hid.symm
  exact ⟨φ₁, u, hφ₁_c2.continuousOn, hφ₁_ge, hφ₁_eq_Kk, hu_weak, hu_int, hu_norm_sq⟩

/-! ### Unweighted `L²` Solvability on Bounded Pseudoconvex Domains -/

/-- **Unweighted `L²` distributional `∂̄`-solvability on a pseudoconvex open subset of a ball**:
if `D ⊆ EuclideanSpace ℂ (Fin n)` is pseudoconvex with `D ⊆ Metric.ball c R`, then for every weakly
`∂̄`-closed `(0, q + 1)`-form `vt` in `L²(U)` (`U = piEquiv n '' D`) there exists a `(0, q)`-form
`u` in `L²(U)` solving `∂̄ u = vt` in the sense of distributions on `U` with squared `L²(U)` norm at
most `(2 * exp(R²) / (q + 1))` times that of `vt`. -/
theorem exists_weak_dbar_l2_of_subset_ball_of_isPseudoconvex {n q : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsPseudoconvex D)
    {c : EuclideanSpace ℂ (Fin n)} {R : ℝ} (hsub : D ⊆ Metric.ball c R)
    {vt : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hvt_mem : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (vt I) 2 ((piMeasure n).restrict (piEquiv n '' D)))
    (hvt_cl : HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' D) (q + 1) vt 0) :
    let U : Set (Fin n → ℂ) := piEquiv n '' D
    ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      HasWeakDelBarFormOn (piMeasure n) U q u vt ∧
      (∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        MemLp (u K) 2 ((piMeasure n).restrict U)) ∧
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 ∂(piMeasure n) ≤
        (2 * Real.exp (R ^ 2) / (q + 1 : ℝ)) *
          ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            ∫ z in U, ‖vt I z‖ ^ 2 ∂(piMeasure n) := by
  classical
  intro U
  let μ := piMeasure n
  have hD_open : IsOpen D := hD.isOpen
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD_open
  have hmap_symm : MapsTo (piEquiv n).symm U D := by
    rintro z ⟨w, hw, rfl⟩; simpa using hw
  let ρt : (Fin n → ℂ) → ℝ := fun z ↦ ‖(piEquiv n).symm z - c‖ ^ 2
  have hρt_cont : ContinuousOn ρt U := (shiftedNormSq_c2_and_levi c).1.continuous.continuousOn
  have hρt_le_R2 (z : Fin n → ℂ) (hz : z ∈ U) : ρt z ≤ R ^ 2 := by
    have hlt : ‖(piEquiv n).symm z - c‖ < R := mem_ball_iff_norm.1 (hsub (hmap_symm hz))
    exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
  obtain ⟨Ψ, hΨ_sm, _, hΨ_levi, hΨ_cpt⟩ :=
    exists_smooth_strictly_psh_exhaustion_of_isPseudoconvex hD
  let Ψt : (Fin n → ℂ) → ℝ := Ψ ∘ (piEquiv n).symm
  have hΨt_cont : ContinuousOn Ψt U :=
    hΨ_sm.continuousOn.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
  have hsol (k : ℕ) :=
    exists_weak_dbar_three_weight_quadratic hD_open hΨ_sm hΨ_levi hΨ_cpt c hvt_mem hvt_cl k
  choose φ_seq u_seq _ hφ_ge hφ_eq hu_weak hu_int hu_est using hsol
  let E_v : ℝ := ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖vt I z‖ ^ 2 ∂μ
  let B₀ : ℝ := (2 / (q + 1 : ℝ)) * E_v
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg hU.measurableSet fun _ _ ↦ sq_nonneg _)
  obtain ⟨K, hK_mono, hK_cpt, hK_sub, _, hK_union, hK_cov⟩ :=
    exists_compact_exhaustion_open hU
  have hN_ex (m : ℕ) : ∃ N : ℕ, ∀ z ∈ K m, Ψt z ≤ (N : ℝ) := by
    obtain ⟨C, hC⟩ := (hK_cpt m).exists_bound_of_continuousOn (hΨt_cont.mono (hK_sub m))
    refine ⟨Nat.ceil (max C 0), fun z hz ↦ ?_⟩
    have h1 : Ψt z ≤ max C 0 :=
      (le_abs_self (Ψt z)).trans ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left _ _))
    exact h1.trans (Nat.le_ceil _)
  choose N hN using hN_ex
  have hu_bdd (m : ℕ) (k : ℕ) (hk : N m ≤ k) (a : FormIdxW n q) :
      MemLp (u_seq k a.val) 2 (μ.restrict (K m)) ∧
        ∫ z in K m, ‖u_seq k a.val z‖ ^ 2 ∂μ ≤ Real.exp (R ^ 2) * B₀ := by
    have hK_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
    have hφ_on (z : Fin n → ℂ) (hz : z ∈ K m) : φ_seq k z = ρt z :=
      hφ_eq k z (hK_sub m hz) ((hN m z hz).trans (Nat.cast_le.2 hk))
    have hmeas : AEStronglyMeasurable (u_seq k a.val) (μ.restrict (K m)) :=
      ((hu_weak k).1 a.val a.property).integrableOn_compact_subset (hK_sub m) (hK_cpt m)
        |>.aestronglyMeasurable
    have hint_w : IntegrableOn (fun z ↦ ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z)) (K m) μ :=
      (hu_int k a.val a.property).mono_set (hK_sub m)
    have hsq_int : IntegrableOn (fun z ↦ ‖u_seq k a.val z‖ ^ 2) (K m) μ := by
      refine (hint_w.const_mul (Real.exp (R ^ 2))).mono' (hmeas.norm.pow 2) ?_
      refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hφ_on z hz]
      have hexp : 1 ≤ Real.exp (R ^ 2) * Real.exp (-ρt z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρt_le_R2 z (hK_sub m hz)])
      have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖u_seq k a.val z‖)
      linarith
    refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 hsq_int, ?_⟩
    have hle1 : ∫ z in K m, ‖u_seq k a.val z‖ ^ 2 ∂μ ≤
        Real.exp (R ^ 2) * ∫ z in K m, ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hsq_int (hint_w.const_mul _) hK_meas fun z hz ↦ ?_
      rw [hφ_on z hz]
      have hexp : 1 ≤ Real.exp (R ^ 2) * Real.exp (-ρt z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρt_le_R2 z (hK_sub m hz)])
      have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖u_seq k a.val z‖)
      linarith
    have hle2 : ∫ z in K m, ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ ≤
        ∫ z in U, ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ :=
      setIntegral_mono_set (hu_int k a.val a.property)
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
        (Eventually.of_forall (hK_sub m))
    have hle3 : ∫ z in U, ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ ≤ B₀ :=
      (Finset.single_le_sum (fun _ _ ↦ setIntegral_nonneg hU.measurableSet fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) a.property).trans (hu_est k)
    exact hle1.trans (mul_le_mul_of_nonneg_left (hle2.trans hle3) (Real.exp_nonneg _))
  obtain ⟨u_lim, σ, hσ_mono, hu_loc, hu_mem, hweak_K, hweak_cpt⟩ :=
    exists_weak_l2_loc_subseq (μ := μ) hU hK_mono hK_cpt hK_sub hK_union hK_cov
      (u := fun k (a : FormIdxW n q) ↦ u_seq k a.val) (M := fun _ ↦ Real.exp (R ^ 2) * B₀)
      (N := N) hu_bdd
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
    fun J ↦ if h : J ∈ powersetCard q (Finset.univ : Finset (Fin n)) then u_lim ⟨J, h⟩ else 0
  have hu_weak_lim : HasWeakDelBarFormOn μ U q u vt := by
    refine hasWeakDelBarFormOn_of_weak_tendsto (U_seq := fun _ ↦ U) (fun _ ↦ hU) monotone_const
      (iUnion_const U) (fun k ↦ hu_weak (σ k)) (fun J hJ ↦ by
        simp only [u, hJ, ↓reduceDIte]; exact hu_loc ⟨J, hJ⟩)
      (fun I hI ↦ hvt_cl.1 I hI)
      (fun J hJ ψ hψ hψc hψs ↦ by
        simp only [u, hJ, ↓reduceDIte]
        exact hweak_cpt ⟨J, hJ⟩ ψ hψ hψc hψs)
  have hKm_est (m : ℕ) :
      ∑ a : FormIdxW n q, ∫ z in K m, ‖u_lim a z‖ ^ 2 * Real.exp (-ρt z) ∂μ ≤ B₀ := by
    refine sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (hK_cpt m)
      (hρt_cont.mono (hK_sub m)) (ρ_seq := fun _ ↦ ρt)
      (Eventually.of_forall fun _ ↦ hρt_cont.mono (hK_sub m)) (fun _ _ ↦ tendsto_const_nhds)
      (hu_mem m) (Filter.eventually_atTop.2 ⟨N m, fun k hk a ↦
        (hu_bdd m (σ k) (hk.trans (hσ_mono.id_le k)) a).1⟩)
      (hweak_K m) hB₀_nn ?_
    refine Filter.eventually_atTop.2 ⟨N m, fun k hk ↦ ?_⟩
    have hσk : N m ≤ σ k := hk.trans (hσ_mono.id_le k)
    have hK_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
    calc ∑ a : FormIdxW n q, ∫ z in K m, ‖u_seq (σ k) a.val z‖ ^ 2 * Real.exp (-ρt z) ∂μ
        = ∑ a : FormIdxW n q,
            ∫ z in K m, ‖u_seq (σ k) a.val z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ setIntegral_congr_fun hK_meas fun z hz ↦ ?_
          rw [hφ_eq (σ k) z (hK_sub m hz) ((hN m z hz).trans (Nat.cast_le.2 hσk))]
      _ ≤ ∑ a : FormIdxW n q,
            ∫ z in U, ‖u_seq (σ k) a.val z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ :=
          Finset.sum_le_sum fun a _ ↦ setIntegral_mono_set (hu_int (σ k) a.val a.property)
            (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
            (Eventually.of_forall (hK_sub m))
      _ = ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            ∫ z in U, ‖u_seq (σ k) J z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ :=
          Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n)))
            (fun J ↦ ∫ z in U, ‖u_seq (σ k) J z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ)
      _ ≤ B₀ := hu_est (σ k)
  obtain ⟨hint_lim, hest_lim⟩ :=
    integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion hU hK_mono hK_cpt
      hK_sub hK_union hρt_cont hu_mem hB₀_nn hKm_est
  have hsum_eq (z : Fin n → ℂ) :
      (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) * Real.exp (-ρt z) =
        (∑ a : FormIdxW n q, ‖u_lim a z‖ ^ 2) * Real.exp (-ρt z) := by
    congr 1
    rw [← Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n)))]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [u, a.property, ↓reduceDIte]
  have hint_u_exp : IntegrableOn (fun z ↦
      (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) * Real.exp (-ρt z))
      U μ :=
    hint_lim.congr (.of_forall fun z ↦ (hsum_eq z).symm)
  have hu_meas (K₀ : Finset (Fin n))
      (hK₀ : K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      AEStronglyMeasurable (u K₀) (μ.restrict U) :=
    (hu_weak_lim.1 K₀ hK₀).aestronglyMeasurable
  have hu_sq_int (K₀ : Finset (Fin n))
      (hK₀ : K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖u K₀ z‖ ^ 2) U μ := by
    refine (hint_u_exp.const_mul (Real.exp (R ^ 2))).mono' ((hu_meas K₀ hK₀).norm.pow 2) ?_
    refine (ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hexp : 1 ≤ Real.exp (R ^ 2) * Real.exp (-ρt z) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρt_le_R2 z hz])
    have hterm : ‖u K₀ z‖ ^ 2 ≤
        ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u J z‖ ^ 2 :=
      Finset.single_le_sum (f := fun J ↦ ‖u J z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hK₀
    calc ‖u K₀ z‖ ^ 2
        = ‖u K₀ z‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖u K₀ z‖ ^ 2 * (Real.exp (R ^ 2) * Real.exp (-ρt z)) :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = Real.exp (R ^ 2) * (‖u K₀ z‖ ^ 2 * Real.exp (-ρt z)) := by ring
      _ ≤ Real.exp (R ^ 2) *
            ((∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u J z‖ ^ 2) *
              Real.exp (-ρt z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm (Real.exp_nonneg _))
            (Real.exp_nonneg _)
  refine ⟨u, hu_weak_lim,
    fun K₀ hK₀ ↦ (memLp_two_iff_integrable_sq_norm (hu_meas K₀ hK₀)).2 (hu_sq_int K₀ hK₀), ?_⟩
  rw [← integral_finsetSum _ fun K₀ hK₀ ↦ hu_sq_int K₀ hK₀]
  have hle_exp :
      ∫ z in U, (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) ∂μ ≤
        Real.exp (R ^ 2) *
          ∫ z in U, (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) *
            Real.exp (-ρt z) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrable_finsetSum _ fun K₀ hK₀ ↦ hu_sq_int K₀ hK₀)
      (hint_u_exp.const_mul (Real.exp (R ^ 2))) hU.measurableSet fun z hz ↦ ?_
    have hexp : 1 ≤ Real.exp (R ^ 2) * Real.exp (-ρt z) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρt_le_R2 z hz])
    have hnn : 0 ≤ ∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2)
        = (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) * 1 :=
          (mul_one _).symm
      _ ≤ (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) *
            (Real.exp (R ^ 2) * Real.exp (-ρt z)) :=
          mul_le_mul_of_nonneg_left hexp hnn
      _ = Real.exp (R ^ 2) *
            ((∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) *
              Real.exp (-ρt z)) := by ring
  have hw_est :
      ∫ z in U, (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) *
          Real.exp (-ρt z) ∂μ ≤ B₀ := by
    rw [setIntegral_congr_fun hU.measurableSet fun z _ ↦ hsum_eq z]
    exact hest_lim
  calc ∫ z in U, (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) ∂μ
      ≤ Real.exp (R ^ 2) * B₀ :=
        hle_exp.trans (mul_le_mul_of_nonneg_left hw_est (Real.exp_nonneg _))
    _ = (2 * Real.exp (R ^ 2) / (q + 1 : ℝ)) * E_v := by
        dsimp only [B₀]; ring

/-- **Uniform unweighted `L²` distributional `∂̄`-solvability on bounded pseudoconvex open sets**:
for every bounded pseudoconvex open set `D ⊆ EuclideanSpace ℂ (Fin n)` and every degree `q : ℕ`,
there exists a domain constant `C > 0` such that every weakly `∂̄`-closed `L²` `(0, q + 1)`-form
on `U = piEquiv n '' D` admits an `L²` distributional `∂̄`-primitive with squared `L²(U)` norm at
most `C` times that of the data form. -/
theorem exists_weak_dbar_l2_of_isBounded_of_isPseudoconvex {n q : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD_bdd : Bornology.IsBounded D) (hD : IsPseudoconvex D) :
    let U : Set (Fin n → ℂ) := piEquiv n '' D
    ∃ C : ℝ, 0 < C ∧
      ∀ vt : Finset (Fin n) → (Fin n → ℂ) → ℂ,
        (∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          MemLp (vt I) 2 ((piMeasure n).restrict U)) →
        HasWeakDelBarFormOn (piMeasure n) U (q + 1) vt 0 →
        ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
          HasWeakDelBarFormOn (piMeasure n) U q u vt ∧
          (∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            MemLp (u K) 2 ((piMeasure n).restrict U)) ∧
          ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
              ∫ z in U, ‖u K z‖ ^ 2 ∂(piMeasure n) ≤
            C * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              ∫ z in U, ‖vt I z‖ ^ 2 ∂(piMeasure n) := by
  intro U
  obtain ⟨R, hR⟩ := hD_bdd.subset_ball (0 : EuclideanSpace ℂ (Fin n))
  refine ⟨2 * Real.exp (R ^ 2) / (q + 1 : ℝ), by positivity, fun vt hvt_mem hvt_cl ↦ ?_⟩
  exact exists_weak_dbar_l2_of_subset_ball_of_isPseudoconvex hD hR hvt_mem hvt_cl

/-! ### Non-Vacuity Witness on the Unit Ball in `ℂ²` -/

/-- Concrete non-vacuity witness on the unit ball `B(0, 1) ⊆ EuclideanSpace ℂ (Fin 2)`: the
constant `(0, 1)`-form `d z̄₀` is weakly `∂̄`-closed and square-integrable on `U = piEquiv 2 '' B`,
and admits a genuinely nonzero `L²(U)` distributional `∂̄`-primitive `u` obeying the sharp `2 e`
bound. -/
theorem exists_nonzero_weak_dbar_l2_unitBall_fin_two :
    let B : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
    let U : Set (Fin 2 → ℂ) := piEquiv 2 '' B
    let vt : Finset (Fin 2) → (Fin 2 → ℂ) → ℂ :=
      fun I _ ↦ if I = ({0} : Finset (Fin 2)) then 1 else 0
    ∃ u : Finset (Fin 2) → (Fin 2 → ℂ) → ℂ,
      HasWeakDelBarFormOn (piMeasure 2) U 0 u vt ∧
      MemLp (u ∅) 2 ((piMeasure 2).restrict U) ∧
      0 < ∫ z in U, ‖u ∅ z‖ ^ 2 ∂(piMeasure 2) ∧
      ∫ z in U, ‖u ∅ z‖ ^ 2 ∂(piMeasure 2) ≤
        2 * Real.exp 1 *
          ∑ I ∈ powersetCard 1 (Finset.univ : Finset (Fin 2)),
            ∫ z in U, ‖vt I z‖ ^ 2 ∂(piMeasure 2) := by
  intro B U vt
  let μ := piMeasure 2
  have hB : IsPseudoconvex B := isPseudoconvex_ball_euclideanSpace 0 zero_lt_one
  have hU : IsOpen U := (piEquiv 2).toHomeomorph.isOpenMap B isOpen_ball
  have hU_bdd : Bornology.IsBounded U :=
    ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1).image
      (piEquiv 2).continuous).isBounded.subset (image_mono ball_subset_closedBall)
  have hfin : IsFiniteMeasure (μ.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hU_bdd.measure_lt_top⟩
  have hvt_mem : ∀ I ∈ powersetCard 1 (Finset.univ : Finset (Fin 2)),
      MemLp (vt I) 2 (μ.restrict U) := fun I _ ↦ by
    dsimp only [vt]
    split_ifs <;> exact memLp_const _
  have hvt_c1 : ∀ I ∈ powersetCard 1 (Finset.univ : Finset (Fin 2)),
      ContDiffOn ℝ 1 (vt I) U := fun I _ ↦ by
    dsimp only [vt]
    split_ifs <;> exact contDiffOn_const
  have hvt_cl : HasWeakDelBarFormOn μ U 1 vt 0 := by
    refine (HasWeakDelBarFormOn.of_contDiffOn (μ := μ) hU hvt_c1).congr_ae hU
      (fun _ _ ↦ EventuallyEq.rfl) fun M _ ↦ ?_
    refine .of_forall fun z ↦ ?_
    rw [delBarCoeff_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hconst : ∃ c : ℂ, vt (M.erase j) = Function.const (Fin 2 → ℂ) c := by
      dsimp only [vt]
      split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := hconst
    rw [hc]
    simp [conjWirtingerDeriv_apply]
  obtain ⟨u, hu_weak, hu_mem, hu_est⟩ :=
    exists_weak_dbar_l2_of_subset_ball_of_isPseudoconvex (q := 0) hB Subset.rfl hvt_mem hvt_cl
  have hempty : (∅ : Finset (Fin 2)) ∈ powersetCard 0 (Finset.univ : Finset (Fin 2)) := by simp
  have hu_mem0 : MemLp (u ∅) 2 (μ.restrict U) := hu_mem ∅ hempty
  have hu_est0 : ∫ z in U, ‖u ∅ z‖ ^ 2 ∂μ ≤
      2 * Real.exp 1 *
        ∑ I ∈ powersetCard 1 (Finset.univ : Finset (Fin 2)), ∫ z in U, ‖vt I z‖ ^ 2 ∂μ := by
    have hpow : powersetCard 0 (Finset.univ : Finset (Fin 2)) = {∅} := by ext S; simp
    rw [hpow, Finset.sum_singleton] at hu_est
    simpa using hu_est
  refine ⟨u, hu_weak, hu_mem0, ?_, hu_est0⟩
  have hnn : 0 ≤ ∫ z in U, ‖u ∅ z‖ ^ 2 ∂μ :=
    setIntegral_nonneg hU.measurableSet fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · exfalso
    have hsq_int : IntegrableOn (fun z ↦ ‖u ∅ z‖ ^ 2) U μ :=
      (memLp_two_iff_integrable_sq_norm hu_mem0.aestronglyMeasurable).1 hu_mem0
    have hae_sq : (fun z ↦ ‖u ∅ z‖ ^ 2) =ᵐ[μ.restrict U] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hsq_int).1 hzero.symm
    have hae_u : u ∅ =ᵐ[μ.restrict U] 0 :=
      hae_sq.mono fun z hz ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 hz)
    have hweak0 : HasWeakDelBarFormOn μ U 0 0 vt :=
      hu_weak.congr_ae hU (fun K hK ↦ by
        have hK0 : K = ∅ := by simpa using hK
        subst hK0; exact hae_u) (fun _ _ ↦ EventuallyEq.rfl)
    have h0U : (0 : Fin 2 → ℂ) ∈ U := ⟨0, mem_ball_self zero_lt_one, map_zero _⟩
    obtain ⟨χ, hχ_sm, hχ_01, hχ_one, hχ_cpt, hχ_ts⟩ :=
      (isCompact_singleton (x := (0 : Fin 2 → ℂ))).exists_contDiff_cutoff_eventuallyEq_one hU
        (singleton_subset_iff.2 h0U)
    have hI0 : ({0} : Finset (Fin 2)) ∈ powersetCard 1 (Finset.univ : Finset (Fin 2)) := by decide
    have hη_sm : ContDiff ℝ ∞ (fun z ↦ (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ_sm
    have hη_cpt : HasCompactSupport (fun z ↦ (χ z : ℂ)) :=
      hχ_cpt.comp_left Complex.ofReal_zero
    have hη_ts : tsupport (fun z ↦ (χ z : ℂ)) ⊆ U :=
      (tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_ts
    have hid := hweak0.2.2 (fun z ↦ (χ z : ℂ)) hη_sm hη_cpt hη_ts {0} hI0
    simp only [vt, ↓reduceIte, one_mul, Pi.zero_apply, zero_mul, integral_zero, mul_zero,
      Finset.sum_const_zero, neg_zero] at hid
    have hχ_int : Integrable χ μ := hχ_sm.continuous.integrable_of_hasCompactSupport hχ_cpt
    have hχ_pos : 0 < ∫ z, χ z ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hχ_01 (mem_range_self z)).1) hχ_int]
      have h0_supp : (0 : Fin 2 → ℂ) ∈ Function.support χ := by
        have h1 : χ 0 = 1 := (hχ_one 0 (mem_singleton 0)).self_of_nhds
        simp [Function.mem_support, h1]
      exact hχ_sm.continuous.isOpen_support.measure_pos μ ⟨0, h0_supp⟩
    have h0 := (Complex.ofRealCLM.integral_comp_comm hχ_int).symm.trans hid
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_eq_zero] at h0
    linarith
  · exact hpos

end Complex
