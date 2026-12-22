module

public import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannOperator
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

/-!
# Two-Region Weighted $L^2$ $\overline{\partial}$-Solvability with Compact Error

This module generalizes Hörmander's three-weight $L^2$ $\overline{\partial}$-solvability
(`PaperLib.Analysis.SeveralComplexVariables.WeakCompoundHormander`) from the quadratic weight to
any bounded nonnegative $C^2$ weight $\rho : D \to [0, B]$ on a pseudoconvex open set
$D \subseteq \mathbb{C}^n$ whose compound Levi curvature on $(0, q + 1)$-forms is bounded below by
$\delta_0 > 0$ globally on $D$ and by $M > 0$ outside a compact subset $K \subseteq D$.

The resulting distributional primitive $u \in L^2_{(0, q)}(D)$ of a weakly
$\overline{\partial}$-closed $(0, q + 1)$-form $v$ satisfies the two-region Catlin--Fu--Straube
energy estimate
$$
  \|u\|_{L^2(D)}^2 \le 2 e^B \bigl(M^{-1} \|v\|_{L^2(D)}^2 + \delta_0^{-1} \|v\|_{L^2(K)}^2\bigr).
$$
Notice that the factor $2 e^B$ depends only on the uniform upper bound $B$ of the weight, while
the large parameter $M$ enters inversely on all of $D$ and the small parameter $\delta_0$ enters
only on the compact interior subset $K$.

## Main declarations

* `PaperLib.Complex.exists_weak_dbar_l2_of_two_region_weight`: coordinate-space two-region $L^2$
  $\overline{\partial}$-solvability on `U = piEquiv n '' D`.
* `PaperLib.Complex.exists_l2WeakDbar_of_two_region_weight`: `L2DolbeaultForm` wrapper on
  `EuclideanSpace ℂ (Fin n)` giving `HasL2WeakDbar D g v` with the two-region energy bound.

## References

* L. Hörmander, *$L^2$ estimates and existence theorems for the $\bar\partial$ operator*, Acta
  Math. 113 (1965), 89--152.
* E. J. Straube, *Lectures on the $\mathcal{L}^2$-Sobolev Theory of the
  $\overline{\partial}$-Neumann Problem*, ESI Lectures in Mathematics and Physics, European
  Mathematical Society, 2010, Ch. 4.
* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory
  Metric Set TauCeti TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace PaperLib.Complex

private abbrev FormIdxTR (n k : ℕ) :=
  {I : Finset (Fin n) // I ∈ powersetCard k (Finset.univ : Finset (Fin n))}

/-! ### Fixed-Threshold Three-Weight Solvability for Two-Region Weights -/

private lemma exists_weak_dbar_three_weight_two_region {n q : ℕ}
    {D K : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ D)
    {Ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hΨ_sm : ContDiffOn ℝ ∞ Ψ D)
    (hΨ_levi : ∀ z ∈ D, ∀ w : EuclideanSpace ℂ (Fin n), ‖w‖ ^ 2 ≤ (leviForm Ψ z w w).re)
    (hΨ_cpt : ∀ s : ℝ, IsCompact {z ∈ D | Ψ z ≤ s})
    {δ₀ M : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 < M)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ_c2 : ContDiffOn ℝ 2 ρ D)
    (hρ_nn : ∀ z ∈ D, 0 ≤ ρ z)
    (hcurv_all : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
      z ∈ piEquiv n '' D →
        δ₀ * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
          ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            (leviForm (ρ ∘ (piEquiv n).symm) z
              (signedFormSlice g K' z) (signedFormSlice g K' z)).re)
    (hcurv_out : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
      z ∈ piEquiv n '' (D \ K) →
        M * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
          ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            (leviForm (ρ ∘ (piEquiv n).symm) z
              (signedFormSlice g K' z) (signedFormSlice g K' z)).re)
    {vt : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hvt_mem : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (vt I) 2 ((piMeasure n).restrict (piEquiv n '' D)))
    (hvt_cl : HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' D) (q + 1) vt 0)
    (k : ℕ) :
    let U : Set (Fin n → ℂ) := piEquiv n '' D
    let K_pi : Set (Fin n → ℂ) := piEquiv n '' K
    let ρt : (Fin n → ℂ) → ℝ := ρ ∘ (piEquiv n).symm
    let Ψt : (Fin n → ℂ) → ℝ := Ψ ∘ (piEquiv n).symm
    ∃ (φ₁ : (Fin n → ℂ) → ℝ) (u : Finset (Fin n) → (Fin n → ℂ) → ℂ),
      ContinuousOn φ₁ U ∧
      (∀ z ∈ U, ρt z ≤ φ₁ z) ∧
      (∀ z ∈ U, Ψt z ≤ (k : ℝ) → φ₁ z = ρt z) ∧
      HasWeakDelBarFormOn (piMeasure n) U q u vt ∧
      (∀ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        IntegrableOn (fun z ↦ ‖u K' z‖ ^ 2 * Real.exp (-φ₁ z)) U (piMeasure n)) ∧
      ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K' z‖ ^ 2 * Real.exp (-φ₁ z) ∂(piMeasure n) ≤
        2 * (M⁻¹ * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              ∫ z in U, ‖vt I z‖ ^ 2 ∂(piMeasure n) +
            δ₀⁻¹ * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              ∫ z in K_pi, ‖vt I z‖ ^ 2 ∂(piMeasure n)) := by
  classical
  intro U K_pi ρt Ψt
  let μ := piMeasure n
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD
  have hKpi_cpt : IsCompact K_pi := hK_cpt.image (piEquiv n).continuous
  have hKpi_meas : MeasurableSet K_pi := hKpi_cpt.isClosed.measurableSet
  have hKpi_sub : K_pi ⊆ U := Set.image_mono hK_sub
  have hmap_symm : MapsTo (piEquiv n).symm U D := by
    rintro z ⟨w, hw, rfl⟩; simpa using hw
  have hΨt_sm : ContDiffOn ℝ ∞ Ψt U :=
    hΨ_sm.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
      hmap_symm
  have hρt_c2 : ContDiffOn ℝ 2 ρt U :=
    hρ_c2.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
      hmap_symm
  have hρt_nn : ∀ z ∈ U, 0 ≤ ρt z := fun z hz ↦ hρ_nn ((piEquiv n).symm z) (hmap_symm hz)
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
  have hK_cpt_m (m : ℕ) : IsCompact (Kset m) := by
    have heq : Kset m = piEquiv n '' {w ∈ D | Ψ w ≤ (m : ℝ)} := by
      ext z
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hle⟩
        exact ⟨w, ⟨hw, by simpa [Ψt] using hle⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hle⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by simpa [Ψt] using hle⟩
    rw [heq]
    exact (hΨ_cpt m).image (piEquiv n).continuous
  have hK_sub_m (m : ℕ) : Kset m ⊆ U := fun _ hz ↦ hz.1
  have hO_open (m : ℕ) : IsOpen (Oset m) :=
    hΨt_sm.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hK_sub_O (m : ℕ) : Kset m ⊆ Oset (m + 1) := fun z ⟨hzU, hle⟩ ↦
    ⟨hzU, by push_cast; linarith⟩
  have hη_ex (m : ℕ) : ∃ η : (Fin n → ℂ) → ℝ,
      ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ z ∈ Kset m, η =ᶠ[𝓝 z] 1) ∧ HasCompactSupport η ∧ tsupport η ⊆ Oset (m + 1) := by
    obtain ⟨η, hsm, h01, hone, hcpt, hts⟩ :=
      (hK_cpt_m m).exists_contDiff_cutoff_eventuallyEq_one (hO_open (m + 1)) (hK_sub_O m)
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
    obtain ⟨G, hG⟩ := (hK_cpt_m m).exists_bound_of_continuousOn (hc.mono (hK_sub_m m))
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
    refine (ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hφ₂_nn : 0 ≤ φ₂ z := add_nonneg (hρt_nn z hz) (hr_pos (Ψt z)).1
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  let E_U : ℝ := ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖vt I z‖ ^ 2 ∂μ
  let E_K : ℝ := ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
    ∫ z in K_pi, ‖vt I z‖ ^ 2 ∂μ
  have hEU_nn : 0 ≤ E_U := Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg hU.measurableSet fun _ _ ↦ sq_nonneg _
  have hEK_nn : 0 ≤ E_K := Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg hKpi_meas fun _ _ ↦ sq_nonneg _
  let I₀ : ℝ := M⁻¹ * E_U + δ₀⁻¹ * E_K
  have hI₀_nn : 0 ≤ I₀ := add_nonneg (mul_nonneg (inv_nonneg.2 hM.le) hEU_nn)
    (mul_nonneg (inv_nonneg.2 hδ₀.le) hEK_nn)
  let θ₁ (ψ : Finset (Fin n) → (Fin n → ℂ) → ℂ) (K' : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
    (Real.exp (-ψk z) : ℂ) * weightedDelBarAdj φ₂ ψ K' z
  have hθ₁_prop (ψ : c2CompactFormsOn U (q + 1)) (K' : Finset (Fin n))
      (hK' : K' ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      Continuous (θ₁ ψ.val K') ∧ HasCompactSupport (θ₁ ψ.val K') ∧ tsupport (θ₁ ψ.val K') ⊆ U ∧
        MemLp (θ₁ ψ.val K') 2 ν₁ := by
    let S : Set (Fin n → ℂ) :=
      ⋃ j ∈ Finset.univ \ K', tsupport (ψ.val (insert j K'))
    have hS_cpt : IsCompact S := (Finset.univ \ K').isCompact_biUnion fun j hj ↦ by
      have hI : insert j K' ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK').2]⟩
      exact (ψ.property _ hI).2.1
    have hS_sub : S ⊆ U := iUnion₂_subset fun j hj ↦ by
      have hI : insert j K' ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK').2]⟩
      exact (ψ.property _ hI).2.2
    have hts : tsupport (θ₁ ψ.val K') ⊆ S :=
      closure_minimal (fun z hz ↦ by
        by_contra hnot
        have hadj0 : weightedDelBarAdj φ₂ ψ.val K' z = 0 := by
          rw [weightedDelBarAdj_def, neg_eq_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjnot : z ∉ tsupport (ψ.val (insert j K')) := fun hm ↦
            hnot (mem_iUnion₂.2 ⟨j, hj, hm⟩)
          have h0 : ψ.val (insert j K') =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hjnot
          rw [twistedWirtingerDeriv_def, h0.wirtingerDeriv_eq, h0.self_of_nhds,
            wirtingerDeriv_apply]; simp
        exact hz (by simp [θ₁, hadj0])) hS_cpt.isClosed
    have hcpt : HasCompactSupport (θ₁ ψ.val K') :=
      hS_cpt.of_isClosed_subset (isClosed_tsupport _) hts
    have hcontOn : ContinuousOn (θ₁ ψ.val K') U := by
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hψk_sm.continuousOn.neg)).mul ?_
      rw [funext (weightedDelBarAdj_def φ₂ ψ.val K')]
      refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
      have hI : insert j K' ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK').2]⟩
      exact continuousOn_const.mul
        ((contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hφ₂_c2
          ((ψ.property _ hI).1.contDiffOn.of_le (by norm_num)) (by norm_num) j).continuousOn)
    have hcont : Continuous (θ₁ ψ.val K') := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ S
      · exact hcontOn.continuousAt (hU.mem_nhds (hS_sub hz))
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun hm ↦ hz (hts hm))] with y hy
        exact hy.symm
    exact ⟨hcont, hcpt, hts.trans hS_sub,
      memLp_two_open_of_continuous_compact hU hφ₁_c2.continuousOn hcont hcpt (hts.trans hS_sub)⟩
  have hduality (ψ : c2CompactFormsOn U (q + 1)) :
      ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z) ∂μ‖ ≤
        √(2 * I₀) * √(∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖θ₁ ψ.val K' z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ) := by
    obtain ⟨g, hg_mem₂, hpair_eq, hg_cl, hg_adj₂⟩ :=
      exists_projected_closed_form hU hφ₂_c2 hvt_mem₂ hvt_cl ψ
    let Eθ : ℝ := ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      ∫ z in U, ‖θ₁ ψ.val K' z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ
    let Q (z : Fin n → ℂ) : ℝ :=
      ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (leviForm ρt z (signedFormSlice g K' z) (signedFormSlice g K' z)).re
    have hQ_nn (z : Fin n → ℂ) (hz : z ∈ U) : 0 ≤ Q z :=
      (mul_nonneg hδ₀.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hcurv_all g z hz)
    obtain ⟨hQ_intU, hQ_bound⟩ := compound_three_weight_curvature_est_of_nonneg hU hΨt_sm hΨt_levi
      hK_cpt_m hρt_c2 hη_sm hη_01 hη_one hη_cpt hη_ts hSη_nn hSη_bound k
      hγ_sm hγ_pos (fun j t ht ↦ (hγ_ge j t ht).1) hr_sm hr_pos hgrad_dom
      hQ_nn hg_mem₂ hg_cl hg_adj₂ (hθ₁_prop ψ)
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
    let S_vt (z : Fin n → ℂ) : ℝ :=
      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖vt I z‖ ^ 2
    have hSvt_nn (z : Fin n → ℂ) : 0 ≤ S_vt z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSvt_int : IntegrableOn S_vt U μ := integrable_finsetSum _ fun I hI ↦ hvt_sq_int I hI
    let f1 (z : Fin n → ℂ) : ℝ :=
      K_pi.indicator (fun w ↦ δ₀⁻¹ * S_vt w) z + (U \ K_pi).indicator (fun w ↦ M⁻¹ * S_vt w) z
    let f2 (z : Fin n → ℂ) : ℝ :=
      if z ∈ U then Q z * Real.exp (-φ₃ z) else 0
    have hf1_nn (z : Fin n → ℂ) : 0 ≤ f1 z :=
      add_nonneg
        (Set.indicator_nonneg (fun w _ ↦ mul_nonneg (inv_nonneg.2 hδ₀.le) (hSvt_nn w)) z)
        (Set.indicator_nonneg (fun w _ ↦ mul_nonneg (inv_nonneg.2 hM.le) (hSvt_nn w)) z)
    have hf2_nn (z : Fin n → ℂ) : 0 ≤ f2 z := by
      dsimp only [f2]; split_ifs with hz
      · exact mul_nonneg (hQ_nn z hz) (Real.exp_nonneg _)
      · exact le_rfl
    have hf1_int : IntegrableOn f1 U μ :=
      ((hSvt_int.const_mul δ₀⁻¹).indicator hKpi_meas).add
        ((hSvt_int.const_mul M⁻¹).indicator (hU.measurableSet.diff hKpi_meas))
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
            S_vt z *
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
        have h2 := hρt_nn z hz
        dsimp only [φ₁, φ₂, φ₃] at h1 ⊢
        linarith
      have hS_prod :
          S_vt z * (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) ≤
            f1 z * Q z := by
        by_cases hzK : z ∈ K_pi
        · have hf1_eq : f1 z = δ₀⁻¹ * S_vt z := by
            dsimp only [f1]
            rw [Set.indicator_of_mem hzK,
              Set.indicator_of_notMem (fun h : z ∈ U \ K_pi ↦ h.2 hzK), add_zero]
          rw [hf1_eq]
          have hQ := hcurv_all g z hz
          calc S_vt z *
                (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2)
              = (δ₀⁻¹ * S_vt z) *
                (δ₀ * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) := by
                field_simp [hδ₀.ne']
            _ ≤ (δ₀⁻¹ * S_vt z) * Q z :=
                mul_le_mul_of_nonneg_left hQ (mul_nonneg (inv_nonneg.2 hδ₀.le) (hSvt_nn z))
        · have hz_out : z ∈ piEquiv n '' (D \ K) := by
            obtain ⟨w, hwD, rfl⟩ := hz
            exact ⟨w, ⟨hwD, fun hwK ↦ hzK ⟨w, hwK, rfl⟩⟩, rfl⟩
          have hf1_eq : f1 z = M⁻¹ * S_vt z := by
            dsimp only [f1]
            rw [Set.indicator_of_notMem hzK,
              Set.indicator_of_mem (show z ∈ U \ K_pi from ⟨hz, hzK⟩), zero_add]
          rw [hf1_eq]
          have hQ := hcurv_out g z hz_out
          calc S_vt z *
                (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2)
              = (M⁻¹ * S_vt z) *
                (M * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2) := by
                field_simp [hM.ne']
            _ ≤ (M⁻¹ * S_vt z) * Q z :=
                mul_le_mul_of_nonneg_left hQ (mul_nonneg (inv_nonneg.2 hM.le) (hSvt_nn z))
      have hsq : (‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
            conj (vt I z) * g I z‖ * Real.exp (-φ₂ z)) ^ 2 ≤ f1 z * f2 z := by
        rw [mul_pow]
        simp only [f2, hz, ↓reduceIte]
        calc _ ≤ (S_vt z *
                (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2)) *
              Real.exp (-φ₃ z) :=
            mul_le_mul hcs_fin hexp_le (sq_nonneg _)
              (mul_nonneg (hSvt_nn z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          _ ≤ (f1 z * Q z) * Real.exp (-φ₃ z) :=
            mul_le_mul_of_nonneg_right hS_prod (Real.exp_nonneg _)
          _ = f1 z * (Q z * Real.exp (-φ₃ z)) := by ring
      rw [← Real.sqrt_mul (hf1_nn z)]
      exact (Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hf1_le : ∫ z in U, f1 z ∂μ ≤ I₀ := by
      have h1 : IntegrableOn (K_pi.indicator (fun w ↦ δ₀⁻¹ * S_vt w)) U μ :=
        (hSvt_int.const_mul δ₀⁻¹).indicator hKpi_meas
      have h2 : IntegrableOn ((U \ K_pi).indicator (fun w ↦ M⁻¹ * S_vt w)) U μ :=
        (hSvt_int.const_mul M⁻¹).indicator (hU.measurableSet.diff hKpi_meas)
      rw [show ∫ z in U, f1 z ∂μ =
            (∫ z in U, K_pi.indicator (fun w ↦ δ₀⁻¹ * S_vt w) z ∂μ) +
            (∫ z in U, (U \ K_pi).indicator (fun w ↦ M⁻¹ * S_vt w) z ∂μ) from
          integral_add h1 h2]
      rw [setIntegral_indicator hKpi_meas, Set.inter_eq_right.2 hKpi_sub,
        setIntegral_indicator (hU.measurableSet.diff hKpi_meas),
        Set.inter_eq_right.2 Set.sdiff_subset,
        integral_const_mul, integral_const_mul]
      have hUK : ∫ z in U \ K_pi, S_vt z ∂μ ≤ ∫ z in U, S_vt z ∂μ :=
        setIntegral_mono_set hSvt_int (.of_forall hSvt_nn) (Eventually.of_forall Set.sdiff_subset)
      have hU_eq : ∫ z in U, S_vt z ∂μ = E_U :=
        integral_finsetSum _ fun I hI ↦ hvt_sq_int I hI
      have hK_eq : ∫ z in K_pi, S_vt z ∂μ = E_K :=
        integral_finsetSum _ fun I hI ↦ (hvt_sq_int I hI).mono_set hKpi_sub
      rw [hK_eq]
      have hM_le : M⁻¹ * ∫ z in U \ K_pi, S_vt z ∂μ ≤ M⁻¹ * E_U := by
        rw [← hU_eq]; exact mul_le_mul_of_nonneg_left hUK (inv_nonneg.2 hM.le)
      dsimp only [I₀]; linarith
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
          rw [hf2_eq]
          exact mul_le_mul (Real.sqrt_le_sqrt hf1_le) (Real.sqrt_le_sqrt hQ_bound)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = √(2 * I₀) * √Eθ := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]; ring
  let T : c2CompactFormsOn U (q + 1) →ₗ[ℂ] PiLp 2 (fun _ : FormIdxTR n q ↦ Lp ℂ 2 ν₁) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun K' : FormIdxTR n q ↦
        (hθ₁_prop ψ K'.val K'.property).2.2.2.toLp (θ₁ ψ.val K'.val)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext1 K'
        refine Lp.ext ?_
        filter_upwards [(hθ₁_prop (ψ₁ + ψ₂) K'.val K'.property).2.2.2.coeFn_toLp,
          Lp.coeFn_add ((hθ₁_prop ψ₁ K'.val K'.property).2.2.2.toLp (θ₁ ψ₁.val K'.val))
            ((hθ₁_prop ψ₂ K'.val K'.property).2.2.2.toLp (θ₁ ψ₂.val K'.val)),
          (hθ₁_prop ψ₁ K'.val K'.property).2.2.2.coeFn_toLp,
          (hθ₁_prop ψ₂ K'.val K'.property).2.2.2.coeFn_toLp] with z hz had h1 h2
        rw [hz, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
          had, Pi.add_apply, h1, h2]
        dsimp only [θ₁]
        rw [← mul_add]
        congr 1
        rw [weightedDelBarAdj_def, weightedDelBarAdj_def, weightedDelBarAdj_def, ← neg_add,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hI : insert j K'.val ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
              (Finset.mem_powersetCard.1 K'.property).2]⟩
        rw [← mul_add]
        congr 1
        exact twistedWirtingerDeriv_add (φ := φ₂)
          ((ψ₁.property _ hI).1.differentiable (by norm_num) z)
          ((ψ₂.property _ hI).1.differentiable (by norm_num) z) j
      map_smul' := fun s ψ ↦ by
        ext1 K'
        refine Lp.ext ?_
        filter_upwards [(hθ₁_prop (s • ψ) K'.val K'.property).2.2.2.coeFn_toLp,
          Lp.coeFn_smul s ((hθ₁_prop ψ K'.val K'.property).2.2.2.toLp (θ₁ ψ.val K'.val)),
          (hθ₁_prop ψ K'.val K'.property).2.2.2.coeFn_toLp] with z hz hsm h1
        rw [hz, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp,
          hsm, Pi.smul_apply, h1, smul_eq_mul]
        dsimp only [θ₁]
        have htw :
            weightedDelBarAdj φ₂ (s • ψ).val K'.val z =
              s * weightedDelBarAdj φ₂ ψ.val K'.val z := by
          rw [weightedDelBarAdj_def, weightedDelBarAdj_def, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1' : twistedWirtingerDeriv φ₂ j (fun y ↦ s * ψ.val (insert j K'.val) y) z =
              s * twistedWirtingerDeriv φ₂ j (ψ.val (insert j K'.val)) z :=
            twistedWirtingerDeriv_const_mul φ₂ j s (ψ.val (insert j K'.val)) z
          change (-1 : ℂ) ^ #{i ∈ K'.val | i < j} *
              twistedWirtingerDeriv φ₂ j (fun y ↦ s * ψ.val (insert j K'.val) y) z = _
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
      ‖e ψ‖ ^ 2 = ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∫ z in U, ‖θ₁ ψ.val K' z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ := by
    change ‖T ψ‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach (powersetCard q Finset.univ)]
    refine Finset.sum_congr rfl fun K' _ ↦ ?_
    change ‖(hθ₁_prop ψ K'.val K'.property).2.2.2.toLp (θ₁ ψ.val K'.val)‖ ^ 2 = _
    rw [norm_toLp_expWeightMeasure_sq hφ₁_meas (hθ₁_prop ψ K'.val K'.property).2.2.2]
    exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [Set.indicator_of_mem hz]
  have hL_bound (ψ : c2CompactFormsOn U (q + 1)) : ‖L ψ‖ ≤ √(2 * I₀) * ‖e ψ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (e ψ)), he_norm_sq ψ]
    exact hduality ψ
  let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
  have hℓ_norm : ‖ℓ‖ ≤ √(2 * I₀) :=
    LinearMap.opNorm_extendOfNorm_le he_dense (Real.sqrt_nonneg _) hL_bound
  let U_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
  let U_H₁ : PiLp 2 (fun _ : FormIdxTR n q ↦ Lp ℂ 2 ν₁) := U_sub.val
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
    fun K' ↦ if h : K' ∈ powersetCard q (Finset.univ : Finset (Fin n)) then
      (U_H₁ ⟨K', h⟩ : (Fin n → ℂ) → ℂ) else 0
  have hu_mem₁ (K' : Finset (Fin n))
      (hK' : K' ∈ powersetCard q (Finset.univ : Finset (Fin n))) : MemLp (u K') 2 ν₁ := by
    simp only [u, hK', ↓reduceDIte]; exact Lp.memLp (U_H₁ ⟨K', hK'⟩)
  have hu_int (K' : Finset (Fin n))
      (hK' : K' ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖u K' z‖ ^ 2 * Real.exp (-φ₁ z)) U μ :=
    (integrableOn_exp_neg_iff_indicator_open hU).2
      ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K' hK')).2
  have hu_norm_sq :
      ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K' z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ ≤ 2 * I₀ := by
    have heq : ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K' z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ = ‖U_H₁‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach (powersetCard q Finset.univ)]
      refine Finset.sum_congr rfl fun K' _ ↦ ?_
      have hK_eq : U_H₁ K' = (hu_mem₁ K'.val K'.property).toLp (u K'.val) := by
        rcases K' with ⟨K', hK'⟩
        refine Lp.ext ?_
        filter_upwards [(hu_mem₁ K' hK').coeFn_toLp] with z hz
        simpa only [u, hK', ↓reduceDIte] using hz.symm
      rw [hK_eq, norm_toLp_expWeightMeasure_sq hφ₁_meas (hu_mem₁ K'.val K'.property)]
      exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by simp [Set.indicator_of_mem hz]
    rw [heq]
    have hnorm : ‖U_H₁‖ ≤ √(2 * I₀) :=
      (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ Vbar).symm ℓ).trans_le hℓ_norm
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt (by linarith))
  have hpair_u (ψ : c2CompactFormsOn U (q + 1)) :
      ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K' z) * weightedDelBarAdj φ₂ ψ.val K' z * Real.exp (-φ₂ z) ∂μ =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z) ∂μ := by
    have h1 : ⟪U_sub, e ψ⟫_ℂ = L ψ :=
      InnerProductSpace.toDual_symm_apply.trans
        (LinearMap.extendOfNorm_eq he_dense ⟨√(2 * I₀), hL_bound⟩ ψ)
    have hLHS : ⟪U_sub, e ψ⟫_ℂ =
        ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K' z) * weightedDelBarAdj φ₂ ψ.val K' z * Real.exp (-φ₂ z) ∂μ := by
      change ⟪U_H₁, T ψ⟫_ℂ = _
      rw [PiLp.inner_apply, ← Finset.sum_attach (powersetCard q Finset.univ)]
      refine Finset.sum_congr rfl fun K' _ ↦ ?_
      have hK_eq : U_H₁ K' = (hu_mem₁ K'.val K'.property).toLp (u K'.val) := by
        rcases K' with ⟨K', hK'⟩
        refine Lp.ext ?_
        filter_upwards [(hu_mem₁ K' hK').coeFn_toLp] with z hz
        simpa only [u, hK', ↓reduceDIte] using hz.symm
      change ⟪U_H₁ K', (hθ₁_prop ψ K'.val K'.property).2.2.2.toLp (θ₁ ψ.val K'.val)⟫_ℂ = _
      rw [hK_eq, inner_toLp_expWeightMeasure hφ₁_meas]
      refine setIntegral_congr_fun hU.measurableSet fun z hz ↦ ?_
      simp only [Set.indicator_of_mem hz, θ₁]
      have he : (Real.exp (-ψk z) : ℂ) * (Real.exp (-φ₁ z) : ℂ) = (Real.exp (-φ₂ z) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; simp only [φ₁, φ₂]; ring
      linear_combination conj (u K'.val z) * weightedDelBarAdj φ₂ ψ.val K'.val z * he
    exact hLHS.symm.trans h1
  have hu_weak : HasWeakDelBarFormOn μ U q u vt := by
    refine ⟨fun K' hK' ↦ locallyIntegrableOn_of_weighted_l2_open hU hφ₁_c2.continuousOn
      ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K' hK')).1 (hu_int K' hK'),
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
        conj (∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K' z) * weightedDelBarAdj φ₂ ψ_fn K' z * Real.exp (-φ₂ z) ∂μ) =
        -∑ j ∈ I_idx, (-1 : ℂ) ^ #{i ∈ I_idx | i < j} *
          ∫ z, u (I_idx.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
      rw [map_sum]
      have hK_eval (K' : Finset (Fin n))
          (hK' : K' ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
          conj (∫ z in U, conj (u K' z) * weightedDelBarAdj φ₂ ψ_fn K' z * Real.exp (-φ₂ z) ∂μ) =
            -∑ j ∈ I_idx, if I_idx.erase j = K' then
              (-1 : ℂ) ^ #{i ∈ I_idx | i < j} *
                ∫ z, u K' z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ
            else 0 := by
        rw [← integral_conj]
        have hpt (z : Fin n → ℂ) (hz : z ∈ U) :
            conj (conj (u K' z) * weightedDelBarAdj φ₂ ψ_fn K' z * Real.exp (-φ₂ z)) =
              -∑ j ∈ I_idx, if I_idx.erase j = K' then
                (-1 : ℂ) ^ #{i ∈ I_idx | i < j} *
                  (u K' z * conjWirtingerDeriv η z (Pi.single j 1))
              else 0 := by
          have hw := weightedDelBarAdj_single_exp_mul_conj_of_mem hU hφ₂_c2 hη hI_idx hK' hz
          dsimp only at hw
          simp only [map_mul, conj_conj, conj_ofReal]
          rw [mul_assoc, hw, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        rw [setIntegral_congr_fun hU.measurableSet hpt, integral_neg]
        congr 1
        have hint_j (j : Fin n) :
            IntegrableOn (fun z ↦ if I_idx.erase j = K' then
              (-1 : ℂ) ^ #{i ∈ I_idx | i < j} * (u K' z * conjWirtingerDeriv η z (Pi.single j 1))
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
              ((memLp_two_expWeightMeasure_iff hφ₁_meas).1 (hu_mem₁ K' hK')).1 (hu_int K' hK')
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
      rw [Finset.sum_eq_single (I_idx.erase j) (fun K' _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd hKm h)]
      simp
    rw [hL_conj, hR_conj] at hid
    exact hid.symm
  exact ⟨φ₁, u, hφ₁_c2.continuousOn, hφ₁_ge, hφ₁_eq_Kk, hu_weak, hu_int, hu_norm_sq⟩

/-! ### Unweighted Two-Region `L²` Solvability on Pseudoconvex Domains -/

/-- **Two-region $L^2$ distributional $\overline{\partial}$-solvability**: given a pseudoconvex
open set `D ⊆ EuclideanSpace ℂ (Fin n)`, a compact set `K ⊆ D`, and a `C²` weight `ρ : D → [0, B]`
whose compound Levi curvature on `(0, q + 1)`-forms is at least `δ₀ > 0` on `D` and at least
`M > 0` on `D \ K`, every weakly `∂̄`-closed `L²` `(0, q + 1)`-form `vt` on `U = piEquiv n '' D`
admits a distributional `∂̄`-primitive `u ∈ L²(U)` satisfying
`‖u‖²_{L²(U)} ≤ 2 * exp B * (M⁻¹ * ‖vt‖²_{L²(U)} + δ₀⁻¹ * ‖vt‖²_{L²(piEquiv n '' K)})`. -/
theorem exists_weak_dbar_l2_of_two_region_weight {n q : ℕ}
    {D K : Set (EuclideanSpace ℂ (Fin n))} (hD : IsPseudoconvex D)
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ D)
    {B δ₀ M : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 < M)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ_c2 : ContDiffOn ℝ 2 ρ D)
    (hρ_bd : ∀ z ∈ D, 0 ≤ ρ z ∧ ρ z ≤ B)
    (hcurv_all : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
      z ∈ piEquiv n '' D →
        δ₀ * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
          ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            (leviForm (ρ ∘ (piEquiv n).symm) z
              (signedFormSlice g K' z) (signedFormSlice g K' z)).re)
    (hcurv_out : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
      z ∈ piEquiv n '' (D \ K) →
        M * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
          ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            (leviForm (ρ ∘ (piEquiv n).symm) z
              (signedFormSlice g K' z) (signedFormSlice g K' z)).re)
    {vt : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hvt_mem : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (vt I) 2 ((piMeasure n).restrict (piEquiv n '' D)))
    (hvt_cl : HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' D) (q + 1) vt 0) :
    let U : Set (Fin n → ℂ) := piEquiv n '' D
    let K_pi : Set (Fin n → ℂ) := piEquiv n '' K
    ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      HasWeakDelBarFormOn (piMeasure n) U q u vt ∧
      (∀ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        MemLp (u K') 2 ((piMeasure n).restrict U)) ∧
      ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K' z‖ ^ 2 ∂(piMeasure n) ≤
        2 * Real.exp B *
          (M⁻¹ * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              ∫ z in U, ‖vt I z‖ ^ 2 ∂(piMeasure n) +
           δ₀⁻¹ * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              ∫ z in K_pi, ‖vt I z‖ ^ 2 ∂(piMeasure n)) := by
  classical
  intro U K_pi
  let μ := piMeasure n
  have hD_open : IsOpen D := hD.isOpen
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD_open
  have hKpi_meas : MeasurableSet K_pi :=
    (hK_cpt.image (piEquiv n).continuous).isClosed.measurableSet
  have hmap_symm : MapsTo (piEquiv n).symm U D := by
    rintro z ⟨w, hw, rfl⟩; simpa using hw
  let ρt : (Fin n → ℂ) → ℝ := ρ ∘ (piEquiv n).symm
  have hρt_cont : ContinuousOn ρt U :=
    hρ_c2.continuousOn.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
  have hρt_le_B (z : Fin n → ℂ) (hz : z ∈ U) : ρt z ≤ B :=
    (hρ_bd ((piEquiv n).symm z) (hmap_symm hz)).2
  obtain ⟨Ψ, hΨ_sm, _, hΨ_levi, hΨ_cpt⟩ :=
    exists_smooth_strictly_psh_exhaustion_of_isPseudoconvex hD
  let Ψt : (Fin n → ℂ) → ℝ := Ψ ∘ (piEquiv n).symm
  have hΨt_cont : ContinuousOn Ψt U :=
    hΨ_sm.continuousOn.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
  have hsol (k : ℕ) :=
    exists_weak_dbar_three_weight_two_region hD_open hK_cpt hK_sub hΨ_sm hΨ_levi hΨ_cpt
      hδ₀ hM hρ_c2 (fun z hz ↦ (hρ_bd z hz).1) hcurv_all hcurv_out hvt_mem hvt_cl k
  choose φ_seq u_seq _ hφ_ge hφ_eq hu_weak hu_int hu_est using hsol
  let E_U : ℝ := ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
    ∫ z in U, ‖vt I z‖ ^ 2 ∂μ
  let E_K : ℝ := ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
    ∫ z in K_pi, ‖vt I z‖ ^ 2 ∂μ
  let B₀ : ℝ := 2 * (M⁻¹ * E_U + δ₀⁻¹ * E_K)
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg zero_le_two (add_nonneg
    (mul_nonneg (inv_nonneg.2 hM.le) (Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg hU.measurableSet fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (inv_nonneg.2 hδ₀.le) (Finset.sum_nonneg fun _ _ ↦
      setIntegral_nonneg hKpi_meas fun _ _ ↦ sq_nonneg _)))
  obtain ⟨Kseq, hK_mono, hK_cpt_s, hK_sub_s, _, hK_union, hK_cov⟩ :=
    exists_compact_exhaustion_open hU
  have hN_ex (m : ℕ) : ∃ N : ℕ, ∀ z ∈ Kseq m, Ψt z ≤ (N : ℝ) := by
    obtain ⟨C, hC⟩ := (hK_cpt_s m).exists_bound_of_continuousOn (hΨt_cont.mono (hK_sub_s m))
    refine ⟨Nat.ceil (max C 0), fun z hz ↦ ?_⟩
    have h1 : Ψt z ≤ max C 0 :=
      (le_abs_self (Ψt z)).trans ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left _ _))
    exact h1.trans (Nat.le_ceil _)
  choose N hN using hN_ex
  have hu_bdd (m : ℕ) (k : ℕ) (hk : N m ≤ k) (a : FormIdxTR n q) :
      MemLp (u_seq k a.val) 2 (μ.restrict (Kseq m)) ∧
        ∫ z in Kseq m, ‖u_seq k a.val z‖ ^ 2 ∂μ ≤ Real.exp B * B₀ := by
    have hK_meas : MeasurableSet (Kseq m) := (hK_cpt_s m).isClosed.measurableSet
    have hφ_on (z : Fin n → ℂ) (hz : z ∈ Kseq m) : φ_seq k z = ρt z :=
      hφ_eq k z (hK_sub_s m hz) ((hN m z hz).trans (Nat.cast_le.2 hk))
    have hmeas : AEStronglyMeasurable (u_seq k a.val) (μ.restrict (Kseq m)) :=
      ((hu_weak k).1 a.val a.property).integrableOn_compact_subset (hK_sub_s m) (hK_cpt_s m)
        |>.aestronglyMeasurable
    have hint_w :
        IntegrableOn (fun z ↦ ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z)) (Kseq m) μ :=
      (hu_int k a.val a.property).mono_set (hK_sub_s m)
    have hsq_int : IntegrableOn (fun z ↦ ‖u_seq k a.val z‖ ^ 2) (Kseq m) μ := by
      refine (hint_w.const_mul (Real.exp B)).mono' (hmeas.norm.pow 2) ?_
      refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hφ_on z hz]
      have hexp : 1 ≤ Real.exp B * Real.exp (-ρt z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρt_le_B z (hK_sub_s m hz)])
      have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖u_seq k a.val z‖)
      linarith
    refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 hsq_int, ?_⟩
    have hle1 : ∫ z in Kseq m, ‖u_seq k a.val z‖ ^ 2 ∂μ ≤
        Real.exp B * ∫ z in Kseq m, ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hsq_int (hint_w.const_mul _) hK_meas fun z hz ↦ ?_
      rw [hφ_on z hz]
      have hexp : 1 ≤ Real.exp B * Real.exp (-ρt z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρt_le_B z (hK_sub_s m hz)])
      have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖u_seq k a.val z‖)
      linarith
    have hle2 : ∫ z in Kseq m, ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ ≤
        ∫ z in U, ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ :=
      setIntegral_mono_set (hu_int k a.val a.property)
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
        (Eventually.of_forall (hK_sub_s m))
    have hle3 : ∫ z in U, ‖u_seq k a.val z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ ≤ B₀ :=
      (Finset.single_le_sum (fun _ _ ↦ setIntegral_nonneg hU.measurableSet fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) a.property).trans (hu_est k)
    exact hle1.trans (mul_le_mul_of_nonneg_left (hle2.trans hle3) (Real.exp_nonneg _))
  obtain ⟨u_lim, σ, hσ_mono, hu_loc, hu_mem, hweak_K, hweak_cpt⟩ :=
    exists_weak_l2_loc_subseq (μ := μ) hU hK_mono hK_cpt_s hK_sub_s hK_union hK_cov
      (u := fun k (a : FormIdxTR n q) ↦ u_seq k a.val) (M := fun _ ↦ Real.exp B * B₀)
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
      ∑ a : FormIdxTR n q, ∫ z in Kseq m, ‖u_lim a z‖ ^ 2 * Real.exp (-ρt z) ∂μ ≤ B₀ := by
    refine sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (hK_cpt_s m)
      (hρt_cont.mono (hK_sub_s m)) (ρ_seq := fun _ ↦ ρt)
      (Eventually.of_forall fun _ ↦ hρt_cont.mono (hK_sub_s m)) (fun _ _ ↦ tendsto_const_nhds)
      (hu_mem m) (Filter.eventually_atTop.2 ⟨N m, fun k hk a ↦
        (hu_bdd m (σ k) (hk.trans (hσ_mono.id_le k)) a).1⟩)
      (hweak_K m) hB₀_nn ?_
    refine Filter.eventually_atTop.2 ⟨N m, fun k hk ↦ ?_⟩
    have hσk : N m ≤ σ k := hk.trans (hσ_mono.id_le k)
    have hK_meas : MeasurableSet (Kseq m) := (hK_cpt_s m).isClosed.measurableSet
    calc ∑ a : FormIdxTR n q, ∫ z in Kseq m, ‖u_seq (σ k) a.val z‖ ^ 2 * Real.exp (-ρt z) ∂μ
        = ∑ a : FormIdxTR n q,
            ∫ z in Kseq m, ‖u_seq (σ k) a.val z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ setIntegral_congr_fun hK_meas fun z hz ↦ ?_
          rw [hφ_eq (σ k) z (hK_sub_s m hz) ((hN m z hz).trans (Nat.cast_le.2 hσk))]
      _ ≤ ∑ a : FormIdxTR n q,
            ∫ z in U, ‖u_seq (σ k) a.val z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ :=
          Finset.sum_le_sum fun a _ ↦ setIntegral_mono_set (hu_int (σ k) a.val a.property)
            (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
            (Eventually.of_forall (hK_sub_s m))
      _ = ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            ∫ z in U, ‖u_seq (σ k) J z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ :=
          Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n)))
            (fun J ↦ ∫ z in U, ‖u_seq (σ k) J z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ)
      _ ≤ B₀ := hu_est (σ k)
  obtain ⟨hint_lim, hest_lim⟩ :=
    integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion hU hK_mono hK_cpt_s
      hK_sub_s hK_union hρt_cont hu_mem hB₀_nn hKm_est
  have hsum_eq (z : Fin n → ℂ) :
      (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) * Real.exp (-ρt z) =
        (∑ a : FormIdxTR n q, ‖u_lim a z‖ ^ 2) * Real.exp (-ρt z) := by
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
    refine (hint_u_exp.const_mul (Real.exp B)).mono' ((hu_meas K₀ hK₀).norm.pow 2) ?_
    refine (ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hexp : 1 ≤ Real.exp B * Real.exp (-ρt z) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρt_le_B z hz])
    have hterm : ‖u K₀ z‖ ^ 2 ≤
        ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u J z‖ ^ 2 :=
      Finset.single_le_sum (f := fun J ↦ ‖u J z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hK₀
    calc ‖u K₀ z‖ ^ 2
        = ‖u K₀ z‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖u K₀ z‖ ^ 2 * (Real.exp B * Real.exp (-ρt z)) :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = Real.exp B * (‖u K₀ z‖ ^ 2 * Real.exp (-ρt z)) := by ring
      _ ≤ Real.exp B *
            ((∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u J z‖ ^ 2) *
              Real.exp (-ρt z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm (Real.exp_nonneg _))
            (Real.exp_nonneg _)
  refine ⟨u, hu_weak_lim,
    fun K₀ hK₀ ↦ (memLp_two_iff_integrable_sq_norm (hu_meas K₀ hK₀)).2 (hu_sq_int K₀ hK₀), ?_⟩
  rw [← integral_finsetSum _ fun K₀ hK₀ ↦ hu_sq_int K₀ hK₀]
  have hle_exp :
      ∫ z in U, (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) ∂μ ≤
        Real.exp B *
          ∫ z in U, (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) *
            Real.exp (-ρt z) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrable_finsetSum _ fun K₀ hK₀ ↦ hu_sq_int K₀ hK₀)
      (hint_u_exp.const_mul (Real.exp B)) hU.measurableSet fun z hz ↦ ?_
    have hexp : 1 ≤ Real.exp B * Real.exp (-ρt z) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρt_le_B z hz])
    have hnn : 0 ≤ ∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2)
        = (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) * 1 :=
          (mul_one _).symm
      _ ≤ (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) *
            (Real.exp B * Real.exp (-ρt z)) :=
          mul_le_mul_of_nonneg_left hexp hnn
      _ = Real.exp B *
            ((∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) *
              Real.exp (-ρt z)) := by ring
  have hw_est :
      ∫ z in U, (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) *
          Real.exp (-ρt z) ∂μ ≤ B₀ := by
    rw [setIntegral_congr_fun hU.measurableSet fun z _ ↦ hsum_eq z]
    exact hest_lim
  calc ∫ z in U, (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) ∂μ
      ≤ Real.exp B * B₀ :=
        hle_exp.trans (mul_le_mul_of_nonneg_left hw_est (Real.exp_nonneg _))
    _ = 2 * Real.exp B * (M⁻¹ * E_U + δ₀⁻¹ * E_K) := by
        dsimp only [B₀]; ring

/-! ### `L2DolbeaultForm` Wrapper on `EuclideanSpace ℂ (Fin n)` -/

section L2DolbeaultWrapper

private lemma piMeasEquiv_symm_apply_tr {n : ℕ} (w : Fin n → ℂ) :
    (piMeasEquiv n).symm w = (piEquiv n).symm w := rfl

private lemma preimage_piMeasEquiv_symm_tr {n : ℕ} (S : Set (EuclideanSpace ℂ (Fin n))) :
    (piMeasEquiv n).symm ⁻¹' S = piEquiv n '' S := by
  ext z
  refine ⟨fun hz ↦ ⟨(piEquiv n).symm z, hz, (piEquiv n).apply_symm_apply z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  change (piMeasEquiv n).symm (piEquiv n w) ∈ S
  rwa [piMeasEquiv_symm_apply_tr, (piEquiv n).symm_apply_apply]

private lemma measurableSet_image_piEquiv_tr {n : ℕ} {S : Set (EuclideanSpace ℂ (Fin n))}
    (hS : MeasurableSet S) : MeasurableSet (piEquiv n '' S) := by
  rw [← preimage_piMeasEquiv_symm_tr]
  exact (piMeasEquiv n).symm.measurable hS

private lemma measurePreserving_piMeasEquiv_symm_restrict_tr {n : ℕ}
    (S : Set (EuclideanSpace ℂ (Fin n))) :
    MeasurePreserving (piMeasEquiv n).symm
      ((piMeasure n).restrict (piEquiv n '' S))
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict S) := by
  have h := (measurePreserving_piMeasEquiv_symm n).restrict_preimage_emb
    (piMeasEquiv n).symm.measurableEmbedding S
  rwa [preimage_piMeasEquiv_symm_tr] at h

private lemma measurePreserving_piMeasEquiv_restrict_tr {n : ℕ}
    (S : Set (EuclideanSpace ℂ (Fin n))) :
    MeasurePreserving (piMeasEquiv n)
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict S)
      ((piMeasure n).restrict (piEquiv n '' S)) :=
  (measurePreserving_piMeasEquiv_symm_restrict_tr S).symm (piMeasEquiv n).symm

private lemma setIntegral_image_piEquiv_tr {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (EuclideanSpace ℂ (Fin n))) (f : EuclideanSpace ℂ (Fin n) → E) :
    ∫ w in piEquiv n '' S, f ((piEquiv n).symm w) ∂(piMeasure n) = ∫ z in S, f z := by
  have h := (measurePreserving_piMeasEquiv_symm n).setIntegral_preimage_emb
    (piMeasEquiv n).symm.measurableEmbedding f S
  rwa [preimage_piMeasEquiv_symm_tr] at h

private lemma memLp_lift_l2DolbeaultForm_tr {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (u : L2DolbeaultForm n q Ω) {S : Finset (Fin n)}
    (hS : S ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
    MemLp (liftDolbeaultForm (fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z) S) 2
      ((piMeasure n).restrict (piEquiv n '' Ω)) := by
  have hcard : S.card = q := (Finset.mem_powersetCard.1 hS).2
  have heq : liftDolbeaultForm (fun K z ↦ (u K : EuclideanSpace ℂ (Fin n) → ℂ) z) S =
      (u (S.orderEmbOfFin hcard) : EuclideanSpace ℂ (Fin n) → ℂ) ∘ (piMeasEquiv n).symm :=
    funext fun w ↦ liftDolbeaultForm_apply_of_card _ hcard w
  rw [heq]
  exact (Lp.memLp (u (S.orderEmbOfFin hcard))).comp_measurePreserving
    (measurePreserving_piMeasEquiv_symm_restrict_tr Ω)

private lemma locallyIntegrableOn_of_memLp_restrict_tr {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : MemLp f 2 (μ.restrict U)) :
    LocallyIntegrableOn f U μ := by
  have : IsLocallyFiniteMeasure (μ.restrict U) :=
    Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  intro x hx
  obtain ⟨s, hs, hfs⟩ := (hf.locallyIntegrable one_le_two) x
  refine ⟨s ∩ U, nhdsWithin_le_nhds (Filter.inter_mem hs (hU.mem_nhds hx)), ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset Set.inter_subset_right]
  exact hfs.mono_set Set.inter_subset_left

private lemma setIntegral_lift_mul_comp_piEquiv_tr {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (w : L2DolbeaultForm n q Ω) (I : Fin q ↪o Fin n)
    {ηt : (Fin n → ℂ) → ℂ} (hηt_ts : tsupport ηt ⊆ piEquiv n '' Ω) :
    ∫ y, liftDolbeaultForm (fun K z ↦ (w K : EuclideanSpace ℂ (Fin n) → ℂ) z)
        (orderEmbToFinset I) y * ηt y ∂(piMeasure n) =
      ∫ z in Ω, (w I : EuclideanSpace ℂ (Fin n) → ℂ) z * ηt (piEquiv n z) := by
  have hU : IsOpen (piEquiv n '' Ω) := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hηt_ts hm)],
    ← setIntegral_image_piEquiv_tr Ω (fun z ↦ (w I : EuclideanSpace ℂ (Fin n) → ℂ) z *
      ηt (piEquiv n z))]
  refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
  rw [liftDolbeaultForm_orderEmbToFinset, (piEquiv n).apply_symm_apply]

private lemma sum_lift_mul_conjWirtingerDeriv_tr {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (u : L2DolbeaultForm n q Ω) (I : Fin (q + 1) ↪o Fin n)
    {ηt : (Fin n → ℂ) → ℂ} (hηt_ts : tsupport ηt ⊆ piEquiv n '' Ω) :
    -∑ j ∈ orderEmbToFinset I, (-1 : ℂ) ^ #{i ∈ orderEmbToFinset I | i < j} *
        ∫ y, liftDolbeaultForm (fun K z ↦ (u K : EuclideanSpace ℂ (Fin n) → ℂ) z)
          ((orderEmbToFinset I).erase j) y *
          conjWirtingerDeriv ηt y (Pi.single j 1) ∂(piMeasure n) =
      -∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
        ∫ z in Ω, (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
          dbarCoord (ηt ∘ piEquiv n) (I r) z := by
  have hU : IsOpen (piEquiv n '' Ω) := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  rw [neg_inj, orderEmbToFinset_def I, Finset.sum_image fun _ _ _ _ heq ↦ I.injective heq,
    ← orderEmbToFinset_def I]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [card_filter_lt_orderEmbToFinset I r, ← orderEmbToFinset_removeOrderEmb I r]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv n '' Ω) fun y hy ↦ by
    simp [(notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hy (hηt_ts hm)).conjWirtingerDeriv_eq],
    ← setIntegral_image_piEquiv_tr Ω (fun z ↦
      (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z *
        dbarCoord (ηt ∘ piEquiv n) (I r) z)]
  refine setIntegral_congr_fun hU.measurableSet fun y _ ↦ ?_
  rw [liftDolbeaultForm_orderEmbToFinset]
  congr 1
  have hcomp : conjWirtingerDeriv ηt y (Pi.single (I r) 1) =
      conjWirtingerDeriv (fun w ↦ (ηt ∘ piEquiv n) ((piEquiv n).symm w))
        (piEquiv n ((piEquiv n).symm y)) (Pi.single (I r) 1) := by simp
  rw [hcomp, conjWirtingerDeriv_comp_piEquiv_symm (I r)]

private lemma hasL2WeakDbar_iff_hasWeakDelBarFormOn_tr {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (u : L2DolbeaultForm n q Ω) (w : L2DolbeaultForm n (q + 1) Ω) :
    HasL2WeakDbar Ω u w ↔
      HasWeakDelBarFormOn (piMeasure n) (piEquiv n '' Ω) q
        (liftDolbeaultForm fun J z ↦ (u J : EuclideanSpace ℂ (Fin n) → ℂ) z)
        (liftDolbeaultForm fun I z ↦ (w I : EuclideanSpace ℂ (Fin n) → ℂ) z) := by
  let U : Set (Fin n → ℂ) := piEquiv n '' Ω
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap Ω hΩ
  rw [hasL2WeakDbar_iff]
  refine ⟨fun h ↦ ⟨fun _ hK ↦ locallyIntegrableOn_of_memLp_restrict_tr hU
      (memLp_lift_l2DolbeaultForm_tr u hK),
    fun _ hI ↦ locallyIntegrableOn_of_memLp_restrict_tr hU (memLp_lift_l2DolbeaultForm_tr w hI),
    fun ηt hηt hηtc hηts S hS ↦ ?_⟩, fun ⟨_, _, hweak⟩ η hη hηc hηs I ↦ ?_⟩
  · let I : Fin (q + 1) ↪o Fin n := (orderEmbEquivPowersetCard n (q + 1)).symm ⟨S, hS⟩
    have hIS : orderEmbToFinset I = S :=
      congrArg Subtype.val ((orderEmbEquivPowersetCard n (q + 1)).apply_symm_apply ⟨S, hS⟩)
    have hη_ts : tsupport (ηt ∘ piEquiv n) ⊆ Ω := by
      change tsupport (ηt ∘ (piEquiv n).toHomeomorph) ⊆ Ω
      rw [tsupport_comp_eq_preimage ηt (piEquiv n).toHomeomorph]
      rintro z hz; obtain ⟨y, hy, hyeq⟩ := hηts hz; rwa [(piEquiv n).injective hyeq] at hy
    rw [← hIS, setIntegral_lift_mul_comp_piEquiv_tr hΩ w I hηts,
      sum_lift_mul_conjWirtingerDeriv_tr hΩ u I hηts]
    exact h (ηt ∘ piEquiv n)
      (hηt.comp ((piEquiv n).toContinuousLinearMap.restrictScalars ℝ).contDiff)
      (hηtc.comp_homeomorph (piEquiv n).toHomeomorph) hη_ts I
  · let ηt : (Fin n → ℂ) → ℂ := η ∘ (piEquiv n).symm
    have hηt_ts : tsupport ηt ⊆ U := by
      change tsupport (η ∘ (piEquiv n).symm.toHomeomorph) ⊆ U
      rw [tsupport_comp_eq_preimage η (piEquiv n).symm.toHomeomorph]
      exact fun y hy ↦ ⟨(piEquiv n).symm y, hηs hy, (piEquiv n).apply_symm_apply y⟩
    have hcomp_η : ηt ∘ piEquiv n = η := funext fun z ↦ by simp [ηt]
    have hid := hweak ηt
      (hη.comp ((piEquiv n).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff)
      (hηc.comp_homeomorph (piEquiv n).symm.toHomeomorph) hηt_ts
      (orderEmbToFinset I) (orderEmbToFinset_mem_powersetCard I)
    rwa [setIntegral_lift_mul_comp_piEquiv_tr hΩ w I hηt_ts,
      sum_lift_mul_conjWirtingerDeriv_tr hΩ u I hηt_ts, hcomp_η] at hid

private noncomputable def ofLiftMemLpTR {n m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (u : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (hu : ∀ K ∈ powersetCard m (Finset.univ : Finset (Fin n)),
      MemLp (u K) 2 ((piMeasure n).restrict (piEquiv n '' Ω))) : L2DolbeaultForm n m Ω :=
  WithLp.toLp 2 fun J ↦
    ((hu (orderEmbToFinset J) (orderEmbToFinset_mem_powersetCard J)).comp_measurePreserving
      (measurePreserving_piMeasEquiv_restrict_tr Ω)).toLp
      fun z ↦ u (orderEmbToFinset J) (piEquiv n z)

private lemma lift_ofLiftMemLpTR_ae {n m : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (u : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (hu : ∀ K ∈ powersetCard m (Finset.univ : Finset (Fin n)),
      MemLp (u K) 2 ((piMeasure n).restrict (piEquiv n '' Ω)))
    {S : Finset (Fin n)} (hS : S ∈ powersetCard m (Finset.univ : Finset (Fin n))) :
    liftDolbeaultForm (fun J z ↦ (ofLiftMemLpTR u hu J : EuclideanSpace ℂ (Fin n) → ℂ) z) S =ᵐ[
      (piMeasure n).restrict (piEquiv n '' Ω)] u S := by
  have hcard : S.card = m := (Finset.mem_powersetCard.1 hS).2
  have hJS : orderEmbToFinset (S.orderEmbOfFin hcard) = S := by
    rw [orderEmbToFinset_def]; exact Finset.image_orderEmbOfFin_univ S hcard
  have hae : (ofLiftMemLpTR u hu (S.orderEmbOfFin hcard) : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[
      volume.restrict Ω] fun z ↦ u S (piEquiv n z) := by
    simp only [ofLiftMemLpTR, WithLp.ofLp_toLp]
    exact (MemLp.coeFn_toLp _).mono fun z hz ↦ by simpa [hJS] using hz
  refine ((measurePreserving_piMeasEquiv_symm_restrict_tr Ω).quasiMeasurePreserving.ae_eq_comp
    hae).mono fun w hw ↦ ?_
  dsimp only; rw [liftDolbeaultForm_apply_of_card _ hcard]
  simpa [piMeasEquiv_symm_apply_tr] using hw

private lemma sum_integral_lift_sq_eq {n m : ℕ}
    {Ω S : Set (EuclideanSpace ℂ (Fin n))} (hS : MeasurableSet S)
    (v : L2DolbeaultForm n m Ω) :
    ∑ I ∈ powersetCard m (Finset.univ : Finset (Fin n)),
        ∫ w in piEquiv n '' S,
          ‖liftDolbeaultForm (fun J z ↦ (v J : EuclideanSpace ℂ (Fin n) → ℂ) z) I w‖ ^ 2
            ∂(piMeasure n) =
      ∑ J : Fin m ↪o Fin n,
        ∫ z in S, ‖(v J : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2 := by
  rw [← Finset.sum_attach (powersetCard m Finset.univ)]
  symm
  refine Fintype.sum_equiv (orderEmbEquivPowersetCard n m) _ _ fun J ↦ ?_
  rw [← setIntegral_image_piEquiv_tr S (fun z ↦ ‖(v J : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2)]
  refine setIntegral_congr_fun (measurableSet_image_piEquiv_tr hS) fun w _ ↦ ?_
  change ‖(v J : EuclideanSpace ℂ (Fin n) → ℂ) ((piEquiv n).symm w)‖ ^ 2 =
    ‖liftDolbeaultForm (fun K z ↦ (v K : EuclideanSpace ℂ (Fin n) → ℂ) z)
      (orderEmbEquivPowersetCard n m J).val w‖ ^ 2
  have hcoe : (orderEmbEquivPowersetCard n m J).val = orderEmbToFinset J := rfl
  rw [hcoe, liftDolbeaultForm_orderEmbToFinset]

private lemma norm_sq_l2DolbeaultForm_eq_sum_setIntegral {n m : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (v : L2DolbeaultForm n m Ω) :
    ‖v‖ ^ 2 = ∑ J : Fin m ↪o Fin n, ∫ z in Ω, ‖(v J : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (v J), RCLike.re_to_complex, L2.inner_def,
    ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (v J) (v J))]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only
    rw [Complex.reCLM_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)])

/-- **`L2DolbeaultForm` two-region $\overline{\partial}$-solvability**: given a pseudoconvex open
set `D ⊆ EuclideanSpace ℂ (Fin n)`, a compact set `K ⊆ D`, and a `C²` weight `ρ : D → [0, B]`
whose compound Levi curvature on `(0, q + 1)`-forms is at least `δ₀ > 0` on `D` and at least
`M > 0` on `D \ K`, every `v : L2DolbeaultForm n (q + 1) D` with `HasL2WeakDbar D v 0` admits
`g : L2DolbeaultForm n q D` with `HasL2WeakDbar D g v` and
`‖g‖² ≤ 2 * Real.exp B * (M⁻¹ * ‖v‖² + δ₀⁻¹ * ∑ I, ∫ z in K, ‖v I z‖²)`. -/
theorem exists_l2WeakDbar_of_two_region_weight {n q : ℕ}
    {D K : Set (EuclideanSpace ℂ (Fin n))} (hD : IsPseudoconvex D)
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ D)
    {B δ₀ M : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 < M)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ_c2 : ContDiffOn ℝ 2 ρ D)
    (hρ_bd : ∀ z ∈ D, 0 ≤ ρ z ∧ ρ z ≤ B)
    (hcurv_all : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
      z ∈ piEquiv n '' D →
        δ₀ * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
          ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            (leviForm (ρ ∘ (piEquiv n).symm) z
              (signedFormSlice g K' z) (signedFormSlice g K' z)).re)
    (hcurv_out : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
      z ∈ piEquiv n '' (D \ K) →
        M * ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ‖g I z‖ ^ 2 ≤
          ∑ K' ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            (leviForm (ρ ∘ (piEquiv n).symm) z
              (signedFormSlice g K' z) (signedFormSlice g K' z)).re)
    {v : L2DolbeaultForm n (q + 1) D} (hv : HasL2WeakDbar D v 0) :
    ∃ g : L2DolbeaultForm n q D,
      HasL2WeakDbar D g v ∧
      ‖g‖ ^ 2 ≤ 2 * Real.exp B *
        (M⁻¹ * ‖v‖ ^ 2 +
         δ₀⁻¹ * ∑ I : Fin (q + 1) ↪o Fin n,
           ∫ z in K, ‖(v I : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2) := by
  have hD_open : IsOpen D := hD.isOpen
  let U : Set (Fin n → ℂ) := piEquiv n '' D
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD_open
  let vt := liftDolbeaultForm fun I z ↦ (v I : EuclideanSpace ℂ (Fin n) → ℂ) z
  have hvt_cl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) vt 0 := by
    refine ((hasL2WeakDbar_iff_hasWeakDelBarFormOn_tr hD_open v 0).1 hv).congr_ae hU
      (fun _ _ ↦ EventuallyEq.rfl) fun K' hK' ↦ ?_
    have hcard : K'.card = q + 2 := (Finset.mem_powersetCard.1 hK').2
    have hzero : ((0 : L2DolbeaultForm n (q + 2) D) (K'.orderEmbOfFin hcard) :
        EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume.restrict D] 0 := by
      rw [PiLp.zero_apply]; exact Lp.coeFn_zero ℂ 2 (volume.restrict D)
    refine ((measurePreserving_piMeasEquiv_symm_restrict_tr D).quasiMeasurePreserving.ae_eq_comp
      hzero).mono fun w hw ↦ ?_
    rw [liftDolbeaultForm_apply_of_card _ hcard]; exact hw
  obtain ⟨u, hu_weak, hu_mem, hu_est⟩ :=
    exists_weak_dbar_l2_of_two_region_weight hD hK_cpt hK_sub hδ₀ hM hρ_c2 hρ_bd hcurv_all hcurv_out
      (fun _ hI ↦ memLp_lift_l2DolbeaultForm_tr v hI) hvt_cl
  let g := ofLiftMemLpTR u hu_mem
  have hg_norm : ‖g‖ ^ 2 = ∑ S ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      ∫ w in U, ‖u S w‖ ^ 2 ∂(piMeasure n) := by
    rw [norm_sq_l2DolbeaultForm_eq_sum_setIntegral g,
      ← sum_integral_lift_sq_eq hD_open.measurableSet g]
    refine Finset.sum_congr rfl fun S hS ↦
      integral_congr_ae ((lift_ofLiftMemLpTR_ae u hu_mem hS).mono fun w hw ↦ ?_)
    dsimp only [g]; rw [hw]
  rw [← hg_norm, sum_integral_lift_sq_eq hD_open.measurableSet v,
    ← norm_sq_l2DolbeaultForm_eq_sum_setIntegral v,
    sum_integral_lift_sq_eq hK_cpt.isClosed.measurableSet v] at hu_est
  exact ⟨g, (hasL2WeakDbar_iff_hasWeakDelBarFormOn_tr hD_open g v).2
    (hu_weak.congr_ae hU (fun S hS ↦ (lift_ofLiftMemLpTR_ae u hu_mem hS).symm)
      fun _ _ ↦ EventuallyEq.rfl), hu_est⟩

end L2DolbeaultWrapper

end PaperLib.Complex
