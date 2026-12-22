module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyFlux
public import PaperLib.NumericalAnalysis.FiniteVolume.GodunovFlux
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

/-!
# Tadmor Numerical Entropy Flux, Cell Entropy Dissipation, and LeFloch–Mercier–Rohde Combinations

Reusable finite-volume infrastructure on scalar (`ℝ`) and system (`Fin m → ℝ` /
`EuclideanSpace ℝ (Fin m)`) state spaces: attained scalar Godunov Riemann interface states and
entropy fluxes, Osher–Tadmor and Lax staggered cell entropy inequalities, Tadmor's system numerical
entropy flux and cell-entropy-dissipative flux pairs, and LeFloch–Mercier–Rohde $2p$-point
conservative flux combinations.

## Main declarations

- **Scalar Godunov interface states & regularity**: `isConsistentFlux_godunovFlux`,
  `godunovInterfaceState`, `godunovInterfaceState_def`, `godunovInterfaceState_self`,
  `godunovInterfaceState_mem_uIcc`, `apply_godunovInterfaceState_eq_godunovFlux`,
  `godunovFlux_le_of_le`, `le_godunovFlux_of_le`, `godunovFlux_neg_swap`,
  `abs_godunovFlux_sub_le`, `lipschitzOnWith_godunovFlux`, `locallyLipschitz_godunovFlux`,
  `godunovFlux_half_sq`, `godunovFlux_half_sq_two_zero`, `godunovFlux_half_sq_neg_one_one`.
- **Scalar entropy inequalities**: `godunovEntropyFlux`, `godunovEntropyFlux_def`,
  `godunovEntropyFlux_self`, `isConsistentFlux_godunovEntropyFlux`,
  `godunov_halfCell_entropy_right`, `godunov_halfCell_entropy_left`, `godunov_cell_entropy_ineq`,
  `godunov_semidiscrete_entropy_le`, `staggeredLaxFriedrichs_entropy_ineq`.
- **System Tadmor flux & cell-dissipative pairs**: `tadmorNumericalEntropyFlux`,
  `tadmorNumericalEntropyFlux_def`, `tadmorNumericalEntropyFlux_apply`,
  `tadmorNumericalEntropyFlux_eq_fluxPotential`, `tadmorNumericalEntropyFlux_halfCell_right_sub`,
  `tadmorNumericalEntropyFlux_halfCell_left_sub`,
  `tadmorNumericalEntropyFlux_self_of_isConsistentFlux`,
  `tadmorNumericalEntropyFlux_halfCell_right_of_ec`,
  `tadmorNumericalEntropyFlux_halfCell_left_of_ec`,
  `tadmorNumericalEntropyFlux_three_point_of_ec`,
  `isConsistentFlux_tadmorNumericalEntropyFlux`, `isSymmetricFlux_tadmorNumericalEntropyFlux`,
  `IsCellEntropyDissipativePair`, `isCellEntropyDissipativePair_def`,
  `isCellEntropyDissipativePair_iff`, `isCellEntropyDissipativePair_iff_halfCell`,
  `isCellEntropyDissipativePair_of_isEntropyStableFlux`,
  `isCellEntropyDissipativePair_of_isEntropyConservativeFlux`,
  `isEntropyStableFlux_iff_exists_cellEntropyDissipativePair`,
  `isCellEntropyDissipativePair_scalarGodunov`, `laxFriedrichs_halfCell_entropy_right`,
  `laxFriedrichs_halfCell_entropy_left`, `isCellEntropyDissipativePair_laxFriedrichs_pi`,
  `isCellEntropyDissipativePair_laxFriedrichs`,
  `isCellEntropyDissipativePair_laxFriedrichs_advection`.
- **LeFloch–Mercier–Rohde combinations**: `lmrFlux`, `lmrFlux_def`, `lmrFlux_zero`,
  `lmrFlux_const_eq`, `lmrFlux_const`, `lmrFlux_const_of_isConsistentFlux`,
  `lmrFlux_sub_pred_eq`, `lmrFlux_sub_lmrFlux_pred`, `IsLMROrderCoeffs`, `isLMROrderCoeffs_def`,
  `isLMROrderCoeffs_iff`, `lmrCoeffs2`, `lmrCoeffs2_def`, `lmrCoeffs3`, `lmrCoeffs3_def`,
  `lmrCoeffs4`, `lmrCoeffs4_def`, `isLMROrderCoeffs_lmrCoeffs2`,
  `isLMROrderCoeffs_lmrCoeffs3`, `isLMROrderCoeffs_lmrCoeffs4`,
  `exists_neg_of_isLMROrderCoeffs`, `lmrFlux_entropy_conservation`,
  `sum_Icc_lmrFlux_entropy_conservation`.

## References

* Simon-Christian Klein, *Using the Dafermos Entropy Rate Criterion in Numerical Schemes*,
  arXiv:2202.13999 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal Topology InnerProductSpace

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Attained Riemann Interface States and Regularity for Osher's Godunov Flux -/

section ScalarGodunovExtensions

/-- Osher's scalar Godunov flux is consistent with `f` on any state set `Ω ⊆ ℝ`. -/
theorem isConsistentFlux_godunovFlux (Ω : Set ℝ) (f : ℝ → ℝ) :
    SummationByParts.IsConsistentFlux Ω f (godunovFlux f) := by
  rw [SummationByParts.isConsistentFlux_iff]; exact fun u _ ↦ godunovFlux_self f u

/-- Attained scalar Riemann interface state `u*(uL, uR) ∈ Set.uIcc uL uR` for Osher's Godunov flux,
with diagonal guard `uL = uR` and minimizer/maximizer selection under `ContinuousOn f`. -/
noncomputable def godunovInterfaceState (f : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  if uL = uR then uL
  else @dite ℝ (ContinuousOn f (Set.uIcc uL uR)) (Classical.propDecidable _)
    (fun hf ↦ if uL ≤ uR then (isCompact_uIcc.exists_isMinOn Set.nonempty_uIcc hf).choose
      else (isCompact_uIcc.exists_isMaxOn Set.nonempty_uIcc hf).choose)
    (fun _ ↦ uL)

theorem godunovInterfaceState_def (f : ℝ → ℝ) (uL uR : ℝ) :
    godunovInterfaceState f uL uR = if uL = uR then uL
      else @dite ℝ (ContinuousOn f (Set.uIcc uL uR)) (Classical.propDecidable _)
        (fun hf ↦ if uL ≤ uR then (isCompact_uIcc.exists_isMinOn Set.nonempty_uIcc hf).choose
          else (isCompact_uIcc.exists_isMaxOn Set.nonempty_uIcc hf).choose)
        (fun _ ↦ uL) := rfl

@[simp, grind =]
theorem godunovInterfaceState_self (f : ℝ → ℝ) (u : ℝ) : godunovInterfaceState f u u = u := by
  simp only [godunovInterfaceState_def, ↓reduceIte]

/-- The Riemann interface state always belongs to `Set.uIcc uL uR`. -/
theorem godunovInterfaceState_mem_uIcc (f : ℝ → ℝ) (uL uR : ℝ) :
    godunovInterfaceState f uL uR ∈ Set.uIcc uL uR := by
  classical
  rw [godunovInterfaceState_def]; split_ifs with heq hf hle
  · exact Set.left_mem_uIcc
  · exact (isCompact_uIcc.exists_isMinOn Set.nonempty_uIcc hf).choose_spec.1
  · exact (isCompact_uIcc.exists_isMaxOn Set.nonempty_uIcc hf).choose_spec.1
  · exact Set.left_mem_uIcc

private lemma isLeast_image_of_isMinOn {s : Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ s) (hmin : IsMinOn f s x) : IsLeast (f '' s) (f x) :=
  ⟨Set.mem_image_of_mem f hx, Set.forall_mem_image.mpr hmin⟩

private lemma isGreatest_image_of_isMaxOn {s : Set ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ s) (hmax : IsMaxOn f s x) : IsGreatest (f '' s) (f x) :=
  ⟨Set.mem_image_of_mem f hx, Set.forall_mem_image.mpr hmax⟩

/-- Whenever `f` is continuous on `Set.uIcc uL uR`, `f (godunovInterfaceState f uL uR)` attains
`godunovFlux f uL uR`. -/
theorem apply_godunovInterfaceState_eq_godunovFlux {f : ℝ → ℝ} {uL uR : ℝ}
    (hf : ContinuousOn f (Set.uIcc uL uR)) :
    f (godunovInterfaceState f uL uR) = godunovFlux f uL uR := by
  by_cases heq : uL = uR
  · subst heq; rw [godunovInterfaceState_self, godunovFlux_self]
  · simp only [godunovInterfaceState_def, heq, hf, ↓reduceIte, ↓reduceDIte]
    by_cases hle : uL ≤ uR
    · simp only [hle, ↓reduceIte]; rw [godunovFlux_of_le f hle, ← Set.uIcc_of_le hle]
      have hspec := (isCompact_uIcc.exists_isMinOn Set.nonempty_uIcc hf).choose_spec
      exact (isLeast_image_of_isMinOn hspec.1 hspec.2).csInf_eq.symm
    · have hlt : uR < uL := lt_of_not_ge hle
      simp only [hle, ↓reduceIte]; rw [godunovFlux_of_lt f hlt, ← Set.uIcc_of_ge hlt.le]
      have hspec := (isCompact_uIcc.exists_isMaxOn Set.nonempty_uIcc hf).choose_spec
      exact (isGreatest_image_of_isMaxOn hspec.1 hspec.2).csSup_eq.symm

/-- Lower extremal bound on `Set.Icc uL uR` for continuous `f`. -/
theorem godunovFlux_le_of_le {f : ℝ → ℝ} {uL uR u : ℝ}
    (hf : ContinuousOn f (Set.Icc uL uR)) (hu : u ∈ Set.Icc uL uR) :
    godunovFlux f uL uR ≤ f u := by
  rw [godunovFlux_of_le f (hu.1.trans hu.2)]
  exact csInf_le (isCompact_Icc.image_of_continuousOn hf).bddBelow (Set.mem_image_of_mem f hu)

/-- Upper extremal bound on `Set.Icc uR uL` for continuous `f`. -/
theorem le_godunovFlux_of_le {f : ℝ → ℝ} {uL uR u : ℝ}
    (hf : ContinuousOn f (Set.Icc uR uL)) (hu : u ∈ Set.Icc uR uL) :
    f u ≤ godunovFlux f uL uR := by
  rw [godunovFlux_of_ge f (hu.1.trans hu.2)]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove (Set.mem_image_of_mem f hu)

/-- Reflection-negation anti-symmetry of the scalar Godunov flux on `Set.uIcc uL uR`. -/
theorem godunovFlux_neg_swap {f : ℝ → ℝ} {uL uR : ℝ} (hf : ContinuousOn f (Set.uIcc uL uR)) :
    godunovFlux (fun x ↦ -f x) uR uL = -godunovFlux f uL uR := by
  rw [Set.uIcc_comm] at hf
  exact godunovFlux_neg hf

/-- Joint Lipschitz bound `|f^G(u₁, v₁) - f^G(u₂, v₂)| ≤ L * (|u₁ - u₂| + |v₁ - v₂|)` on
`Set.Icc a b`. -/
theorem abs_godunovFlux_sub_le {f : ℝ → ℝ} {L : ℝ≥0} {a b u₁ v₁ u₂ v₂ : ℝ}
    (hf : LipschitzOnWith L f (Set.Icc a b))
    (hu₁ : u₁ ∈ Set.Icc a b) (hv₁ : v₁ ∈ Set.Icc a b)
    (hu₂ : u₂ ∈ Set.Icc a b) (hv₂ : v₂ ∈ Set.Icc a b) :
    |godunovFlux f u₁ v₁ - godunovFlux f u₂ v₂| ≤ (L : ℝ) * (|u₁ - u₂| + |v₁ - v₂|) := by
  linarith [abs_sub_le (godunovFlux f u₁ v₁) (godunovFlux f u₂ v₁) (godunovFlux f u₂ v₂),
    abs_godunovFlux_sub_left_le hf hu₁ hu₂ hv₁, abs_godunovFlux_sub_right_le hf hu₂ hv₁ hv₂]

/-- `LipschitzOnWith (2 * L)` regularity of `Function.uncurry (godunovFlux f)` on
`Set.Icc a b ×ˢ Set.Icc a b`. -/
theorem lipschitzOnWith_godunovFlux {f : ℝ → ℝ} {L : ℝ≥0} {a b : ℝ}
    (hf : LipschitzOnWith L f (Set.Icc a b)) :
    LipschitzOnWith (2 * L) (Function.uncurry (godunovFlux f)) (Set.Icc a b ×ˢ Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩
  simp only [Function.uncurry_apply_pair, Prod.dist_eq, Real.dist_eq]
  refine (abs_godunovFlux_sub_le hf hu₁ hv₁ hu₂ hv₂).trans ?_
  push_cast
  nlinarith [L.coe_nonneg, le_max_left |u₁ - u₂| |v₁ - v₂|, le_max_right |u₁ - u₂| |v₁ - v₂|]

/-- Local Lipschitz continuity of Osher's scalar Godunov flux on `ℝ × ℝ`. -/
theorem locallyLipschitz_godunovFlux {f : ℝ → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (Function.uncurry (godunovFlux f)) := by
  rintro ⟨u₀, v₀⟩
  set a : ℝ := min u₀ v₀ - 1; set b : ℝ := max u₀ v₀ + 1
  obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc (a := a))
  exact ⟨2 * L, Set.Icc a b ×ˢ Set.Icc a b,
    prod_mem_nhds (Icc_mem_nhds (by linarith [min_le_left u₀ v₀]) (by linarith [le_max_left u₀ v₀]))
      (Icc_mem_nhds (by linarith [min_le_right u₀ v₀]) (by linarith [le_max_right u₀ v₀])),
    lipschitzOnWith_godunovFlux hL⟩

/-- Exact closed-form Godunov numerical flux for inviscid Burgers' equation `u ↦ u ^ 2 / 2`. -/
theorem godunovFlux_half_sq (uL uR : ℝ) :
    godunovFlux (fun u : ℝ ↦ u ^ 2 / 2) uL uR = max (max uL 0 ^ 2) (min uR 0 ^ 2) / 2 := by
  have hfn : (fun u : ℝ ↦ u ^ 2 / 2) = fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 := by ext u; ring
  rw [hfn, godunovFlux_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) ((continuous_pow 2).continuousOn),
    godunovFlux_sq_eq]; ring

/-- Right-moving shock benchmark for Burgers' Godunov flux: `f^G(2, 0) = 2`. -/
theorem godunovFlux_half_sq_two_zero : godunovFlux (fun u : ℝ ↦ u ^ 2 / 2) 2 0 = 2 := by
  rw [godunovFlux_half_sq]; norm_num

/-- Transonic rarefaction benchmark for Burgers' Godunov flux: `f^G(-1, 1) = 0`. -/
theorem godunovFlux_half_sq_neg_one_one : godunovFlux (fun u : ℝ ↦ u ^ 2 / 2) (-1) 1 = 0 := by
  rw [godunovFlux_half_sq]; norm_num

end ScalarGodunovExtensions

/-! ### 2. Osher–Tadmor Cell Entropy Inequality and Lax's Staggered Entropy Inequality -/

section ScalarEntropyInequalities

/-- Numerical entropy flux `F^G(uL, uR) = F (godunovInterfaceState f uL uR)`. -/
noncomputable def godunovEntropyFlux (f F : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  F (godunovInterfaceState f uL uR)

theorem godunovEntropyFlux_def (f F : ℝ → ℝ) (uL uR : ℝ) :
    godunovEntropyFlux f F uL uR = F (godunovInterfaceState f uL uR) := rfl

@[simp, grind =]
theorem godunovEntropyFlux_self (f F : ℝ → ℝ) (u : ℝ) : godunovEntropyFlux f F u u = F u := by
  rw [godunovEntropyFlux_def, godunovInterfaceState_self]

/-- `godunovEntropyFlux f F` is consistent with the physical entropy flux `F` on any set `Ω`. -/
theorem isConsistentFlux_godunovEntropyFlux (Ω : Set ℝ) (f F : ℝ → ℝ) :
    SummationByParts.IsConsistentFlux Ω F (godunovEntropyFlux f F) := by
  rw [SummationByParts.isConsistentFlux_iff]; exact fun u _ ↦ godunovEntropyFlux_self f F u

section OsherTadmor
variable {f v F : ℝ → ℝ} (hf : Differentiable ℝ f) (hv : Differentiable ℝ v)
  (hv' : ∀ u, 0 ≤ deriv v u) (hF : ∀ u, HasDerivAt F (v u * deriv f u) u)

include hf hv hv' hF in
private lemma osher_tadmor_aux (uL uR : ℝ) :
    v uR * (godunovFlux f uL uR - f uR) ≤ godunovEntropyFlux f F uL uR - F uR ∧
      v uL * (f uL - godunovFlux f uL uR) ≤ F uL - godunovEntropyFlux f F uL uR := by
  set uStar := godunovInterfaceState f uL uR
  have huStar_mem : uStar ∈ Set.uIcc uL uR := godunovInterfaceState_mem_uIcc f uL uR
  have huStar_flux : f uStar = godunovFlux f uL uR :=
    apply_godunovInterfaceState_eq_godunovFlux hf.continuous.continuousOn
  let Φ : ℝ → ℝ := fun w ↦ F w - F uStar - v w * (f w - f uStar)
  have hΦ_star : Φ uStar = 0 := by simp [Φ]
  have hΦ_deriv : ∀ w : ℝ, HasDerivAt Φ (-deriv v w * (f w - f uStar)) w := fun w ↦ by
    convert ((hF w).sub_const (F uStar)).sub
      ((hv w).hasDerivAt.mul ((hf w).hasDerivAt.sub_const (f uStar))) using 1; ring
  have hsigns : Φ uR ≤ 0 ∧ 0 ≤ Φ uL := by
    by_cases hle : uL ≤ uR
    · rw [Set.uIcc_of_le hle] at huStar_mem
      have hanti : AntitoneOn Φ (Set.Icc uL uR) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc uL uR)
          (fun w _ ↦ (hΦ_deriv w).hasDerivWithinAt.continuousWithinAt)
          (fun w _ ↦ (hΦ_deriv w).hasDerivWithinAt) fun w hw ↦
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hv' w)) (sub_nonneg.mpr
              (huStar_flux.trans_le (godunovFlux_le_of_le hf.continuous.continuousOn
                (interior_subset hw))))
      exact ⟨by linarith [hanti huStar_mem ⟨hle, le_rfl⟩ huStar_mem.2],
        by linarith [hanti ⟨le_rfl, hle⟩ huStar_mem huStar_mem.1]⟩
    · have hlt : uR < uL := lt_of_not_ge hle; rw [Set.uIcc_of_ge hlt.le] at huStar_mem
      have hmono : MonotoneOn Φ (Set.Icc uR uL) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc uR uL)
          (fun w _ ↦ (hΦ_deriv w).hasDerivWithinAt.continuousWithinAt)
          (fun w _ ↦ (hΦ_deriv w).hasDerivWithinAt) fun w hw ↦
            mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hv' w)) (sub_nonpos.mpr
              ((le_godunovFlux_of_le hf.continuous.continuousOn (interior_subset hw)).trans_eq
                huStar_flux.symm))
      exact ⟨by linarith [hmono ⟨le_rfl, hlt.le⟩ huStar_mem huStar_mem.1],
        by linarith [hmono huStar_mem ⟨hlt.le, le_rfl⟩ huStar_mem.2]⟩
  dsimp only [Φ] at hsigns; rw [godunovEntropyFlux_def, ← huStar_flux]
  exact ⟨by linarith [hsigns.1], by linarith [hsigns.2]⟩

include hf hv hv' hF in
/-- Right half-cell Osher–Tadmor interface entropy inequality for the scalar Godunov flux. -/
theorem godunov_halfCell_entropy_right (uL uR : ℝ) :
    v uR * (godunovFlux f uL uR - f uR) ≤ godunovEntropyFlux f F uL uR - F uR :=
  (osher_tadmor_aux hf hv hv' hF uL uR).1

include hf hv hv' hF in
/-- Left half-cell Osher–Tadmor interface entropy inequality for the scalar Godunov flux. -/
theorem godunov_halfCell_entropy_left (uL uR : ℝ) :
    v uL * (f uL - godunovFlux f uL uR) ≤ F uL - godunovEntropyFlux f F uL uR :=
  (osher_tadmor_aux hf hv hv' hF uL uR).2

include hf hv hv' hF in
/-- Three-point Osher–Tadmor semidiscrete cell entropy inequality for the scalar Godunov flux. -/
theorem godunov_cell_entropy_ineq (uL uM uR : ℝ) :
    v uM * (godunovFlux f uL uM - godunovFlux f uM uR) ≤
      godunovEntropyFlux f F uL uM - godunovEntropyFlux f F uM uR := by
  linarith [godunov_halfCell_entropy_right hf hv hv' hF uL uM,
    godunov_halfCell_entropy_left hf hv hv' hF uM uR]
end OsherTadmor

/-- Trajectory semidiscrete cell entropy dissipation for the scalar Godunov scheme (`0 < dx`). -/
theorem godunov_semidiscrete_entropy_le {f U v F : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hv : Differentiable ℝ v) (hv' : ∀ s, 0 ≤ deriv v s) (hU : ∀ s, HasDerivAt U (v s) s)
    (hF : ∀ s, HasDerivAt F (v s * deriv f s) s) {u : ℝ → ℤ → ℝ} {dx t : ℝ} (hdx : 0 < dx)
    (j : ℤ) (hu : HasDerivAt (fun τ ↦ u τ j)
      (-(godunovFlux f (u t j) (u t (j + 1)) - godunovFlux f (u t (j - 1)) (u t j)) / dx) t) :
    deriv (fun τ ↦ U (u τ j)) t + (godunovEntropyFlux f F (u t j) (u t (j + 1)) -
      godunovEntropyFlux f F (u t (j - 1)) (u t j)) / dx ≤ 0 := by
  have hcomp : HasDerivAt (fun τ ↦ U (u τ j)) (v (u t j) *
      (-(godunovFlux f (u t j) (u t (j + 1)) - godunovFlux f (u t (j - 1)) (u t j)) / dx)) t :=
    (hU (u t j)).comp t hu
  rw [hcomp.deriv]
  have hdiv := div_le_div_of_nonneg_right
    (godunov_cell_entropy_ineq hf hv hv' hF (u t (j - 1)) (u t j) (u t (j + 1))) hdx.le
  have hrew : v (u t j) *
      (-(godunovFlux f (u t j) (u t (j + 1)) - godunovFlux f (u t (j - 1)) (u t j)) / dx) =
      (v (u t j) * (godunovFlux f (u t (j - 1)) (u t j) - godunovFlux f (u t j) (u t (j + 1)))) /
        dx := by ring
  have hneg : (godunovEntropyFlux f F (u t j) (u t (j + 1)) -
      godunovEntropyFlux f F (u t (j - 1)) (u t j)) / dx = -((godunovEntropyFlux f F (u t (j - 1))
        (u t j) - godunovEntropyFlux f F (u t j) (u t (j + 1))) / dx) := by ring
  linarith

/-- Lax's (1971) discrete cell entropy inequality for the staggered Lax–Friedrichs update under
`0 ≤ lam` and `lam * |deriv f w| ≤ 1` on `Set.uIcc vL vR`. -/
theorem staggeredLaxFriedrichs_entropy_ineq {f U F : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hU : Differentiable ℝ U) (hU_mono : Monotone (deriv U))
    (hF : ∀ w, HasDerivAt F (deriv U w * deriv f w) w) {lam vL vR : ℝ} (hlam : 0 ≤ lam)
    (hcfl : ∀ w ∈ Set.uIcc vL vR, lam * |deriv f w| ≤ 1) :
    U ((vL + vR) / 2 + lam * (f vL - f vR) / 2) - (U vL + U vR) / 2 +
      lam * (F vR - F vL) / 2 ≤ 0 := by
  let m : ℝ → ℝ := fun w ↦ (w + vR) / 2 + lam * (f w - f vR) / 2
  let g : ℝ → ℝ := fun w ↦ w - m w
  let Ψ : ℝ → ℝ := fun w ↦ (U w + U vR) / 2 + lam * (F w - F vR) / 2 - U (m w)
  have hm_vR : m vR = vR := by simp [m]
  have hg_vR : g vR = 0 := by simp [g, hm_vR]
  have hΨ_vR : Ψ vR = 0 := by simp [Ψ, hm_vR]
  have hm_deriv : ∀ w : ℝ, HasDerivAt m ((1 + lam * deriv f w) / 2) w := fun w ↦ by
    convert ((((hasDerivAt_id' w).add_const vR).div_const 2).add
      ((((hf w).hasDerivAt.sub_const (f vR)).const_mul lam).div_const 2)) using 1; ring
  have hg_deriv : ∀ w : ℝ, HasDerivAt g ((1 - lam * deriv f w) / 2) w := fun w ↦ by
    convert (hasDerivAt_id' w).sub (hm_deriv w) using 1; ring
  have hΨ_deriv : ∀ w : ℝ,
      HasDerivAt Ψ (((1 + lam * deriv f w) / 2) * (deriv U w - deriv U (m w))) w := fun w ↦ by
    have h3 : HasDerivAt (fun z ↦ U (m z)) (deriv U (m w) * ((1 + lam * deriv f w) / 2)) w :=
      (hU (m w)).hasDerivAt.comp w (hm_deriv w)
    convert ((((hU w).hasDerivAt.add_const (U vR)).div_const 2).add
      ((((hF w).sub_const (F vR)).const_mul lam).div_const 2)).sub h3 using 1; ring
  have hcfl_bounds : ∀ w ∈ Set.uIcc vL vR,
      0 ≤ (1 + lam * deriv f w) / 2 ∧ 0 ≤ (1 - lam * deriv f w) / 2 := fun w hw ↦ by
    have habs : |lam * deriv f w| ≤ 1 := by rw [abs_mul, abs_of_nonneg hlam]; exact hcfl w hw
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hg_mono : MonotoneOn g (Set.uIcc vL vR) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_uIcc vL vR)
      (fun w _ ↦ (hg_deriv w).hasDerivWithinAt.continuousWithinAt)
      (fun w _ ↦ (hg_deriv w).hasDerivWithinAt) fun w hw ↦ (hcfl_bounds w (interior_subset hw)).2
  have hΨ_nonneg : 0 ≤ Ψ vL := by
    by_cases hle : vL ≤ vR
    · have hanti : AntitoneOn Ψ (Set.Icc vL vR) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc vL vR)
          (fun w _ ↦ (hΨ_deriv w).hasDerivWithinAt.continuousWithinAt)
          (fun w _ ↦ (hΨ_deriv w).hasDerivWithinAt) fun w hw ↦ by
            have hw_uIcc : w ∈ Set.uIcc vL vR := by
              rw [Set.uIcc_of_le hle]; exact interior_subset hw
            have hgw := hg_mono hw_uIcc Set.right_mem_uIcc (interior_subset hw).2
            exact mul_nonpos_of_nonneg_of_nonpos (hcfl_bounds w hw_uIcc).1
              (sub_nonpos.mpr (hU_mono (by dsimp only [g] at hgw; linarith [hg_vR])))
      linarith [hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle, hΨ_vR]
    · have hlt : vR < vL := lt_of_not_ge hle
      have hmono : MonotoneOn Ψ (Set.Icc vR vL) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc vR vL)
          (fun w _ ↦ (hΨ_deriv w).hasDerivWithinAt.continuousWithinAt)
          (fun w _ ↦ (hΨ_deriv w).hasDerivWithinAt) fun w hw ↦ by
            have hw_uIcc : w ∈ Set.uIcc vL vR := by
              rw [Set.uIcc_of_ge hlt.le]; exact interior_subset hw
            have hgw := hg_mono Set.right_mem_uIcc hw_uIcc (interior_subset hw).1
            exact mul_nonneg (hcfl_bounds w hw_uIcc).1
              (sub_nonneg.mpr (hU_mono (by dsimp only [g] at hgw; linarith [hg_vR])))
      linarith [hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le, hΨ_vR]
  dsimp only [Ψ, m] at hΨ_nonneg; linarith

end ScalarEntropyInequalities

/-! ### 3. System Tadmor Numerical Entropy Flux and Cell-Entropy-Dissipative Pairs -/

section SystemTadmorAndCellDissipation

section TadmorEntropyFlux

variable {m : ℕ}

section TadmorExplicit
variable (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
  (fT : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))

/-- System Tadmor numerical entropy flux on `Fin m → ℝ`. -/
noncomputable def tadmorNumericalEntropyFlux (uL uR : Fin m → ℝ) : ℝ :=
  ((w uL + w uR) ⬝ᵥ fT uL uR + F uL + F uR - w uL ⬝ᵥ f uL - w uR ⬝ᵥ f uR) / 2

theorem tadmorNumericalEntropyFlux_def : tadmorNumericalEntropyFlux f F w fT = fun uL uR ↦
    ((w uL + w uR) ⬝ᵥ fT uL uR + F uL + F uR - w uL ⬝ᵥ f uL - w uR ⬝ᵥ f uR) / 2 := rfl

@[simp, grind =]
theorem tadmorNumericalEntropyFlux_apply (uL uR : Fin m → ℝ) :
    tadmorNumericalEntropyFlux f F w fT uL uR =
      ((w uL + w uR) ⬝ᵥ fT uL uR + F uL + F uR - w uL ⬝ᵥ f uL - w uR ⬝ᵥ f uR) / 2 := rfl

/-- Representation of `tadmorNumericalEntropyFlux` via `SummationByParts.fluxPotential`. -/
theorem tadmorNumericalEntropyFlux_eq_fluxPotential (uL uR : Fin m → ℝ) :
    tadmorNumericalEntropyFlux f F w fT uL uR =
      ((w uL + w uR) ⬝ᵥ fT uL uR - SummationByParts.fluxPotential f F w uL -
        SummationByParts.fluxPotential f F w uR) / 2 := by
  rw [tadmorNumericalEntropyFlux_apply, SummationByParts.fluxPotential_apply,
    SummationByParts.fluxPotential_apply]; ring

/-- Right half-cell residual of `tadmorNumericalEntropyFlux` via `interfaceEntropyProd`. -/
theorem tadmorNumericalEntropyFlux_halfCell_right_sub (uL uR : Fin m → ℝ) :
    (tadmorNumericalEntropyFlux f F w fT uL uR - F uR) - w uR ⬝ᵥ (fT uL uR - f uR) =
      -SummationByParts.interfaceEntropyProd f F w fT uL uR / 2 := by
  rw [tadmorNumericalEntropyFlux_eq_fluxPotential, SummationByParts.interfaceEntropyProd_apply,
    SummationByParts.fluxPotential_apply f F w uR, add_dotProduct, dotProduct_sub]; ring

/-- Left half-cell residual of `tadmorNumericalEntropyFlux` via `interfaceEntropyProd`. -/
theorem tadmorNumericalEntropyFlux_halfCell_left_sub (uL uR : Fin m → ℝ) :
    (F uL - tadmorNumericalEntropyFlux f F w fT uL uR) - w uL ⬝ᵥ (f uL - fT uL uR) =
      -SummationByParts.interfaceEntropyProd f F w fT uL uR / 2 := by
  rw [tadmorNumericalEntropyFlux_eq_fluxPotential, SummationByParts.interfaceEntropyProd_apply,
    SummationByParts.fluxPotential_apply f F w uL, add_dotProduct, dotProduct_sub]; ring
end TadmorExplicit

section TadmorImplicit
variable {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {fT : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}

/-- Diagonal consistency of `tadmorNumericalEntropyFlux` at `u ∈ Ω` when `fT` is consistent. -/
theorem tadmorNumericalEntropyFlux_self_of_isConsistentFlux
    (hcons : SummationByParts.IsConsistentFlux Ω f fT) {u : Fin m → ℝ} (hu : u ∈ Ω) :
    tadmorNumericalEntropyFlux f F w fT u u = F u := by
  rw [tadmorNumericalEntropyFlux_apply, hcons.apply hu, add_dotProduct]; ring

/-- Right half-cell entropy equality for an entropy-conservative flux `fT`. -/
theorem tadmorNumericalEntropyFlux_halfCell_right_of_ec
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fT)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    w uR ⬝ᵥ (fT uL uR - f uR) = tadmorNumericalEntropyFlux f F w fT uL uR - F uR := by
  have hres := tadmorNumericalEntropyFlux_halfCell_right_sub f F w fT uL uR
  rw [SummationByParts.interfaceEntropyProd_eq_zero_of_isEntropyConservative hEC huL huR] at hres
  linarith

/-- Left half-cell entropy equality for an entropy-conservative flux `fT`. -/
theorem tadmorNumericalEntropyFlux_halfCell_left_of_ec
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fT)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    w uL ⬝ᵥ (f uL - fT uL uR) = F uL - tadmorNumericalEntropyFlux f F w fT uL uR := by
  have hres := tadmorNumericalEntropyFlux_halfCell_left_sub f F w fT uL uR
  rw [SummationByParts.interfaceEntropyProd_eq_zero_of_isEntropyConservative hEC huL huR] at hres
  linarith

/-- Three-point semidiscrete entropy conservation identity for an entropy-conservative flux `fT`. -/
theorem tadmorNumericalEntropyFlux_three_point_of_ec
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fT)
    {uL uM uR : Fin m → ℝ} (huL : uL ∈ Ω) (huM : uM ∈ Ω) (huR : uR ∈ Ω) :
    w uM ⬝ᵥ (fT uL uM - fT uM uR) =
      tadmorNumericalEntropyFlux f F w fT uL uM - tadmorNumericalEntropyFlux f F w fT uM uR := by
  rw [show fT uL uM - fT uM uR = (fT uL uM - f uM) + (f uM - fT uM uR) by abel, dotProduct_add,
    tadmorNumericalEntropyFlux_halfCell_right_of_ec hEC huL huM,
    tadmorNumericalEntropyFlux_halfCell_left_of_ec hEC huM huR]; ring
end TadmorImplicit

/-- `tadmorNumericalEntropyFlux` preserves `SummationByParts.IsConsistentFlux` on `Ω`. -/
theorem isConsistentFlux_tadmorNumericalEntropyFlux {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    {fT : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hcons : SummationByParts.IsConsistentFlux Ω f fT) :
    SummationByParts.IsConsistentFlux Ω F (tadmorNumericalEntropyFlux f F w fT) := by
  rw [SummationByParts.isConsistentFlux_iff]
  exact fun _ hu ↦ tadmorNumericalEntropyFlux_self_of_isConsistentFlux hcons hu

/-- `tadmorNumericalEntropyFlux` preserves `SummationByParts.IsSymmetricFlux` on `Ω`. -/
theorem isSymmetricFlux_tadmorNumericalEntropyFlux {Ω : Set (Fin m → ℝ)}
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    {fT : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hsym : SummationByParts.IsSymmetricFlux Ω fT) :
    SummationByParts.IsSymmetricFlux Ω (tadmorNumericalEntropyFlux f F w fT) := by
  rw [SummationByParts.isSymmetricFlux_iff]; intro uL huL uR huR
  rw [tadmorNumericalEntropyFlux_apply, tadmorNumericalEntropyFlux_apply, hsym.apply huL huR,
    add_comm (w uL) (w uR)]; ring

section CellDissipativeExplicit
variable (Ω : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
  (w : (Fin m → ℝ) → (Fin m → ℝ)) (fD : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
  (FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)

/-- A pair `(fD, FD)` of two-point fluxes on `Fin m → ℝ` is cell-entropy-dissipative on `Ω` if
both fluxes are consistent and `w uM ⬝ᵥ (fD uL uM - fD uM uR) ≤ FD uL uM - FD uM uR` on `Ω`. -/
def IsCellEntropyDissipativePair : Prop :=
  SummationByParts.IsConsistentFlux Ω f fD ∧ (∀ u ∈ Ω, FD u u = F u) ∧
    ∀ uL ∈ Ω, ∀ uM ∈ Ω, ∀ uR ∈ Ω, w uM ⬝ᵥ (fD uL uM - fD uM uR) ≤ FD uL uM - FD uM uR

theorem isCellEntropyDissipativePair_def : IsCellEntropyDissipativePair Ω f F w fD FD =
    (SummationByParts.IsConsistentFlux Ω f fD ∧ (∀ u ∈ Ω, FD u u = F u) ∧
      ∀ uL ∈ Ω, ∀ uM ∈ Ω, ∀ uR ∈ Ω, w uM ⬝ᵥ (fD uL uM - fD uM uR) ≤ FD uL uM - FD uM uR) := rfl

@[simp, grind =]
theorem isCellEntropyDissipativePair_iff : IsCellEntropyDissipativePair Ω f F w fD FD ↔
    SummationByParts.IsConsistentFlux Ω f fD ∧ (∀ u ∈ Ω, FD u u = F u) ∧
      ∀ uL ∈ Ω, ∀ uM ∈ Ω, ∀ uR ∈ Ω, w uM ⬝ᵥ (fD uL uM - fD uM uR) ≤ FD uL uM - FD uM uR := Iff.rfl
end CellDissipativeExplicit

namespace IsCellEntropyDissipativePair
variable {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {fD : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
  {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}

/-- Consistency of `fD` with `f` on `Ω`. -/
theorem isConsistent (h : IsCellEntropyDissipativePair Ω f F w fD FD) :
    SummationByParts.IsConsistentFlux Ω f fD := h.1

/-- Diagonal consistency of `FD` with `F` on `Ω`. -/
theorem entropyFlux_self (h : IsCellEntropyDissipativePair Ω f F w fD FD) {u : Fin m → ℝ}
    (hu : u ∈ Ω) : FD u u = F u := h.2.1 u hu

/-- Three-point semidiscrete cell entropy inequality on `Ω`. -/
theorem cell_ineq (h : IsCellEntropyDissipativePair Ω f F w fD FD) {uL uM uR : Fin m → ℝ}
    (huL : uL ∈ Ω) (huM : uM ∈ Ω) (huR : uR ∈ Ω) :
    w uM ⬝ᵥ (fD uL uM - fD uM uR) ≤ FD uL uM - FD uM uR := h.2.2 uL huL uM huM uR huR

/-- Right half-cell interface entropy inequality (`uM = uR`). -/
theorem halfCell_right (h : IsCellEntropyDissipativePair Ω f F w fD FD) {uL uR : Fin m → ℝ}
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) : w uR ⬝ᵥ (fD uL uR - f uR) ≤ FD uL uR - F uR := by
  have hcell := h.cell_ineq huL huR huR
  rwa [h.isConsistent.apply huR, h.entropyFlux_self huR] at hcell

/-- Left half-cell interface entropy inequality (`uM = uL`). -/
theorem halfCell_left (h : IsCellEntropyDissipativePair Ω f F w fD FD) {uL uR : Fin m → ℝ}
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) : w uL ⬝ᵥ (f uL - fD uL uR) ≤ F uL - FD uL uR := by
  have hcell := h.cell_ineq huL huL huR
  rwa [h.isConsistent.apply huL, h.entropyFlux_self huL] at hcell

/-- Monotonicity of `IsCellEntropyDissipativePair` under shrinking `Ω`. -/
theorem mono {Ω' : Set (Fin m → ℝ)} (h : IsCellEntropyDissipativePair Ω f F w fD FD)
    (hsub : Ω' ⊆ Ω) : IsCellEntropyDissipativePair Ω' f F w fD FD :=
  ⟨h.isConsistent.mono hsub, fun _ hu ↦ h.entropyFlux_self (hsub hu),
    fun _ huL _ huM _ huR ↦ h.cell_ineq (hsub huL) (hsub huM) (hsub huR)⟩

/-- Every cell-entropy-dissipative pair has an entropy-stable numerical flux `fD`. -/
theorem isEntropyStableFlux (h : IsCellEntropyDissipativePair Ω f F w fD FD) :
    SummationByParts.IsEntropyStableFlux Ω f F w fD := by
  rw [SummationByParts.isEntropyStableFlux_iff]; refine ⟨h.isConsistent, fun uL huL uR huR ↦ ?_⟩
  have hR := h.halfCell_right huL huR; have hL := h.halfCell_left huL huR
  rw [dotProduct_sub] at hR hL
  rw [sub_dotProduct, SummationByParts.fluxPotential_apply, SummationByParts.fluxPotential_apply]
  linarith
end IsCellEntropyDissipativePair

/-- Equivalence between `IsCellEntropyDissipativePair` and the two half-cell inequalities. -/
theorem isCellEntropyDissipativePair_iff_halfCell (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fD : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) :
    IsCellEntropyDissipativePair Ω f F w fD FD ↔
      SummationByParts.IsConsistentFlux Ω f fD ∧ (∀ u ∈ Ω, FD u u = F u) ∧
        ∀ uL ∈ Ω, ∀ uR ∈ Ω, w uR ⬝ᵥ (fD uL uR - f uR) ≤ FD uL uR - F uR ∧
          w uL ⬝ᵥ (f uL - fD uL uR) ≤ F uL - FD uL uR := by
  refine ⟨fun h ↦ ⟨h.isConsistent, fun _ hu ↦ h.entropyFlux_self hu,
      fun _ huL _ huR ↦ ⟨h.halfCell_right huL huR, h.halfCell_left huL huR⟩⟩, ?_⟩
  rintro ⟨hcons, hFD, hhalf⟩; refine ⟨hcons, hFD, fun uL huL uM huM uR huR ↦ ?_⟩
  rw [show fD uL uM - fD uM uR = (fD uL uM - f uM) + (f uM - fD uM uR) by abel, dotProduct_add]
  linarith [(hhalf uL huL uM huM).1, (hhalf uM huM uR huR).2]

section CellDissipativeOfES
variable {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}

/-- Every Tadmor entropy-stable flux `fES` forms a cell-entropy-dissipative pair with `F^T`. -/
theorem isCellEntropyDissipativePair_of_isEntropyStableFlux
    (hES : SummationByParts.IsEntropyStableFlux Ω f F w fES) :
    IsCellEntropyDissipativePair Ω f F w fES (tadmorNumericalEntropyFlux f F w fES) := by
  rw [isCellEntropyDissipativePair_iff_halfCell]
  refine ⟨hES.isConsistent,
    fun _ hu ↦ tadmorNumericalEntropyFlux_self_of_isConsistentFlux hES.isConsistent hu,
    fun uL huL uR huR ↦ ?_⟩
  have hprod := SummationByParts.interfaceEntropyProd_nonpos_of_isEntropyStable hES huL huR
  exact ⟨by linarith [tadmorNumericalEntropyFlux_halfCell_right_sub f F w fES uL uR],
    by linarith [tadmorNumericalEntropyFlux_halfCell_left_sub f F w fES uL uR]⟩

/-- Every Tadmor EC flux `fES` forms a cell-entropy-dissipative pair with `F^T`. -/
theorem isCellEntropyDissipativePair_of_isEntropyConservativeFlux
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fES) :
    IsCellEntropyDissipativePair Ω f F w fES (tadmorNumericalEntropyFlux f F w fES) :=
  isCellEntropyDissipativePair_of_isEntropyStableFlux hEC.isEntropyStableFlux
end CellDissipativeOfES

/-- Tadmor's characterization: `fD` is entropy-stable on `Ω` iff it admits a companion `FD`. -/
theorem isEntropyStableFlux_iff_exists_cellEntropyDissipativePair (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fD : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    SummationByParts.IsEntropyStableFlux Ω f F w fD ↔
      ∃ FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ, IsCellEntropyDissipativePair Ω f F w fD FD :=
  ⟨fun hES ↦ ⟨tadmorNumericalEntropyFlux f F w fD,
    isCellEntropyDissipativePair_of_isEntropyStableFlux hES⟩, fun ⟨_, hD⟩ ↦ hD.isEntropyStableFlux⟩
end TadmorEntropyFlux

/-- Lifting Osher's scalar Godunov flux and `godunovEntropyFlux` to `Fin 1 → ℝ` yields a
cell-entropy-dissipative pair on any subset `Ω ⊆ Fin 1 → ℝ`. -/
theorem isCellEntropyDissipativePair_scalarGodunov (Ω : Set (Fin 1 → ℝ)) {f v F : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hv : Differentiable ℝ v) (hv' : ∀ s, 0 ≤ deriv v s)
    (hF : ∀ s, HasDerivAt F (v s * deriv f s) s) :
    IsCellEntropyDissipativePair Ω (fun u _ ↦ f (u 0)) (fun u ↦ F (u 0)) (fun u _ ↦ v (u 0))
      (fun uL uR _ ↦ godunovFlux f (uL 0) (uR 0))
      (fun uL uR ↦ godunovEntropyFlux f F (uL 0) (uR 0)) := by
  refine ⟨?_, fun u _ ↦ godunovEntropyFlux_self f F (u 0), fun uL _ uM _ uR _ ↦ ?_⟩
  · rw [SummationByParts.isConsistentFlux_iff]; intro u _; ext _; simp [godunovFlux_self]
  · simpa [dotProduct, Fin.sum_univ_one] using
      godunov_cell_entropy_ineq hf hv hv' hF (uL 0) (uM 0) (uR 0)

section SystemLaxFriedrichsRealization
section NormedHalfCell
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U B : Set E} {η q : E → ℝ}
  {f : E → E} {μ ν L α : ℝ} {uL uR : E}

/-- Normed-space right half-cell entropy inequality for the Lax–Friedrichs pair. -/
theorem laxFriedrichs_halfCell_entropy_right
    (hη : DiscontinuousGalerkin.IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η q)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hα : 2 * (ν / μ) * L ≤ α) (huL : uL ∈ B) (huR : uR ∈ B) :
    fderiv ℝ η uR (laxFriedrichsFlux f α uL uR - f uR) ≤
      DiscontinuousGalerkin.laxFriedrichsEntropyFlux η q α uL uR - q uR := by
  have hsplit := DiscontinuousGalerkin.laxFriedrichsEntropyFlux_relative_split η q f α uL uR uR
  rw [bregmanDivergence_self, DiscontinuousGalerkin.relativeEntropyFlux_self] at hsplit
  have hbr := (DiscontinuousGalerkin.laxFriedrichs_entropy_bracket_add_bounds hη hpair hL hα
    huL huR).1
  have hα0 : 0 ≤ α := (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hη.nu_pos.le hη.mu_pos.le))
    ((norm_nonneg _).trans (hL uL huL))).trans hα
  linarith [mul_nonneg (div_nonneg (mul_nonneg hα0 hη.mu_pos.le) (by norm_num : (0 : ℝ) ≤ 8))
    (sq_nonneg ‖uL - uR‖)]

/-- Normed-space left half-cell entropy inequality for the Lax–Friedrichs pair. -/
theorem laxFriedrichs_halfCell_entropy_left
    (hη : DiscontinuousGalerkin.IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η q)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hα : 2 * (ν / μ) * L ≤ α) (huL : uL ∈ B) (huR : uR ∈ B) :
    fderiv ℝ η uL (f uL - laxFriedrichsFlux f α uL uR) ≤
      q uL - DiscontinuousGalerkin.laxFriedrichsEntropyFlux η q α uL uR := by
  have hsplit := DiscontinuousGalerkin.laxFriedrichsEntropyFlux_relative_split η q f α uL uR uL
  rw [bregmanDivergence_self, DiscontinuousGalerkin.relativeEntropyFlux_self,
    show fderiv ℝ η uL (laxFriedrichsFlux f α uL uR - f uL) =
      -fderiv ℝ η uL (f uL - laxFriedrichsFlux f α uL uR) by rw [← map_neg, neg_sub]] at hsplit
  have hbr := (DiscontinuousGalerkin.laxFriedrichs_entropy_bracket_sub_bounds hη hpair hL hα
    huR huL).1
  have hα0 : 0 ≤ α := (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hη.nu_pos.le hη.mu_pos.le))
    ((norm_nonneg _).trans (hL uL huL))).trans hα
  linarith [mul_nonneg (div_nonneg (mul_nonneg hα0 hη.mu_pos.le) (by norm_num : (0 : ℝ) ≤ 8))
    (sq_nonneg ‖uR - uL‖)]
end NormedHalfCell

/-- Direct `Fin m → ℝ` realization of `IsCellEntropyDissipativePair` for Lax–Friedrichs fluxes. -/
theorem isCellEntropyDissipativePair_laxFriedrichs_pi {m : ℕ} {U B : Set (Fin m → ℝ)}
    {η F : (Fin m → ℝ) → ℝ} {f w : (Fin m → ℝ) → (Fin m → ℝ)} {μ ν L α : ℝ}
    (hη : DiscontinuousGalerkin.IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η F)
    (hw : ∀ u ∈ B, ∀ z : Fin m → ℝ, fderiv ℝ η u z = w u ⬝ᵥ z)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hα : 2 * (ν / μ) * L ≤ α) :
    IsCellEntropyDissipativePair B f F w (laxFriedrichsFlux f α)
      (DiscontinuousGalerkin.laxFriedrichsEntropyFlux η F α) := by
  rw [isCellEntropyDissipativePair_iff_halfCell]
  refine ⟨?_, fun u _ ↦ DiscontinuousGalerkin.laxFriedrichsEntropyFlux_self η F α u,
    fun uL huL uR huR ↦ ⟨?_, ?_⟩⟩
  · rw [SummationByParts.isConsistentFlux_iff]; exact fun u _ ↦ laxFriedrichsFlux_self f α u
  · rw [← hw uR huR]; exact laxFriedrichs_halfCell_entropy_right hη hpair hL hα huL huR
  · rw [← hw uL huL]; exact laxFriedrichs_halfCell_entropy_left hη hpair hL hα huL huR

/-- Euclidean $L^2$ realization on `Fin m → ℝ` induced from `EuclideanSpace ℝ (Fin m)`. -/
theorem isCellEntropyDissipativePair_laxFriedrichs {m : ℕ} {U B : Set (EuclideanSpace ℝ (Fin m))}
    {η F : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {μ ν L α : ℝ} (hη : DiscontinuousGalerkin.IsUniformlyConvexEntropyOn U B η μ ν)
    (hpair : MeasureTheory.IsSystemEntropyPairOn U f η F)
    (hw : ∀ u : Fin m → ℝ, WithLp.toLp 2 u ∈ B → ∀ z : Fin m → ℝ,
      fderiv ℝ η (WithLp.toLp 2 u) (WithLp.toLp 2 z) = w u ⬝ᵥ z)
    (hL : ∀ u ∈ B, ‖fderiv ℝ f u‖ ≤ L) (hα : 2 * (ν / μ) * L ≤ α) :
    IsCellEntropyDissipativePair {u : Fin m → ℝ | WithLp.toLp 2 u ∈ B}
      (fun u ↦ WithLp.ofLp (f (WithLp.toLp 2 u))) (fun u ↦ F (WithLp.toLp 2 u)) w
      (laxFriedrichsFlux (fun u ↦ WithLp.ofLp (f (WithLp.toLp 2 u))) α)
      (DiscontinuousGalerkin.laxFriedrichsEntropyFlux
        (fun u ↦ η (WithLp.toLp 2 u)) (fun u ↦ F (WithLp.toLp 2 u)) α) := by
  rw [isCellEntropyDissipativePair_iff_halfCell]
  refine ⟨?_, fun u _ ↦ DiscontinuousGalerkin.laxFriedrichsEntropyFlux_self _ _ α u,
    fun uL huL uR huR ↦ ?_⟩
  · rw [SummationByParts.isConsistentFlux_iff]; exact fun u _ ↦ laxFriedrichsFlux_self _ α u
  · have hflux_eq : laxFriedrichsFlux (fun u ↦ WithLp.ofLp (f (WithLp.toLp 2 u))) α uL uR =
        WithLp.ofLp (laxFriedrichsFlux f α (WithLp.toLp 2 uL) (WithLp.toLp 2 uR)) := by
      rw [laxFriedrichsFlux_def, laxFriedrichsFlux_def]; rfl
    have hF_eq : DiscontinuousGalerkin.laxFriedrichsEntropyFlux
        (fun u ↦ η (WithLp.toLp 2 u)) (fun u ↦ F (WithLp.toLp 2 u)) α uL uR =
        DiscontinuousGalerkin.laxFriedrichsEntropyFlux η F α
          (WithLp.toLp 2 uL) (WithLp.toLp 2 uR) := by
      rw [DiscontinuousGalerkin.laxFriedrichsEntropyFlux_def,
        DiscontinuousGalerkin.laxFriedrichsEntropyFlux_def]
    rw [hflux_eq, hF_eq, ← hw uR huR, ← hw uL huL]
    exact ⟨laxFriedrichs_halfCell_entropy_right hη hpair hL hα huL huR,
      laxFriedrichs_halfCell_entropy_left hη hpair hL hα huL huR⟩

/-- Non-vacuity witness in arbitrary dimension `m : ℕ`: linear advection `u ↦ c • u` with
quadratic energy and viscosity `2 * |c| ≤ α` is cell-entropy-dissipative on `Set.univ`. -/
theorem isCellEntropyDissipativePair_laxFriedrichs_advection (m : ℕ) (c α : ℝ) (hα : 2 * |c| ≤ α) :
    IsCellEntropyDissipativePair (Set.univ : Set (Fin m → ℝ))
      (fun u ↦ c • u) (fun u ↦ c * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2)) id
      (laxFriedrichsFlux (fun u ↦ c • u) α)
      (DiscontinuousGalerkin.laxFriedrichsEntropyFlux
        (fun u ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2)
        (fun u ↦ c * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2)) α) := by
  have hη := DiscontinuousGalerkin.isUniformlyConvexEntropyOn_half_norm_sq
    (E := EuclideanSpace ℝ (Fin m))
  have hpair := DiscontinuousGalerkin.isSystemEntropyPairOn_smul_half_norm_sq
    (E := EuclideanSpace ℝ (Fin m)) c
  have hw : ∀ u : Fin m → ℝ, WithLp.toLp 2 u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) →
      ∀ z : Fin m → ℝ, fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
        (WithLp.toLp 2 u) (WithLp.toLp 2 z) = id u ⬝ᵥ z := fun u _ z ↦ by
    rw [(hasFDerivAt_half_norm_sq (WithLp.toLp 2 u)).fderiv, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  have hL : ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))),
      ‖fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦ c • v) u‖ ≤ |c| := fun u _ ↦ by
    have hd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ c • v)
        (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) u :=
      (hasFDerivAt_id u).const_smul c
    rw [hd.fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le
  exact isCellEntropyDissipativePair_laxFriedrichs hη hpair hw hL (by linarith)

end SystemLaxFriedrichsRealization
end SystemTadmorAndCellDissipation

/-! ### 4. LeFloch–Mercier–Rohde (2002) $2p$-Point Flux Combinations -/

section LeFlochMercierRohde

section AddCommMonoid
variable {α E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- LeFloch–Mercier–Rohde (2002) $2p$-point numerical flux combination at interface `k + 1/2`. -/
def lmrFlux (p : ℕ) (c : Fin p → ℝ) (fTwo : α → α → E) (u : ℤ → α) (k : ℤ) : E :=
  ∑ r : Fin p, c r •
    ∑ s ∈ Finset.range (r.val + 1), fTwo (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.val : ℤ) + 1)))

theorem lmrFlux_def (p : ℕ) (c : Fin p → ℝ) (fTwo : α → α → E) (u : ℤ → α) (k : ℤ) :
    lmrFlux p c fTwo u k = ∑ r : Fin p, c r • ∑ s ∈ Finset.range (r.val + 1),
      fTwo (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.val : ℤ) + 1))) := rfl

@[simp, grind =]
theorem lmrFlux_zero (c : Fin 0 → ℝ) (fTwo : α → α → E) (u : ℤ → α) (k : ℤ) :
    lmrFlux 0 c fTwo u k = 0 := by simp [lmrFlux_def]

/-- Evaluation of `lmrFlux` on a constant discrete state `fun _ ↦ a`. -/
theorem lmrFlux_const_eq (p : ℕ) (c : Fin p → ℝ) (fTwo : α → α → E) (a : α) (k : ℤ) :
    lmrFlux p c fTwo (fun _ ↦ a) k =
      (∑ r : Fin p, ((r.val + 1 : ℕ) : ℝ) * c r) • fTwo a a := by
  rw [lmrFlux_def, Finset.sum_smul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]

/-- Whenever `∑ r, (r + 1) * c r = 1`, `lmrFlux` on a constant state `a` equals `fTwo a a`. -/
theorem lmrFlux_const {p : ℕ} {c : Fin p → ℝ}
    (hc : ∑ r : Fin p, ((r.val + 1 : ℕ) : ℝ) * c r = 1) (fTwo : α → α → E) (a : α) (k : ℤ) :
    lmrFlux p c fTwo (fun _ ↦ a) k = fTwo a a := by rw [lmrFlux_const_eq, hc, one_smul]

/-- Consistency of `lmrFlux` on constant states `a ∈ Ω` under `∑ r, (r + 1) * c r = 1`. -/
theorem lmrFlux_const_of_isConsistentFlux {Ω : Set α} {f : α → E} {fTwo : α → α → E}
    (hcons : SummationByParts.IsConsistentFlux Ω f fTwo) {p : ℕ} {c : Fin p → ℝ}
    (hc : ∑ r : Fin p, ((r.val + 1 : ℕ) : ℝ) * c r = 1) {a : α} (ha : a ∈ Ω) (k : ℤ) :
    lmrFlux p c fTwo (fun _ ↦ a) k = f a := by rw [lmrFlux_const hc, hcons.apply ha]
end AddCommMonoid

private lemma sum_range_shift_sub {E : Type*} [AddCommGroup E] (g : ℤ → E) (k : ℤ) (n : ℕ) :
    (∑ s ∈ Finset.range (n + 1), g (k - 1 - (s : ℤ))) -
      (∑ s ∈ Finset.range (n + 1), g (k - (s : ℤ))) = g (k - ((n : ℤ) + 1)) - g k := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ s ∈ Finset.range n, g (k - ((s + 1 : ℕ) : ℤ)) =
      ∑ s ∈ Finset.range n, g (k - 1 - (s : ℤ)) :=
    Finset.sum_congr rfl fun s _ ↦ congrArg g (by push_cast; ring)
  rw [hmid, show g (k - 1 - (n : ℤ)) = g (k - ((n : ℤ) + 1)) from congrArg g (by ring)]
  simp only [Nat.cast_zero, sub_zero]; abel

section AddCommGroup
variable {α E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact flux-difference telescoping of LeFloch–Mercier–Rohde's $2p$-point flux. -/
theorem lmrFlux_sub_pred_eq (p : ℕ) (c : Fin p → ℝ) (fTwo : α → α → E) (u : ℤ → α) (k : ℤ) :
    lmrFlux p c fTwo u (k - 1) - lmrFlux p c fTwo u k = ∑ r : Fin p, c r •
      (fTwo (u (k - ((r.val : ℤ) + 1))) (u k) - fTwo (u k) (u (k + ((r.val : ℤ) + 1)))) := by
  rw [lmrFlux_def, lmrFlux_def, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← smul_sub]; congr 1
  have htele := sum_range_shift_sub (fun j : ℤ ↦ fTwo (u j) (u (j + ((r.val : ℤ) + 1)))) k r.val
  rwa [show k - ((r.val : ℤ) + 1) + ((r.val : ℤ) + 1) = k by ring] at htele

/-- Forward flux-difference form of `lmrFlux_sub_pred_eq`. -/
theorem lmrFlux_sub_lmrFlux_pred (p : ℕ) (c : Fin p → ℝ) (fTwo : α → α → E) (u : ℤ → α) (k : ℤ) :
    lmrFlux p c fTwo u k - lmrFlux p c fTwo u (k - 1) = ∑ r : Fin p, c r •
      (fTwo (u k) (u (k + ((r.val : ℤ) + 1))) - fTwo (u (k - ((r.val : ℤ) + 1))) (u k)) := by
  rw [← neg_sub, lmrFlux_sub_pred_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← smul_neg, neg_sub]
end AddCommGroup

/-- Order-$2p$ accuracy moment conditions for LeFloch–Mercier–Rohde weights `c : Fin p → ℝ`. -/
def IsLMROrderCoeffs (p : ℕ) (c : Fin p → ℝ) : Prop :=
  (∑ r : Fin p, ((r.val + 1 : ℕ) : ℝ) * c r = 1) ∧
    ∀ q : Fin p, 0 < q.val → ∑ r : Fin p, (((r.val + 1 : ℕ) : ℝ) ^ (2 * q.val + 1)) * c r = 0

theorem isLMROrderCoeffs_def (p : ℕ) (c : Fin p → ℝ) :
    IsLMROrderCoeffs p c = ((∑ r : Fin p, ((r.val + 1 : ℕ) : ℝ) * c r = 1) ∧
      ∀ q : Fin p, 0 < q.val →
          ∑ r : Fin p, (((r.val + 1 : ℕ) : ℝ) ^ (2 * q.val + 1)) * c r = 0) := rfl

@[simp, grind =]
theorem isLMROrderCoeffs_iff (p : ℕ) (c : Fin p → ℝ) :
    IsLMROrderCoeffs p c ↔ (∑ r : Fin p, ((r.val + 1 : ℕ) : ℝ) * c r = 1) ∧
      ∀ q : Fin p, 0 < q.val →
          ∑ r : Fin p, (((r.val + 1 : ℕ) : ℝ) ^ (2 * q.val + 1)) * c r = 0 := Iff.rfl

/-- First-order consistency moment `∑ r, (r + 1) * c r = 1`. -/
theorem IsLMROrderCoeffs.sum_mul_eq_one {p : ℕ} {c : Fin p → ℝ} (h : IsLMROrderCoeffs p c) :
    ∑ r : Fin p, ((r.val + 1 : ℕ) : ℝ) * c r = 1 := h.1

/-- Higher odd-power vanishing moment `∑ r, (r + 1) ^ (2 * q + 1) * c r = 0` for `0 < q`. -/
theorem IsLMROrderCoeffs.sum_odd_pow_eq_zero {p : ℕ} {c : Fin p → ℝ} (h : IsLMROrderCoeffs p c)
    (q : Fin p) (hq : 0 < q.val) :
    ∑ r : Fin p, (((r.val + 1 : ℕ) : ℝ) ^ (2 * q.val + 1)) * c r = 0 := h.2 q hq

/-- Fourth-order ($p = 2$) LeFloch–Mercier–Rohde weights `(4 / 3, -1 / 6)`. -/
noncomputable def lmrCoeffs2 : Fin 2 → ℝ := ![4 / 3, -1 / 6]

theorem lmrCoeffs2_def : lmrCoeffs2 = ![4 / 3, -1 / 6] := rfl

/-- Sixth-order ($p = 3$) LeFloch–Mercier–Rohde weights `(3 / 2, -3 / 10, 1 / 30)`. -/
noncomputable def lmrCoeffs3 : Fin 3 → ℝ := ![3 / 2, -3 / 10, 1 / 30]

theorem lmrCoeffs3_def : lmrCoeffs3 = ![3 / 2, -3 / 10, 1 / 30] := rfl

/-- Eighth-order ($p = 4$) LeFloch–Mercier–Rohde weights `(8 / 5, -2 / 5, 8 / 105, -1 / 140)`. -/
noncomputable def lmrCoeffs4 : Fin 4 → ℝ := ![8 / 5, -2 / 5, 8 / 105, -1 / 140]

theorem lmrCoeffs4_def : lmrCoeffs4 = ![8 / 5, -2 / 5, 8 / 105, -1 / 140] := rfl

/-- Verification of the fourth-order ($p = 2$) LMR moment system for `lmrCoeffs2`. -/
theorem isLMROrderCoeffs_lmrCoeffs2 : IsLMROrderCoeffs 2 lmrCoeffs2 := by
  rw [isLMROrderCoeffs_iff, lmrCoeffs2_def]; refine ⟨by norm_num [Fin.sum_univ_two], fun q hq ↦ ?_⟩
  fin_cases q; · simp at hq
  · norm_num [Fin.sum_univ_two]

/-- Verification of the sixth-order ($p = 3$) LMR moment system for `lmrCoeffs3`. -/
theorem isLMROrderCoeffs_lmrCoeffs3 : IsLMROrderCoeffs 3 lmrCoeffs3 := by
  rw [isLMROrderCoeffs_iff, lmrCoeffs3_def]
  refine ⟨by norm_num [Fin.sum_univ_three], fun q hq ↦ ?_⟩
  fin_cases q; · simp at hq
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]

/-- Verification of the eighth-order ($p = 4$) LMR moment system for `lmrCoeffs4`. -/
theorem isLMROrderCoeffs_lmrCoeffs4 : IsLMROrderCoeffs 4 lmrCoeffs4 := by
  rw [isLMROrderCoeffs_iff, lmrCoeffs4_def]; refine ⟨by norm_num [Fin.sum_univ_four], fun q hq ↦ ?_⟩
  fin_cases q; · simp at hq
  · norm_num [Fin.sum_univ_four]
  · norm_num [Fin.sum_univ_four]
  · norm_num [Fin.sum_univ_four]

/-- Negative-weight barrier: for `2 ≤ p`, any `IsLMROrderCoeffs p c` has some `c r < 0`. -/
theorem exists_neg_of_isLMROrderCoeffs {p : ℕ} (hp : 2 ≤ p) {c : Fin p → ℝ}
    (hc : IsLMROrderCoeffs p c) : ∃ r : Fin p, c r < 0 := by
  by_contra! hnonneg
  have hq₁ := hc.sum_odd_pow_eq_zero ⟨1, by omega⟩ zero_lt_one
  have hle : ∑ r : Fin p, ((r.val + 1 : ℕ) : ℝ) * c r ≤
      ∑ r : Fin p, (((r.val + 1 : ℕ) : ℝ) ^ (2 * 1 + 1)) * c r :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by exact_mod_cast Nat.succ_pos r.val) (by omega)) (hnonneg r)
  linarith [hc.sum_mul_eq_one]

section LMREntropyConservation
variable {m : ℕ} {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}

/-- LeFloch–Mercier–Rohde semidiscrete cell entropy conservation identity for any EC flux `fEC`. -/
theorem lmrFlux_entropy_conservation (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    (p : ℕ) (c : Fin p → ℝ) {u : ℤ → Fin m → ℝ} (hu : ∀ j : ℤ, u j ∈ Ω) (k : ℤ) :
    w (u k) ⬝ᵥ (lmrFlux p c fEC u (k - 1) - lmrFlux p c fEC u k) =
      lmrFlux p c (tadmorNumericalEntropyFlux f F w fEC) u (k - 1) -
        lmrFlux p c (tadmorNumericalEntropyFlux f F w fEC) u k := by
  rw [lmrFlux_sub_pred_eq, lmrFlux_sub_pred_eq, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, smul_eq_mul,
    tadmorNumericalEntropyFlux_three_point_of_ec hEC (hu _) (hu k) (hu _)]

/-- Spatial interval telescoping of LMR cell entropy production over `Finset.Icc jMin jMax`. -/
theorem sum_Icc_lmrFlux_entropy_conservation
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    (p : ℕ) (c : Fin p → ℝ) {u : ℤ → Fin m → ℝ} (hu : ∀ j : ℤ, u j ∈ Ω)
    {jMin jMax : ℤ} (hj : jMin ≤ jMax) :
    ∑ k ∈ Finset.Icc jMin jMax, w (u k) ⬝ᵥ (lmrFlux p c fEC u (k - 1) - lmrFlux p c fEC u k) =
      lmrFlux p c (tadmorNumericalEntropyFlux f F w fEC) u (jMin - 1) -
        lmrFlux p c (tadmorNumericalEntropyFlux f F w fEC) u jMax := by
  have hcongr : ∑ k ∈ Finset.Icc jMin jMax,
      w (u k) ⬝ᵥ (lmrFlux p c fEC u (k - 1) - lmrFlux p c fEC u k) =
      ∑ k ∈ Finset.Icc jMin jMax, -(lmrFlux p c (tadmorNumericalEntropyFlux f F w fEC) u k -
        lmrFlux p c (tadmorNumericalEntropyFlux f F w fEC) u (k - 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [lmrFlux_entropy_conservation hEC p c hu k]; ring
  rw [hcongr, Finset.sum_neg_distrib,
    sum_Icc_sub_pred_int (lmrFlux p c (tadmorNumericalEntropyFlux f F w fEC) u) hj]; ring
end LMREntropyConservation

end LeFlochMercierRohde
end NumericalAnalysis.FiniteVolume
