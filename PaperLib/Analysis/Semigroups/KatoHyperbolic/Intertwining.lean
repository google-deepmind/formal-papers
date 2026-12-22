module

public import PaperLib.Analysis.Semigroups.KatoHyperbolic.StepApprox

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.Compact

/-!
# Volterra Intertwining and Forward Differentiability for Kato Evolution Families

Given a two-parameter strong limit `W(t, s)` of the uniform-mesh step approximations
`stepEvolution` satisfying the diagonal identity, evolution cocycle, Kato exponential growth bound,
joint strong continuity, uniform strong convergence, and backward Bochner integral identity, this
module constructs the strongly continuous graph-space restriction `WZ(t, s)` on `GraphSpace (A 0)`
and proves forward differentiability on `GraphSpace (A 0)`:

1. **Volterra–Step Comparison**: Using the discrete Volterra identity for `stepConj`, the
   `L¹`-Lipschitz generator derivative, the discrete Gronwall inequality, and the uniform `L¹`
   strong-convergence lemma, `stepConj n t s (cellIdx T n s) (cellIdx T n t) x` converges to the
   Volterra series solution `V(t, s) x` associated with `B₀(t) = -B(t) ∘ Λ(t)⁻¹`.
2. **Intertwining Identity**: Passing to the limit in `stepEvolution_graphInclL_symm_eq` yields
   `W(t, s) (graphInclL (Λ(s)⁻¹ x)) = graphInclL (Λ(t)⁻¹ (V(t, s) x))`.
3. **Graph-Space Evolution and Forward Derivative**: Setting `WZ(t, s) = Λ(t)⁻¹ ∘ V(t, s) ∘ Λ(s)`
   yields a jointly strongly continuous bounded operator family on `GraphSpace (A 0)` intertwining
   `W(t, s)`, and combining the cocycle and backward integral identities yields the forward
   derivative `∂_t W(t, s) z = A(t) (WZ(t, s) z)` for all `z ∈ GraphSpace (A 0)` and
   `0 ≤ s ≤ t ≤ T`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.LinearEvolution.exists_graphOp_of_strongLimit`: existence of the jointly strongly
  continuous graph-space evolution family `WZ(t, s)` intertwining `W(t, s)` and giving forward
  differentiability of `r ↦ W r s (graphInclL (A 0) z)` on `[s, T]`.

## References

* Roberto de A. Capistrano-Filho, Boumediène Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo
  Muñoz, *On the boundary stabilization of the KdV-KdV system with time-dependent delay*,
  arXiv:2305.15532 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open TauCeti.Semigroups MeasureTheory Filter Set TopologicalSpace LinearEvolution
open scoped Topology

namespace PaperLib.LinearEvolution

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### 1. Basic Bounds, Mesh Sums, and Discrete Volterra at Mesh Points -/

private lemma norm_exp_le_uniform {T C m t s : ℝ} (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    C * Real.exp (m * (t - s)) ≤ C * Real.exp (|m| * T) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_right (le_abs_self m) (sub_nonneg.mpr hst)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m))) hC

omit [CompleteSpace H] in
private lemma norm_stepEvolution_le_uniform {T C m : ℝ} (hT : 0 ≤ T)
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hstable : IsKatoStableFamily T S C m) (n : ℕ) {t s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖stepEvolution hT S n t s‖ ≤ C * Real.exp (|m| * T) :=
  (norm_stepEvolution_le hT hstable n hs hst ht).trans
    (norm_exp_le_uniform ((zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1) hs hst ht)

private lemma cellIdx_meshPt_last {T : ℝ} (hT : 0 < T) (n : ℕ) :
    cellIdx T n (meshPt T n (n + 1)) = n := by
  apply le_antisymm (cellIdx_le T n _)
  by_contra hlt; push Not at hlt
  have h1 := le_meshPt_cellIdx_succ hT n (meshPt_last T n).le
  have h2 := meshPt_mono hT.le n hlt
  have h3 := meshPt_succ_sub T n n
  have hpos : 0 < T / ((n : ℝ) + 1) := div_pos hT (by positivity)
  linarith

private lemma sum_Ico_sub_max_eq {T : ℝ} (hT : 0 < T) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) {b : ℕ} (hb : cellIdx T n s < b) :
    ∑ j ∈ Finset.Ico (cellIdx T n s) b, (meshPt T n (j + 1) - max s (meshPt T n j)) =
      meshPt T n b - s := by
  set j₀ := cellIdx T n s
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hb
  induction k with
  | zero =>
    rw [add_zero, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add,
      max_eq_left (meshPt_cellIdx_le hT n hs0)]
  | succ k ih =>
    set m₁ := j₀ + k + 1
    rw [show j₀ + (k + 1) + 1 = m₁ + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      ih (by omega),
      max_eq_right ((le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n (by omega)))]
    ring

omit [CompleteSpace H] in
private lemma sum_Ico_integral_max_eq {T : ℝ} (hT : 0 < T) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) {b : ℕ} (hb : cellIdx T n s < b)
    {f : ℝ → H} (hf : IntegrableOn f (Ioc s (meshPt T n b)) volume) :
    ∑ j ∈ Finset.Ico (cellIdx T n s) b,
        ∫ r in Ioc (max s (meshPt T n j)) (meshPt T n (j + 1)), f r =
      ∫ r in Ioc s (meshPt T n b), f r := by
  set j₀ := cellIdx T n s
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hb
  induction k with
  | zero =>
    rw [add_zero, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add,
      max_eq_left (meshPt_cellIdx_le hT n hs0)]
  | succ k ih =>
    set m₁ := j₀ + k + 1
    have hs_le : s ≤ meshPt T n m₁ :=
      (le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n (by omega))
    have hm_le : meshPt T n m₁ ≤ meshPt T n (m₁ + 1) := meshPt_mono hT.le n (Nat.le_succ m₁)
    have hsub1 : Ioc s (meshPt T n m₁) ⊆ Ioc s (meshPt T n (m₁ + 1)) := Ioc_subset_Ioc_right hm_le
    have hsub2 : Ioc (meshPt T n m₁) (meshPt T n (m₁ + 1)) ⊆ Ioc s (meshPt T n (m₁ + 1)) :=
      Ioc_subset_Ioc_left hs_le
    rw [show j₀ + (k + 1) + 1 = m₁ + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      ih (hf.mono_set hsub1) (by omega), max_eq_right hs_le,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf.mono_set hsub1) (hf.mono_set hsub2),
      Ioc_union_Ioc_eq_Ioc hs_le hm_le]

omit [CompleteSpace H] in
private lemma aestronglyMeasurable_stepEvolution_shifted {T : ℝ} (hT : 0 < T)
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (n : ℕ) {s t : ℝ} (htT : t ≤ T) {y : ℝ → H} (hy : IntegrableOn y (Icc s T) volume) :
    AEStronglyMeasurable
      (fun r ↦ stepEvolution hT.le S n t (min t (meshPt T n (cellIdx T n r + 1))) (y r))
      (volume.restrict (Ioc s t)) := by
  have hmeas_idx : Measurable (cellIdx T n) :=
    Monotone.measurable fun _ _ hab ↦ cellIdx_mono hT n hab
  have hy_st : AEStronglyMeasurable y (volume.restrict (Ioc s t)) :=
    (hy.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT))).aestronglyMeasurable
  let F : ℕ → ℝ → H := fun j r ↦
    Set.indicator (cellIdx T n ⁻¹' {j})
      (fun r ↦ stepEvolution hT.le S n t (min t (meshPt T n (j + 1))) (y r)) r
  have heq : (fun r ↦ stepEvolution hT.le S n t (min t (meshPt T n (cellIdx T n r + 1))) (y r)) =
      ∑ j ∈ Finset.range (n + 1), F j := by
    ext r; symm; rw [Finset.sum_apply, Finset.sum_eq_single (cellIdx T n r)]
    · exact Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _)) _
    · intro j _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (cellIdx_le T n r))) hnot
  rw [heq]
  exact Finset.aestronglyMeasurable_sum (Finset.range (n + 1)) fun j _ ↦
    ((stepEvolution hT.le S n t (min t (meshPt T n (j + 1)))).continuous.comp_aestronglyMeasurable
      hy_st).indicator (hmeas_idx (measurableSet_singleton j))

/-! ### 2. Volterra–Step Comparison and Intertwining -/

section VolterraComparison

variable {T C m lam K₁ L : ℝ}
  {A : ℝ → H →ₗ.[ℝ] H} {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
  {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
  {hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t}
  {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
  {hstable : IsKatoStableFamily T S C m} {hlam : m < lam}

private lemma stepConj_discrete_volterra_at_mesh (hT : 0 < T)
    (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) {j : ℕ}
    (hj0 : cellIdx T n s ≤ j) (hjn : j ≤ n) :
    let j₀ := cellIdx T n s
    stepConj hA₀ hgen hdom hstable hlam hT.le n (meshPt T n (j + 1)) s j₀ j =
      stepEvolution hT.le S n (meshPt T n (j + 1)) s +
        ∑ i ∈ Finset.Ico j₀ j,
          (stepEvolution hT.le S n (meshPt T n (j + 1)) (meshPt T n (i + 1))).comp
            ((stepPerturbOp hA₀ hgen hdom hstable hlam hT.le n i).comp
              (stepConj hA₀ hgen hdom hstable hlam hT.le n (meshPt T n (i + 1)) s j₀ i)) := by
  dsimp only
  set j₀ := cellIdx T n s; set t := meshPt T n (j + 1)
  have hst : s ≤ t :=
    (le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n (Nat.succ_le_succ hj0))
  have htT : t ≤ T := (meshPt_mono hT.le n (Nat.succ_le_succ hjn)).trans_eq (meshPt_last T n)
  have hvol := stepConj_discrete_volterra hA₀ hgen hdom hstable hlam hT n hs0 hst htT
  dsimp only at hvol
  rcases eq_or_lt_of_le hjn with rfl | hjlt
  · rw [cellIdx_meshPt_last hT j] at hvol; exact hvol
  · have hlt : t < meshPt T n (j + 2) := by
      have := meshPt_succ_sub T n (j + 1); have : 0 < T / ((n : ℝ) + 1) :=
        div_pos hT (by positivity)
      linarith
    have hidx : cellIdx T n t = j + 1 := cellIdx_eq_of_mem_Ico hT n hjlt le_rfl hlt
    rw [hidx, Finset.sum_Ico_succ_top hj0, stepEvolution_self, ContinuousLinearMap.id_comp] at hvol
    have hcell_id : stepCellOp hT.le S n t s (j + 1) = ContinuousLinearMap.id ℝ H := by
      rw [stepCellOp_of_le hT.le S n t s hjlt, cellOverlap_eq_zero_of_le_left le_rfl]
      exact ContinuousLinearMap.ext fun x ↦ (S _ _).realOperator_zero_apply x
    have hlhs : stepConj hA₀ hgen hdom hstable hlam hT.le n t s j₀ (j + 1) =
        stepConj hA₀ hgen hdom hstable hlam hT.le n t s j₀ j +
          (stepPerturbOp hA₀ hgen hdom hstable hlam hT.le n j).comp
            (stepConj hA₀ hgen hdom hstable hlam hT.le n t s j₀ j) := by
      rw [stepConj_def, perturbedChain_succ _ _ hj0, hcell_id, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp, ← stepConj_def]
    rw [hlhs, ← add_assoc] at hvol
    exact add_right_cancel hvol

private lemma norm_stepPerturbOp_le (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap‖ ≤ K₁)
    (hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).toContinuousLinearMap‖ ≤ L * |t - s|)
    (n : ℕ) {j : ℕ} (hj : j < n) :
    ‖stepPerturbOp hA₀ hgen hdom hstable hlam hT n j‖ ≤ L * K₁ * (T / ((n : ℝ) + 1)) := by
  rw [stepPerturbOp_of_lt hA₀ hgen hdom hstable hlam hT n hj]
  have hstep : |meshPt T n (j + 1) - meshPt T n j| = T / ((n : ℝ) + 1) := by
    rw [meshPt_succ_sub, abs_of_nonneg (div_nonneg hT (by positivity))]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (hLipΛ _ _ _ _) (hbd₁ _ _) (norm_nonneg _)
      (mul_nonneg hL (abs_nonneg _))).trans_eq ?_
  rw [hstep]; ring

private lemma norm_stepPerturbOp_sub_integral_le (hT : 0 ≤ T) (hL : 0 ≤ L)
    {B : ℝ → GraphSpace (A 0) →L[ℝ] H}
    (hB_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ L)
    (hB_int : ∀ z : GraphSpace (A 0), IntegrableOn (fun t ↦ B t z) (Icc (0 : ℝ) T) volume)
    (hftc : ∀ (z : GraphSpace (A 0)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), s ≤ t →
      operatorOnGraphL hA₀ (hA t ht) (hdom t ht) z -
        operatorOnGraphL hA₀ (hA s hs) (hdom s hs) z = ∫ r in Ioc s t, B r z)
    (hLipInv : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).symm.toContinuousLinearMap‖ ≤
        K₁ ^ 2 * L * |t - s|)
    (n : ℕ) {j : ℕ} (hj : j < n) (y : H) :
    let Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace (A 0) ≃L[ℝ] H :=
      fun t ht ↦ graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam
    ‖stepPerturbOp hA₀ hgen hdom hstable hlam hT n j y -
        ∫ r in Ioc (meshPt T n j) (meshPt T n (j + 1)), intertwiningPerturb T B Λ r y‖ ≤
      L ^ 2 * K₁ ^ 2 * (T / ((n : ℝ) + 1)) ^ 2 * ‖y‖ := by
  intro Λ
  set τ₀ := meshPt T n j; set τ₁ := meshPt T n (j + 1)
  have hτ0 : τ₀ ∈ Icc (0 : ℝ) T := meshPt_mem_Icc hT n (by omega)
  have hτ1 : τ₁ ∈ Icc (0 : ℝ) T := meshPt_mem_Icc hT n (by omega)
  have hτ01 : τ₀ ≤ τ₁ := meshPt_mono hT n (Nat.le_succ j)
  have hsubIcc : Ioc τ₀ τ₁ ⊆ Icc (0 : ℝ) T := fun r hr ↦ ⟨hτ0.1.trans hr.1.le, hr.2.trans hτ1.2⟩
  set z₀ : GraphSpace (A 0) := (Λ τ₀ hτ0).symm y
  have hD_eq : stepPerturbOp hA₀ hgen hdom hstable hlam hT n j y = ∫ r in Ioc τ₀ τ₁, -(B r z₀) := by
    rw [stepPerturbOp_of_lt hA₀ hgen hdom hstable hlam hT n hj, ContinuousLinearMap.comp_apply,
      sub_apply]
    change (Λ τ₁ hτ1) z₀ - (Λ τ₀ hτ0) z₀ = _
    have hdiff : (Λ τ₁ hτ1) z₀ - (Λ τ₀ hτ0) z₀ =
        -(operatorOnGraphL hA₀ (hA τ₁ hτ1) (hdom τ₁ hτ1) z₀ -
          operatorOnGraphL hA₀ (hA τ₀ hτ0) (hdom τ₀ hτ0) z₀) := by
      simp only [Λ, graphResolventEquiv_apply, operatorOnGraphL_apply, graphInclL_apply]; abel
    rw [hdiff, hftc z₀ τ₀ hτ0 τ₁ hτ1 hτ01, integral_neg]
  have hint1 : IntegrableOn (fun r ↦ -(B r z₀)) (Ioc τ₀ τ₁) volume :=
    ((hB_int z₀).mono_set hsubIcc).neg
  have hint2 : IntegrableOn (fun r ↦ intertwiningPerturb T B Λ r y) (Ioc τ₀ τ₁) volume :=
    (integrableOn_intertwiningPerturb_apply hT hL hB_bd hB_int
      (continuousOn_symm_apply_of_lipschitz (by positivity) hLipInv) y).mono_set hsubIcc
  rw [hD_eq, ← integral_sub hint1 hint2]
  have hvol : (volume (Ioc τ₀ τ₁)).toReal = T / ((n : ℝ) + 1) := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ01), meshPt_succ_sub]
  have hbd : ∀ r ∈ Ioc τ₀ τ₁,
      ‖-(B r z₀) - intertwiningPerturb T B Λ r y‖ ≤
        L ^ 2 * K₁ ^ 2 * (T / ((n : ℝ) + 1)) * ‖y‖ := by
    intro r hr; have hrT : r ∈ Icc (0 : ℝ) T := hsubIcc hr
    rw [intertwiningPerturb_apply_of_mem hrT,
      show -(B r z₀) - -(B r ((Λ r hrT).symm y)) = B r ((Λ r hrT).symm y - z₀) by
        rw [map_sub]; abel]
    have hdist : |r - τ₀| ≤ T / ((n : ℝ) + 1) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le)]; have := meshPt_succ_sub T n j; linarith [hr.2]
    have hzdiff : ‖(Λ r hrT).symm y - z₀‖ ≤ K₁ ^ 2 * L * (T / ((n : ℝ) + 1)) * ‖y‖ :=
      (ContinuousLinearMap.le_opNorm
        ((Λ r hrT).symm.toContinuousLinearMap - (Λ τ₀ hτ0).symm.toContinuousLinearMap) y).trans <|
        mul_le_mul_of_nonneg_right ((hLipInv τ₀ hτ0 r hrT).trans <|
          mul_le_mul_of_nonneg_left hdist (by positivity)) (norm_nonneg y)
    calc ‖B r ((Λ r hrT).symm y - z₀)‖
        ≤ L * ‖(Λ r hrT).symm y - z₀‖ :=
          ((B r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB_bd r hrT) (norm_nonneg _))
      _ ≤ L * (K₁ ^ 2 * L * (T / ((n : ℝ) + 1)) * ‖y‖) := mul_le_mul_of_nonneg_left hzdiff hL
      _ = L ^ 2 * K₁ ^ 2 * (T / ((n : ℝ) + 1)) * ‖y‖ := by ring
  calc ‖∫ r in Ioc τ₀ τ₁, (-(B r z₀) - intertwiningPerturb T B Λ r y)‖
      ≤ (L ^ 2 * K₁ ^ 2 * (T / ((n : ℝ) + 1)) * ‖y‖) * (volume (Ioc τ₀ τ₁)).toReal :=
        norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
          hbd
    _ = L ^ 2 * K₁ ^ 2 * (T / ((n : ℝ) + 1)) ^ 2 * ‖y‖ := by rw [hvol]; ring

private lemma stepConj_volterra_cell_bound {MW MV : ℝ} (hT : 0 < T)
    (hK₁ : 0 ≤ K₁) (hL : 0 ≤ L) (hMW : 0 ≤ MW) (hMV : 0 ≤ MV)
    {B : ℝ → GraphSpace (A 0) →L[ℝ] H}
    (hB_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ L)
    (hB_int : ∀ z : GraphSpace (A 0), IntegrableOn (fun t ↦ B t z) (Icc (0 : ℝ) T) volume)
    (hftc : ∀ (z : GraphSpace (A 0)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), s ≤ t →
      operatorOnGraphL hA₀ (hA t ht) (hdom t ht) z -
        operatorOnGraphL hA₀ (hA s hs) (hdom s hs) z = ∫ r in Ioc s t, B r z)
    (hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap‖ ≤ K₁)
    (hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).toContinuousLinearMap‖ ≤ L * |t - s|)
    (hLipInv : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).symm.toContinuousLinearMap‖ ≤
        K₁ ^ 2 * L * |t - s|)
    {W V : ℝ → ℝ → H →L[ℝ] H}
    (hU_bd : ∀ n t s, 0 ≤ s → s ≤ t → t ≤ T → ‖stepEvolution hT.le S n t s‖ ≤ MW)
    (hW_bd : ∀ t s, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ MW)
    (hV_bd : ∀ t s, 0 ≤ s → s ≤ t → t ≤ T → ‖V t s‖ ≤ MV)
    (hV_eq : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : H,
      IntegrableOn (fun r ↦ W t r (intertwiningPerturb T B
        (fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
          (IsKatoStableFamily.hasGrowthBound hstable hu) hlam) r (V r s x))) (Ioc s t) volume ∧
      V t s x = W t s x + ∫ r in Ioc s t, W t r (intertwiningPerturb T B
        (fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
          (IsKatoStableFamily.hasGrowthBound hstable hu) hlam) r (V r s x)))
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (x : H)
    (hy_int : IntegrableOn (fun r ↦ intertwiningPerturb T B
      (fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
        (IsKatoStableFamily.hasGrowthBound hstable hu) hlam) r (V r s x)) (Icc s T) volume)
    (n : ℕ) {εC : ℝ} (hεC : 0 ≤ εC)
    (hV_unif : ∀ r₁ ∈ Icc s T, ∀ r₂ ∈ Icc s T, |r₁ - r₂| ≤ T / ((n : ℝ) + 1) →
      ‖V r₁ s x - V r₂ s x‖ ≤ εC)
    {t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {b : ℕ}
    (hb0 : cellIdx T n s ≤ b) (hbn : b ≤ n)
    (htb_lo : meshPt T n b ≤ t) (htb_hi : t ≤ meshPt T n (b + 1))
    (hvol : stepConj hA₀ hgen hdom hstable hlam hT.le n t s (cellIdx T n s) b =
      stepEvolution hT.le S n t s +
        ∑ j ∈ Finset.Ico (cellIdx T n s) b,
          (stepEvolution hT.le S n t (meshPt T n (j + 1))).comp
            ((stepPerturbOp hA₀ hgen hdom hstable hlam hT.le n j).comp
              (stepConj hA₀ hgen hdom hstable hlam hT.le n
                (meshPt T n (j + 1)) s (cellIdx T n s) j))) :
    let Λ : ∀ u ∈ Icc (0 : ℝ) T, GraphSpace (A 0) ≃L[ℝ] H :=
      fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
          (IsKatoStableFamily.hasGrowthBound hstable hu) hlam
    let B₀ := intertwiningPerturb T B Λ
    let h := T / ((n : ℝ) + 1)
    ‖stepConj hA₀ hgen hdom hstable hlam hT.le n t s (cellIdx T n s) b x - V t s x‖ ≤
      ‖stepEvolution hT.le S n t s x - W t s x‖ +
        2 * MW * (L * K₁) * MV * ‖x‖ * h +
        MW * L ^ 2 * K₁ ^ 2 * T * MV * ‖x‖ * h +
        MW * (L * K₁) * T * εC +
        (∫ r in Ioc s t,
          ‖stepEvolution hT.le S n t (min t (meshPt T n (cellIdx T n r + 1))) (B₀ r (V r s x)) -
            W t r (B₀ r (V r s x))‖) +
        (MW * (L * K₁) * h) *
          ∑ j ∈ Finset.Ico (cellIdx T n s) b,
            ‖stepConj hA₀ hgen hdom hstable hlam hT.le n
              (meshPt T n (j + 1)) s (cellIdx T n s) j x - V (meshPt T n (j + 1)) s x‖ := by
  dsimp only
  set Λ : ∀ u ∈ Icc (0 : ℝ) T, GraphSpace (A 0) ≃L[ℝ] H :=
    fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
        (IsKatoStableFamily.hasGrowthBound hstable hu) hlam
  set B₀ := intertwiningPerturb T B Λ; set U := stepEvolution hT.le S n
  set D := stepPerturbOp hA₀ hgen hdom hstable hlam hT.le n
  set P := stepConj hA₀ hgen hdom hstable hlam hT.le n
  set j₀ := cellIdx T n s; set h := T / ((n : ℝ) + 1)
  have hh_nn : 0 ≤ h := div_nonneg hT.le (by positivity)
  have hMB_nn : 0 ≤ L * K₁ := mul_nonneg hL hK₁
  have hB₀_bd : ∀ r ∈ Icc (0 : ℝ) T, ‖B₀ r‖ ≤ L * K₁ :=
    fun _ hr ↦ norm_intertwiningPerturb_le hL hB_bd hbd₁ hr
  have hB₀_int : ∀ v : H, IntegrableOn (fun r ↦ B₀ r v) (Icc (0 : ℝ) T) volume :=
    integrableOn_intertwiningPerturb_apply hT.le hL hB_bd hB_int
      (continuousOn_symm_apply_of_lipschitz (by positivity) hLipInv)
  have hy_bd : ∀ r ∈ Icc s T, ‖B₀ r (V r s x)‖ ≤ L * K₁ * MV * ‖x‖ := fun r hr ↦ by
    calc ‖B₀ r (V r s x)‖
        ≤ L * K₁ * ‖V r s x‖ :=
          ((B₀ r).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hB₀_bd r ⟨hs0.trans hr.1, hr.2⟩) (norm_nonneg _))
      _ ≤ L * K₁ * (MV * ‖x‖) := mul_le_mul_of_nonneg_left
          (((V r s).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hV_bd r s hs0 hr.1 hr.2) (norm_nonneg x))) hMB_nn
      _ = L * K₁ * MV * ‖x‖ := by ring
  obtain ⟨hW_int_st, hV_st⟩ := hV_eq t s hs0 hst htT x
  have hvol_x : P t s j₀ b x = U t s x +
      ∑ j ∈ Finset.Ico j₀ b, U t (meshPt T n (j + 1)) (D j (P (meshPt T n (j + 1)) s j₀ j x)) := by
    simpa only [add_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hvol x
  have hIntD_nn : 0 ≤ ∫ r in Ioc s t,
      ‖U t (min t (meshPt T n (cellIdx T n r + 1))) (B₀ r (V r s x)) - W t r (B₀ r (V r s x))‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rcases eq_or_lt_of_le hb0 with rfl | hlt
  · rw [hvol_x, hV_st, Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_empty, mul_zero,
      add_zero, show U t s x - (W t s x + ∫ r in Ioc s t, W t r (B₀ r (V r s x))) =
      (U t s x - W t s x) - ∫ r in Ioc s t, W t r (B₀ r (V r s x)) by abel]
    have hts_le : t - s ≤ h := by
      have := meshPt_cellIdx_le hT n hs0; have := meshPt_succ_sub T n j₀; linarith
    have hint_bd : ‖∫ r in Ioc s t, W t r (B₀ r (V r s x))‖ ≤ MW * (L * K₁) * MV * ‖x‖ * h := by
      have hvol_st : (volume (Ioc s t)).toReal = t - s := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
      calc ‖∫ r in Ioc s t, W t r (B₀ r (V r s x))‖
          ≤ (MW * (L * K₁ * MV * ‖x‖)) * (volume (Ioc s t)).toReal :=
            norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
              fun r hr ↦ ((W t r).le_opNorm _).trans <|
                mul_le_mul (hW_bd t r (hs0.trans hr.1.le) hr.2 htT)
                  (hy_bd r ⟨hr.1.le, hr.2.trans htT⟩) (norm_nonneg _) hMW
        _ = MW * (L * K₁) * MV * ‖x‖ * (t - s) := by rw [hvol_st]; ring
        _ ≤ MW * (L * K₁) * MV * ‖x‖ * h := mul_le_mul_of_nonneg_left hts_le (by positivity)
    have h1 := norm_sub_le (U t s x - W t s x) (∫ r in Ioc s t, W t r (B₀ r (V r s x)))
    have : 0 ≤ MW * (L * K₁) * MV * ‖x‖ * h := by positivity
    have : 0 ≤ MW * L ^ 2 * K₁ ^ 2 * T * MV * ‖x‖ * h := by positivity
    have : 0 ≤ MW * (L * K₁) * T * εC := by positivity
    linarith
  · have hs_le_τb : s ≤ meshPt T n b :=
      (le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n hlt)
    have hUshift_int : IntegrableOn
        (fun r ↦ U t (min t (meshPt T n (cellIdx T n r + 1))) (B₀ r (V r s x)))
        (Ioc s t) volume := by
      refine ((hy_int.mono_set (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_right htT))).norm.const_mul MW).mono'
        (aestronglyMeasurable_stepEvolution_shifted hT n htT hy_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
      have hu0 : 0 ≤ min t (meshPt T n (cellIdx T n r + 1)) :=
        le_min (hs0.trans hst) (meshPt_mem_Icc hT.le n (Nat.succ_le_succ (cellIdx_le T n r))).1
      exact ((U t _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hU_bd n t _ hu0 (min_le_left _ _) htT) (norm_nonneg _))
    let termA : ℕ → H := fun j ↦
      U t (meshPt T n (j + 1)) (D j (P (meshPt T n (j + 1)) s j₀ j x - V (meshPt T n (j + 1)) s x))
    let termB : ℕ → H := fun j ↦
      U t (meshPt T n (j + 1)) (D j (V (meshPt T n (j + 1)) s x) -
        ∫ r in Ioc (meshPt T n j) (meshPt T n (j + 1)), B₀ r (V (meshPt T n (j + 1)) s x))
    let termL : ℕ → H := fun j ↦
      ∫ r in Ioc (meshPt T n j) (max s (meshPt T n j)),
        U t (meshPt T n (j + 1)) (B₀ r (V (meshPt T n (j + 1)) s x))
    let termC : ℕ → H := fun j ↦
      ∫ r in Ioc (max s (meshPt T n j)) (meshPt T n (j + 1)),
        U t (meshPt T n (j + 1)) (B₀ r (V (meshPt T n (j + 1)) s x - V r s x))
    let termD : ℕ → H := fun j ↦
      ∫ r in Ioc (max s (meshPt T n j)) (meshPt T n (j + 1)),
        U t (min t (meshPt T n (cellIdx T n r + 1))) (B₀ r (V r s x))
    have hcell_split : ∀ j ∈ Finset.Ico j₀ b,
        U t (meshPt T n (j + 1)) (D j (P (meshPt T n (j + 1)) s j₀ j x)) =
          termA j + termB j + termL j + termC j + termD j := by
      intro j hj; obtain ⟨hj0, hjb⟩ := Finset.mem_Ico.mp hj
      set τj := meshPt T n j; set τj1 := meshPt T n (j + 1); set aj := max s τj; set wj := V τj1 s x
      have hτj_mem := meshPt_mem_Icc hT.le n (j := j) (by omega)
      have hτj1_mem := meshPt_mem_Icc hT.le n (j := j + 1) (by omega)
      have hτj_le_aj : τj ≤ aj := le_max_right s τj
      have haj_le_τj1 : aj ≤ τj1 := max_le
        ((le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n (Nat.succ_le_succ hj0)))
        (meshPt_mono hT.le n (Nat.le_succ j))
      have hint_w : IntegrableOn (fun r ↦ B₀ r wj) (Ioc τj τj1) volume :=
        (hB₀_int wj).mono_set fun r hr ↦ ⟨hτj_mem.1.trans hr.1.le, hr.2.trans hτj1_mem.2⟩
      have hint_Uw : IntegrableOn (fun r ↦ U t τj1 (B₀ r wj)) (Ioc τj τj1) volume :=
        (U t τj1).integrable_comp hint_w
      have hint_Uy : IntegrableOn (fun r ↦ U t τj1 (B₀ r (V r s x))) (Ioc aj τj1) volume :=
        (U t τj1).integrable_comp
          (hy_int.mono_set fun r hr ↦ ⟨(le_max_left s τj).trans hr.1.le, hr.2.trans hτj1_mem.2⟩)
      have hD_step : U t τj1 (D j (P τj1 s j₀ j x)) =
          termA j + termB j + ∫ r in Ioc τj τj1, U t τj1 (B₀ r wj) := by
        rw [ContinuousLinearMap.integral_comp_comm _ hint_w]; simp only [termA, termB,
          map_sub]; abel
      have hsplit_L : ∫ r in Ioc τj τj1, U t τj1 (B₀ r wj) =
          termL j + ∫ r in Ioc aj τj1, U t τj1 (B₀ r wj) := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_Uw.mono_set (Ioc_subset_Ioc_right haj_le_τj1))
          (hint_Uw.mono_set (Ioc_subset_Ioc_left hτj_le_aj)),
          Ioc_union_Ioc_eq_Ioc hτj_le_aj haj_le_τj1]
      have hsplit_C : ∫ r in Ioc aj τj1, U t τj1 (B₀ r wj) =
          termC j + ∫ r in Ioc aj τj1, U t τj1 (B₀ r (V r s x)) := by
        have hsub : termC j =
            ∫ r in Ioc aj τj1, (U t τj1 (B₀ r wj) - U t τj1 (B₀ r (V r s x))) :=
          setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp only [τj1, wj, map_sub]
        rw [hsub, integral_sub (hint_Uw.mono_set (Ioc_subset_Ioc_left hτj_le_aj)) hint_Uy]; abel
      have hD_eq : ∫ r in Ioc aj τj1, U t τj1 (B₀ r (V r s x)) = termD j := by
        dsimp only [termD]
        rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [cellIdx_eq_of_mem_Ico hT n (by omega) (hτj_le_aj.trans hr.1.le) hr.2,
          min_eq_right ((meshPt_mono hT.le n hjb).trans htb_lo)]
      rw [hD_step, hsplit_L, hsplit_C, hD_eq]; abel
    have hsum_D := sum_Ico_integral_max_eq hT n hs0 hsT hlt
      (hUshift_int.mono_set (Ioc_subset_Ioc_right htb_lo))
    have hW_split : ∫ r in Ioc s t, W t r (B₀ r (V r s x)) =
        (∫ r in Ioc s (meshPt T n b), W t r (B₀ r (V r s x))) +
          ∫ r in Ioc (meshPt T n b) t, W t r (B₀ r (V r s x)) := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hW_int_st.mono_set (Ioc_subset_Ioc_right htb_lo))
        (hW_int_st.mono_set (Ioc_subset_Ioc_left hs_le_τb)), Ioc_union_Ioc_eq_Ioc hs_le_τb htb_lo]
    have htotal : P t s j₀ b x - V t s x = (U t s x - W t s x) +
        (∑ j ∈ Finset.Ico j₀ b, termL j - ∫ r in Ioc (meshPt T n b) t, W t r (B₀ r (V r s x))) +
        (∑ j ∈ Finset.Ico j₀ b, termB j) + (∑ j ∈ Finset.Ico j₀ b, termC j) +
        ((∫ r in Ioc s (meshPt T n b),
            U t (min t (meshPt T n (cellIdx T n r + 1))) (B₀ r (V r s x))) -
          ∫ r in Ioc s (meshPt T n b), W t r (B₀ r (V r s x))) +
        (∑ j ∈ Finset.Ico j₀ b, termA j) := by
      rw [hvol_x, hV_st, Finset.sum_congr rfl hcell_split, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_D, hW_split]
      abel
    have hbd_A : ‖∑ j ∈ Finset.Ico j₀ b, termA j‖ ≤
        (MW * (L * K₁) * h) * ∑ j ∈ Finset.Ico j₀ b,
          ‖P (meshPt T n (j + 1)) s j₀ j x - V (meshPt T n (j + 1)) s x‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      obtain ⟨_, hjb⟩ := Finset.mem_Ico.mp hj
      have hU_le := hU_bd n t (meshPt T n (j + 1)) (meshPt_mem_Icc hT.le n (by omega)).1
        ((meshPt_mono hT.le n hjb).trans htb_lo) htT
      have hD_le := norm_stepPerturbOp_le (hA₀ := hA₀) (hgen := hgen) (hdom := hdom)
        (hstable := hstable) (hlam := hlam) hT.le hL hbd₁ hLipΛ n (hjb.trans_le hbn)
      calc ‖termA j‖
          ≤ MW * ‖D j (P (meshPt T n (j + 1)) s j₀ j x - V (meshPt T n (j + 1)) s x)‖ :=
            ((U t _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hU_le (norm_nonneg _))
        _ ≤ MW * ((L * K₁ * h) * ‖P (meshPt T n (j + 1)) s j₀ j x - V (meshPt T n (j + 1)) s x‖) :=
            mul_le_mul_of_nonneg_left
              (((D j).le_opNorm _).trans (mul_le_mul_of_nonneg_right hD_le (norm_nonneg _))) hMW
        _ = MW * (L * K₁) * h * ‖P (meshPt T n (j + 1)) s j₀ j x - V (meshPt T n (j + 1)) s x‖ :=
            by ring
    have hbd_B : ‖∑ j ∈ Finset.Ico j₀ b, termB j‖ ≤
        MW * L ^ 2 * K₁ ^ 2 * T * MV * ‖x‖ * h := by
      have hterm : ∀ j ∈ Finset.Ico j₀ b,
          ‖termB j‖ ≤ MW * L ^ 2 * K₁ ^ 2 * h ^ 2 * MV * ‖x‖ := fun j hj ↦ by
        obtain ⟨hj0, hjb⟩ := Finset.mem_Ico.mp hj
        have hτ1 := meshPt_mem_Icc hT.le n (j := j + 1) (by omega)
        have hs1 :=
          (le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n (Nat.succ_le_succ hj0))
        have hw_le : ‖V (meshPt T n (j + 1)) s x‖ ≤ MV * ‖x‖ := ((V _ s).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hV_bd _ s hs0 hs1 hτ1.2) (norm_nonneg x))
        have hdiff := norm_stepPerturbOp_sub_integral_le (hA₀ := hA₀) (hA := hA) (hgen := hgen)
          (hdom := hdom) (hstable := hstable) (hlam := hlam) hT.le hL hB_bd hB_int hftc hLipInv
          n (hjb.trans_le hbn) (V (meshPt T n (j + 1)) s x)
        calc ‖termB j‖
            ≤ MW * (L ^ 2 * K₁ ^ 2 * h ^ 2 * ‖V (meshPt T n (j + 1)) s x‖) :=
              ((U t _).le_opNorm _).trans
                (mul_le_mul (hU_bd n t _ hτ1.1 ((meshPt_mono hT.le n hjb).trans htb_lo) htT) hdiff
                  (norm_nonneg _) hMW)
          _ ≤ MW * (L ^ 2 * K₁ ^ 2 * h ^ 2 * (MV * ‖x‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_le (by positivity)) hMW
          _ = MW * L ^ 2 * K₁ ^ 2 * h ^ 2 * MV * ‖x‖ := by ring
      have hcard : ((Finset.Ico j₀ b).card : ℝ) ≤ (n : ℝ) + 1 := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : b - j₀ ≤ n + 1)
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      calc ‖∑ j ∈ Finset.Ico j₀ b, termB j‖
          ≤ ∑ j ∈ Finset.Ico j₀ b, ‖termB j‖ := norm_sum_le _ _
        _ ≤ ((Finset.Ico j₀ b).card : ℝ) * (MW * L ^ 2 * K₁ ^ 2 * h ^ 2 * MV * ‖x‖) := by
            simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
        _ ≤ ((n : ℝ) + 1) * (MW * L ^ 2 * K₁ ^ 2 * h ^ 2 * MV * ‖x‖) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = MW * L ^ 2 * K₁ ^ 2 * T * MV * ‖x‖ * h := by dsimp only [h]; field_simp [hpos]
    have hbd_L : ‖∑ j ∈ Finset.Ico j₀ b, termL j‖ ≤ MW * (L * K₁) * MV * ‖x‖ * h := by
      have hsingle : ∑ j ∈ Finset.Ico j₀ b, termL j = termL j₀ :=
        Finset.sum_eq_single j₀ (fun j hj hne ↦ by
          obtain ⟨hj0, _⟩ := Finset.mem_Ico.mp hj
          have hs_le : s ≤ meshPt T n j :=
            (le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n (by omega))
          simp only [termL, max_eq_right hs_le, Ioc_self, Measure.restrict_empty,
            integral_zero_measure])
          (fun hnot ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩) hnot)
      rw [hsingle]; dsimp only [termL]
      have hτ0_le_s := meshPt_cellIdx_le hT n hs0
      have hτ1 := meshPt_mem_Icc hT.le n (j := j₀ + 1) (by omega)
      have hw0_le : ‖V (meshPt T n (j₀ + 1)) s x‖ ≤ MV * ‖x‖ := ((V _ s).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hV_bd _ s hs0 (le_meshPt_cellIdx_succ hT n hsT) hτ1.2)
          (norm_nonneg x))
      have hvolL : (volume (Ioc (meshPt T n j₀) s)).toReal = s - meshPt T n j₀ := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hτ0_le_s)]
      rw [max_eq_left hτ0_le_s]
      calc ‖∫ r in Ioc (meshPt T n j₀) s,
              U t (meshPt T n (j₀ + 1)) (B₀ r (V (meshPt T n (j₀ + 1)) s x))‖
          ≤ (MW * (L * K₁ * (MV * ‖x‖))) * (volume (Ioc (meshPt T n j₀) s)).toReal :=
            norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
              fun r hr ↦ ((U t _).le_opNorm _).trans <|
                mul_le_mul (hU_bd n t _ hτ1.1 ((meshPt_mono hT.le n hlt).trans htb_lo) htT)
                  (((B₀ r).le_opNorm _).trans (mul_le_mul
                    (hB₀_bd r ⟨(meshPt_mem_Icc hT.le n (by omega)).1.trans hr.1.le, hr.2.trans hsT⟩)
                    hw0_le (norm_nonneg _) hMB_nn)) (norm_nonneg _) hMW
        _ = MW * (L * K₁) * MV * ‖x‖ * (s - meshPt T n j₀) := by rw [hvolL]; ring
        _ ≤ MW * (L * K₁) * MV * ‖x‖ * h := mul_le_mul_of_nonneg_left
            (by have := meshPt_succ_sub T n j₀; have := le_meshPt_cellIdx_succ hT n hsT; linarith)
            (by positivity)
    have hbd_R : ‖∫ r in Ioc (meshPt T n b) t, W t r (B₀ r (V r s x))‖ ≤
        MW * (L * K₁) * MV * ‖x‖ * h := by
      have hvolR : (volume (Ioc (meshPt T n b) t)).toReal = t - meshPt T n b := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr htb_lo)]
      calc ‖∫ r in Ioc (meshPt T n b) t, W t r (B₀ r (V r s x))‖
          ≤ (MW * (L * K₁ * MV * ‖x‖)) * (volume (Ioc (meshPt T n b) t)).toReal :=
            norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
              fun r hr ↦ ((W t r).le_opNorm _).trans <|
                mul_le_mul (hW_bd t r (hs0.trans (hs_le_τb.trans hr.1.le)) hr.2 htT)
                  (hy_bd r ⟨hs_le_τb.trans hr.1.le, hr.2.trans htT⟩) (norm_nonneg _) hMW
        _ = MW * (L * K₁) * MV * ‖x‖ * (t - meshPt T n b) := by rw [hvolR]; ring
        _ ≤ MW * (L * K₁) * MV * ‖x‖ * h :=
            mul_le_mul_of_nonneg_left (by have := meshPt_succ_sub T n b; linarith) (by positivity)
    have hbd_C : ‖∑ j ∈ Finset.Ico j₀ b, termC j‖ ≤ MW * (L * K₁) * T * εC := by
      have hterm : ∀ j ∈ Finset.Ico j₀ b,
          ‖termC j‖ ≤ MW * (L * K₁) * εC * (meshPt T n (j + 1) - max s (meshPt T n j)) := by
        intro j hj; obtain ⟨hj0, hjb⟩ := Finset.mem_Ico.mp hj
        set τ1 := meshPt T n (j + 1); set aj := max s (meshPt T n j)
        have hτ1 := meshPt_mem_Icc hT.le n (j := j + 1) (by omega)
        have hs1 :=
          (le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n (Nat.succ_le_succ hj0))
        have haj_le : aj ≤ τ1 := max_le hs1 (meshPt_mono hT.le n (Nat.le_succ j))
        have hvolC : (volume (Ioc aj τ1)).toReal = τ1 - aj := by
          rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr haj_le)]
        calc ‖termC j‖
            ≤ (MW * (L * K₁ * εC)) * (volume (Ioc aj τ1)).toReal :=
              norm_setIntegral_le_of_norm_le_const
                (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
                fun r hr ↦ by
                  have hr_sT : r ∈ Icc s T := ⟨(le_max_left s _).trans hr.1.le, hr.2.trans hτ1.2⟩
                  have hdist : |τ1 - r| ≤ h := by
                    rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
                    have := meshPt_succ_sub T n j
                    linarith [(le_max_right s (meshPt T n j)).trans hr.1.le]
                  exact ((U t _).le_opNorm _).trans <|
                    mul_le_mul (hU_bd n t _ hτ1.1 ((meshPt_mono hT.le n hjb).trans htb_lo) htT)
                      (((B₀ r).le_opNorm _).trans (mul_le_mul (hB₀_bd r ⟨hs0.trans hr_sT.1,
                        hr_sT.2⟩)
                        (hV_unif τ1 ⟨hs1, hτ1.2⟩ r hr_sT hdist) (norm_nonneg _) hMB_nn))
                      (norm_nonneg _) hMW
          _ = MW * (L * K₁) * εC * (τ1 - aj) := by rw [hvolC]; ring
      calc ‖∑ j ∈ Finset.Ico j₀ b, termC j‖
          ≤ ∑ j ∈ Finset.Ico j₀ b,
              MW * (L * K₁) * εC * (meshPt T n (j + 1) - max s (meshPt T n j)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = MW * (L * K₁) * εC * (meshPt T n b - s) := by
            rw [← Finset.mul_sum, sum_Ico_sub_max_eq hT n hs0 hsT hlt]
        _ ≤ MW * (L * K₁) * εC * T :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = MW * (L * K₁) * T * εC := by ring
    have hbd_D :
        ‖(∫ r in Ioc s (meshPt T n b),
            U t (min t (meshPt T n (cellIdx T n r + 1))) (B₀ r (V r s x))) -
          ∫ r in Ioc s (meshPt T n b), W t r (B₀ r (V r s x))‖ ≤
        ∫ r in Ioc s t,
          ‖U t (min t (meshPt T n (cellIdx T n r + 1))) (B₀ r (V r s x)) -
            W t r (B₀ r (V r s x))‖ := by
      have hsub_b : Ioc s (meshPt T n b) ⊆ Ioc s t := Ioc_subset_Ioc_right htb_lo
      rw [← integral_sub (hUshift_int.mono_set hsub_b) (hW_int_st.mono_set hsub_b)]
      exact (norm_integral_le_integral_norm _).trans <|
        setIntegral_mono_set ((hUshift_int.sub hW_int_st).norm)
          (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub_b)
    have hbd_LR :
        ‖∑ j ∈ Finset.Ico j₀ b, termL j - ∫ r in Ioc (meshPt T n b) t, W t r (B₀ r (V r s x))‖ ≤
          2 * MW * (L * K₁) * MV * ‖x‖ * h := by
      have := norm_sub_le (∑ j ∈ Finset.Ico j₀ b, termL j)
        (∫ r in Ioc (meshPt T n b) t, W t r (B₀ r (V r s x)))
      linarith
    rw [htotal]
    exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_add_le_of_le le_rfl hbd_LR) hbd_B) hbd_C) hbd_D) hbd_A

private lemma tendsto_stepConj_volterra (hT : 0 < T) (hK₁ : 0 ≤ K₁) (hL : 0 ≤ L)
    {B : ℝ → GraphSpace (A 0) →L[ℝ] H}
    (hB_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ L)
    (hB_int : ∀ z : GraphSpace (A 0), IntegrableOn (fun t ↦ B t z) (Icc (0 : ℝ) T) volume)
    (hftc : ∀ (z : GraphSpace (A 0)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), s ≤ t →
      operatorOnGraphL hA₀ (hA t ht) (hdom t ht) z -
        operatorOnGraphL hA₀ (hA s hs) (hdom s hs) z = ∫ r in Ioc s t, B r z)
    (hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap‖ ≤ K₁)
    (hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).toContinuousLinearMap‖ ≤ L * |t - s|)
    (hLipInv : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).symm.toContinuousLinearMap‖ ≤
        K₁ ^ 2 * L * |t - s|)
    {W V : ℝ → ℝ → H →L[ℝ] H}
    (hW_norm : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ C * Real.exp (m * (t - s)))
    (hW_cont : ∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    (hW_conv : ∀ x : H, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t s : ℝ,
      0 ≤ s → s ≤ t → t ≤ T → ‖stepEvolution hT.le S n t s x - W t s x‖ ≤ ε)
    (hV_norm : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖V t s‖ ≤ C * Real.exp (|m| * T) *
        Real.exp (C * Real.exp (|m| * T) * (L * K₁) * (t - s)))
    (hV_cont : ∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2 x) (evolutionSimplex T))
    (hV_eq : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ x : H,
      IntegrableOn (fun r ↦ W t r (intertwiningPerturb T B
        (fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
          (IsKatoStableFamily.hasGrowthBound hstable hu) hlam) r (V r s x))) (Ioc s t) volume ∧
      V t s x = W t s x + ∫ r in Ioc s t, W t r (intertwiningPerturb T B
        (fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
          (IsKatoStableFamily.hasGrowthBound hstable hu) hlam) r (V r s x)))
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (x : H) :
    Tendsto (fun n ↦ stepConj hA₀ hgen hdom hstable hlam hT.le n t s
      (cellIdx T n s) (cellIdx T n t) x) atTop (𝓝 (V t s x)) := by
  have hsT : s ≤ T := hst.trans htT
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  set MW : ℝ := C * Real.exp (|m| * T); set MB : ℝ := L * K₁
  set MV : ℝ := MW * Real.exp (MW * MB * T)
  have hMW : 0 ≤ MW := by positivity
  have hMB : 0 ≤ MB := mul_nonneg hL hK₁
  have hMV : 0 ≤ MV := by positivity
  have hU_bd : ∀ n u v, 0 ≤ v → v ≤ u → u ≤ T → ‖stepEvolution hT.le S n u v‖ ≤ MW :=
    fun n _ _ hv hvu hu ↦ norm_stepEvolution_le_uniform hT.le hstable n hv hvu hu
  have hW_bd : ∀ u v, 0 ≤ v → v ≤ u → u ≤ T → ‖W u v‖ ≤ MW :=
    fun u v hv hvu hu ↦ (hW_norm u v hv hvu hu).trans (norm_exp_le_uniform hC hv hvu hu)
  have hV_bd : ∀ u v, 0 ≤ v → v ≤ u → u ≤ T → ‖V u v‖ ≤ MV := fun u v hv hvu hu ↦
    (hV_norm u v hv hvu hu).trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hMW
  set Λ : ∀ u ∈ Icc (0 : ℝ) T, GraphSpace (A 0) ≃L[ℝ] H :=
    fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
        (IsKatoStableFamily.hasGrowthBound hstable hu) hlam
  set B₀ := intertwiningPerturb T B Λ
  have hV_cont_s : ContinuousOn (fun r ↦ V r s x) (Icc s T) :=
    (hV_cont x).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hr ↦ ⟨hs0, hr.1, hr.2⟩
  have hy_int : IntegrableOn (fun r ↦ B₀ r (V r s x)) (Icc s T) volume :=
    integrableOn_clm_apply_continuousOn hsT hMB
      (fun _ hr ↦ norm_intertwiningPerturb_le hL hB_bd hbd₁ ⟨hs0.trans hr.1, hr.2⟩)
      (fun v ↦ (integrableOn_intertwiningPerturb_apply hT.le hL hB_bd hB_int
        (continuousOn_symm_apply_of_lipschitz (by positivity) hLipInv) v).mono_set
        (Icc_subset_Icc_left hs0)) hV_cont_s
  rw [Metric.tendsto_atTop]; intro ε hε
  set KG : ℝ := 1 + MW * MB * T * Real.exp (MW * MB * T)
  have hKG_pos : 0 < KG := by positivity
  set δ : ℝ := ε / (2 * KG); have hδ_pos : 0 < δ := by positivity
  obtain ⟨N1, hN1⟩ := hW_conv x (δ / 5) (by positivity)
  set K_h : ℝ := (2 * MW * MB * MV + MW * L ^ 2 * K₁ ^ 2 * T * MV) * ‖x‖ * T
  obtain ⟨N2, hN2⟩ := exists_nat_gt (5 * K_h / δ)
  set εC : ℝ := δ / (5 * (MW * MB * T + 1)); have hεC_pos : 0 < εC := by positivity
  obtain ⟨η, hη_pos, hη⟩ := (Metric.uniformContinuousOn_iff.mp <|
    isCompact_Icc.uniformContinuousOn_of_continuous hV_cont_s) εC hεC_pos
  obtain ⟨N3, hN3⟩ := exists_nat_gt (T / η)
  obtain ⟨N4, hN4⟩ := tendsto_integral_norm_op_sub_uniform hT hMW hU_bd hW_bd hW_cont hW_conv
    (ρ := fun n r ↦ meshPt T n (cellIdx T n r + 1))
    (fun n r _ _ ↦ (meshPt_mem_Icc hT.le n (Nat.succ_le_succ (cellIdx_le T n r))).1)
    (fun n r hr0 hrT ↦ abs_meshPt_cellIdx_succ_sub_le hT n ⟨hr0, hrT⟩)
    ⟨hs0, hsT⟩ hy_int
    (fun n _ hu ↦ aestronglyMeasurable_stepEvolution_shifted hT n hu.2 hy_int) (δ / 5)
      (by positivity)
  refine ⟨max (max N1 N2) (max N3 N4), fun n hn ↦ ?_⟩
  have hn1 : N1 ≤ n := (le_max_left N1 N2).trans ((le_max_left _ _).trans hn)
  have hn2 : N2 ≤ n := (le_max_right N1 N2).trans ((le_max_left _ _).trans hn)
  have hn3 : N3 ≤ n := (le_max_left N3 N4).trans ((le_max_right _ _).trans hn)
  have hn4 : N4 ≤ n := (le_max_right N3 N4).trans ((le_max_right _ _).trans hn)
  set h := T / ((n : ℝ) + 1)
  have hh_lt_η : h < η := (div_lt_iff₀ (by positivity)).mpr <| by
    have hlt : T / η < (n : ℝ) + 1 := by
      linarith [hN3, (Nat.cast_le.mpr hn3 : (N3 : ℝ) ≤ (n : ℝ))]
    linarith [(div_lt_iff₀ hη_pos).mp hlt]
  have hV_unif : ∀ r₁ ∈ Icc s T, ∀ r₂ ∈ Icc s T, |r₁ - r₂| ≤ h → ‖V r₁ s x - V r₂ s x‖ ≤ εC := by
    intro r₁ hr₁ r₂ hr₂ hdist
    have hlt := hη r₁ hr₁ r₂ hr₂ (by rw [Real.dist_eq]; exact hdist.trans_lt hh_lt_η)
    rw [dist_eq_norm] at hlt; exact hlt.le
  have hKh_le : K_h / ((n : ℝ) + 1) ≤ δ / 5 := by
    have hlt : 5 * K_h / δ < (n : ℝ) + 1 := by
      linarith [hN2, (Nat.cast_le.mpr hn2 : (N2 : ℝ) ≤ (n : ℝ))]
    have := (div_lt_iff₀ hδ_pos).mp hlt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hC_le : MW * MB * T * εC ≤ δ / 5 := by
    have hpos : 0 < MW * MB * T + 1 := by positivity
    calc MW * MB * T * εC ≤ (MW * MB * T + 1) * εC :=
          mul_le_mul_of_nonneg_right (by linarith) hεC_pos.le
      _ = δ / 5 := by dsimp only [εC]; field_simp [hpos.ne']
  have hbase_le : ∀ (u : ℝ) (hu : u ∈ Icc s T) {b : ℕ} (hb0 : cellIdx T n s ≤ b) (hbn : b ≤ n)
      (hlo : meshPt T n b ≤ u) (hhi : u ≤ meshPt T n (b + 1)),
      stepConj hA₀ hgen hdom hstable hlam hT.le n u s (cellIdx T n s) b =
        stepEvolution hT.le S n u s +
          ∑ j ∈ Finset.Ico (cellIdx T n s) b,
            (stepEvolution hT.le S n u (meshPt T n (j + 1))).comp
              ((stepPerturbOp hA₀ hgen hdom hstable hlam hT.le n j).comp
                (stepConj hA₀ hgen hdom hstable hlam hT.le n
                  (meshPt T n (j + 1)) s (cellIdx T n s) j)) →
      ‖stepConj hA₀ hgen hdom hstable hlam hT.le n u s (cellIdx T n s) b x - V u s x‖ ≤
        δ + (MW * MB * h) * ∑ j ∈ Finset.Ico (cellIdx T n s) b,
          ‖stepConj hA₀ hgen hdom hstable hlam hT.le n
            (meshPt T n (j + 1)) s (cellIdx T n s) j x - V (meshPt T n (j + 1)) s x‖ := by
    intro u hu b hb0 hbn hlo hhi hvol
    have hcell := stepConj_volterra_cell_bound (hA₀ := hA₀) (hA := hA) (hgen := hgen)
      (hdom := hdom) (hstable := hstable) (hlam := hlam) hT hK₁ hL hMW hMV hB_bd hB_int hftc hbd₁
      hLipΛ hLipInv hU_bd hW_bd hV_bd hV_eq hs0 hsT x hy_int n hεC_pos.le hV_unif hu.1 hu.2 hb0 hbn
      hlo hhi hvol
    dsimp only at hcell
    have h1 := hN1 n hn1 u s hs0 hu.1 hu.2
    have h4 := hN4 n hn4 u hu
    have h23 : 2 * MW * MB * MV * ‖x‖ * h + MW * L ^ 2 * K₁ ^ 2 * T * MV * ‖x‖ * h =
        K_h / ((n : ℝ) + 1) := by dsimp only [K_h, h, MB]; ring
    linarith
  set j₀ := cellIdx T n s
  let a : ℕ → ℝ := fun k ↦
    ‖stepConj hA₀ hgen hdom hstable hlam hT.le n
      (meshPt T n (j₀ + k + 1)) s j₀ (j₀ + k) x - V (meshPt T n (j₀ + k + 1)) s x‖
  have hrec : ∀ k < n + 1 - j₀, a k ≤ δ + (MW * MB * h) * ∑ i ∈ Finset.range k, a i := by
    intro k hk; have hjk_le : j₀ + k ≤ n := by omega
    have hu_mem : meshPt T n (j₀ + k + 1) ∈ Icc s T :=
      ⟨(le_meshPt_cellIdx_succ hT n hsT).trans (meshPt_mono hT.le n (by omega)),
       (meshPt_mono hT.le n (by omega)).trans_eq (meshPt_last T n)⟩
    have hstep := hbase_le _ hu_mem (Nat.le_add_right j₀ k) hjk_le
      (meshPt_mono hT.le n (Nat.le_succ _)) le_rfl
      (stepConj_discrete_volterra_at_mesh (hA₀ := hA₀) (hgen := hgen) (hdom := hdom)
        (hstable := hstable) (hlam := hlam) hT n hs0 hsT (Nat.le_add_right j₀ k) hjk_le)
    simpa only [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left] using hstep
  have hgron := discrete_gronwall_exp hδ_pos.le (by positivity) hrec
  have hfinal := hbase_le t ⟨hst, htT⟩ (cellIdx_mono hT n hst) (cellIdx_le T n t)
    (meshPt_cellIdx_le hT n (hs0.trans hst)) (le_meshPt_cellIdx_succ hT n htT)
    (stepConj_discrete_volterra hA₀ hgen hdom hstable hlam hT n hs0 hst htT)
  have hj1_le : cellIdx T n t ≤ n := cellIdx_le T n t
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsum_bd : ∑ j ∈ Finset.Ico j₀ (cellIdx T n t),
      ‖stepConj hA₀ hgen hdom hstable hlam hT.le n
        (meshPt T n (j + 1)) s j₀ j x - V (meshPt T n (j + 1)) s x‖ ≤
      ((n : ℝ) + 1) * (δ * Real.exp (MW * MB * T)) := by
    have heach : ∀ j ∈ Finset.Ico j₀ (cellIdx T n t),
        ‖stepConj hA₀ hgen hdom hstable hlam hT.le n
          (meshPt T n (j + 1)) s j₀ j x - V (meshPt T n (j + 1)) s x‖ ≤
          δ * Real.exp (MW * MB * T) := by
      intro j hj; obtain ⟨hj0, hjt⟩ := Finset.mem_Ico.mp hj
      have hka_le : ((j - j₀ : ℕ) : ℝ) * (MW * MB * h) ≤ MW * MB * T := by
        have hcast : ((j - j₀ : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast (by omega : j - j₀ ≤ n + 1)
        calc ((j - j₀ : ℕ) : ℝ) * (MW * MB * h)
            ≤ ((n : ℝ) + 1) * (MW * MB * h) := mul_le_mul_of_nonneg_right hcast (by positivity)
          _ = MW * MB * T := by dsimp only [h]; field_simp [hpos]
      simpa only [a, Nat.add_sub_of_le hj0] using (hgron (j - j₀) (by omega)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hka_le) hδ_pos.le)
    have hcard : ((Finset.Ico j₀ (cellIdx T n t)).card : ℝ) ≤ (n : ℝ) + 1 := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : cellIdx T n t - j₀ ≤ n + 1)
    calc ∑ j ∈ Finset.Ico j₀ (cellIdx T n t),
            ‖stepConj hA₀ hgen hdom hstable hlam hT.le n
              (meshPt T n (j + 1)) s j₀ j x - V (meshPt T n (j + 1)) s x‖
        ≤ ((Finset.Ico j₀ (cellIdx T n t)).card : ℝ) * (δ * Real.exp (MW * MB * T)) := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum heach
      _ ≤ ((n : ℝ) + 1) * (δ * Real.exp (MW * MB * T)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hmul : (MW * MB * h) * (((n : ℝ) + 1) * (δ * Real.exp (MW * MB * T))) =
      MW * MB * T * Real.exp (MW * MB * T) * δ := by dsimp only [h]; field_simp [hpos]
  rw [dist_eq_norm]
  calc ‖stepConj hA₀ hgen hdom hstable hlam hT.le n t s j₀ (cellIdx T n t) x - V t s x‖
      ≤ δ + (MW * MB * h) * (((n : ℝ) + 1) * (δ * Real.exp (MW * MB * T))) :=
        hfinal.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum_bd (by positivity)) _)
    _ = δ * KG := by rw [hmul]; dsimp only [KG]; ring
    _ = ε / 2 := by dsimp only [δ]; field_simp [hKG_pos.ne']
    _ < ε := half_lt_self hε

private lemma intertwining_of_volterra (hT : 0 < T) (hK₁ : 0 ≤ K₁) (hL : 0 ≤ L)
    (hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap‖ ≤ K₁)
    (hLipInv : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).symm.toContinuousLinearMap‖ ≤
        K₁ ^ 2 * L * |t - s|)
    {W V : ℝ → ℝ → H →L[ℝ] H}
    (hW_conv : ∀ x : H, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t s : ℝ,
      0 ≤ s → s ≤ t → t ≤ T → ‖stepEvolution hT.le S n t s x - W t s x‖ ≤ ε)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (x : H)
    (hconj_lim : Tendsto (fun n ↦ stepConj hA₀ hgen hdom hstable hlam hT.le n t s
      (cellIdx T n s) (cellIdx T n t) x) atTop (𝓝 (V t s x))) :
    let Λ : ∀ u ∈ Icc (0 : ℝ) T, GraphSpace (A 0) ≃L[ℝ] H :=
      fun u hu ↦ graphResolventEquiv hA₀ (hgen u hu) (hdom u hu)
          (IsKatoStableFamily.hasGrowthBound hstable hu) hlam
    W t s (graphInclL (A 0) ((Λ s ⟨hs0, hst.trans htT⟩).symm x)) =
      graphInclL (A 0) ((Λ t ⟨hs0.trans hst, htT⟩).symm (V t s x)) := by
  intro Λ
  have hs : s ∈ Icc (0 : ℝ) T := ⟨hs0, hst.trans htT⟩
  have ht : t ∈ Icc (0 : ℝ) T := ⟨hs0.trans hst, htT⟩
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  set MW : ℝ := C * Real.exp (|m| * T); have hMW : 0 ≤ MW := by positivity
  let lhsSeq : ℕ → H := fun n ↦ stepEvolution hT.le S n t s
    (graphInclL (A 0) ((Λ (meshPt T n (cellIdx T n s))
      (meshPt_mem_Icc hT.le n (Nat.le_succ_of_le (cellIdx_le T n s)))).symm x))
  let rhsSeq : ℕ → H := fun n ↦ graphInclL (A 0) ((Λ (meshPt T n (cellIdx T n t))
    (meshPt_mem_Icc hT.le n (Nat.le_succ_of_le (cellIdx_le T n t)))).symm
    (stepConj hA₀ hgen hdom hstable hlam hT.le n t s (cellIdx T n s) (cellIdx T n t) x))
  have heq : lhsSeq = rhsSeq := funext fun n ↦
    stepEvolution_graphInclL_symm_eq hA₀ hgen hdom hstable hlam hT n hs0 hst htT x
  have hlhs_lim : Tendsto lhsSeq atTop (𝓝 (W t s (graphInclL (A 0) ((Λ s hs).symm x)))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N1, hN1⟩ := hW_conv (graphInclL (A 0) ((Λ s hs).symm x)) (ε / 2) (half_pos hε)
    set K := MW * K₁ ^ 2 * L * T * ‖x‖; obtain ⟨N2, hN2⟩ := exists_nat_gt (2 * K / ε)
    refine ⟨max N1 N2, fun n hn ↦ ?_⟩
    set hτ0 := meshPt_mem_Icc hT.le n (j := cellIdx T n s) (Nat.le_succ_of_le (cellIdx_le T n s))
    have hsplit : lhsSeq n - W t s (graphInclL (A 0) ((Λ s hs).symm x)) =
        stepEvolution hT.le S n t s (graphInclL (A 0) ((Λ _ hτ0).symm x - (Λ s hs).symm x)) +
        (stepEvolution hT.le S n t s (graphInclL (A 0) ((Λ s hs).symm x)) -
          W t s (graphInclL (A 0) ((Λ s hs).symm x))) := by simp only [lhsSeq, map_sub]; abel
    have hterm2 := hN1 n ((le_max_left N1 N2).trans hn) t s hs0 hst htT
    have hterm1 : ‖stepEvolution hT.le S n t s
        (graphInclL (A 0) ((Λ _ hτ0).symm x - (Λ s hs).symm x))‖ < ε / 2 := by
      have h1 : ‖(Λ _ hτ0).symm x - (Λ s hs).symm x‖ ≤ K₁ ^ 2 * L * (T / ((n : ℝ) + 1)) * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm
          ((Λ _ hτ0).symm.toContinuousLinearMap - (Λ s hs).symm.toContinuousLinearMap) x).trans <|
          mul_le_mul_of_nonneg_right ((hLipInv s hs _ hτ0).trans <| mul_le_mul_of_nonneg_left
            (by rw [abs_sub_comm]; exact abs_sub_meshPt_cellIdx_le hT n hs) (by positivity))
            (norm_nonneg x)
      have h2 : 2 * K / ε < (n : ℝ) + 1 := by
        linarith [hN2, (Nat.cast_le.mpr ((le_max_right N1 N2).trans hn) : (N2 : ℝ) ≤ (n : ℝ))]
      have h3 : K / ((n : ℝ) + 1) < ε / 2 := by
        have := (div_lt_iff₀ hε).mp h2; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      calc ‖stepEvolution hT.le S n t s (graphInclL (A 0) ((Λ _ hτ0).symm x - (Λ s hs).symm x))‖
          ≤ MW * ‖graphInclL (A 0) ((Λ _ hτ0).symm x - (Λ s hs).symm x)‖ :=
            ((stepEvolution hT.le S n t s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              (norm_stepEvolution_le_uniform hT.le hstable n hs0 hst htT) (norm_nonneg _))
        _ ≤ MW * ‖(Λ _ hτ0).symm x - (Λ s hs).symm x‖ :=
            mul_le_mul_of_nonneg_left (norm_graphInclL_le (A 0) _) hMW
        _ ≤ MW * (K₁ ^ 2 * L * (T / ((n : ℝ) + 1)) * ‖x‖) := mul_le_mul_of_nonneg_left h1 hMW
        _ = K / ((n : ℝ) + 1) := by dsimp only [K]; ring
        _ < ε / 2 := h3
    rw [dist_eq_norm, hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)
  have hrhs_lim : Tendsto rhsSeq atTop (𝓝 (graphInclL (A 0) ((Λ t ht).symm (V t s x)))) := by
    refine ((graphInclL (A 0)).continuous.tendsto _).comp ?_
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hconj_lim (ε / (2 * (K₁ + 1))) (by positivity)
    set K := K₁ ^ 2 * L * T * ‖V t s x‖; obtain ⟨N2, hN2⟩ := exists_nat_gt (2 * K / ε)
    refine ⟨max N1 N2, fun n hn ↦ ?_⟩
    set hτ1 := meshPt_mem_Icc hT.le n (j := cellIdx T n t) (Nat.le_succ_of_le (cellIdx_le T n t))
    set yn := stepConj hA₀ hgen hdom hstable hlam hT.le n t s (cellIdx T n s) (cellIdx T n t) x
    have hsplit : (Λ _ hτ1).symm yn - (Λ t ht).symm (V t s x) =
        (Λ _ hτ1).symm (yn - V t s x) + ((Λ _ hτ1).symm (V t s x) - (Λ t ht).symm (V t s x)) := by
      simp only [map_sub]; abel
    have hterm1 : ‖(Λ _ hτ1).symm (yn - V t s x)‖ < ε / 2 := by
      have h1 := hN1 n ((le_max_left N1 N2).trans hn); rw [dist_eq_norm] at h1
      have hK1_pos : 0 < K₁ + 1 := by linarith
      calc ‖(Λ _ hτ1).symm (yn - V t s x)‖
          ≤ (K₁ + 1) * ‖yn - V t s x‖ :=
            ((Λ _ hτ1).symm.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right ((hbd₁ _ hτ1).trans (by linarith)) (norm_nonneg _))
        _ < (K₁ + 1) * (ε / (2 * (K₁ + 1))) := mul_lt_mul_of_pos_left h1 hK1_pos
        _ = ε / 2 := by field_simp [hK1_pos.ne']
    have hterm2 : ‖(Λ _ hτ1).symm (V t s x) - (Λ t ht).symm (V t s x)‖ < ε / 2 := by
      have h2 : 2 * K / ε < (n : ℝ) + 1 := by
        linarith [hN2, (Nat.cast_le.mpr ((le_max_right N1 N2).trans hn) : (N2 : ℝ) ≤ (n : ℝ))]
      have h3 : K / ((n : ℝ) + 1) < ε / 2 := by
        have := (div_lt_iff₀ hε).mp h2; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      calc ‖(Λ _ hτ1).symm (V t s x) - (Λ t ht).symm (V t s x)‖
          ≤ K₁ ^ 2 * L * (T / ((n : ℝ) + 1)) * ‖V t s x‖ :=
            (ContinuousLinearMap.le_opNorm
              ((Λ _ hτ1).symm.toContinuousLinearMap - (Λ t ht).symm.toContinuousLinearMap)
              (V t s x)).trans <| mul_le_mul_of_nonneg_right
                ((hLipInv t ht _ hτ1).trans <| mul_le_mul_of_nonneg_left
                  (by rw [abs_sub_comm]; exact abs_sub_meshPt_cellIdx_le hT n ht) (by positivity))
                (norm_nonneg _)
        _ = K / ((n : ℝ) + 1) := by dsimp only [K]; ring
        _ < ε / 2 := h3
    rw [dist_eq_norm, hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)
  rw [heq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

end VolterraComparison

/-! ### 3. Graph-Space Continuity and Forward Differentiability -/

omit [CompleteSpace H] in
private lemma continuousOn_graphOp {T K₁ L MV : ℝ} (hK₁ : 0 ≤ K₁) (hL : 0 ≤ L) (hMV : 0 ≤ MV)
    {A₀ : H →ₗ.[ℝ] H} {Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace A₀ ≃L[ℝ] H}
    (hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T), ‖(Λ t ht).symm.toContinuousLinearMap‖ ≤ K₁)
    (hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(Λ t ht).toContinuousLinearMap - (Λ s hs).toContinuousLinearMap‖ ≤ L * |t - s|)
    (hLipInv : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(Λ t ht).symm.toContinuousLinearMap - (Λ s hs).symm.toContinuousLinearMap‖ ≤
        K₁ ^ 2 * L * |t - s|)
    {V : ℝ → ℝ → H →L[ℝ] H}
    (hV_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖V t s‖ ≤ MV)
    (hV_cont : ∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2 x) (evolutionSimplex T))
    (z : GraphSpace A₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      (if ht : p.1 ∈ Icc (0 : ℝ) T then
        if hs : p.2 ∈ Icc (0 : ℝ) T then
          (Λ p.1 ht).symm.toContinuousLinearMap.comp
            ((V p.1 p.2).comp (Λ p.2 hs).toContinuousLinearMap)
        else 0
      else 0) z) (evolutionSimplex T) := by
  intro p₀ hp₀
  have hs₀ : p₀.2 ∈ Icc (0 : ℝ) T := ⟨hp₀.1, hp₀.2.1.trans hp₀.2.2⟩
  have ht₀ : p₀.1 ∈ Icc (0 : ℝ) T := ⟨hp₀.1.trans hp₀.2.1, hp₀.2.2⟩
  set x₀ : H := Λ p₀.2 hs₀ z; set v₀ : H := V p₀.1 p₀.2 x₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δV, hδV_pos, hδV⟩ := (Metric.continuousWithinAt_iff.mp (hV_cont x₀ p₀ hp₀))
    (ε / (3 * (K₁ + 1))) (by positivity)
  set c₁ : ℝ := K₁ * MV * L * ‖z‖ + 1; set c₂ : ℝ := K₁ ^ 2 * L * ‖v₀‖ + 1
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨min δV (min (ε / (3 * c₁)) (ε / (3 * c₂))), by positivity, fun p hp hdist ↦ ?_⟩
  have hs : p.2 ∈ Icc (0 : ℝ) T := ⟨hp.1, hp.2.1.trans hp.2.2⟩
  have ht : p.1 ∈ Icc (0 : ℝ) T := ⟨hp.1.trans hp.2.1, hp.2.2⟩
  have hd_t : |p.1 - p₀.1| < ε / (3 * c₂) :=
    (le_max_left (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hd_s : |p.2 - p₀.2| < ε / (3 * c₁) :=
    (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_V : ‖V p.1 p.2 x₀ - v₀‖ < ε / (3 * (K₁ + 1)) := by
    have := hδV hp (hdist.trans_le (min_le_left _ _)); rwa [dist_eq_norm] at this
  rw [dist_eq_norm]
  simp only [ht, hs, ht₀, hs₀, ↓reduceDIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have hsplit : (Λ p.1 ht).symm (V p.1 p.2 (Λ p.2 hs z)) - (Λ p₀.1 ht₀).symm v₀ =
      (Λ p.1 ht).symm (V p.1 p.2 (Λ p.2 hs z - x₀)) +
      (Λ p.1 ht).symm (V p.1 p.2 x₀ - v₀) +
      ((Λ p.1 ht).symm v₀ - (Λ p₀.1 ht₀).symm v₀) := by simp only [map_sub]; abel
  have h1 : ‖(Λ p.1 ht).symm (V p.1 p.2 (Λ p.2 hs z - x₀))‖ < ε / 3 := by
    have hΛdiff : ‖Λ p.2 hs z - x₀‖ ≤ L * |p.2 - p₀.2| * ‖z‖ :=
      (ContinuousLinearMap.le_opNorm
        ((Λ p.2 hs).toContinuousLinearMap - (Λ p₀.2 hs₀).toContinuousLinearMap) z).trans
        (mul_le_mul_of_nonneg_right (hLipΛ p₀.2 hs₀ p.2 hs) (norm_nonneg z))
    calc ‖(Λ p.1 ht).symm (V p.1 p.2 (Λ p.2 hs z - x₀))‖
        ≤ K₁ * (MV * (L * |p.2 - p₀.2| * ‖z‖)) :=
          ((Λ p.1 ht).symm.toContinuousLinearMap.le_opNorm _).trans <|
            mul_le_mul (hbd₁ p.1 ht) (((V p.1 p.2).le_opNorm _).trans <|
              mul_le_mul (hV_bd p.1 p.2 hp.1 hp.2.1 hp.2.2) hΛdiff (norm_nonneg _) hMV)
              (norm_nonneg _) hK₁
      _ ≤ c₁ * |p.2 - p₀.2| := by
          rw [show K₁ * (MV * (L * |p.2 - p₀.2| * ‖z‖)) = (K₁ * MV * L * ‖z‖) * |p.2 - p₀.2| by
            ring]
          exact mul_le_mul_of_nonneg_right (by dsimp only [c₁]; linarith) (abs_nonneg _)
      _ < c₁ * (ε / (3 * c₁)) := mul_lt_mul_of_pos_left hd_s hc₁
      _ = ε / 3 := by field_simp [hc₁.ne']
  have h2 : ‖(Λ p.1 ht).symm (V p.1 p.2 x₀ - v₀)‖ < ε / 3 := by
    have hK1_pos : 0 < K₁ + 1 := by linarith
    calc ‖(Λ p.1 ht).symm (V p.1 p.2 x₀ - v₀)‖
        ≤ (K₁ + 1) * ‖V p.1 p.2 x₀ - v₀‖ :=
          ((Λ p.1 ht).symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((hbd₁ p.1 ht).trans (by linarith)) (norm_nonneg _))
      _ < (K₁ + 1) * (ε / (3 * (K₁ + 1))) := mul_lt_mul_of_pos_left hd_V hK1_pos
      _ = ε / 3 := by field_simp [hK1_pos.ne']
  have h3 : ‖(Λ p.1 ht).symm v₀ - (Λ p₀.1 ht₀).symm v₀‖ < ε / 3 := by
    calc ‖(Λ p.1 ht).symm v₀ - (Λ p₀.1 ht₀).symm v₀‖
        ≤ K₁ ^ 2 * L * |p.1 - p₀.1| * ‖v₀‖ :=
          (ContinuousLinearMap.le_opNorm
            ((Λ p.1 ht).symm.toContinuousLinearMap - (Λ p₀.1 ht₀).symm.toContinuousLinearMap)
            v₀).trans (mul_le_mul_of_nonneg_right (hLipInv p₀.1 ht₀ p.1 ht) (norm_nonneg v₀))
      _ ≤ c₂ * |p.1 - p₀.1| := by
          rw [show K₁ ^ 2 * L * |p.1 - p₀.1| * ‖v₀‖ = (K₁ ^ 2 * L * ‖v₀‖) * |p.1 - p₀.1| by ring]
          exact mul_le_mul_of_nonneg_right (by dsimp only [c₂]; linarith) (abs_nonneg _)
      _ < c₂ * (ε / (3 * c₂)) := mul_lt_mul_of_pos_left hd_t hc₂
      _ = ε / 3 := by field_simp [hc₂.ne']
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

private lemma integrableOn_W_op_apply {T L MW : ℝ} (hL : 0 ≤ L) (hMW : 0 ≤ MW)
    {A : ℝ → H →ₗ.[ℝ] H} (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hLipA : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖operatorOnGraphL hA₀ (hA t ht) (hdom t ht) -
        operatorOnGraphL hA₀ (hA s hs) (hdom s hs)‖ ≤ L * |t - s|)
    {W : ℝ → ℝ → H →L[ℝ] H}
    (hW_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ MW)
    (hW_cont : ∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    {a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ T) (z : GraphSpace (A 0)) :
    IntegrableOn (fun τ ↦
      if hτ : τ ∈ Icc (0 : ℝ) T then W b τ (operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) z)
      else 0) (Ioc a b) volume := by
  have hcont : ContinuousOn (fun τ ↦
      if hτ : τ ∈ Icc (0 : ℝ) T then W b τ (operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) z)
      else 0) (Icc a b) := by
    intro τ₀ hτ₀
    have hτ₀T : τ₀ ∈ Icc (0 : ℝ) T := ⟨ha0.trans hτ₀.1, hτ₀.2.trans hbT⟩
    set v₀ := operatorOnGraphL hA₀ (hA τ₀ hτ₀T) (hdom τ₀ hτ₀T) z
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hWv : ContinuousOn (fun τ ↦ W b τ v₀) (Icc a b) :=
      (hW_cont v₀).comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hτ ↦ ⟨ha0.trans hτ.1, hτ.2, hbT⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.continuousWithinAt_iff.mp (hWv τ₀ hτ₀)) (ε / 2)
      (half_pos hε)
    set c := MW * L * ‖z‖ + 1; have hc : 0 < c := by positivity
    refine ⟨min δ₁ (ε / (2 * c)), by positivity, fun τ hτ hdist ↦ ?_⟩
    have hτT : τ ∈ Icc (0 : ℝ) T := ⟨ha0.trans hτ.1, hτ.2.trans hbT⟩
    rw [dist_eq_norm]; simp only [hτT, hτ₀T, ↓reduceDIte]
    have hsplit : W b τ (operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) z) - W b τ₀ v₀ =
        W b τ (operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) z - v₀) + (W b τ v₀ - W b τ₀ v₀) := by
      simp only [map_sub]; abel
    have h1 : ‖W b τ (operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) z - v₀)‖ < ε / 2 := by
      have hAdiff : ‖operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) z - v₀‖ ≤ L * |τ - τ₀| * ‖z‖ :=
        (ContinuousLinearMap.le_opNorm
          (operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) -
            operatorOnGraphL hA₀ (hA τ₀ hτ₀T) (hdom τ₀ hτ₀T)) z).trans
          (mul_le_mul_of_nonneg_right (hLipA τ₀ hτ₀T τ hτT) (norm_nonneg z))
      have hd : |τ - τ₀| < ε / (2 * c) := by
        rw [← Real.dist_eq]; exact hdist.trans_le (min_le_right _ _)
      calc ‖W b τ (operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) z - v₀)‖
          ≤ MW * (L * |τ - τ₀| * ‖z‖) :=
            ((W b τ).le_opNorm _).trans
              (mul_le_mul (hW_bd b τ hτT.1 hτ.2 hbT) hAdiff (norm_nonneg _) hMW)
        _ ≤ c * |τ - τ₀| := by
            rw [show MW * (L * |τ - τ₀| * ‖z‖) = (MW * L * ‖z‖) * |τ - τ₀| by ring]
            exact mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) (abs_nonneg _)
        _ < c * (ε / (2 * c)) := mul_lt_mul_of_pos_left hd hc
        _ = ε / 2 := by field_simp [hc.ne']
    have h2 : ‖W b τ v₀ - W b τ₀ v₀‖ < ε / 2 := by
      have := hδ₁ hτ (hdist.trans_le (min_le_left _ _)); rwa [dist_eq_norm] at this
    rw [hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)
  exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma hasDerivWithinAt_forward_of_back_int {T L MW : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hMW : 0 ≤ MW)
    {A : ℝ → H →ₗ.[ℝ] H} (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hLipA : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖operatorOnGraphL hA₀ (hA t ht) (hdom t ht) -
        operatorOnGraphL hA₀ (hA s hs) (hdom s hs)‖ ≤ L * |t - s|)
    {W : ℝ → ℝ → H →L[ℝ] H} {WZ : ℝ → ℝ → GraphSpace (A 0) →L[ℝ] GraphSpace (A 0)}
    (hW_id : ∀ t ∈ Icc (0 : ℝ) T, W t t = ContinuousLinearMap.id ℝ H)
    (hW_comp : ∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ T → (W t s).comp (W s r) = W t r)
    (hW_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ MW)
    (hW_cont : ∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    (hW_back_int : ∀ (z : GraphSpace (A 0)) (s₁ s₂ t : ℝ),
      0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → t ≤ T →
      W t s₂ (graphInclL (A 0) z) - W t s₁ (graphInclL (A 0) z) =
        - ∫ r in Ioc s₁ s₂,
            if hr : r ∈ Icc (0 : ℝ) T then
              W t r (operatorOnGraphL hA₀ (hA r hr) (hdom r hr) z)
            else 0)
    (hWZ_inter : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : GraphSpace (A 0),
      graphInclL (A 0) (WZ t s z) = W t s (graphInclL (A 0) z))
    (hWZ_cont : ∀ z : GraphSpace (A 0),
      ContinuousOn (fun p : ℝ × ℝ ↦ WZ p.1 p.2 z) (evolutionSimplex T))
    (z : GraphSpace (A 0)) (s : ℝ) (hs0 : 0 ≤ s) (t : ℝ) (ht : t ∈ Icc s T) :
    HasDerivWithinAt (fun r ↦ W r s (graphInclL (A 0) z))
      (operatorOnGraphL hA₀ (hA t ⟨hs0.trans ht.1, ht.2⟩)
        (hdom t ⟨hs0.trans ht.1, ht.2⟩) (WZ t s z)) (Icc s T) t := by
  have htT : t ∈ Icc (0 : ℝ) T := ⟨hs0.trans ht.1, ht.2⟩
  set y₀ : H := operatorOnGraphL hA₀ (hA t htT) (hdom t htT) (WZ t s z)
  set MA : ℝ := 1 + L * T; have hMA : 0 ≤ MA := by positivity
  have hA_bd : ∀ u (hu : u ∈ Icc (0 : ℝ) T),
      ‖operatorOnGraphL hA₀ (hA u hu) (hdom u hu)‖ ≤ MA := fun u hu ↦ by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    have hnorm0 : ‖operatorOnGraphL hA₀ (hA 0 h0) (hdom 0 h0)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [one_mul, operatorOnGraphL_apply]; exact norm_graphMapL_le (A 0) w
    have htri := norm_le_norm_sub_add (operatorOnGraphL hA₀ (hA u hu) (hdom u hu))
      (operatorOnGraphL hA₀ (hA 0 h0) (hdom 0 h0))
    have hstep := hLipA 0 h0 u hu; rw [sub_zero, abs_of_nonneg hu.1] at hstep
    dsimp only [MA]; linarith [mul_le_mul_of_nonneg_left hu.2 hL]
  have hdiff_int : ∀ {a b : ℝ}, s ≤ a → a ≤ b → b ≤ T →
      W b s (graphInclL (A 0) z) - W a s (graphInclL (A 0) z) =
        ∫ τ in Ioc a b,
          if hτ : τ ∈ Icc (0 : ℝ) T then
            W b τ (operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) (WZ a s z))
          else 0 := by
    intro a b hsa hab hbT
    have hbi := hW_back_int (WZ a s z) a b b (hs0.trans hsa) hab le_rfl hbT
    have hbb : W b b (graphInclL (A 0) (WZ a s z)) = W a s (graphInclL (A 0) z) := by
      rw [hW_id b ⟨hs0.trans (hsa.trans hab), hbT⟩, ContinuousLinearMap.id_apply,
        hWZ_inter a s hs0 hsa (hab.trans hbT) z]
    have hba : W b a (graphInclL (A 0) (WZ a s z)) = W b s (graphInclL (A 0) z) := by
      rw [hWZ_inter a s hs0 hsa (hab.trans hbT) z, ← ContinuousLinearMap.comp_apply,
        hW_comp b a s hs0 hsa hab hbT]
    rw [hbb, hba] at hbi
    calc W b s (graphInclL (A 0) z) - W a s (graphInclL (A 0) z)
        = -(W a s (graphInclL (A 0) z) - W b s (graphInclL (A 0) z)) := by abel
      _ = _ := by rw [hbi, neg_neg]
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hWZ_s : ContinuousOn (fun a ↦ WZ a s z) (Icc s T) :=
    (hWZ_cont z).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ ha ↦ ⟨hs0, ha.1, ha.2⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.continuousWithinAt_iff.mp (hWZ_s t ht))
    (ε / (6 * (MW * MA + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    (Metric.continuousWithinAt_iff.mp (hW_cont y₀ (t, t) ⟨htT.1, le_rfl, htT.2⟩))
      (ε / 6) (by positivity)
  set cA : ℝ := MW * L * ‖WZ t s z‖ + 1; have hcA : 0 < cA := by positivity
  set δ := min δ₁ (min δ₂ (ε / (6 * cA)))
  refine ⟨δ, by positivity, fun r hr hdist ↦ ?_⟩
  obtain ⟨hr_Icc, hrt_ne⟩ := hr; rw [Set.mem_singleton_iff] at hrt_ne
  rw [slope_def_module, dist_eq_norm]
  have hslope_bound : ∀ {a b : ℝ}, a ∈ Icc s T → b ∈ Icc s T → a < b →
      |a - t| < δ → |b - t| < δ →
      ‖(b - a)⁻¹ • (W b s (graphInclL (A 0) z) - W a s (graphInclL (A 0) z)) - y₀‖ < ε := by
    intro a b ha hb hab hda hdb
    have ha0 : 0 ≤ a := hs0.trans ha.1
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    set f : ℝ → H := fun τ ↦
      if hτ : τ ∈ Icc (0 : ℝ) T then W b τ (operatorOnGraphL hA₀ (hA τ hτ) (hdom τ hτ) (WZ a s z))
      else 0
    have hf_int :=
      integrableOn_W_op_apply hL hMW hA₀ hA hdom hLipA hW_bd hW_cont ha0 hb.2 (WZ a s z)
    have hvol : (volume (Ioc a b)).toReal = b - a := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    have hrew : (b - a)⁻¹ • (W b s (graphInclL (A 0) z) - W a s (graphInclL (A 0) z)) - y₀ =
        (b - a)⁻¹ • ∫ τ in Ioc a b, (f τ - y₀) := by
      rw [hdiff_int ha.1 hab.le hb.2, integral_sub hf_int (integrableOn_const (by simp)),
        setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_sub, inv_smul_smul₀ hba_pos.ne']
    have hpw : ∀ τ ∈ Ioc a b, ‖f τ - y₀‖ ≤ ε / 2 := by
      intro τ hτ
      have hτT : τ ∈ Icc (0 : ℝ) T := ⟨ha0.trans hτ.1.le, hτ.2.trans hb.2⟩
      have hdτ : |τ - t| < δ := by
        rw [abs_lt] at hda hdb ⊢; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hWtt : W t t y₀ = y₀ := by rw [hW_id t htT, ContinuousLinearMap.id_apply]
      have hsplit : f τ - y₀ =
          W b τ (operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) (WZ a s z - WZ t s z)) +
          W b τ ((operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) -
            operatorOnGraphL hA₀ (hA t htT) (hdom t htT)) (WZ t s z)) +
          (W b τ y₀ - W t t y₀) := by
        simp only [f, hτT, ↓reduceDIte, hWtt, y₀, sub_apply, map_sub]; abel
      have h1 : ‖W b τ (operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) (WZ a s z - WZ t s z))‖ <
          ε / 6 := by
        have hWZ_d : ‖WZ a s z - WZ t s z‖ < ε / (6 * (MW * MA + 1)) := by
          have := hδ₁ ha (by rw [Real.dist_eq]; exact hda.trans_le (min_le_left _ _))
          rwa [dist_eq_norm] at this
        have hpos : 0 < MW * MA + 1 := by positivity
        calc ‖W b τ (operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) (WZ a s z - WZ t s z))‖
            ≤ MW * (MA * ‖WZ a s z - WZ t s z‖) := ((W b τ).le_opNorm _).trans <|
              mul_le_mul (hW_bd b τ hτT.1 hτ.2 hb.2) ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hA_bd τ hτT) (norm_nonneg _))) (norm_nonneg _) hMW
          _ ≤ (MW * MA + 1) * ‖WZ a s z - WZ t s z‖ := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (MW * MA + 1) * (ε / (6 * (MW * MA + 1))) := mul_lt_mul_of_pos_left hWZ_d hpos
          _ = ε / 6 := by field_simp [hpos.ne']
      have h2 : ‖W b τ ((operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) -
            operatorOnGraphL hA₀ (hA t htT) (hdom t htT)) (WZ t s z))‖ < ε / 6 := by
        have hd : |τ - t| < ε / (6 * cA) :=
          hdτ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        calc ‖W b τ ((operatorOnGraphL hA₀ (hA τ hτT) (hdom τ hτT) -
                operatorOnGraphL hA₀ (hA t htT) (hdom t htT)) (WZ t s z))‖
            ≤ MW * (L * |τ - t| * ‖WZ t s z‖) := ((W b τ).le_opNorm _).trans <|
              mul_le_mul (hW_bd b τ hτT.1 hτ.2 hb.2) ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hLipA t htT τ hτT) (norm_nonneg _)))
                (norm_nonneg _) hMW
          _ ≤ cA * |τ - t| := by
              rw [show MW * (L * |τ - t| * ‖WZ t s z‖) = (MW * L * ‖WZ t s z‖) * |τ - t| by ring]
              exact mul_le_mul_of_nonneg_right (by dsimp only [cA]; linarith) (abs_nonneg _)
          _ < cA * (ε / (6 * cA)) := mul_lt_mul_of_pos_left hd hcA
          _ = ε / 6 := by field_simp [hcA.ne']
      have h3 : ‖W b τ y₀ - W t t y₀‖ < ε / 6 := by
        have hp_dist : dist (b, τ) (t, t) < δ₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (hdb.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
            (hdτ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have := hδ₂ (show (b, τ) ∈ evolutionSimplex T from ⟨hτT.1, hτ.2, hb.2⟩) hp_dist
        rwa [dist_eq_norm] at this
      rw [hsplit]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hba_pos)]
    calc (b - a)⁻¹ * ‖∫ τ in Ioc a b, (f τ - y₀)‖
        ≤ (b - a)⁻¹ * ((ε / 2) * (volume (Ioc a b)).toReal) :=
          mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hpw) (inv_nonneg.mpr hba_pos.le)
      _ = ε / 2 := by rw [hvol]; field_simp [hba_pos.ne']
      _ < ε := half_lt_self hε
  rw [Real.dist_eq] at hdist
  have hdt0 : |t - t| < δ := by rw [sub_self, abs_zero]; positivity
  rcases lt_or_gt_of_ne hrt_ne with hlt | hgt
  · rw [show (r - t)⁻¹ • (W r s (graphInclL (A 0) z) - W t s (graphInclL (A 0) z)) =
      (t - r)⁻¹ • (W t s (graphInclL (A 0) z) - W r s (graphInclL (A 0) z)) by
        rw [show r - t = -(t - r) by ring, inv_neg, neg_smul, ← smul_neg, neg_sub]]
    exact hslope_bound hr_Icc ht hlt hdist hdt0
  · exact hslope_bound ht hr_Icc hgt hdt0 hdist

/-! ### 4. Main Intertwining and Graph-Space Evolution Theorem -/

/-- Given a uniform strong limit `W(t, s)` of the uniform-mesh step approximations `stepEvolution`
satisfying the diagonal identity, evolution cocycle, Kato exponential growth bound, joint strong
continuity, uniform strong convergence, and backward Bochner integral identity, there exists a
jointly strongly continuous graph-space evolution family `WZ(t, s)` on `GraphSpace (A 0)`
intertwining `W(t, s)` such that `r ↦ W r s (graphInclL (A 0) z)` is forward differentiable on
`[s, T]` with derivative `A(t) (WZ t s z)`. -/
theorem exists_graphOp_of_strongLimit {T C m : ℝ} (hT : 0 < T)
    {A : ℝ → H →ₗ.[ℝ] H}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hA₀ : (A 0).IsClosed) (hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain)
    (hstable : IsKatoStableFamily T S C m)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom)
    {W : ℝ → ℝ → (H →L[ℝ] H)}
    (hW_id : ∀ t ∈ Icc (0 : ℝ) T, W t t = ContinuousLinearMap.id ℝ H)
    (hW_comp : ∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t → t ≤ T → (W t s).comp (W s r) = W t r)
    (hW_norm : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ C * Real.exp (m * (t - s)))
    (hW_cont : ∀ x : H, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2 x) (evolutionSimplex T))
    (hW_conv : ∀ x : H, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t s : ℝ,
      0 ≤ s → s ≤ t → t ≤ T → ‖stepEvolution hT.le S n t s x - W t s x‖ ≤ ε)
    (hW_back_int : ∀ (z : GraphSpace (A 0)) (s₁ s₂ t : ℝ),
      0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → t ≤ T →
      W t s₂ (graphInclL (A 0) z) - W t s₁ (graphInclL (A 0) z) =
        - ∫ r in Ioc s₁ s₂,
            if hr : r ∈ Icc (0 : ℝ) T then
              W t r (operatorOnGraphL hA₀ (hA r hr) (hdom r hr) z)
            else 0) :
    ∃ WZ : ℝ → ℝ → (GraphSpace (A 0) →L[ℝ] GraphSpace (A 0)),
      (∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : GraphSpace (A 0),
        graphInclL (A 0) (WZ t s z) = W t s (graphInclL (A 0) z)) ∧
      (∀ z : GraphSpace (A 0),
        ContinuousOn (fun p : ℝ × ℝ ↦ WZ p.1 p.2 z) (evolutionSimplex T)) ∧
      (∀ (z : GraphSpace (A 0)) (s : ℝ) (hs0 : 0 ≤ s), s ≤ T →
        ∀ (t : ℝ) (ht : t ∈ Icc s T),
          HasDerivWithinAt (fun r ↦ W r s (graphInclL (A 0) z))
            (operatorOnGraphL hA₀ (hA t ⟨hs0.trans ht.1, ht.2⟩)
              (hdom t ⟨hs0.trans ht.1, ht.2⟩) (WZ t s z)) (Icc s T) t) := by
  have hlam : m < m + 1 := lt_add_one m
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  obtain ⟨_, K₁, LΛ, _, hK₁, _, _, hbd₁, hLipΛ₀, hLipInv₀⟩ :=
    exists_graphResolventEquiv_bounds hT.le hgen hstable hderiv hlam
  obtain ⟨LA, _, hLipA₀⟩ := hderiv.exists_opNorm_sub_le
  obtain ⟨B, LB, hLB, hB_bd₀, hB_int, hftc⟩ := hderiv
  set L : ℝ := max LB (max LΛ LA); have hL : 0 ≤ L := hLB.trans (le_max_left _ _)
  have hB_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ L := fun t ht ↦ (hB_bd₀ t ht).trans (le_max_left _ _)
  have hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).toContinuousLinearMap‖ ≤
        L * |t - s| :=
    fun s hs t ht ↦ (hLipΛ₀ s hs t ht).trans <|
      mul_le_mul_of_nonneg_right ((le_max_left LΛ LA).trans (le_max_right LB _)) (abs_nonneg _)
  have hLipInv : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
          (IsKatoStableFamily.hasGrowthBound hstable ht) hlam).symm.toContinuousLinearMap -
        (graphResolventEquiv hA₀ (hgen s hs) (hdom s hs)
          (IsKatoStableFamily.hasGrowthBound hstable hs) hlam).symm.toContinuousLinearMap‖ ≤
        K₁ ^ 2 * L * |t - s| :=
    fun s hs t ht ↦ (hLipInv₀ s hs t ht).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_max_left LΛ LA).trans (le_max_right LB _)) (sq_nonneg K₁))
      (abs_nonneg _)
  have hLipA : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖operatorOnGraphL hA₀ (hA t ht) (hdom t ht) -
        operatorOnGraphL hA₀ (hA s hs) (hdom s hs)‖ ≤ L * |t - s| :=
    fun s hs t ht ↦ (hLipA₀ s hs t ht).trans <|
      mul_le_mul_of_nonneg_right ((le_max_right LΛ LA).trans (le_max_right LB _)) (abs_nonneg _)
  let Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace (A 0) ≃L[ℝ] H :=
    fun t ht ↦ graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam
  set MW : ℝ := C * Real.exp (|m| * T); have hMW : 0 ≤ MW := by positivity
  have hW_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖W t s‖ ≤ MW :=
    fun t s hs hst ht ↦ (hW_norm t s hs hst ht).trans (norm_exp_le_uniform hC hs hst ht)
  obtain ⟨V, hV_norm, hV_cont, hV_eq⟩ := exists_volterraSeries hT.le hMW (mul_nonneg hL hK₁)
    hW_bd hW_cont (fun _ hr ↦ norm_intertwiningPerturb_le hL hB_bd hbd₁ hr)
    (integrableOn_intertwiningPerturb_apply hT.le hL hB_bd hB_int
      (continuousOn_symm_apply_of_lipschitz (by positivity) hLipInv))
  set MV : ℝ := MW * Real.exp (MW * (L * K₁) * T); have hMV : 0 ≤ MV := by positivity
  have hV_bd : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ‖V t s‖ ≤ MV := fun t s hs hst ht ↦
    (hV_norm t s hs hst ht).trans <| mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hMW
  let WZ : ℝ → ℝ → (GraphSpace (A 0) →L[ℝ] GraphSpace (A 0)) := fun t s ↦
    if ht : t ∈ Icc (0 : ℝ) T then
      if hs : s ∈ Icc (0 : ℝ) T then
        (Λ t ht).symm.toContinuousLinearMap.comp ((V t s).comp (Λ s hs).toContinuousLinearMap)
      else 0
    else 0
  have hWZ_inter : ∀ t s : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : GraphSpace (A 0),
      graphInclL (A 0) (WZ t s z) = W t s (graphInclL (A 0) z) := by
    intro t s hs0 hst htT z
    have hs : s ∈ Icc (0 : ℝ) T := ⟨hs0, hst.trans htT⟩
    have ht : t ∈ Icc (0 : ℝ) T := ⟨hs0.trans hst, htT⟩
    have hlim := tendsto_stepConj_volterra (hA₀ := hA₀) (hA := hA) (hgen := hgen) (hdom := hdom)
      (hstable := hstable) (hlam := hlam) hT hK₁ hL hB_bd hB_int hftc hbd₁ hLipΛ hLipInv hW_norm
      hW_cont hW_conv hV_norm hV_cont hV_eq hs0 hst htT (Λ s hs z)
    have hint := intertwining_of_volterra (hA₀ := hA₀) (hgen := hgen) (hdom := hdom)
      (hstable := hstable) (hlam := hlam) hT hK₁ hL hbd₁ hLipInv hW_conv hs0 hst htT (Λ s hs z) hlim
    dsimp only at hint; rw [ContinuousLinearEquiv.symm_apply_apply] at hint
    simpa only [WZ, ht, hs, ↓reduceDIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using hint.symm
  have hWZ_cont : ∀ z : GraphSpace (A 0),
      ContinuousOn (fun p : ℝ × ℝ ↦ WZ p.1 p.2 z) (evolutionSimplex T) :=
    continuousOn_graphOp hK₁ hL hMV hbd₁ hLipΛ hLipInv hV_bd hV_cont
  exact ⟨WZ, hWZ_inter, hWZ_cont, fun z s hs0 _ t ht ↦
    hasDerivWithinAt_forward_of_back_int hT.le hL hMW hA₀ hA hdom hLipA hW_id hW_comp hW_bd
      hW_cont hW_back_int hWZ_inter hWZ_cont z s hs0 t ht⟩

end PaperLib.LinearEvolution
