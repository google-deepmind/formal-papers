module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.Geometry.IsotropicConvex.GaussianSandwiched
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Geometry.Convex.GaussianGridDiscretization
import PaperLib.Geometry.Convex.GridMetropolisWalk
import PaperLib.Geometry.Convex.SmoothGridPoincare
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Annealed Grid Integration for Gaussian-Sandwiched Log-Concave Densities

This module assembles Gaussian grid discretization (`GaussianGridDiscretization`), discrete grid
Poincaré inequalities for strongly convex potentials (`SmoothGridPoincare`), and quantized lazy
Metropolis walks with decision-tree realizations (`GridMetropolisWalk`) to establish the
unconditional positive-dimension Lovász–Vempala randomized log-concave integration theorem under
standard Lean axioms.

## Main Results

- `MeasureTheory.lovasz_vempala_logConcave_integration_pos`: there exist universal constants
  `C, d : ℕ` such that for all `m > 0`, `R ≥ 0`, and `0 < ε ≤ 1`, there is a randomized adaptive
  query decision tree achieving relative error at most `ε` with probability at least `3 / 4` and
  query cost at most `(C + 1) * (m + R + ε⁻¹ + 1) ^ d` uniformly over all `R`-Gaussian-sandwiched
  log-concave densities on `ℝ^m`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Finite-Product i.i.d. Chebyshev Inequality and Union Bound -/

section FiniteProductConcentration

private theorem card_piSplitAt_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (i : ι) :
    (Fintype.card α : ℝ) * (Fintype.card ({j : ι // j ≠ i} → α) : ℝ) =
      (Fintype.card (ι → α) : ℝ) := by
  norm_cast
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.piSplitAt i fun _ : ι ↦ α).symm

private theorem sum_pi_coord_mul_eq_zero {Ω : Type*} [Fintype Ω] {M : ℕ}
    {Z : Ω → ℝ} (hZ : ∑ ω : Ω, Z ω = 0) {s₁ s₂ : Fin M} (hne : s₁ ≠ s₂) :
    ∑ ωs : Fin M → Ω, Z (ωs s₁) * Z (ωs s₂) = 0 := by
  let e : (Fin M → Ω) ≃ Ω × ({s : Fin M // s ≠ s₁} → Ω) :=
    Equiv.piSplitAt s₁ fun _ : Fin M ↦ Ω
  rw [Fintype.sum_equiv e (fun ωs : Fin M → Ω ↦ Z (ωs s₁) * Z (ωs s₂))
    (fun p : Ω × ({s : Fin M // s ≠ s₁} → Ω) ↦ Z p.1 * Z (p.2 ⟨s₂, hne.symm⟩))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hZ, zero_mul]

private theorem sum_pi_coord_sq_le {Ω : Type*} [Fintype Ω] {M : ℕ}
    {Z : Ω → ℝ} {B : ℝ} (hZ : ∀ ω, Z ω ^ 2 ≤ B ^ 2) (s₁ : Fin M) :
    ∑ ωs : Fin M → Ω, Z (ωs s₁) ^ 2 ≤ (Fintype.card (Fin M → Ω) : ℝ) * B ^ 2 := by
  let e : (Fin M → Ω) ≃ Ω × ({s : Fin M // s ≠ s₁} → Ω) :=
    Equiv.piSplitAt s₁ fun _ : Fin M ↦ Ω
  rw [Fintype.sum_equiv e (fun ωs : Fin M → Ω ↦ Z (ωs s₁) ^ 2)
    (fun p : Ω × ({s : Fin M // s ≠ s₁} → Ω) ↦ Z p.1 ^ 2)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  calc (Fintype.card ({s : Fin M // s ≠ s₁} → Ω) : ℝ) * ∑ a : Ω, Z a ^ 2
      ≤ (Fintype.card ({s : Fin M // s ≠ s₁} → Ω) : ℝ) * ∑ _a : Ω, B ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hZ a) (Nat.cast_nonneg _)
    _ = ((Fintype.card Ω : ℝ) * (Fintype.card ({s : Fin M // s ≠ s₁} → Ω) : ℝ)) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ = (Fintype.card (Fin M → Ω) : ℝ) * B ^ 2 := by rw [card_piSplitAt_mul s₁]

private theorem fin_iid_chebyshev_card_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {M : ℕ} (hM : 0 < M) (X : Ω → ℝ) {B : ℝ}
    (hX : ∀ ω, 0 ≤ X ω ∧ X ω ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    let μ : ℝ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω
    let avg : (Fin M → Ω) → ℝ := fun ωs ↦ (M : ℝ)⁻¹ * ∑ s : Fin M, X (ωs s)
    ((Finset.univ.filter fun ωs : Fin M → Ω ↦ δ < |avg ωs - μ|).card : ℝ) /
        (Fintype.card (Fin M → Ω) : ℝ) ≤
      B ^ 2 / ((M : ℝ) * δ ^ 2) := by
  intro μ avg
  have hcardΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardP : (0 : ℝ) < (Fintype.card (Fin M → Ω) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let Z : Ω → ℝ := fun ω ↦ X ω - μ
  have hμ_ge : 0 ≤ μ :=
    mul_nonneg (inv_nonneg.mpr hcardΩ.le) (Finset.sum_nonneg fun ω _ ↦ (hX ω).1)
  have hμ_le : μ ≤ B := by
    have hsum : ∑ ω : Ω, X ω ≤ (Fintype.card Ω : ℝ) * B := by
      calc ∑ ω : Ω, X ω ≤ ∑ _ω : Ω, B := Finset.sum_le_sum fun ω _ ↦ (hX ω).2
        _ = (Fintype.card Ω : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    calc μ = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω := rfl
      _ ≤ (Fintype.card Ω : ℝ)⁻¹ * ((Fintype.card Ω : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcardΩ.le)
      _ = B := inv_mul_cancel_left₀ hcardΩ.ne' B
  have hZ_sum : ∑ ω : Ω, Z ω = 0 := by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    rw [mul_inv_cancel_left₀ hcardΩ.ne', sub_self]
  have hZ_sq : ∀ ω : Ω, Z ω ^ 2 ≤ B ^ 2 := fun ω ↦ by
    have h1 := (hX ω).1
    have h2 := (hX ω).2
    have habs : |Z ω| ≤ B := abs_le.mpr ⟨by dsimp only [Z]; linarith, by dsimp only [Z]; linarith⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum_sq : ∑ ωs : Fin M → Ω, (∑ s : Fin M, Z (ωs s)) ^ 2 ≤
      (M : ℝ) * ((Fintype.card (Fin M → Ω) : ℝ) * B ^ 2) := by
    have hexp : ∀ ωs : Fin M → Ω,
        (∑ s : Fin M, Z (ωs s)) ^ 2 = ∑ s₁ : Fin M, ∑ s₂ : Fin M, Z (ωs s₁) * Z (ωs s₂) :=
      fun ωs ↦ by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ s₁ : Fin M,
        (∑ ωs : Fin M → Ω, ∑ s₂ : Fin M, Z (ωs s₁) * Z (ωs s₂)) =
          ∑ ωs : Fin M → Ω, Z (ωs s₁) ^ 2 := fun s₁ ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single s₁]
      · exact Finset.sum_congr rfl fun ωs _ ↦ (sq _).symm
      · intro s₂ _ hs₂; exact sum_pi_coord_mul_eq_zero hZ_sum hs₂.symm
      · intro hmem; exact absurd (Finset.mem_univ s₁) hmem
    simp_rw [hswap]
    calc ∑ s₁ : Fin M, ∑ ωs : Fin M → Ω, Z (ωs s₁) ^ 2
        ≤ ∑ _s₁ : Fin M, (Fintype.card (Fin M → Ω) : ℝ) * B ^ 2 :=
          Finset.sum_le_sum fun s₁ _ ↦ sum_pi_coord_sq_le hZ_sq s₁
      _ = (M : ℝ) * ((Fintype.card (Fin M → Ω) : ℝ) * B ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have havg_sub : ∀ ωs : Fin M → Ω, avg ωs - μ = (M : ℝ)⁻¹ * ∑ s : Fin M, Z (ωs s) := fun ωs ↦ by
    simp only [avg, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hM_pos.ne']
  have hvar_sum : ∑ ωs : Fin M → Ω, (avg ωs - μ) ^ 2 ≤
      (Fintype.card (Fin M → Ω) : ℝ) * (B ^ 2 / (M : ℝ)) := by
    simp_rw [havg_sub, mul_pow, ← Finset.mul_sum]
    calc ((M : ℝ)⁻¹) ^ 2 * ∑ ωs : Fin M → Ω, (∑ s : Fin M, Z (ωs s)) ^ 2
        ≤ ((M : ℝ)⁻¹) ^ 2 * ((M : ℝ) * ((Fintype.card (Fin M → Ω) : ℝ) * B ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      _ = (Fintype.card (Fin M → Ω) : ℝ) * (B ^ 2 / (M : ℝ)) := by
          field_simp [hM_pos.ne']
  let S := Finset.univ.filter fun ωs : Fin M → Ω ↦ δ < |avg ωs - μ|
  have hmarkov : (S.card : ℝ) * δ ^ 2 ≤ ∑ ωs : Fin M → Ω, (avg ωs - μ) ^ 2 := by
    calc (S.card : ℝ) * δ ^ 2
        = ∑ _ωs ∈ S, δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ωs ∈ S, (avg ωs - μ) ^ 2 := by
          refine Finset.sum_le_sum fun ωs hωs ↦ ?_
          have hlt : δ < |avg ωs - μ| := (Finset.mem_filter.mp hωs).2
          simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hlt.le 2
      _ ≤ ∑ ωs : Fin M → Ω, (avg ωs - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hcomb : (S.card : ℝ) * δ ^ 2 ≤ (Fintype.card (Fin M → Ω) : ℝ) * (B ^ 2 / (M : ℝ)) :=
    hmarkov.trans hvar_sum
  rw [div_le_iff₀ hcardP]
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  calc (S.card : ℝ)
      = ((S.card : ℝ) * δ ^ 2) / δ ^ 2 := (mul_div_cancel_right₀ _ hδ2.ne').symm
    _ ≤ ((Fintype.card (Fin M → Ω) : ℝ) * (B ^ 2 / (M : ℝ))) / δ ^ 2 :=
        div_le_div_of_nonneg_right hcomb hδ2.le
    _ = B ^ 2 / ((M : ℝ) * δ ^ 2) * (Fintype.card (Fin M → Ω) : ℝ) := by
        field_simp [hM_pos.ne', hδ2.ne']

private def unifPMF (β : Type*) [Fintype β] [Nonempty β] : PMF β :=
  PMF.ofFintype (fun _ : β ↦ (Fintype.card β : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

private theorem unifPMF_map_toOuterMeasure_ge_of_union {α γ : Type*} [Fintype α] [Nonempty α]
    {K : ℕ} (Bad : Fin K → α → Prop) [∀ j, DecidablePred (Bad j)]
    {p : ℝ} (hbad : ∀ j : Fin K,
      ((Finset.univ.filter fun a : α ↦ Bad j a).card : ℝ) / (Fintype.card α : ℝ) ≤ p)
    (F : (Fin K → α) → γ) (E : Set γ)
    (hE : ∀ ω : Fin K → α, (∀ j : Fin K, ¬ Bad j (ω j)) → F ω ∈ E)
    (hprob : (3 / 4 : ℝ) ≤ 1 - (K : ℝ) * p) :
    (3 / 4 : ℝ≥0∞) ≤ ((unifPMF (Fin K → α)).map F).toOuterMeasure E := by
  classical
  have hcardα : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardP : (0 : ℝ) < (Fintype.card (Fin K → α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let BadJ : Fin K → Finset (Fin K → α) := fun j ↦
    Finset.univ.filter fun ω : Fin K → α ↦ Bad j (ω j)
  let GoodSet : Finset (Fin K → α) := Finset.univ.filter fun ω : Fin K → α ↦ ∀ j, ¬ Bad j (ω j)
  have hcard_BadJ : ∀ j : Fin K,
      ((BadJ j).card : ℝ) ≤ p * (Fintype.card (Fin K → α) : ℝ) := fun j ↦ by
    let e : (Fin K → α) ≃ α × ({i : Fin K // i ≠ j} → α) := Equiv.piSplitAt j fun _ ↦ α
    have heq : (BadJ j).card =
        (Finset.univ.filter fun a : α ↦ Bad j a).card *
          Fintype.card ({i : Fin K // i ≠ j} → α) := by
      rw [← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij (fun ω _ ↦ e ω)
        (fun ω hω ↦ by simp only [BadJ, Finset.mem_filter, Finset.mem_univ, true_and] at hω
                       simp [hω, e])
        (fun _ _ _ _ h ↦ e.injective h)
        (fun q hq ↦ ⟨e.symm q, by
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
            and_true] at hq
          simp only [BadJ, Finset.mem_filter, Finset.mem_univ, true_and]; simpa [e] using hq,
          e.apply_symm_apply q⟩)
    rw [heq, Nat.cast_mul, ← card_piSplitAt_mul j]
    calc ((Finset.univ.filter fun a : α ↦ Bad j a).card : ℝ) *
            (Fintype.card ({i : Fin K // i ≠ j} → α) : ℝ)
        ≤ (p * (Fintype.card α : ℝ)) * (Fintype.card ({i : Fin K // i ≠ j} → α) : ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hcardα).mp (hbad j)) (Nat.cast_nonneg _)
      _ = p * ((Fintype.card α : ℝ) * (Fintype.card ({i : Fin K // i ≠ j} → α) : ℝ)) := by ring
  have hbad_union :
      ((Finset.univ.filter fun ω : Fin K → α ↦ ∃ j : Fin K, Bad j (ω j)).card : ℝ) ≤
        (K : ℝ) * p * (Fintype.card (Fin K → α) : ℝ) := by
    have hle_nat : (Finset.univ.filter fun ω : Fin K → α ↦ ∃ j : Fin K, Bad j (ω j)).card ≤
        ∑ j : Fin K, (BadJ j).card := by
      refine (Finset.card_le_card fun ω hω ↦ ?_).trans Finset.card_biUnion_le
      rcases (Finset.mem_filter.mp hω).2 with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hj⟩⟩
    calc ((Finset.univ.filter fun ω : Fin K → α ↦ ∃ j : Fin K, Bad j (ω j)).card : ℝ)
        ≤ ∑ j : Fin K, ((BadJ j).card : ℝ) := by exact_mod_cast hle_nat
      _ ≤ ∑ _j : Fin K, p * (Fintype.card (Fin K → α) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hcard_BadJ j
      _ = (K : ℝ) * p * (Fintype.card (Fin K → α) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hgood_card : (3 / 4 : ℝ) * (Fintype.card (Fin K → α) : ℝ) ≤ (GoodSet.card : ℝ) := by
    have hcompl : GoodSet.card +
        (Finset.univ.filter fun ω : Fin K → α ↦ ∃ j : Fin K, Bad j (ω j)).card =
        Fintype.card (Fin K → α) := by
      rw [show (Finset.univ.filter fun ω : Fin K → α ↦ ∃ j : Fin K, Bad j (ω j)) =
          Finset.univ.filter fun ω : Fin K → α ↦ ¬ (∀ j : Fin K, ¬ Bad j (ω j)) by
        ext ω; simp [not_forall], Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hcomplR : (GoodSet.card : ℝ) +
        ((Finset.univ.filter fun ω : Fin K → α ↦ ∃ j : Fin K, Bad j (ω j)).card : ℝ) =
        (Fintype.card (Fin K → α) : ℝ) := by exact_mod_cast hcompl
    linarith [mul_le_mul_of_nonneg_right hprob hcardP.le]
  have hgood_enn : (3 / 4 : ℝ≥0∞) ≤
      (GoodSet.card : ℝ≥0∞) * (Fintype.card (Fin K → α) : ℝ≥0∞)⁻¹ := by
    have hof := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hcardP).mpr hgood_card)
    rw [show ENNReal.ofReal (3 / 4 : ℝ) = (3 / 4 : ℝ≥0∞) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num,
      ENNReal.ofReal_div_of_pos hcardP, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv] at hof
    exact hof
  calc (3 / 4 : ℝ≥0∞)
      ≤ (GoodSet.card : ℝ≥0∞) * (Fintype.card (Fin K → α) : ℝ≥0∞)⁻¹ := hgood_enn
    _ = ∑ _ω ∈ GoodSet, (Fintype.card (Fin K → α) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ ω : Fin K → α, if ω ∈ GoodSet then (unifPMF (Fin K → α)) ω else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext ω; simp) fun ω _ ↦ by simp [unifPMF]
    _ ≤ ∑ ω : Fin K → α, (F ⁻¹' E).indicator (fun x ↦ (unifPMF (Fin K → α)) x) ω := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        by_cases hω : ω ∈ GoodSet
        · simp [hω, Set.indicator_of_mem (show ω ∈ F ⁻¹' E from hE ω (Finset.mem_filter.mp hω).2)]
        · simp [hω]
    _ = (unifPMF (Fin K → α)).toOuterMeasure (F ⁻¹' E) := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype]
    _ = ((unifPMF (Fin K → α)).map F).toOuterMeasure E := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        have hstep : ∀ b : γ, E.indicator (fun x ↦ ((unifPMF (Fin K → α)).map F) x) b =
            ∑' ω : Fin K → α, if b = F ω ∧ b ∈ E then (unifPMF (Fin K → α)) ω else 0 := fun b ↦ by
          by_cases hbe : b ∈ E
          · rw [Set.indicator_of_mem hbe, PMF.map_apply]; exact tsum_congr fun _ ↦ by simp [hbe]
          · rw [Set.indicator_of_notMem hbe]
            exact (tsum_eq_zero_iff.mpr fun _ ↦ by simp [hbe]).symm
        simp_rw [hstep]; rw [tsum_comm]
        refine tsum_congr fun ω ↦ ?_
        by_cases hmem : ω ∈ F ⁻¹' E
        · have hfe : F ω ∈ E := hmem
          rw [Set.indicator_of_mem hmem, tsum_eq_single (F ω) fun b hb ↦ by simp [hb]]; simp [hfe]
        · have hfe : F ω ∉ E := hmem
          rw [Set.indicator_of_notMem hmem]
          exact (tsum_eq_zero_iff.mpr fun b ↦ by
            by_cases hbf : b = F ω
            · subst hbf; simp [hfe]
            · simp [hbf]).symm

end FiniteProductConcentration

/-! ### 2. Telescoping Product Relative Error -/

section TelescopingError

private theorem one_sub_mul_le_pow {α : ℝ} (h1 : α ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * α ≤ (1 - α) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hnn : 0 ≤ 1 - α := sub_nonneg.mpr h1
    have hmul : (1 - (n : ℝ) * α) * (1 - α) ≤ (1 - α) ^ n * (1 - α) :=
      mul_le_mul_of_nonneg_right ih hnn
    have hextra : 0 ≤ (n : ℝ) * α ^ 2 := by positivity
    nlinarith

private theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  have h1_pos : 0 < 1 - x := by linarith
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := (le_inv_comm₀ (Real.exp_pos x) h1_pos).mpr h1
  have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ h1_pos (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  exact hexp_le.trans hinv_le

private theorem abs_prod_sub_le_of_rel_err {K : ℕ} (hK : 0 < K) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {R R_hat : Fin K → ℝ}
    (hR : ∀ j, 0 < R j)
    (hclose : ∀ j, |R_hat j - R j| ≤ (ε / (6 * (K : ℝ))) * R j) :
    |∏ j : Fin K, R_hat j - ∏ j : Fin K, R j| ≤ (ε / 3) * ∏ j : Fin K, R j := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set α : ℝ := ε / (6 * (K : ℝ)) with hα_def
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    rw [hα_def, div_le_one (by positivity)]; linarith
  have hKα : (K : ℝ) * α = ε / 6 := by
    rw [hα_def]; field_simp [hK_pos.ne']
  have hlo_j : ∀ j : Fin K, (1 - α) * R j ≤ R_hat j := fun j ↦ by
    have h := (abs_le.mp (hclose j)).1; linarith
  have hhi_j : ∀ j : Fin K, R_hat j ≤ (1 + α) * R j := fun j ↦ by
    have h := (abs_le.mp (hclose j)).2; linarith
  have hP_pos : 0 < ∏ j : Fin K, R j := Finset.prod_pos fun j _ ↦ hR j
  have hprod_lo : (1 - α) ^ K * ∏ j : Fin K, R j ≤ ∏ j : Fin K, R_hat j := by
    have heq : ∏ j : Fin K, ((1 - α) * R j) = (1 - α) ^ K * ∏ j : Fin K, R j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← heq]
    exact Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (sub_nonneg.mpr hα1) (hR j).le)
      fun j _ ↦ hlo_j j
  have hprod_hi : ∏ j : Fin K, R_hat j ≤ (1 + α) ^ K * ∏ j : Fin K, R j := by
    have heq : ∏ j : Fin K, ((1 + α) * R j) = (1 + α) ^ K * ∏ j : Fin K, R j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← heq]
    exact Finset.prod_le_prod₀
      (fun j _ ↦ (mul_nonneg (sub_nonneg.mpr hα1) (hR j).le).trans (hlo_j j))
      fun j _ ↦ hhi_j j
  have hpow_lo : 1 - ε / 3 ≤ (1 - α) ^ K := by
    have h := one_sub_mul_le_pow hα1 K
    linarith
  have hpow_hi : (1 + α) ^ K ≤ 1 + ε / 3 := by
    have h1 : (1 + α) ^ K ≤ (Real.exp α) ^ K :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) K
    have h2 : (Real.exp α) ^ K = Real.exp (ε / 6) := by
      rw [← Real.exp_natCast_mul, hKα]
    have h3 : Real.exp (ε / 6) ≤ 1 + 2 * (ε / 6) :=
      exp_le_one_add_two_mul (by linarith) (by linarith)
    linarith
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_right hpow_lo hP_pos.le
    linarith
  · have h := mul_le_mul_of_nonneg_right hpow_hi hP_pos.le
    linarith

private theorem prod_telescoping_ratios {K : ℕ} {Z : ℕ → ℝ} (hZ : ∀ j, 0 < Z j) :
    Z 0 * ∏ j : Fin K, (Z (j.val + 1) / Z j.val) = Z K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    exact mul_div_cancel₀ _ (hZ K).ne'

private theorem combine_rel_err_third {ε E_hat S_grid I : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hI : 0 < I)
    (hS : |S_grid - I| ≤ (ε / 3) * I)
    (hE : |E_hat - S_grid| ≤ (ε / 3) * S_grid) :
    |E_hat - I| ≤ ε * I := by
  have hS_le : S_grid ≤ (4 / 3) * I := by
    have h := (abs_le.mp hS).2; nlinarith
  calc |E_hat - I|
      = |(E_hat - S_grid) + (S_grid - I)| := by ring_nf
    _ ≤ |E_hat - S_grid| + |S_grid - I| := abs_add_le _ _
    _ ≤ (ε / 3) * S_grid + (ε / 3) * I := add_le_add hE hS
    _ ≤ (ε / 3) * ((4 / 3) * I) + (ε / 3) * I := by gcongr
    _ ≤ ε * I := by nlinarith

end TelescopingError

/-! ### 3. Decision-Tree Combinators and Annealed Ratio Estimator Tree -/

section DecisionTreeCombinators

private def bindDTree {I A O₁ O₂ : Type*} :
    QueryComplexity.DTree I A O₁ → (O₁ → QueryComplexity.DTree I A O₂) →
      QueryComplexity.DTree I A O₂
  | .leaf o, f => f o
  | .node i k, f => .node i fun a ↦ bindDTree (k a) f

private theorem eval_bindDTree {I A O₁ O₂ : Type*}
    (T : QueryComplexity.DTree I A O₁) (f : O₁ → QueryComplexity.DTree I A O₂) (x : I → A) :
    (bindDTree T f).eval x = (f (T.eval x)).eval x := by
  induction T with
  | leaf o => rfl
  | node i k ih => exact ih (x i)

private theorem cost_bindDTree {I A O₁ O₂ : Type*}
    (T : QueryComplexity.DTree I A O₁) (f : O₁ → QueryComplexity.DTree I A O₂) (x : I → A) :
    (bindDTree T f).cost x = T.cost x + (f (T.eval x)).cost x := by
  induction T with
  | leaf o => simp [bindDTree]
  | node i k ih =>
    simp only [bindDTree, QueryComplexity.DTree.cost_node, QueryComplexity.DTree.eval_node]
    rw [ih (x i), Nat.add_assoc]

private def seqFinDTree {I A O : Type*} :
    (n : ℕ) → (Fin n → QueryComplexity.DTree I A O) → QueryComplexity.DTree I A (Fin n → O)
  | 0, _ => .leaf Fin.elim0
  | n + 1, ts =>
      bindDTree (ts 0) fun o₀ ↦
        bindDTree (seqFinDTree n fun i ↦ ts i.succ) fun os ↦
          .leaf (Fin.cons o₀ os)

private theorem eval_seqFinDTree {I A O : Type*} (n : ℕ)
    (ts : Fin n → QueryComplexity.DTree I A O) (x : I → A) :
    (seqFinDTree n ts).eval x = fun i ↦ (ts i).eval x := by
  induction n with
  | zero =>
    ext i; exact Fin.elim0 i
  | succ n ih =>
    rw [seqFinDTree, eval_bindDTree, eval_bindDTree, QueryComplexity.DTree.eval_leaf, ih]
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i

private theorem cost_seqFinDTree {I A O : Type*} (n : ℕ)
    (ts : Fin n → QueryComplexity.DTree I A O) (x : I → A) :
    (seqFinDTree n ts).cost x = ∑ i : Fin n, (ts i).cost x := by
  induction n with
  | zero => simp [seqFinDTree]
  | succ n ih =>
    simp only [seqFinDTree, cost_bindDTree, QueryComplexity.DTree.cost_leaf, add_zero, ih,
      Fin.sum_univ_succ]

private def annealedRatioDTree (m N Q : ℕ) (L β₁ β₂ : ℝ) (t : ℕ) (k₀ : Fin m → Fin N)
    (rs : Fin t → Bool × Fin m × Bool × Fin Q) :
    QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ :=
  bindDTree (quantizedWalkDTree m N Q L β₁ t k₀ rs) fun k ↦
    .node (centeredGridPoint m L N k) fun a ↦
      .leaf
        ((a ^ β₂ * Real.exp (-(1 - β₂) * ‖centeredGridPoint m L N k‖ ^ 2 / 2)) /
          (a ^ β₁ * Real.exp (-(1 - β₁) * ‖centeredGridPoint m L N k‖ ^ 2 / 2)))

private theorem cost_annealedRatioDTree_le (m N Q : ℕ) (L β₁ β₂ : ℝ) (t : ℕ)
    (k₀ : Fin m → Fin N) (rs : Fin t → Bool × Fin m × Bool × Fin Q)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (annealedRatioDTree m N Q L β₁ β₂ t k₀ rs).cost g ≤ 2 * t + 1 := by
  rw [annealedRatioDTree, cost_bindDTree]
  simp only [QueryComplexity.DTree.cost_node, QueryComplexity.DTree.cost_leaf, add_zero]
  have h := cost_quantizedWalkDTree_le m N Q L β₁ t k₀ rs g
  omega

private theorem eval_annealedRatioDTree (m N Q : ℕ) (L β₁ β₂ : ℝ) (t : ℕ)
    (k₀ : Fin m → Fin N) (rs : Fin t → Bool × Fin m × Bool × Fin Q)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (annealedRatioDTree m N Q L β₁ β₂ t k₀ rs).eval g =
      let k := quantizedLazyWalk
        (fun k ↦ annealedLogConcave β₁ g (centeredGridPoint m L N k)) t k₀ rs
      annealedLogConcave β₂ g (centeredGridPoint m L N k) /
        annealedLogConcave β₁ g (centeredGridPoint m L N k) := by
  rw [annealedRatioDTree, eval_bindDTree, eval_quantizedWalkDTree]
  simp [annealedLogConcave_def]

private def annealedStageDTree (m N Q : ℕ) (L β₁ β₂ : ℝ) (M_samp t : ℕ) (k₀ : Fin m → Fin N)
    (ωs : Fin M_samp → Fin t → Bool × Fin m × Bool × Fin Q) :
    QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ :=
  bindDTree
    (seqFinDTree M_samp fun s ↦ annealedRatioDTree m N Q L β₁ β₂ t k₀ (ωs s))
    fun vals ↦ .leaf ((M_samp : ℝ)⁻¹ * ∑ s : Fin M_samp, vals s)

private theorem cost_annealedStageDTree_le (m N Q : ℕ) (L β₁ β₂ : ℝ) (M_samp t : ℕ)
    (k₀ : Fin m → Fin N) (ωs : Fin M_samp → Fin t → Bool × Fin m × Bool × Fin Q)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (annealedStageDTree m N Q L β₁ β₂ M_samp t k₀ ωs).cost g ≤ M_samp * (2 * t + 1) := by
  rw [annealedStageDTree, cost_bindDTree, QueryComplexity.DTree.cost_leaf, add_zero,
    cost_seqFinDTree]
  calc ∑ s : Fin M_samp, (annealedRatioDTree m N Q L β₁ β₂ t k₀ (ωs s)).cost g
      ≤ ∑ _s : Fin M_samp, (2 * t + 1) :=
        Finset.sum_le_sum fun s _ ↦ cost_annealedRatioDTree_le m N Q L β₁ β₂ t k₀ (ωs s) g
    _ = M_samp * (2 * t + 1) := by simp [Finset.sum_const]

private def annealedEstimatorDTree (m N Q K M_samp t : ℕ) (L : ℝ) (k₀ : Fin m → Fin N)
    (ω : Fin K → Fin M_samp → Fin t → Bool × Fin m × Bool × Fin Q) :
    QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ :=
  let Z0 : ℝ := (∑ a : Fin N, Real.exp (-(centeredGridCoord L N a) ^ 2 / 2)) ^ m
  bindDTree
    (seqFinDTree K fun j ↦
      annealedStageDTree m N Q L ((j : ℝ) / (K : ℝ)) (((j : ℕ) + 1 : ℕ) / (K : ℝ))
        M_samp t k₀ (ω j))
    fun ratios ↦ .leaf ((2 * L / (N : ℝ)) ^ m * Z0 * ∏ j : Fin K, ratios j)

private theorem cost_annealedEstimatorDTree_le (m N Q K M_samp t : ℕ) (L : ℝ)
    (k₀ : Fin m → Fin N)
    (ω : Fin K → Fin M_samp → Fin t → Bool × Fin m × Bool × Fin Q)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (annealedEstimatorDTree m N Q K M_samp t L k₀ ω).cost g ≤ K * (M_samp * (2 * t + 1)) := by
  rw [annealedEstimatorDTree, cost_bindDTree, QueryComplexity.DTree.cost_leaf, add_zero,
    cost_seqFinDTree]
  calc ∑ j : Fin K, (annealedStageDTree m N Q L ((j : ℝ) / (K : ℝ))
          (((j : ℕ) + 1 : ℕ) / (K : ℝ)) M_samp t k₀ (ω j)).cost g
      ≤ ∑ _j : Fin K, M_samp * (2 * t + 1) :=
        Finset.sum_le_sum fun j _ ↦ cost_annealedStageDTree_le _ _ _ _ _ _ _ _ _ _ _
    _ = K * (M_samp * (2 * t + 1)) := by simp [Finset.sum_const]

private theorem eval_annealedEstimatorDTree (m N Q K M_samp t : ℕ) (L : ℝ)
    (k₀ : Fin m → Fin N)
    (ω : Fin K → Fin M_samp → Fin t → Bool × Fin m × Bool × Fin Q)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (annealedEstimatorDTree m N Q K M_samp t L k₀ ω).eval g =
      (2 * L / (N : ℝ)) ^ m *
        (∑ a : Fin N, Real.exp (-(centeredGridCoord L N a) ^ 2 / 2)) ^ m *
        ∏ j : Fin K,
          ((M_samp : ℝ)⁻¹ * ∑ s : Fin M_samp,
            let β₁ : ℝ := (j : ℝ) / (K : ℝ)
            let β₂ : ℝ := (((j : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)
            let k := quantizedLazyWalk
              (fun k ↦ annealedLogConcave β₁ g (centeredGridPoint m L N k)) t k₀ (ω j s)
            annealedLogConcave β₂ g (centeredGridPoint m L N k) /
              annealedLogConcave β₁ g (centeredGridPoint m L N k)) := by
  rw [annealedEstimatorDTree, eval_bindDTree, QueryComplexity.DTree.eval_leaf, eval_seqFinDTree]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [annealedStageDTree]
  rw [eval_bindDTree, QueryComplexity.DTree.eval_leaf, eval_seqFinDTree]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact eval_annealedRatioDTree m N Q L _ _ t k₀ (ω j s) g

end DecisionTreeCombinators

/-! ### 4. Analytical, Oscillation, Warm-Start, and Mixing Bounds -/

section AnalyticHelpers

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have h2 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    rw [Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 10 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  have h3 : Real.exp 1 = (Real.exp (1 / 10 : ℝ)) ^ 10 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h3]
  calc (Real.exp (1 / 10 : ℝ)) ^ 10
      ≤ (10 / 9 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le h2 10
    _ ≤ 3 := by norm_num

private theorem exp_neg_inv_le {x : ℝ} (hx : 0 < x) : Real.exp (-x⁻¹) ≤ x := by
  have h1 : x⁻¹ ≤ Real.exp x⁻¹ := by linarith [Real.add_one_le_exp x⁻¹]
  rw [Real.exp_neg]
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx
  have h := inv_anti₀ hinv_pos h1
  rwa [inv_inv] at h

private theorem centeredGridPoint_center_eq_zero (m nHalf : ℕ) (L : ℝ) :
    centeredGridPoint m L (2 * nHalf + 1) (fun _ : Fin m ↦ ⟨nHalf, by omega⟩) = 0 := by
  ext i
  rw [centeredGridPoint_apply, centeredGridCoord_def, PiLp.zero_apply]
  have hN : ((2 * nHalf + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hN]
  ring

private theorem oscillation_of_sandwiched {m N : ℕ} (hN : 0 < N) {R L : ℝ} (hL : 0 < L)
    (hstep : (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (2 * L / (N : ℝ)) ≤ 1 / 10)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsGaussianSandwichedLogConcave R g)
    (k : Fin m → Fin N) (x : EuclideanSpace ℝ (Fin m))
    (hx : ∀ i : Fin m, x i ∈ Set.Icc (-L) L)
    (hnear : ∀ i : Fin m, |x i - (-L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))| ≤
      2 * L / (N : ℝ)) :
    (Real.exp (1 / 10 : ℝ))⁻¹ * g (centeredGridPoint m L N k) ≤ g x ∧
      g x ≤ Real.exp (1 / 10 : ℝ) * g (centeredGridPoint m L N k) := by
  have hx_box : x ∈ centeredBox m L := mem_centeredBox_iff.mpr hx
  have hnear' : ∀ i : Fin m, |x i - centeredGridPoint m L N k i| ≤ 2 * L / (N : ℝ) := by
    intro i; simpa only [centeredGridPoint_apply, centeredGridCoord_def] using hnear i
  have hlog := (hg.abs_log_sub_centeredGridPoint_le hN hL k hx_box hnear').trans hstep
  have hlr := abs_le.mp hlog
  have hgx : 0 < g x := hg.pos x
  have hgk : 0 < g (centeredGridPoint m L N k) := hg.pos _
  constructor
  · have h1 := Real.exp_le_exp.mpr
      (show -(1 / 10 : ℝ) + Real.log (g (centeredGridPoint m L N k)) ≤ Real.log (g x) by
        linarith [hlr.1])
    rwa [Real.exp_add, Real.exp_neg, Real.exp_log hgk, Real.exp_log hgx] at h1
  · have h2 := Real.exp_le_exp.mpr
      (show Real.log (g x) ≤ (1 / 10 : ℝ) + Real.log (g (centeredGridPoint m L N k)) by
        linarith [hlr.2])
    rwa [Real.exp_add, Real.exp_log hgk, Real.exp_log hgx] at h2

private theorem warm_start_inv_sqrt_le {m nHalf : ℕ} {R L : ℝ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsGaussianSandwichedLogConcave R g) :
    let N : ℕ := 2 * nHalf + 1
    let k₀ : Fin m → Fin N := fun _ ↦ ⟨nHalf, by omega⟩
    let w : (Fin m → Fin N) → ℝ := fun k ↦ g (centeredGridPoint m L N k)
    1 / Real.sqrt ((gridWeightMeasure w).real {k₀}) ≤ Real.exp (R + (m : ℝ) * (N : ℝ)) := by
  intro N k₀ w
  have hN : 0 < N := by omega
  have hw_pos : ∀ k, 0 < w k := fun k ↦ hg.pos _
  rw [gridWeightMeasure_real_singleton hN hw_pos k₀]
  have hk0_zero : centeredGridPoint m L N k₀ = 0 := centeredGridPoint_center_eq_zero m nHalf L
  have hwk0_ge : Real.exp (-R) ≤ w k₀ := by
    have h := hg.exp_neg_le 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero] at h
    simpa only [w, hk0_zero] using h
  have hsum_le : ∑ k : Fin m → Fin N, w k ≤ Real.exp ((m : ℝ) * (N : ℝ) + R) := by
    have hpt : ∀ k : Fin m → Fin N, w k ≤ Real.exp R := fun k ↦ by
      calc w k ≤ Real.exp (R - ‖centeredGridPoint m L N k‖ ^ 2 / 2) := hg.le_exp _
        _ ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖centeredGridPoint m L N k‖])
    have hpow : (N : ℝ) ^ m ≤ Real.exp ((m : ℝ) * (N : ℝ)) := by
      calc (N : ℝ) ^ m ≤ (Real.exp (N : ℝ)) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith [Real.add_one_le_exp (N : ℝ)]) m
        _ = Real.exp ((m : ℝ) * (N : ℝ)) := by rw [← Real.exp_natCast_mul]
    calc ∑ k : Fin m → Fin N, w k
        ≤ ∑ _k : Fin m → Fin N, Real.exp R := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (N : ℝ) ^ m * Real.exp R := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((m : ℝ) * (N : ℝ)) * Real.exp R :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos R).le
      _ = Real.exp ((m : ℝ) * (N : ℝ) + R) := (Real.exp_add _ _).symm
  have hZ_pos : 0 < ∑ k : Fin m → Fin N, w k :=
    Finset.sum_pos (fun k _ ↦ hw_pos k) (Finset.univ_nonempty_iff.mpr ⟨k₀⟩)
  have hratio : Real.exp (-(2 * R + (m : ℝ) * (N : ℝ))) ≤ w k₀ / ∑ k, w k := by
    rw [le_div_iff₀ hZ_pos]
    calc Real.exp (-(2 * R + (m : ℝ) * (N : ℝ))) * ∑ k, w k
        ≤ Real.exp (-(2 * R + (m : ℝ) * (N : ℝ))) * Real.exp ((m : ℝ) * (N : ℝ) + R) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = Real.exp (-R) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ w k₀ := hwk0_ge
  have hsqrt_ge : Real.exp (-(R + (m : ℝ) * (N : ℝ))) ≤ Real.sqrt (w k₀ / ∑ k, w k) := by
    have hhalf : Real.exp (-(R + (m : ℝ) * (N : ℝ))) ^ 2 ≤ w k₀ / ∑ k, w k := by
      rw [sq, ← Real.exp_add]
      have hmN0 : (0 : ℝ) ≤ (m : ℝ) * (N : ℝ) := by positivity
      exact (Real.exp_le_exp.mpr (by linarith)).trans hratio
    calc Real.exp (-(R + (m : ℝ) * (N : ℝ)))
        = Real.sqrt (Real.exp (-(R + (m : ℝ) * (N : ℝ))) ^ 2) :=
          (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ ≤ Real.sqrt (w k₀ / ∑ k, w k) := Real.sqrt_le_sqrt hhalf
  have hsqrt_pos : 0 < Real.sqrt (w k₀ / ∑ k, w k) :=
    lt_of_lt_of_le (Real.exp_pos _) hsqrt_ge
  rw [one_div, inv_le_comm₀ hsqrt_pos (Real.exp_pos _), ← Real.exp_neg]
  exact hsqrt_ge

private theorem mean_walk_eq_sum_pmf {m N Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (w : (Fin m → Fin N) → ℝ) (t : ℕ) (k₀ : Fin m → Fin N) (Y : (Fin m → Fin N) → ℝ) :
    let Ω := Fin t → Bool × Fin m × Bool × Fin Q
    (Fintype.card Ω : ℝ)⁻¹ * ∑ rs : Ω, Y (quantizedLazyWalk w t k₀ rs) =
      ∑ k : Fin m → Fin N, (quantizedLazyWalkPMF hm hQ w t k₀).toMeasure.real {k} * Y k := by
  classical
  intro Ω
  have hprob : ∀ k : Fin m → Fin N,
      (quantizedLazyWalkPMF hm hQ w t k₀).toMeasure.real {k} =
        ((Finset.univ.filter fun rs : Ω ↦ quantizedLazyWalk w t k₀ rs = k).card : ℝ) *
          (Fintype.card Ω : ℝ)⁻¹ := fun k ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      quantizedLazyWalkPMF_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hprob]
  have hpart : ∑ rs : Ω, Y (quantizedLazyWalk w t k₀ rs) =
      ∑ k : Fin m → Fin N,
        ((Finset.univ.filter fun rs : Ω ↦ quantizedLazyWalk w t k₀ rs = k).card : ℝ) * Y k := by
    have hfib : ∀ k : Fin m → Fin N,
        ∑ rs ∈ Finset.univ.filter (fun rs : Ω ↦ quantizedLazyWalk w t k₀ rs = k),
            Y (quantizedLazyWalk w t k₀ rs) =
          ((Finset.univ.filter fun rs : Ω ↦ quantizedLazyWalk w t k₀ rs = k).card : ℝ) * Y k :=
      fun k ↦ by
        rw [Finset.sum_congr rfl fun rs hrs ↦ by rw [(Finset.mem_filter.mp hrs).2],
          Finset.sum_const, nsmul_eq_mul]
    simp_rw [← hfib]
    rw [← Finset.sum_fiberwise_of_maps_to (g := quantizedLazyWalk w t k₀)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem abs_expectation_sub_le_tvDist {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Y : α → ℝ} {B : ℝ} (hY : ∀ a, |Y a| ≤ B) :
    |∑ a : α, μ.real {a} * Y a - ∑ a : α, ν.real {a} * Y a| ≤ B * tvDist μ ν := by
  rw [← Finset.sum_sub_distrib, tvDist_eq_tsum_abs_singleton, tsum_fintype, Finset.mul_sum]
  calc |∑ a : α, (μ.real {a} * Y a - ν.real {a} * Y a)|
      ≤ ∑ a : α, |μ.real {a} * Y a - ν.real {a} * Y a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |μ.real {a} - ν.real {a}| * |Y a| :=
        Finset.sum_congr rfl fun a _ ↦ by rw [← sub_mul, abs_mul]
    _ ≤ ∑ a : α, |μ.real {a} - ν.real {a}| * B :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hY a) (abs_nonneg _)
    _ = ∑ a : α, B * |μ.real {a} - ν.real {a}| :=
        Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

end AnalyticHelpers

/-! ### 5. Parameter Bounds, Per-Stage Mixing/Chebyshev, and Main Theorem -/

section StageAnalysis

private theorem ceil_add_one_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ≤ ((Nat.ceil x + 1 : ℕ) : ℝ) ∧ ((Nat.ceil x + 1 : ℕ) : ℝ) ≤ x + 2 := by
  have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have h2 : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  push_cast
  exact ⟨by linarith, by linarith⟩

private theorem step_bound_of_params {m N : ℕ} (hm : 0 < m) (hN : 0 < N) {R ε S L : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hS : S = (m : ℝ) + R + ε⁻¹ + 1) (hL : L = 4 * S)
    (hN_ge : 500 * S ^ 5 ≤ (N : ℝ)) :
    (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (2 * L / (N : ℝ)) ≤ ε / 10 := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hinv_ge1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hS_ge3 : 3 ≤ S := by linarith
  have hS_pos : 0 < S := by linarith
  have hS_le_sq : S ≤ S ^ 2 := by
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * S := mul_le_mul_of_nonneg_left (by linarith) hS_pos.le
      _ = S ^ 2 := (sq S).symm
  have hsqrt_m : Real.sqrt m ≤ S := by
    have hm_sq : (m : ℝ) ≤ S ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt hm_sq).trans (by rw [Real.sqrt_sq hS_pos.le])
  have hsqrt_R : Real.sqrt R ≤ S := by
    have hR_sq : R ≤ S ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt hR_sq).trans (by rw [Real.sqrt_sq hS_pos.le])
  have h1 : Real.sqrt m * L + 2 * Real.sqrt R ≤ 6 * S ^ 2 := by
    have hsq : Real.sqrt m * L ≤ 4 * S ^ 2 := by
      rw [hL]
      calc Real.sqrt m * (4 * S) ≤ S * (4 * S) := mul_le_mul_of_nonneg_right hsqrt_m (by positivity)
        _ = 4 * S ^ 2 := by ring
    linarith
  have h2 : (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m ≤ 6 * S ^ 3 := by
    calc (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m
        ≤ (6 * S ^ 2) * S := mul_le_mul h1 hsqrt_m (Real.sqrt_nonneg m) (by positivity)
      _ = 6 * S ^ 3 := by ring
  have hnum : (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (2 * L) ≤ 48 * S ^ 4 := by
    have h2L : 2 * L = 8 * S := by rw [hL]; ring
    rw [h2L]
    calc (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (8 * S)
        ≤ (6 * S ^ 3) * (8 * S) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 48 * S ^ 4 := by ring
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmul : (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (2 * L / (N : ℝ)) =
      ((Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (2 * L)) / (N : ℝ) := by ring
  rw [hmul, div_le_iff₀ hN_real_pos]
  have hεS : 1 ≤ ε * S := by
    have h := mul_le_mul_of_nonneg_left (show ε⁻¹ ≤ S by linarith) hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at h
  have h50 : 48 * S ^ 4 ≤ (ε / 10) * (500 * S ^ 5) := by
    have h48 : (48 : ℝ) ≤ 50 * (ε * S) := by linarith
    calc 48 * S ^ 4 ≤ (50 * (ε * S)) * S ^ 4 := mul_le_mul_of_nonneg_right h48 (by positivity)
      _ = (ε / 10) * (500 * S ^ 5) := by ring
  exact hnum.trans (h50.trans (mul_le_mul_of_nonneg_left hN_ge (by positivity)))

private theorem cost_poly_bound_of_params {m N K M_samp t : ℕ}
    {R ε S L C_P_uni η_mix γ_uni : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hS_ge3 : 3 ≤ S) (hm_le : (m : ℝ) ≤ S) (hR_le : R ≤ S)
    (hinv_le : ε⁻¹ ≤ S) (hL : L = 4 * S) (hN_le : (N : ℝ) ≤ 505 * S ^ 5)
    (hK_pos : (0 : ℝ) < (K : ℝ)) (hK_le_2S : (K : ℝ) ≤ 2 * S)
    (hCP_def : C_P_uni = 9 * (K : ℝ) / (2 * L / (N : ℝ)) ^ 2 + 1)
    (hη_def : η_mix = ε / (250 * (K : ℝ)))
    (hγ_def : γ_uni = (8 * (m : ℝ) * C_P_uni)⁻¹)
    (ht_le_ceil : (t : ℝ) ≤ γ_uni⁻¹ * (R + (m : ℝ) * (N : ℝ) + η_mix⁻¹) + 2)
    (hM_le_ceil : (M_samp : ℝ) ≤ 46656 * (K : ℝ) ^ 3 / ε ^ 2 + 2) :
    ((K * (M_samp * (2 * t + 1)) : ℕ) : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) * S ^ 60 := by
  have hS_pos : 0 < S := by linarith
  have hS_ge1 : 1 ≤ S := by linarith
  have hSpow : ∀ k : ℕ, (3 : ℝ) ^ k ≤ S ^ k := fun k ↦ pow_le_pow_left₀ (by norm_num) hS_ge3 k
  have hSpow_mono : ∀ {a b : ℕ}, a ≤ b → S ^ a ≤ S ^ b := fun hab ↦ pow_le_pow_right₀ hS_ge1 hab
  have hK_le : (K : ℝ) ≤ S ^ 2 := by
    calc (K : ℝ) ≤ 2 * S := hK_le_2S
      _ ≤ S * S := mul_le_mul_of_nonneg_right (by linarith) hS_pos.le
      _ = S ^ 2 := (sq S).symm
  have hN_le_S11 : (N : ℝ) ≤ S ^ 11 := by
    calc (N : ℝ) ≤ 505 * S ^ 5 := hN_le
      _ ≤ S ^ 6 * S ^ 5 := mul_le_mul_of_nonneg_right
          ((by norm_num : (505 : ℝ) ≤ 3 ^ 6).trans (hSpow 6)) (by positivity)
      _ = S ^ 11 := by ring
  have hinv_h : (2 * L / (N : ℝ))⁻¹ ≤ S ^ 8 := by
    rw [show 2 * L = 8 * S by rw [hL]; ring, inv_div, div_le_iff₀ (by positivity)]
    calc (N : ℝ) ≤ 505 * S ^ 5 := hN_le
      _ ≤ (8 * S ^ 4) * S ^ 5 := mul_le_mul_of_nonneg_right
          ((by norm_num : (505 : ℝ) ≤ 8 * 3 ^ 4).trans
            (mul_le_mul_of_nonneg_left (hSpow 4) (by norm_num))) (by positivity)
      _ = S ^ 8 * (8 * S) := by ring
  have hCP_le : C_P_uni ≤ S ^ 21 := by
    have hL_nn : 0 ≤ L := by rw [hL]; positivity
    have hsq : ((2 * L / (N : ℝ)) ^ 2)⁻¹ ≤ S ^ 16 := by
      rw [← inv_pow]
      exact (pow_le_pow_left₀ (by positivity) hinv_h 2).trans_eq (by ring)
    have h9K : 9 * (K : ℝ) / (2 * L / (N : ℝ)) ^ 2 ≤ 9 * S ^ 18 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul (show 9 * (K : ℝ) ≤ 9 * S ^ 2 by linarith) hsq
        (by positivity) (by positivity)).trans_eq (by ring)
    have hS18_ge1 : 1 ≤ S ^ 18 := one_le_pow₀ hS_ge1
    rw [hCP_def]
    calc 9 * (K : ℝ) / (2 * L / (N : ℝ)) ^ 2 + 1 ≤ 10 * S ^ 18 := by linarith
      _ ≤ S ^ 3 * S ^ 18 := mul_le_mul_of_nonneg_right
          ((by norm_num : (10 : ℝ) ≤ 3 ^ 3).trans (hSpow 3)) (by positivity)
      _ = S ^ 21 := by ring
  have hγ_inv_le : γ_uni⁻¹ ≤ S ^ 24 := by
    rw [hγ_def, inv_inv]
    have hCP_nn : 0 ≤ C_P_uni := by rw [hCP_def]; positivity
    calc 8 * (m : ℝ) * C_P_uni ≤ 8 * S * S ^ 21 := by gcongr
      _ = 8 * S ^ 22 := by ring
      _ ≤ S ^ 2 * S ^ 22 := mul_le_mul_of_nonneg_right
          ((by norm_num : (8 : ℝ) ≤ 3 ^ 2).trans (hSpow 2)) (by positivity)
      _ = S ^ 24 := by ring
  have hη_inv_le : η_mix⁻¹ ≤ S ^ 9 := by
    rw [hη_def, inv_div]
    calc 250 * (K : ℝ) / ε = 250 * (K : ℝ) * ε⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 250 * S ^ 2 * S := by gcongr
      _ = 250 * S ^ 3 := by ring
      _ ≤ S ^ 6 * S ^ 3 := mul_le_mul_of_nonneg_right
          ((by norm_num : (250 : ℝ) ≤ 3 ^ 6).trans (hSpow 6)) (by positivity)
      _ = S ^ 9 := by ring
  have harg_le : R + (m : ℝ) * (N : ℝ) + η_mix⁻¹ ≤ S ^ 13 := by
    have hmN : (m : ℝ) * (N : ℝ) ≤ S ^ 12 :=
      (mul_le_mul hm_le hN_le_S11 (Nat.cast_nonneg N) hS_pos.le).trans_eq (by ring)
    have hS1 : S ≤ S ^ 12 := by simpa only [pow_one] using hSpow_mono (show 1 ≤ 12 by omega)
    have hS9 : S ^ 9 ≤ S ^ 12 := hSpow_mono (by omega)
    calc R + (m : ℝ) * (N : ℝ) + η_mix⁻¹ ≤ 3 * S ^ 12 := by linarith
      _ ≤ S * S ^ 12 := mul_le_mul_of_nonneg_right hS_ge3 (by positivity)
      _ = S ^ 13 := by ring
  have ht_le : (t : ℝ) ≤ S ^ 38 := by
    have harg_nn : 0 ≤ R + (m : ℝ) * (N : ℝ) + η_mix⁻¹ := by
      have hη0 : 0 ≤ η_mix⁻¹ := by rw [hη_def]; positivity
      have hmN0 : 0 ≤ (m : ℝ) * (N : ℝ) := by positivity
      linarith
    have hprod : γ_uni⁻¹ * (R + (m : ℝ) * (N : ℝ) + η_mix⁻¹) ≤ S ^ 37 :=
      (mul_le_mul hγ_inv_le harg_le harg_nn (by positivity)).trans_eq (by ring)
    have hS37_ge1 : 1 ≤ S ^ 37 := one_le_pow₀ hS_ge1
    calc (t : ℝ) ≤ 3 * S ^ 37 := by linarith
      _ ≤ S * S ^ 37 := mul_le_mul_of_nonneg_right hS_ge3 (by positivity)
      _ = S ^ 38 := by ring
  have h2t1_le : (2 * (t : ℝ) + 1) ≤ S ^ 39 := by
    have hS38_ge1 : 1 ≤ S ^ 38 := one_le_pow₀ hS_ge1
    calc 2 * (t : ℝ) + 1 ≤ 3 * S ^ 38 := by linarith
      _ ≤ S * S ^ 38 := mul_le_mul_of_nonneg_right hS_ge3 (by positivity)
      _ = S ^ 39 := by ring
  have hMsamp_le : (M_samp : ℝ) ≤ S ^ 18 := by
    have hterm : 46656 * (K : ℝ) ^ 3 / ε ^ 2 ≤ 46656 * S ^ 8 := by
      rw [div_eq_mul_inv, ← inv_pow]
      have hK3 : (K : ℝ) ^ 3 ≤ (S ^ 2) ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le 3
      have hε2 : (ε⁻¹) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
      calc 46656 * (K : ℝ) ^ 3 * (ε⁻¹) ^ 2 ≤ 46656 * (S ^ 2) ^ 3 * S ^ 2 := by gcongr
        _ = 46656 * S ^ 8 := by ring
    have hS8_ge1 : 1 ≤ S ^ 8 := one_le_pow₀ hS_ge1
    calc (M_samp : ℝ) ≤ 46658 * S ^ 8 := by linarith
      _ ≤ S ^ 10 * S ^ 8 := mul_le_mul_of_nonneg_right
          ((by norm_num : (46658 : ℝ) ≤ 3 ^ 10).trans (hSpow 10)) (by positivity)
      _ = S ^ 18 := by ring
  rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, one_mul]; push_cast
  calc (K : ℝ) * ((M_samp : ℝ) * (2 * (t : ℝ) + 1)) ≤ S ^ 2 * (S ^ 18 * S ^ 39) := by gcongr
    _ = S ^ 59 := by ring
    _ ≤ S ^ 60 := hSpow_mono (by omega)

private theorem stage_ratio_bounds {m N K : ℕ} {R L : ℝ} (hR_le_K : R ≤ (K : ℝ)) (hK : 0 < K)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsGaussianSandwichedLogConcave R g)
    (j : Fin K) (k : Fin m → Fin N) :
    let β₁ : ℝ := (j : ℝ) / (K : ℝ)
    let β₂ : ℝ := (((j : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)
    (1 / 3 : ℝ) ≤ annealedLogConcave β₂ g (centeredGridPoint m L N k) /
        annealedLogConcave β₁ g (centeredGridPoint m L N k) ∧
      annealedLogConcave β₂ g (centeredGridPoint m L N k) /
        annealedLogConcave β₁ g (centeredGridPoint m L N k) ≤ 3 := by
  intro β₁ β₂
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hβ_le : β₁ ≤ β₂ := by dsimp only [β₁, β₂]; gcongr; exact Nat.le_succ _
  have hdiff : β₂ - β₁ = (K : ℝ)⁻¹ := by
    dsimp only [β₁, β₂]; push_cast; field_simp [hK_pos.ne']; ring
  have hprod_le1 : (β₂ - β₁) * R ≤ 1 := by
    rw [hdiff, inv_mul_eq_div, div_le_one hK_pos]; exact hR_le_K
  have hrb := annealedLogConcave_ratio_bounds hg hβ_le (centeredGridPoint m L N k)
  have hlo : (1 / 3 : ℝ) ≤ Real.exp (-(β₂ - β₁) * R) :=
    (show (1 / 3 : ℝ) ≤ Real.exp (-1) by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) exp_one_le_three).trans
      (Real.exp_le_exp.mpr (by linarith))
  exact ⟨hlo.trans hrb.1, hrb.2.trans ((Real.exp_le_exp.mpr hprod_le1).trans exp_one_le_three)⟩

private theorem stage_bias_le {m nHalf Q K t : ℕ}
    (hm : 0 < m) (hnHalf : 1 ≤ nHalf) (hQ : 0 < Q) (hK : 0 < K)
    {R ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (hR_le_K : R ≤ (K : ℝ))
    (hstep : (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m *
      (2 * L / ((2 * nHalf + 1 : ℕ) : ℝ)) ≤ 1 / 10)
    (ht_ge : (8 * (m : ℝ) * (9 * (K : ℝ) / (2 * L / ((2 * nHalf + 1 : ℕ) : ℝ)) ^ 2 + 1)) *
      (R + (m : ℝ) * ((2 * nHalf + 1 : ℕ) : ℝ) + (ε / (250 * (K : ℝ)))⁻¹) ≤ (t : ℝ))
    (hQ_ge : (t : ℝ) / (ε / (250 * (K : ℝ))) ≤ (Q : ℝ))
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsGaussianSandwichedLogConcave R g)
    (j : Fin K) :
    let N : ℕ := 2 * nHalf + 1
    let k₀ : Fin m → Fin N := fun _ ↦ ⟨nHalf, by omega⟩
    let β₁ : ℝ := (j : ℝ) / (K : ℝ)
    let β₂ : ℝ := (((j : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)
    let w₁ : (Fin m → Fin N) → ℝ := fun k ↦ annealedLogConcave β₁ g (centeredGridPoint m L N k)
    let w₂ : (Fin m → Fin N) → ℝ := fun k ↦ annealedLogConcave β₂ g (centeredGridPoint m L N k)
    let Ω := Fin t → Bool × Fin m × Bool × Fin Q
    |(Fintype.card Ω : ℝ)⁻¹ * ∑ rs : Ω,
        (w₂ (quantizedLazyWalk w₁ t k₀ rs) / w₁ (quantizedLazyWalk w₁ t k₀ rs)) -
      (∑ k : Fin m → Fin N, w₂ k) / (∑ k : Fin m → Fin N, w₁ k)| ≤ ε / (36 * (K : ℝ)) := by
  intro N k₀ β₁ β₂ w₁ w₂ Ω
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hβ₁_0 : 0 ≤ β₁ := by positivity
  have hβ₁_1 : β₁ ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast j.isLt.le)
  have hgj := hg.annealed hβ₁_0 hβ₁_1
  have hw₁_pos : ∀ k, 0 < w₁ k := fun k ↦ hgj.pos _
  have hZ₁_pos : 0 < ∑ k : Fin m → Fin N, w₁ k :=
    Finset.sum_pos (fun k _ ↦ hw₁_pos k) (Finset.univ_nonempty_iff.mpr ⟨k₀⟩)
  let C_osc : ℝ := Real.exp (1 / 10 : ℝ)
  have hCosc_ge1 : 1 ≤ C_osc := Real.one_le_exp (by norm_num)
  have hCosc_le2 : C_osc ≤ 2 :=
    (exp_le_one_add_two_mul (by norm_num) (by norm_num)).trans (by norm_num)
  let C_P_uni : ℝ := 9 * (K : ℝ) / (2 * L / (N : ℝ)) ^ 2 + 1
  have hCP_pos : 0 < C_P_uni := by positivity
  let η_mix : ℝ := ε / (250 * (K : ℝ))
  have hη_pos : 0 < η_mix := by positivity
  have hκ_ge : (K : ℝ)⁻¹ ≤ 1 - β₁ := by
    have hj1 : ((j.val : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    dsimp only [β₁]; rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_one hK_pos]; linarith
  have hκ_pos : 0 < 1 - β₁ := lt_of_lt_of_le (inv_pos.mpr hK_pos) hκ_ge
  have hV := hg.strongConvexOn_neg_log_annealed hβ₁_0
  have hpt_eq : ∀ k : Fin m → Fin N,
      (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) =
        centeredGridPoint m L N k := fun k ↦ by
    rw [centeredGridPoint_def]; congr 1; ext i; exact (centeredGridCoord_def L N (k i)).symm
  have hosc_j : ∀ (k : Fin m → Fin N) (x : EuclideanSpace ℝ (Fin m)),
      (∀ i, x i ∈ Set.Icc (-L) L) →
      (∀ i, |x i - (-L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))| ≤ 2 * L / (N : ℝ)) →
      C_osc⁻¹ * Real.exp (-(-Real.log (annealedLogConcave β₁ g
          (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))))) ≤
        Real.exp (-(-Real.log (annealedLogConcave β₁ g x))) ∧
      Real.exp (-(-Real.log (annealedLogConcave β₁ g x))) ≤
        C_osc * Real.exp (-(-Real.log (annealedLogConcave β₁ g
          (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)))))) :=
            fun k x hx hnear ↦ by
    simp_rw [neg_neg, Real.exp_log (hgj.pos _), hpt_eq]
    exact oscillation_of_sandwiched hN_pos hL hstep hgj k x hx hnear
  have hPoinc_j : ∀ f : (Fin m → Fin N) → ℝ,
      (∑ k, w₁ k)⁻¹ * ∑ k, w₁ k * (f k - (∑ k, w₁ k)⁻¹ * ∑ k', w₁ k' * f k') ^ 2 ≤
        C_P_uni * ((∑ k, w₁ k)⁻¹ * ∑ i : Fin m, ∑ k : Fin m → Fin N,
          if h : (k i : ℕ) + 1 < N then
            w₁ k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
          else 0) := fun f ↦ by
    have hP := discreteGridPoincare_of_strongConvexOn hN_ge2 hL hκ_pos hCosc_ge1 hV hosc_j f
    have hwg_eq : (fun k : Fin m → Fin N ↦
        Real.exp (-(-Real.log (annealedLogConcave β₁ g
          (WithLp.toLp 2 fun i ↦ -L + ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ))))))) = w₁ := by
      ext k; rw [neg_neg, Real.exp_log (hgj.pos _), hpt_eq]
    dsimp only at hP; rw [hwg_eq, discreteGridVar_def, discreteGridDirichlet_def] at hP
    have hdir_nn : 0 ≤ (∑ k, w₁ k)⁻¹ * ∑ i : Fin m, ∑ k : Fin m → Fin N,
        if h : (k i : ℕ) + 1 < N then
          w₁ k * (f (Function.update k i ⟨(k i : ℕ) + 1, h⟩) - f k) ^ 2
        else 0 :=
      mul_nonneg (inv_nonneg.mpr hZ₁_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦ by
        split_ifs
        · exact mul_nonneg (hw₁_pos k).le (sq_nonneg _)
        · exact le_rfl)
    have hcoef : C_osc ^ 2 * (9 * (1 - β₁)⁻¹ / (4 * (2 * L / (N : ℝ)) ^ 2) + 1 / 4) ≤ C_P_uni := by
      have hC2 : C_osc ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ (by linarith) hCosc_le2 2).trans_eq (by norm_num)
      have hinv_le : (1 - β₁)⁻¹ ≤ (K : ℝ) := by
        have h := inv_anti₀ (inv_pos.mpr hK_pos) hκ_ge; rwa [inv_inv] at h
      have hinner : 9 * (1 - β₁)⁻¹ / (4 * (2 * L / (N : ℝ)) ^ 2) + 1 / 4 ≤
          9 * (K : ℝ) / (4 * (2 * L / (N : ℝ)) ^ 2) + 1 / 4 := by gcongr
      exact (mul_le_mul hC2 hinner (by positivity) (by norm_num)).trans_eq
        (by dsimp only [C_P_uni]; ring)
    exact hP.trans (mul_le_mul_of_nonneg_right hcoef hdir_nn)
  have hadj_j : ∀ (i : Fin m) (k : Fin m → Fin N) (h : (k i : ℕ) + 1 < N),
      C_osc⁻¹ * w₁ k ≤ w₁ (Function.update k i ⟨(k i : ℕ) + 1, h⟩) := fun i k h ↦ by
    let k' : Fin m → Fin N := Function.update k i ⟨(k i : ℕ) + 1, h⟩
    refine (oscillation_of_sandwiched hN_pos hL hstep hgj k (centeredGridPoint m L N k')
      (mem_centeredBox_iff.mp (centeredGridPoint_mem_centeredBox hN_pos hL.le k')) fun r ↦ ?_).1
    rw [centeredGridPoint_apply, centeredGridCoord_def]
    by_cases hr : r = i
    · subst hr; simp only [k', Function.update_self, Nat.cast_add, Nat.cast_one]
      rw [show -L + (((k r : ℕ) : ℝ) + 1 + 1 / 2) * (2 * L / (N : ℝ)) -
          (-L + (((k r : ℕ) : ℝ) + 1 / 2) * (2 * L / (N : ℝ))) = 2 * L / (N : ℝ) by ring,
        abs_of_nonneg (by positivity)]
    · simp only [k', Function.update_of_ne hr, sub_self, abs_zero]; positivity
  have htv := tvDist_quantizedLazyWalkPMF_target_le hm hN_ge2 hQ hCP_pos hCosc_ge1
    hw₁_pos hadj_j hPoinc_j k₀ t
  have hpart1 : (t : ℝ) / (Q : ℝ) ≤ η_mix := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hQ)]
    have h := mul_le_mul_of_nonneg_left hQ_ge hη_pos.le
    rw [mul_div_cancel₀ _ hη_pos.ne'] at h; linarith
  have hpart2 : (1 / Real.sqrt ((gridWeightMeasure w₁).real {k₀})) *
      Real.exp (-(4 * (m : ℝ) * C_osc * C_P_uni)⁻¹ * (t : ℝ)) ≤ η_mix := by
    have hgap : (8 * (m : ℝ) * C_P_uni)⁻¹ ≤ (4 * (m : ℝ) * C_osc * C_P_uni)⁻¹ :=
      inv_anti₀ (by positivity) (by
        have h : 4 * (m : ℝ) * C_osc * C_P_uni ≤ 4 * (m : ℝ) * 2 * C_P_uni := by gcongr
        linarith)
    have hexp_le : Real.exp (-(4 * (m : ℝ) * C_osc * C_P_uni)⁻¹ * (t : ℝ)) ≤
        Real.exp (-(R + (m : ℝ) * (N : ℝ) + η_mix⁻¹)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg t)
      have h8pos : 0 < 8 * (m : ℝ) * C_P_uni := by positivity
      have h2 := mul_le_mul_of_nonneg_left ht_ge (inv_nonneg.mpr h8pos.le)
      rw [inv_mul_cancel_left₀ h8pos.ne'] at h2; linarith
    calc (1 / Real.sqrt ((gridWeightMeasure w₁).real {k₀})) *
            Real.exp (-(4 * (m : ℝ) * C_osc * C_P_uni)⁻¹ * (t : ℝ))
        ≤ Real.exp (R + (m : ℝ) * (N : ℝ)) * Real.exp (-(R + (m : ℝ) * (N : ℝ) + η_mix⁻¹)) :=
          mul_le_mul (warm_start_inv_sqrt_le hgj) hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-η_mix⁻¹) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ η_mix := exp_neg_inv_le hη_pos
  have : IsProbabilityMeasure (gridWeightMeasure w₁) :=
    isProbabilityMeasure_gridWeightMeasure hN_pos hw₁_pos
  let Y : (Fin m → Fin N) → ℝ := fun k ↦ w₂ k / w₁ k
  have hR_eq : (∑ k : Fin m → Fin N, w₂ k) / (∑ k : Fin m → Fin N, w₁ k) =
      ∑ k : Fin m → Fin N, (gridWeightMeasure w₁).real {k} * Y k := by
    simp_rw [gridWeightMeasure_real_singleton hN_pos hw₁_pos, Y,
      show ∀ k, w₁ k / (∑ k', w₁ k') * (w₂ k / w₁ k) = w₂ k / (∑ k', w₁ k') from fun k ↦ by
        field_simp [(hw₁_pos k).ne', hZ₁_pos.ne'], ← Finset.sum_div]
  change |(Fintype.card Ω : ℝ)⁻¹ * ∑ rs : Ω, Y (quantizedLazyWalk w₁ t k₀ rs) - _| ≤ _
  rw [mean_walk_eq_sum_pmf hm hQ w₁ t k₀ Y, hR_eq]
  have habs_Y : ∀ k, |Y k| ≤ 3 := fun k ↦ by
    have hbd := stage_ratio_bounds (m := m) (N := N) (L := L) hR_le_K hK hg j k
    exact abs_le.mpr ⟨by linarith [hbd.1], hbd.2⟩
  calc |∑ k, (quantizedLazyWalkPMF hm hQ w₁ t k₀).toMeasure.real {k} * Y k -
          ∑ k, (gridWeightMeasure w₁).real {k} * Y k|
      ≤ 3 * tvDist (quantizedLazyWalkPMF hm hQ w₁ t k₀).toMeasure (gridWeightMeasure w₁) :=
        abs_expectation_sub_le_tvDist _ _ habs_Y
    _ ≤ 3 * (2 * η_mix) := mul_le_mul_of_nonneg_left (htv.trans (by linarith)) (by norm_num)
    _ = (6 / 250 : ℝ) * (ε / (K : ℝ)) := by dsimp only [η_mix]; ring
    _ ≤ (1 / 36 : ℝ) * (ε / (K : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ε / (36 * (K : ℝ)) := by ring

private theorem stage_chebyshev_le {m N Q K M_samp t : ℕ}
    (hm : 0 < m) (hQ : 0 < Q) (hK : 0 < K) (hM : 0 < M_samp)
    {R ε L : ℝ} (hε : 0 < ε) (hR_le_K : R ≤ (K : ℝ))
    (hM_ge : 46656 * (K : ℝ) ^ 3 / ε ^ 2 ≤ (M_samp : ℝ))
    (k₀ : Fin m → Fin N)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsGaussianSandwichedLogConcave R g)
    (j : Fin K) :
    let Ω := Fin t → Bool × Fin m × Bool × Fin Q
    let β₁ : ℝ := (j : ℝ) / (K : ℝ)
    let β₂ : ℝ := (((j : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)
    let w₁ : (Fin m → Fin N) → ℝ := fun k ↦ annealedLogConcave β₁ g (centeredGridPoint m L N k)
    let X : Ω → ℝ := fun rs ↦
      annealedLogConcave β₂ g (centeredGridPoint m L N (quantizedLazyWalk w₁ t k₀ rs)) /
        annealedLogConcave β₁ g (centeredGridPoint m L N (quantizedLazyWalk w₁ t k₀ rs))
    let μ : ℝ := (Fintype.card Ω : ℝ)⁻¹ * ∑ rs : Ω, X rs
    let avg : (Fin M_samp → Ω) → ℝ := fun ωs ↦ (M_samp : ℝ)⁻¹ * ∑ s : Fin M_samp, X (ωs s)
    ((Finset.univ.filter fun ωs : Fin M_samp → Ω ↦
        ε / (36 * (K : ℝ)) < |avg ωs - μ|).card : ℝ) /
      (Fintype.card (Fin M_samp → Ω) : ℝ) ≤ (4 * (K : ℝ))⁻¹ := by
  intro Ω β₁ β₂ w₁ X μ avg
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have : Nonempty Ω := inferInstance
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hδ_pos : 0 < ε / (36 * (K : ℝ)) := by positivity
  have hX_bd : ∀ rs : Ω, 0 ≤ X rs ∧ X rs ≤ 3 := fun rs ↦ by
    have hbd := stage_ratio_bounds (m := m) (N := N) (L := L) hR_le_K hK hg j
      (quantizedLazyWalk w₁ t k₀ rs)
    exact ⟨by linarith [hbd.1], hbd.2⟩
  have hcheb := fin_iid_chebyshev_card_le hM X hX_bd hδ_pos
  refine hcheb.trans ?_
  have hden_pos : 0 < (M_samp : ℝ) * (ε / (36 * (K : ℝ))) ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hM_mul : 46656 * (K : ℝ) ^ 3 ≤ (M_samp : ℝ) * ε ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hM_ge (sq_nonneg ε)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne')] at h
  have hcalc : (M_samp : ℝ) * (ε / (36 * (K : ℝ))) ^ 2 =
      ((M_samp : ℝ) * ε ^ 2) / (1296 * (K : ℝ) ^ 2) := by
    field_simp [hK_pos.ne']; ring
  rw [hcalc, le_div_iff₀ (by positivity)]
  calc (3 : ℝ) ^ 2 * (4 * (K : ℝ)) * (1296 * (K : ℝ) ^ 2) = 46656 * (K : ℝ) ^ 3 := by ring
    _ ≤ (M_samp : ℝ) * ε ^ 2 := hM_mul

private theorem assembly_of_params {m nHalf K Q M_samp t : ℕ}
    (hm : 0 < m) (hnHalf : 1 ≤ nHalf) (hK : 0 < K) (hQ : 0 < Q) (hM : 0 < M_samp)
    {R ε S L : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hS : S = (m : ℝ) + R + ε⁻¹ + 1) (hL : L = 4 * S) (hL_pos : 0 < L)
    (hR_le_K : R ≤ (K : ℝ))
    (hstep_eps : (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m *
      (2 * L / ((2 * nHalf + 1 : ℕ) : ℝ)) ≤ ε / 10)
    (ht_ge : (8 * (m : ℝ) * (9 * (K : ℝ) / (2 * L / ((2 * nHalf + 1 : ℕ) : ℝ)) ^ 2 + 1)) *
      (R + (m : ℝ) * ((2 * nHalf + 1 : ℕ) : ℝ) + (ε / (250 * (K : ℝ)))⁻¹) ≤ (t : ℝ))
    (hQ_ge : (t : ℝ) / (ε / (250 * (K : ℝ))) ≤ (Q : ℝ))
    (hM_ge : 46656 * (K : ℝ) ^ 3 / ε ^ 2 ≤ (M_samp : ℝ))
    (hcost_poly : ((K * (M_samp * (2 * t + 1)) : ℕ) : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) * S ^ 60) :
    ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ),
      ∀ g : EuclideanSpace ℝ (Fin m) → ℝ,
        IsGaussianSandwichedLogConcave R g →
        (3 / 4 : ℝ≥0∞) ≤
          M.toOuterMeasure
            {T | (T.cost g : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) * ((m : ℝ) + R + ε⁻¹ + 1) ^ 60 ∧
              |T.eval g - ∫ x, g x| ≤ ε * ∫ x, g x} := by
  classical
  let N : ℕ := 2 * nHalf + 1
  have hN_pos : 0 < N := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstep_tenth : (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m *
      (2 * L / ((2 * nHalf + 1 : ℕ) : ℝ)) ≤ 1 / 10 := hstep_eps.trans (by linarith)
  let k₀ : Fin m → Fin N := fun _ ↦ ⟨nHalf, by omega⟩
  let StepRand := Bool × Fin m × Bool × Fin Q
  let StageRand := Fin M_samp → Fin t → StepRand
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have : Nonempty StepRand := inferInstance
  have : Nonempty StageRand := inferInstance
  let F : (Fin K → StageRand) → QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ :=
    annealedEstimatorDTree m N Q K M_samp t L k₀
  refine ⟨(unifPMF (Fin K → StageRand)).map F, fun g hg ↦ ?_⟩
  let β : ℕ → ℝ := fun j ↦ (j : ℝ) / (K : ℝ)
  let w : ℕ → (Fin m → Fin N) → ℝ := fun j k ↦
    annealedLogConcave (β j) g (centeredGridPoint m L N k)
  let Z : ℕ → ℝ := fun j ↦ ∑ k : Fin m → Fin N, w j k
  let R_true : Fin K → ℝ := fun j ↦ Z (j.val + 1) / Z j.val
  let X_walk : Fin K → (Fin t → StepRand) → ℝ := fun j rs ↦
    w (j.val + 1) (quantizedLazyWalk (w j.val) t k₀ rs) /
      w j.val (quantizedLazyWalk (w j.val) t k₀ rs)
  let μ_walk : Fin K → ℝ := fun j ↦
    (Fintype.card (Fin t → StepRand) : ℝ)⁻¹ * ∑ rs : Fin t → StepRand, X_walk j rs
  let avg_stage : Fin K → StageRand → ℝ := fun j ωs ↦
    (M_samp : ℝ)⁻¹ * ∑ s : Fin M_samp, X_walk j (ωs s)
  let δ : ℝ := ε / (36 * (K : ℝ))
  let Bad : Fin K → StageRand → Prop := fun j ωs ↦ δ < |avg_stage j ωs - μ_walk j|
  have hbad_prob : ∀ j : Fin K,
      ((Finset.univ.filter fun ωs : StageRand ↦ Bad j ωs).card : ℝ) /
          (Fintype.card StageRand : ℝ) ≤ (4 * (K : ℝ))⁻¹ := fun j ↦
    stage_chebyshev_le hm hQ hK hM hε hR_le_K hM_ge k₀ hg j
  refine unifPMF_map_toOuterMeasure_ge_of_union Bad hbad_prob F _ ?_ ?_
  · intro ω hgood
    refine ⟨?_, ?_⟩
    · rw [← hS]
      exact (Nat.cast_le.mpr (cost_annealedEstimatorDTree_le m N Q K M_samp t L k₀ ω g)).trans
        hcost_poly
    · have hR_ge_third : ∀ j : Fin K, (1 / 3 : ℝ) ≤ R_true j := fun j ↦ by
        have hw_pos : ∀ k, 0 < w j.val k := fun k ↦ by
          dsimp only [w]; rw [annealedLogConcave_def]
          exact mul_pos (Real.rpow_pos_of_pos (hg.pos _) _) (Real.exp_pos _)
        have hZ_pos : 0 < Z j.val :=
          Finset.sum_pos (fun k _ ↦ hw_pos k) (Finset.univ_nonempty_iff.mpr ⟨k₀⟩)
        rw [le_div_iff₀ hZ_pos, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact (le_div_iff₀ (hw_pos k)).mp
          (stage_ratio_bounds (m := m) (N := N) (L := L) hR_le_K hK hg j k).1
      have hbias : ∀ j : Fin K, |μ_walk j - R_true j| ≤ δ := fun j ↦
        stage_bias_le hm hnHalf hQ hK hε hL_pos hR_le_K hstep_tenth ht_ge hQ_ge hg j
      have hstage_rel : ∀ j : Fin K,
          |avg_stage j (ω j) - R_true j| ≤ (ε / (6 * (K : ℝ))) * R_true j := fun j ↦ by
        have htri : |avg_stage j (ω j) - R_true j| ≤ 2 * δ := by
          have h := (abs_add_le (avg_stage j (ω j) - μ_walk j) (μ_walk j - R_true j)).trans
            (add_le_add (not_lt.mp (hgood j)) (hbias j))
          rw [sub_add_sub_cancel] at h; linarith
        have h2δ : 2 * δ = (ε / (6 * (K : ℝ))) * (1 / 3) := by dsimp only [δ]; ring
        exact (h2δ ▸ htri).trans (mul_le_mul_of_nonneg_left (hR_ge_third j) (by positivity))
      have hprod_err := abs_prod_sub_le_of_rel_err hK hε hε1
        (fun j ↦ lt_of_lt_of_le (by norm_num) (hR_ge_third j)) hstage_rel
      have hZ_all : ∀ j : ℕ, 0 < Z j := fun j ↦
        Finset.sum_pos (fun k _ ↦ by
          dsimp only [w]; rw [annealedLogConcave_def]
          exact mul_pos (Real.rpow_pos_of_pos (hg.pos _) _) (Real.exp_pos _))
          (Finset.univ_nonempty_iff.mpr ⟨k₀⟩)
      have hZ0_eq : Z 0 = (∑ a : Fin N, Real.exp (-(centeredGridCoord L N a) ^ 2 / 2)) ^ m := by
        dsimp only [Z, w, β]; simp_rw [Nat.cast_zero, zero_div, annealedLogConcave_zero]
        exact sum_exp_neg_norm_sq_centeredGridPoint m L N
      have hZK_eq : Z K = ∑ k : Fin m → Fin N, g (centeredGridPoint m L N k) := by
        dsimp only [Z, w, β]; simp_rw [div_self hK_real_pos.ne', annealedLogConcave_one]
      let S_grid : ℝ := (2 * L / (N : ℝ)) ^ m * ∑ k : Fin m → Fin N, g (centeredGridPoint m L N k)
      have hS_eq : S_grid = (2 * L / (N : ℝ)) ^ m * Z 0 * ∏ j : Fin K, R_true j := by
        dsimp only [S_grid]; rw [← hZK_eq, ← prod_telescoping_ratios hZ_all, mul_assoc]
      have hE_eq : (F ω).eval g =
          (2 * L / (N : ℝ)) ^ m * Z 0 * ∏ j : Fin K, avg_stage j (ω j) := by
        dsimp only [F]; rw [eval_annealedEstimatorDTree, ← hZ0_eq]
      have hfactor_pos : 0 ≤ (2 * L / (N : ℝ)) ^ m * Z 0 :=
        mul_nonneg (pow_nonneg (by positivity) m) (hZ_all 0).le
      have hE_S : |(F ω).eval g - S_grid| ≤ (ε / 3) * S_grid := by
        rw [hE_eq, hS_eq, ← mul_sub, abs_mul, abs_of_nonneg hfactor_pos]
        exact (mul_le_mul_of_nonneg_left hprod_err hfactor_pos).trans_eq (by ring)
      exact combine_rel_err_third hε hε1 hg.integral_pos
        (hg.abs_gridSum_sub_integral_le hN_pos hR hε hε1 (by rw [hL, hS]) hstep_eps) hE_S
  · have hKinv : (K : ℝ) * (4 * (K : ℝ))⁻¹ = 1 / 4 := by field_simp [hK_real_pos.ne']
    linarith

end StageAnalysis

/-- Positive-dimension Lovász–Vempala randomized log-concave integration theorem: there exist
universal constants $C, d \in \mathbb{N}$ such that for every dimension $m > 0$, envelope radius
$R \ge 0$, and accuracy $\varepsilon \in (0, 1]$, there is a randomized adaptive query decision
tree achieving relative error at most $\varepsilon$ with probability at least $3/4$ and query
cost at most $(C + 1)(m + R + \varepsilon^{-1} + 1)^d$ uniformly over all $R$-Gaussian-sandwiched
log-concave densities on $\mathbb{R}^m$. -/
theorem lovasz_vempala_logConcave_integration_pos :
    ∃ (C d : ℕ),
      ∀ (m : ℕ) (R ε : ℝ), 0 < m → 0 ≤ R → 0 < ε → ε ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ),
          ∀ g : EuclideanSpace ℝ (Fin m) → ℝ,
            IsGaussianSandwichedLogConcave R g →
            (3 / 4 : ℝ≥0∞) ≤
              M.toOuterMeasure
                {T | (T.cost g : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * ((m : ℝ) + R + ε⁻¹ + 1) ^ d ∧
                  |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := by
  refine ⟨0, 60, fun m R ε hm hR hε hε1 ↦ ?_⟩
  set S : ℝ := (m : ℝ) + R + ε⁻¹ + 1 with hS_def
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hinv_ge1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hS_ge3 : 3 ≤ S := by linarith
  have hS_pos : 0 < S := by linarith
  set L : ℝ := 4 * S with hL_def
  have hL_pos : 0 < L := by positivity
  set nHalf : ℕ := Nat.ceil (250 * S ^ 5) + 1 with hnHalf_def
  have hnHalf_ge1 : 1 ≤ nHalf := Nat.succ_le_succ (Nat.zero_le _)
  have hnHalf_bd := ceil_add_one_bounds (show 0 ≤ 250 * S ^ 5 by positivity)
  set N : ℕ := 2 * nHalf + 1 with hN_def
  have hN_pos : 0 < N := by omega
  have hN_eq : (N : ℝ) = 2 * ((Nat.ceil (250 * S ^ 5) + 1 : ℕ) : ℝ) + 1 := by
    rw [hN_def, hnHalf_def]; push_cast; ring
  have hN_ge : 500 * S ^ 5 ≤ (N : ℝ) := by linarith [hnHalf_bd.1]
  have hN_le : (N : ℝ) ≤ 505 * S ^ 5 := by
    have hS5_ge1 : 1 ≤ S ^ 5 := one_le_pow₀ (by linarith)
    linarith [hnHalf_bd.2]
  have hstep_eps := step_bound_of_params hm hN_pos hR hε hε1 hS_def hL_def hN_ge
  set K : ℕ := Nat.ceil R + 1 with hK_def
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK_bd := ceil_add_one_bounds hR
  have hR_le_K : R ≤ (K : ℝ) := by rw [hK_def]; exact hK_bd.1
  have hK_le_2S : (K : ℝ) ≤ 2 * S := by rw [hK_def]; linarith [hK_bd.2]
  set C_P_uni : ℝ := 9 * (K : ℝ) / (2 * L / (N : ℝ)) ^ 2 + 1 with hCP_def
  set η_mix : ℝ := ε / (250 * (K : ℝ)) with hη_def
  set γ_uni : ℝ := (8 * (m : ℝ) * C_P_uni)⁻¹ with hγ_def
  have harg_nn : 0 ≤ γ_uni⁻¹ * (R + (m : ℝ) * (N : ℝ) + η_mix⁻¹) := by
    rw [hγ_def, inv_inv, hCP_def, hη_def]; positivity
  set t : ℕ := Nat.ceil (γ_uni⁻¹ * (R + (m : ℝ) * (N : ℝ) + η_mix⁻¹)) + 1 with ht_def
  have ht_bd := ceil_add_one_bounds harg_nn
  set Q : ℕ := Nat.ceil ((t : ℝ) / η_mix) + 1 with hQ_def
  have hQ_pos : 0 < Q := Nat.succ_pos _
  have hQ_ge : (t : ℝ) / (ε / (250 * (K : ℝ))) ≤ (Q : ℝ) := by
    rw [← hη_def, hQ_def]
    exact (ceil_add_one_bounds (show 0 ≤ (t : ℝ) / η_mix by rw [hη_def]; positivity)).1
  set M_samp : ℕ := Nat.ceil (46656 * (K : ℝ) ^ 3 / ε ^ 2) + 1 with hM_def
  have hMsamp_pos : 0 < M_samp := Nat.succ_pos _
  have hMsamp_bd := ceil_add_one_bounds (show 0 ≤ 46656 * (K : ℝ) ^ 3 / ε ^ 2 by positivity)
  have ht_ge' :
      (8 * (m : ℝ) * (9 * (K : ℝ) / (2 * L / ((2 * nHalf + 1 : ℕ) : ℝ)) ^ 2 + 1)) *
        (R + (m : ℝ) * ((2 * nHalf + 1 : ℕ) : ℝ) + (ε / (250 * (K : ℝ)))⁻¹) ≤ (t : ℝ) := by
    have h : γ_uni⁻¹ * (R + (m : ℝ) * (N : ℝ) + η_mix⁻¹) ≤ (t : ℝ) := by rw [ht_def]; exact ht_bd.1
    rw [hγ_def, inv_inv, hCP_def, hη_def, hN_def] at h; exact h
  exact assembly_of_params hm hnHalf_ge1 hK_pos hQ_pos hMsamp_pos hR hε hε1 hS_def hL_def hL_pos
    hR_le_K hstep_eps ht_ge' hQ_ge (by rw [hM_def]; exact hMsamp_bd.1)
    (cost_poly_bound_of_params hR hε hS_ge3 (by linarith) (by linarith) (by linarith) hL_def hN_le
      hK_real_pos hK_le_2S hCP_def hη_def hγ_def (by rw [ht_def]; exact ht_bd.2)
      (by rw [hM_def]; exact hMsamp_bd.2))

end MeasureTheory
