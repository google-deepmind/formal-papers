module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLindebergCore
public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolventBounds
public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolvent
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeTruncation
import PaperLib.Probability.RandomMatrixUniversality.TraceNormBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Stage-A Edge Lindeberg Comparison (`H₁ ↔ H̃`)

standard Lean axioms Stage-A Lindeberg comparison between a bounded real symmetric asymptotic
Wigner matrix
`(H₁, P₁)` and its exact 2-point moment-matching ensemble `twoPointEnsembleMeasure S M₃`:

1. `integral_edgeImTrace_pow_lindeberg_le`: `L^p` comparison for `edgeImTrace` outside the
   semicircle edge (`2 + N^(-2/3 + 10 δ) ≤ |E| ≤ 8 √c₂ + 1`) via weighted discrete Grönwall.
2. `no_outliers_of_lindeberg`: transfer of the no-outliers probability bound from the 2-point
   ensemble to `H₁` via grid covering, Markov's inequality, and `TraceNormBound`.
3. `integral_im_trace_lindeberg_le`: bulk-tail Lindeberg comparison for `edgeImTrace` at scale
   `η₀ = N^(-2/3)` near the spectral edge `2`.
4. `edgeCutoff_lindeberg_compare`: Stage-A comparison for `twEdgeCut₁ ∘ edgeResolventInt` at
   sub-microscopic scale `η₂ = N^(-2/3 - γ_η)` via vertical resolvent extension.
-/

public section
noncomputable section

open Finset Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Shared Telescoping, Grönwall, and Local-Law Perturbation Helpers -/

section StageAHelpers

private lemma im_sub_le_of_norm_sub {z w : ℂ} {b : ℝ} (h : ‖z - w‖ ≤ b) : z.im - w.im ≤ b :=
  ((le_abs_self _).trans (Complex.sub_im z w ▸ Complex.abs_im_le_norm (z - w))).trans h

private lemma exists_eigenvalue_eq_eigenvalues₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin N))) :
    ∃ j : Fin N, hA.eigenvalues j = hA.eigenvalues₀ k := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  exact ⟨e k, by change hA.eigenvalues₀ (e.symm (e k)) = _; rw [Equiv.symm_apply_apply]⟩

private lemma symmMatrixOfCoords_update_eq_add_sub {N : ℕ} (x : GoeUpTri N → ℝ)
    (p : GoeUpTri N) (s : ℝ) :
    symmMatrixOfCoords (Function.update x p s) =
      symmMatrixOfCoords x + (s - x p) • Matrix.symmElementary p.val.1 p.val.2 := by
  have hx : symmMatrixOfCoords x =
      symmMatrixOfCoords (Function.update x p 0) +
          (x p) • Matrix.symmElementary p.val.1 p.val.2 := by
    conv_lhs => rw [show x = Function.update x p (x p) by simp]
    exact symmMatrixOfCoords_update x p (x p)
  rw [symmMatrixOfCoords_update, hx, add_assoc, ← add_smul, add_sub_cancel]

private lemma iteratedDeriv_update_eq {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ → ℝ)
    (x : GoeUpTri N → ℝ) (p : GoeUpTri N) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ F (symmMatrixOfCoords (Function.update x p s))) t =
      iteratedDeriv k
        (fun s ↦ F (symmMatrixOfCoords x +
            s • Matrix.symmElementary p.val.1 p.val.2)) (t - x p) := by
  have heq : (fun s ↦ F (symmMatrixOfCoords (Function.update x p s))) =
      fun s ↦ (fun u ↦ F (symmMatrixOfCoords x + u • Matrix.symmElementary p.val.1 p.val.2))
        (s - x p) := funext fun s ↦ by rw [symmMatrixOfCoords_update_eq_add_sub]
  rw [heq]
  exact congr_fun (iteratedDeriv_comp_sub_const k
    (fun u ↦ F (symmMatrixOfCoords x + u • Matrix.symmElementary p.val.1 p.val.2)) (x p)) t

private lemma sum_range_equiv_eq {α : Type*} [Fintype α] (e : Fin (Fintype.card α) ≃ α)
    (f : α → ℝ) :
    ∑ k ∈ range (Fintype.card α), (if h : k < Fintype.card α then f (e ⟨k, h⟩) else 0) =
      ∑ q : α, f q := by
  rw [← Fin.sum_univ_eq_sum_range]; simpa using Equiv.sum_comp e f

private lemma sum_upperTri_diag_offDiag_le {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ q : GoeUpTri N, (if q.val.1 = q.val.2 then a * (N : ℝ) ^ (-(3 : ℝ) / 2)
      else b * (N : ℝ) ^ (-(2 : ℝ))) ≤ a + b := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hdiag_card : ((Finset.univ.filter fun q : GoeUpTri N ↦ q.val.1 = q.val.2).card : ℝ) ≤ N := by
    have hc : (Finset.univ.filter fun q : GoeUpTri N ↦ q.val.1 = q.val.2).card ≤
        (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ q.val.1) (fun _ _ ↦ Finset.mem_univ _) ?_
      intro q₁ hq₁ q₂ hq₂ heq
      exact Subtype.ext (Prod.ext heq
        ((Finset.mem_filter.mp hq₁).2.symm.trans (heq.trans (Finset.mem_filter.mp hq₂).2)))
    simpa using (Nat.cast_le (α := ℝ).mpr hc)
  have hoff_card : ((Finset.univ.filter fun q : GoeUpTri N ↦ ¬q.val.1 = q.val.2).card : ℝ) ≤
      (N : ℝ) ^ 2 := by
    have hc : (Finset.univ.filter fun q : GoeUpTri N ↦ ¬q.val.1 = q.val.2).card ≤ N * N :=
      (Finset.card_filter_le _ _).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
    exact_mod_cast (by simpa [sq] using hc : _ ≤ N ^ 2)
  have h1 : ((Finset.univ.filter fun q : GoeUpTri N ↦ q.val.1 = q.val.2).card : ℝ) *
      (a * (N : ℝ) ^ (-(3 : ℝ) / 2)) ≤ a := by
    calc _ ≤ (N : ℝ) * (a * (N : ℝ) ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hdiag_card (by positivity)
      _ = a * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
      _ = a * (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)) ha
      _ = a := mul_one a
  have h2 : ((Finset.univ.filter fun q : GoeUpTri N ↦ ¬q.val.1 = q.val.2).card : ℝ) *
      (b * (N : ℝ) ^ (-(2 : ℝ))) ≤ b := by
    calc _ ≤ (N : ℝ) ^ 2 * (b * (N : ℝ) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hoff_card (by positivity)
      _ = b * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ))) := by
          rw [← Real.rpow_natCast (N : ℝ) 2]; push_cast; ring
      _ = b := by rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]
  linarith

private lemma measureReal_good_compl_le {N : ℕ} (ν : GoeUpTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] {Good_WLL : Set (GoeUpTri N → ℝ)} {B r : ℝ}
    (hB : ∀ p, ∀ᵐ t ∂(ν p), |t| ≤ B) (hWLL : (Measure.pi ν).real Good_WLLᶜ ≤ r) :
    (Measure.pi ν).real (Good_WLL ∩ {x | ∀ q : GoeUpTri N, |x q| ≤ B})ᶜ ≤ r := by
  have hae : ∀ᵐ x ∂(Measure.pi ν), ∀ q : GoeUpTri N, |x q| ≤ B :=
    ae_all_iff.mpr fun q ↦ (measurePreserving_eval ν q).quasiMeasurePreserving.ae (hB q)
  have h0 : (Measure.pi ν).real {x | ¬ ∀ q : GoeUpTri N, |x q| ≤ B} = 0 := by
    rw [Measure.real_def, ae_iff.mp hae, ENNReal.toReal_zero]
  rw [Set.compl_inter]
  calc (Measure.pi ν).real (Good_WLLᶜ ∪ {x | ¬ ∀ q : GoeUpTri N, |x q| ≤ B})
      ≤ (Measure.pi ν).real Good_WLLᶜ + (Measure.pi ν).real {x | ¬ ∀ q : GoeUpTri N, |x q| ≤ B} :=
        measureReal_union_le _ _
    _ ≤ r + 0 := add_le_add hWLL h0.le
    _ = r := add_zero r

private lemma hybridCoordMeasure_props {N : ℕ} {μ₁ μ₂ : GoeUpTri N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (μ₁ p)] [∀ p, IsProbabilityMeasure (μ₂ p)]
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) (S : Matrix (Fin N) (Fin N) ℝ) {B : ℝ}
    (hB₁ : ∀ p, ∀ᵐ t ∂(μ₁ p), |t| ≤ B) (hB₂ : ∀ p, ∀ᵐ t ∂(μ₂ p), |t| ≤ B)
    (hm₁ : ∀ p, ∫ t, t ∂(μ₁ p) = 0 ∧ ∫ t, t ^ 2 ∂(μ₁ p) = S p.val.1 p.val.2)
    (hm₂ : ∀ p, ∫ t, t ∂(μ₂ p) = 0 ∧ ∫ t, t ^ 2 ∂(μ₂ p) = S p.val.1 p.val.2) :
    hybridCoordMeasure μ₁ μ₂ e 0 = μ₁ ∧
    hybridCoordMeasure μ₁ μ₂ e (Fintype.card (GoeUpTri N)) = μ₂ ∧
    (∀ γ p, IsProbabilityMeasure (hybridCoordMeasure μ₁ μ₂ e γ p)) ∧
    (∀ γ p, ∀ᵐ t ∂(hybridCoordMeasure μ₁ μ₂ e γ p), |t| ≤ B) ∧
    (∀ γ p, ∫ t, t ∂(hybridCoordMeasure μ₁ μ₂ e γ p) = 0) ∧
    (∀ γ p, ∫ t, t ^ 2 ∂(hybridCoordMeasure μ₁ μ₂ e γ p) = S p.val.1 p.val.2) := by
  refine ⟨funext fun p ↦ by rw [hybridCoordMeasure_def]; simp,
    funext fun p ↦ by rw [hybridCoordMeasure_def]; simp [(e.symm p).isLt],
    fun γ p ↦ by rw [hybridCoordMeasure_def]; split_ifs <;> infer_instance,
    fun γ p ↦ by rw [hybridCoordMeasure_def]; split_ifs <;> [exact hB₂ p; exact hB₁ p],
    fun γ p ↦ by rw [hybridCoordMeasure_def]; split_ifs <;> [exact (hm₂ p).1; exact (hm₁ p).1],
    fun γ p ↦ by rw [hybridCoordMeasure_def]; split_ifs <;> [exact (hm₂ p).2; exact (hm₁ p).2]⟩

private lemma exists_stageA_threshold {c₁ c₂ c₃ φ M₄ E₀ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 4)
    (hE₀ : 0 ≤ E₀) (hD : 0 < D) :
    let β : ℝ := min (1 / 24) (φ / 4)
    let C_sup : ℝ := (c₂ + M₄) / (2 * c₁) + Real.sqrt c₂
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      (C_sup / Real.sqrt N ≤ 2 * (N : ℝ) ^ (-φ)) ∧
      (64 * (N : ℝ) ^ (-φ) ≤ (N : ℝ) ^ (-β)) ∧
      (2 ≤ (N : ℝ) ^ (1 / 4 - β)) ∧
      (4 ≤ (N : ℝ) ^ (β / 4)) ∧
      (∀ (S : Matrix (Fin N) (Fin N) ℝ) (ν : GoeUpTri N → Measure ℝ)
        [∀ p, IsProbabilityMeasure (ν p)],
        S.IsSymm → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (∀ p, ∀ᵐ t ∂(ν p), |t| ≤ 2 * (N : ℝ) ^ (-φ)) →
        (∀ p, ∫ t, t ∂(ν p) = 0) → (∀ p, ∫ t, t ^ 2 ∂(ν p) = S p.val.1 p.val.2) →
        (Measure.pi ν).real {x | ¬ ∀ z : ℂ, |z.re| ≤ E₀ → (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ z.im →
          z.im ≤ 10 →
          (∀ i j : Fin N, ‖(symmMatrixOfCoords x - z • 1)⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ (N : ℝ) ^ (-β)) ∧
          ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
            resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (-β)} ≤ (N : ℝ) ^ (-D)) := by
  intro β C_sup
  have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 24 := min_le_left _ _; have hβ2 : β ≤ φ / 4 := min_le_right _ _
  obtain ⟨N_wll, hN_wll⟩ := measureReal_weak_local_law_pi_bad_le hc₁ hc₁₂ hc₃ hφ0
    (by linarith : φ < 1 / 2) (B₀ := 2) (by norm_num) hE₀ (γ := (2 : ℝ) / 3) (η_max := 10)
    (by norm_num) (by norm_num) hD
  rw [show min ((1 - (2 : ℝ) / 3) / 8) (φ / 4) = β by dsimp only [β]; norm_num,
    show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring] at hN_wll
  have hC1 := (tendsto_rpow_atTop (show 0 < 1 / 2 - φ by linarith)).eventually_ge_atTop
    (C_sup / 2 + 1)
  have hC2 := (tendsto_rpow_atTop (show 0 < φ - β by linarith)).eventually_ge_atTop (64 : ℝ)
  have hC3 := (tendsto_rpow_atTop (show 0 < 1 / 4 - β by linarith)).eventually_ge_atTop (2 : ℝ)
  have hC4 := (tendsto_rpow_atTop (show 0 < β / 4 by positivity)).eventually_ge_atTop (4 : ℝ)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp ((hC1.and hC2).and (hC3.and hC4))
  refine ⟨max N_wll (max 1 (Nat.ceil X₀)), (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro N hN
  have hN1_nat : 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1_nat
  have hNX : X₀ ≤ (N : ℝ) := (Nat.le_ceil X₀).trans
    (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  obtain ⟨⟨h1N, h2N⟩, ⟨h3N, h4N⟩⟩ := hX₀ (N : ℝ) hNX
  refine ⟨?_, ?_, h3N, h4N, hN_wll ((le_max_left _ _).trans hN)⟩
  · rw [Real.sqrt_eq_rpow, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
    calc C_sup = 2 * (C_sup / 2) := by ring
      _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2 - φ) := by linarith
      _ = 2 * (N : ℝ) ^ (-φ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
  · exact (mul_le_mul_of_nonneg_right h2N (by positivity)).trans_eq
      (by rw [← Real.rpow_add hNpos]; congr 1; ring)

private lemma eta_ext_lo {N : ℕ} (hN1 : (1 : ℝ) ≤ N) {δ E : ℝ} (hδ : 0 < δ)
    (hE : 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E|) :
    (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ) := by
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have h1 : ((N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ)) ^ ((1 : ℝ) / 4) ≤ (|E| - 2) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rw [← Real.rpow_mul hNpos.le] at h1
  refine (Real.rpow_le_rpow_of_exponent_le hN1 (show -(2 : ℝ) / 3 ≤
    (-(2 : ℝ) / 3 + 10 * δ) * (1 / 4) + (-(1 : ℝ) / 2 - δ) by linarith)).trans ?_
  rw [Real.rpow_add hNpos]; exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma im_msc_near_two_le {N : ℕ} (hN1 : (1 : ℝ) ≤ N) {γ₂ β E : ℝ}
    (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1 / 6) (h2N : 2 ≤ (N : ℝ) ^ (1 / 4 - β))
    (hE : |E - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂)) :
    |E| ≤ 3 ∧
    (resolventTransform (semicircleReal 0 1) (⟨E, (N : ℝ) ^ (-(2 : ℝ) / 3)⟩ : ℂ)).im ≤
      (N : ℝ) ^ (-β) := by
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  set r : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂); set η : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  have hη : 0 < η := Real.rpow_pos_of_pos hNpos _
  have hηr : η ≤ r := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hE_abs := abs_le.mp (hE.trans hr1)
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  set z : ℂ := ⟨E, η⟩; set m := resolventTransform (semicircleReal 0 1) z; set w : ℂ := 2 * m + z
  have hsq : w ^ 2 = z ^ 2 - 4 := by
    linear_combination 4 * resolventTransform_semicircleReal_sq_add_mul_add_one (z := z) hη
  have hz1 : ‖z - 2‖ ≤ 2 * r := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    have hre : |(z - 2).re| ≤ r := by simp only [Complex.sub_re, Complex.re_ofNat, z]; exact hE
    have him : |(z - 2).im| = η := by simp [z, abs_of_pos hη]
    linarith)
  have hz2 : ‖z + 2‖ ≤ 6 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    have hre : |(z + 2).re| ≤ 5 := by
      simp only [Complex.add_re, Complex.re_ofNat, z, abs_le]; constructor <;> linarith
    have him : |(z + 2).im| ≤ 1 := by simp [z, abs_of_pos hη]; linarith
    linarith)
  have hw_sq : ‖w‖ ^ 2 ≤ 16 * r := by
    have h1 : ‖w‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
      rw [← norm_pow, hsq, show z ^ 2 - 4 = (z - 2) * (z + 2) by ring, norm_mul]
    rw [h1]; nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
  have hw_le : ‖w‖ ≤ 4 * Real.sqrt r := by
    rw [← Real.sqrt_sq (norm_nonneg w)]
    refine (Real.sqrt_le_sqrt hw_sq).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have h2m : 2 * m.im ≤ ‖w‖ :=
    (by simp [w, z]; linarith : 2 * m.im ≤ w.im).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  have hm_le : m.im ≤ 2 * Real.sqrt r := by linarith
  refine hm_le.trans ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
  have h1 : (N : ℝ) ^ ((-(2 : ℝ) / 3 + γ₂) * (1 / 2)) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  calc 2 * (N : ℝ) ^ ((-(2 : ℝ) / 3 + γ₂) * (1 / 2))
      ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h1 zero_le_two
    _ ≤ (N : ℝ) ^ (1 / 4 - β) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h2N (by positivity)
    _ = (N : ℝ) ^ (-β) := by rw [← Real.rpow_add hNpos]; congr 1; ring

private def wllGoodSet (N : ℕ) (E₀ β : ℝ) : Set (GoeUpTri N → ℝ) :=
  {x | ∀ z : ℂ, |z.re| ≤ E₀ → (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ z.im → z.im ≤ 10 →
    (∀ i j : Fin N, ‖(symmMatrixOfCoords x - z • 1)⁻¹ i j -
      (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ (N : ℝ) ^ (-β)) ∧
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
      resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (-β)}

private lemma rankTwo_good_resolvent_bounds {N : ℕ} {x : GoeUpTri N → ℝ} {E₀ β φ E η : ℝ}
    (hE : |E| ≤ E₀) (hη_lo : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ η) (hη_hi : η ≤ 10) (hη_pos : 0 < η)
    (hβ_le1 : (N : ℝ) ^ (-β) ≤ 1) (h64 : 64 * (N : ℝ) ^ (-φ) ≤ (N : ℝ) ^ (-β))
    (hIm_msc : (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im ≤ (N : ℝ) ^ (-β))
    (hx_wll : x ∈ wllGoodSet N E₀ β)
    (hx_B : ∀ q : GoeUpTri N, |x q| ≤ 2 * (N : ℝ) ^ (-φ))
    (p : GoeUpTri N) {t : ℝ} (ht : t ∈ Icc (-(2 * (N : ℝ) ^ (-φ))) (2 * (N : ℝ) ^ (-φ))) :
    let A := symmMatrixOfCoords x; let u := t - x p
    let G := (A + u • Matrix.symmElementary p.val.1 p.val.2 - (⟨E, η⟩ : ℂ) • 1)⁻¹
    (∀ a ∈ ({p.val.1, p.val.2} : Finset (Fin N)), ∀ b ∈ ({p.val.1, p.val.2} : Finset (Fin N)),
      ‖G a b‖ ≤ 4) ∧
    (∀ a ∈ ({p.val.1, p.val.2} : Finset (Fin N)), (G a a).im ≤ 3 * (N : ℝ) ^ (-β)) ∧
    |edgeImTrace (A + u • Matrix.symmElementary p.val.1 p.val.2) E η - edgeImTrace A E η| ≤
      3 * (N : ℝ) ^ (-β) := by
  intro A u G
  set z : ℂ := ⟨E, η⟩; set G0 := (A - z • 1)⁻¹
  have hA : A.IsHermitian := symmMatrixOfCoords_isHermitian x
  have hz_wll := (hx_wll z (by simpa [z] using hE) (by simpa [z] using hη_lo)
    (by simpa [z] using hη_hi)).1
  have hm_lt1 : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
    (tw_norm_resTrans_sc_lt_one₁ (z := z) hη_pos).le
  have hG0_le2 (a b : Fin N) : ‖G0 a b‖ ≤ 2 := by
    have h1 := hz_wll a b
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at h1
      calc ‖G0 a a‖ = ‖(G0 a a - resolventTransform (semicircleReal 0 1) z) +
              resolventTransform (semicircleReal 0 1) z‖ := by ring_nf
        _ ≤ ‖G0 a a - resolventTransform (semicircleReal 0 1) z‖ +
              ‖resolventTransform (semicircleReal 0 1) z‖ := norm_add_le _ _
        _ ≤ (N : ℝ) ^ (-β) + 1 := add_le_add h1 hm_lt1
        _ ≤ 2 := by linarith
    · simp only [hab, ite_false, sub_zero] at h1; linarith
  have hG0_im (a : Fin N) : (G0 a a).im ≤ 2 * (N : ℝ) ^ (-β) := by
    have h1 := hz_wll a a; simp only [ite_true] at h1
    linarith [im_sub_le_of_norm_sub h1]
  have hu_le : |u| ≤ 4 * (N : ℝ) ^ (-φ) := by
    calc |t - x p| ≤ |t| + |x p| := abs_sub _ _
      _ ≤ 2 * (N : ℝ) ^ (-φ) + 2 * (N : ℝ) ^ (-φ) := add_le_add (abs_le.mpr ht) (hx_B p)
      _ = 4 * (N : ℝ) ^ (-φ) := by ring
  have huK : 2 * |u| * (2 : ℝ) ≤ 1 / 2 := by linarith
  have hstab := rankTwo_resolvent_stability hA p.val.1 p.val.2 (z := z) (by simp [z, hη_pos.ne'])
    (K := 2) (by norm_num) (fun a _ b _ ↦ hG0_le2 a b) huK
  refine ⟨fun a ha b hb ↦ (hstab.1 a ha b hb).trans_eq (by norm_num),
    fun a ha ↦ by linarith [im_sub_le_of_norm_sub (hstab.2 a ha a ha), hG0_im a], ?_⟩
  have hsub := abs_edgeImTrace_sub_le hA p.val.1 p.val.2 hη_pos (K := 2) (by norm_num)
    (fun a _ b _ ↦ hG0_le2 a b) huK
  have hmax : max (G0 p.val.1 p.val.1).im (G0 p.val.2 p.val.2).im ≤ 2 * (N : ℝ) ^ (-β) :=
    max_le (hG0_im p.val.1) (hG0_im p.val.2)
  have hnn_in : 0 ≤
      max (G0 p.val.1 p.val.1).im (G0 p.val.2 p.val.2).im + 4 * |u| * (2 : ℝ) ^ 2 := by
    have hi : 0 ≤ max (G0 p.val.1 p.val.1).im (G0 p.val.2 p.val.2).im :=
      (hA.im_inv_sub_smul_one_apply_self_pos (z := z) hη_pos p.val.1).le.trans (le_max_left _ _)
    have h2 : 0 ≤ 4 * |u| * (2 : ℝ) ^ 2 := by positivity
    linarith
  exact hsub.trans ((mul_le_mul (by linarith) (by linarith) hnn_in zero_le_one).trans_eq
    (one_mul _))

private lemma hybrid_lindeberg_const_compare {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} {H₁ : Ω₁ → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ φ M₄ D : ℝ}
    (hN : 1 ≤ N) (hW₁ : IsAsymptoticWignerMatrix H₁ P₁ c₁ c₂ c₃)
    (hreal₁ : IsRealSymmetricEnsemble H₁) (hM₄ : 0 < M₄)
    (hB₁ : ∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ 2 * (N : ℝ) ^ (-φ))
    (h4₁ : ∀ i j : Fin N, ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁ ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ)))
    (hCsup_B : ((c₂ + M₄) / (2 * c₁) + Real.sqrt c₂) / Real.sqrt N ≤ 2 * (N : ℝ) ^ (-φ))
    {Good_WLL : Set (GoeUpTri N → ℝ)}
    (hWLL : ∀ (ν : GoeUpTri N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)],
      (∀ p, ∀ᵐ t ∂(ν p), |t| ≤ 2 * (N : ℝ) ^ (-φ)) →
      (∀ p, ∫ t, t ∂(ν p) = 0) →
      (∀ p, ∫ t, t ^ 2 ∂(ν p) = ∫ ω, ‖H₁ ω p.val.1 p.val.2‖ ^ 2 ∂P₁) →
      (Measure.pi ν).real Good_WLLᶜ ≤ (N : ℝ) ^ (-D))
    {F : Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hF_cd : ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ∀ p : GoeUpTri N,
      ContDiff ℝ 4 (fun s : ℝ ↦ F (A + s • Matrix.symmElementary p.val.1 p.val.2)))
    (hF_cont : Continuous (fun x : GoeUpTri N → ℝ ↦ F (symmMatrixOfCoords x)))
    (hF_bd : ∃ C_F : ℝ, ∀ x : GoeUpTri N → ℝ, |F (symmMatrixOfCoords x)| ≤ C_F)
    {M_good M_det : ℝ} (hMg_nn : 0 ≤ M_good) (hMd_nn : 0 ≤ M_det)
    (hbd_good : ∀ x ∈ Good_WLL, (∀ q : GoeUpTri N, |x q| ≤ 2 * (N : ℝ) ^ (-φ)) →
      ∀ p : GoeUpTri N, let r := if p.val.1 = p.val.2 then 2 else 3
      ∀ t ∈ Icc (-(2 * (N : ℝ) ^ (-φ))) (2 * (N : ℝ) ^ (-φ)),
        |iteratedDeriv (r + 1)
          (fun s ↦ F (symmMatrixOfCoords x + s • Matrix.symmElementary p.val.1 p.val.2))
          (t - x p)| ≤ M_good)
    (hbd_det : ∀ (x : GoeUpTri N → ℝ) (p : GoeUpTri N),
      let r := if p.val.1 = p.val.2 then 2 else 3
      ∀ t ∈ Icc (-(2 * (N : ℝ) ^ (-φ))) (2 * (N : ℝ) ^ (-φ)),
        |iteratedDeriv (r + 1)
          (fun s ↦ F (symmMatrixOfCoords x + s • Matrix.symmElementary p.val.1 p.val.2))
          (t - x p)| ≤ M_det) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H₁ ω i j‖ ^ 2 ∂P₁
    let M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H₁ ω i j).re ^ 3 ∂P₁
    let C_sup : ℝ := (c₂ + M₄) / (2 * c₁) + Real.sqrt c₂
    |∫ ω, F (H₁ ω) ∂P₁ - ∫ x, F (symmMatrixOfCoords x) ∂twoPointEnsembleMeasure S M₃| ≤
      ((C_sup ^ 3 + (c₂ + M₄) / 2) / 6 + (C_sup ^ 4 + M₄) / 24) *
        (M_good + M_det * (N : ℝ) ^ (-D)) := by
  intro S M₃ C_sup
  obtain ⟨hprob₁, hprob₂, _, _, _, _, _, hm₁, hm₂, hmom_eq, hB₁_sup, hB₂_sup, hm₃_bd, hm₄_bd⟩ :=
    wigner_twoPoint_moment_package hN hW₁ hreal₁ hM₄ hB₁ h4₁
  set μ₁ : GoeUpTri N → Measure ℝ := fun p ↦
    if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
    else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
  set μ₂ : GoeUpTri N → Measure ℝ := wignerCoordMeasure H₁ P₁
  have _ : ∀ p, IsProbabilityMeasure (μ₁ p) := hprob₁
  have _ : ∀ p, IsProbabilityMeasure (μ₂ p) := hprob₂
  set B : ℝ := 2 * (N : ℝ) ^ (-φ)
  have hB₁_B (p : GoeUpTri N) : ∀ᵐ t ∂(μ₁ p), |t| ≤ B := by
    filter_upwards [hB₁_sup p] with t ht; exact ht.trans hCsup_B
  let e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N := (Fintype.equivFin (GoeUpTri N)).symm
  let M : ℕ := Fintype.card (GoeUpTri N)
  obtain ⟨hhyb0, hhybM, hhyb_prob, hhyb_B, hhyb_mean, hhyb_var⟩ :=
    hybridCoordMeasure_props e S hB₁_B hB₂_sup hm₁ hm₂
  obtain ⟨C_F, hCF⟩ := hF_bd
  have hF_int (γ : ℕ) (_ : γ ≤ M) :
      Integrable (fun x : GoeUpTri N → ℝ ↦ F (symmMatrixOfCoords x))
        (Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)) := by
    have _ : ∀ p, IsProbabilityMeasure (hybridCoordMeasure μ₁ μ₂ e γ p) := hhyb_prob γ
    exact Integrable.of_bound hF_cont.aestronglyMeasurable C_F
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hCF x)
  set Good : Set (GoeUpTri N → ℝ) := Good_WLL ∩ {x | ∀ q : GoeUpTri N, |x q| ≤ B}
  set m₃_c : ℝ := C_sup ^ 3 + (c₂ + M₄) / 2; set m₄_c : ℝ := C_sup ^ 4 + M₄
  have hW_def := hW₁; rw [isAsymptoticWignerMatrix_def] at hW_def
  have hc₁ : 0 < c₁ := hW_def.1; have hc₂ : 0 < c₂ := hc₁.trans_le hW_def.2.1
  let a : ℕ → ℝ := fun γ ↦
    ∫ x, F (symmMatrixOfCoords x) ∂Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)
  have ha0 : a 0 = ∫ x, F (symmMatrixOfCoords x) ∂twoPointEnsembleMeasure S M₃ := by
    dsimp only [a]; rw [hhyb0, twoPointEnsembleMeasure_def]
  have haM : a M = ∫ ω, F (H₁ ω) ∂P₁ := by
    dsimp only [a]; rw [hhybM]
    have hmp := measurePreserving_coords_of_real_symm_wigner hW₁ hreal₁
    simpa [hmp.2.2] using (hmp.2.1.hasLaw.integral_comp hF_cont.aestronglyMeasurable).symm
  let w : GoeUpTri N → ℝ := fun q ↦
    if q.val.1 = q.val.2 then (m₃_c / 6) * (N : ℝ) ^ (-(3 : ℝ) / 2)
    else (m₄_c / 24) * (N : ℝ) ^ (-(2 : ℝ))
  have hstep (γ : ℕ) (hγ : γ < M) :
      |a γ - a (γ + 1)| ≤ w (e ⟨γ, hγ⟩) * (M_good + M_det * (N : ℝ) ^ (-D)) := by
    have _ : ∀ p, IsProbabilityMeasure (hybridCoordMeasure μ₁ μ₂ e γ p) := hhyb_prob γ
    have hts := hybrid_telescoping_step μ₁ μ₂ e (by positivity : 0 ≤ B) hB₁_B hB₂_sup hmom_eq
      (m₃ := m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2)) (m₄ := m₄_c * (N : ℝ) ^ (-(2 : ℝ)))
      (fun p _ ↦ hm₃_bd p) (fun p _ ↦ hm₄_bd p) hF_cd hF_int hγ
      (Good := Good) (M_good := fun _ ↦ M_good) (M_det := M_det)
      (integrable_const M_good) (fun _ ↦ hMg_nn) hMd_nn
      (fun x hx t ht ↦ by rw [iteratedDeriv_update_eq]; exact hbd_good x hx.1 hx.2 _ t ht)
      (fun x t ht ↦ by rw [iteratedDeriv_update_eq]; exact hbd_det x _ t ht)
    dsimp only at hts
    have hbad := measureReal_good_compl_le (hybridCoordMeasure μ₁ μ₂ e γ) (hhyb_B γ)
      (hWLL _ (hhyb_B γ) (hhyb_mean γ) (hhyb_var γ))
    have hcoeff : (if (e ⟨γ, hγ⟩).val.1 = (e ⟨γ, hγ⟩).val.2 then
          m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2) / 6 else m₄_c * (N : ℝ) ^ (-(2 : ℝ)) / 24) =
        w (e ⟨γ, hγ⟩) := by dsimp only [w]; split_ifs <;> ring
    rw [integral_const, probReal_univ, one_smul, hcoeff] at hts
    exact hts.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad hMd_nn))
      (by dsimp only [w]; split_ifs <;> positivity))
  rw [← haM, ← ha0, abs_sub_comm]
  calc |a 0 - a M| = |∑ γ ∈ range M, (a γ - a (γ + 1))| := by rw [Finset.sum_range_sub']
    _ ≤ ∑ γ ∈ range M, |a γ - a (γ + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ γ ∈ range M, (if hγ : γ < M then
          w (e ⟨γ, hγ⟩) * (M_good + M_det * (N : ℝ) ^ (-D)) else 0) :=
        Finset.sum_le_sum fun γ hγ ↦ by
          rw [dite_eq_left (Finset.mem_range.mp hγ)]; exact hstep γ (Finset.mem_range.mp hγ)
    _ = (∑ q : GoeUpTri N, w q) * (M_good + M_det * (N : ℝ) ^ (-D)) := by
        dsimp only [M]
        rw [sum_range_equiv_eq e (fun q ↦ w q * (M_good + M_det * (N : ℝ) ^ (-D))),
          ← Finset.sum_mul]
    _ ≤ (m₃_c / 6 + m₄_c / 24) * (M_good + M_det * (N : ℝ) ^ (-D)) :=
        mul_le_mul_of_nonneg_right
          (sum_upperTri_diag_offDiag_le hN (by positivity) (by positivity)) (by positivity)

end StageAHelpers

/-! ### 2. `L^p` Edge Resolvent Moment Comparison and No-Outliers Transfer -/

section EdgeImTraceLindebergAndNoOutliers

private lemma abs_iteratedDeriv_pow_le {W : ℝ → ℝ} (hW : ContDiff ℝ 5 W) {p : ℕ} (hp : 1 ≤ p)
    {W₀ Cw Λ t : ℝ} (hW0_nn : 0 ≤ W₀) (hCw : 1 ≤ Cw) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hWt_nn : 0 ≤ W t) (hWt_le : W t ≤ W₀ + Λ)
    (hWd : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → |iteratedDeriv r W t| ≤ Cw * Λ) :
    ∀ k : ℕ, 3 ≤ k → k ≤ 4 →
      |iteratedDeriv k (fun s ↦ (W s) ^ p) t| ≤
        (15 * (p : ℝ) ^ 4 * Cw ^ 4 * 2 ^ (p + 1)) * Real.sqrt Λ *
          (W₀ ^ p + (Real.sqrt Λ) ^ p) := by
  have hq : ContDiff ℝ 5 (fun u : ℝ ↦ u ^ p) := contDiff_id.pow p
  have hqp (r : ℕ) (u : ℝ) (hu : 0 ≤ u) :
      |iteratedDeriv r (fun y : ℝ ↦ y ^ p) u| ≤
        (p : ℝ) ^ r * (if r ≤ p then u ^ (p - r) else 0) := by
    rw [iteratedDeriv_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg hu _)]
    split_ifs with hrp
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.descFactorial_le_pow p r) (pow_nonneg hu _)
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hrp)]; simp
  have hyoung (m : ℕ) (hm1 : 1 ≤ m) (hmp : m ≤ p) :
      (W₀ + Λ) ^ (p - m) * Λ ^ m ≤
        2 ^ (p + 1) * Real.sqrt Λ * (W₀ ^ p + (Real.sqrt Λ) ^ p) := by
    set c := Real.sqrt Λ; have hc0 : 0 ≤ c := Real.sqrt_nonneg Λ
    have hc1 : c ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΛ1
    have hΛ_eq : Λ = c ^ 2 := (Real.sq_sqrt hΛ0).symm
    have hcm : c ^ m ≤ c := by
      calc c ^ m = c ^ (m - 1) * c := by rw [← pow_succ, Nat.sub_add_cancel hm1]
        _ ≤ 1 * c := mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 hc1) hc0
        _ = c := one_mul c
    have hmax_le : (W₀ + Λ) ^ (p - m) * c ^ m ≤ (max (W₀ + Λ) c) ^ p := by
      calc (W₀ + Λ) ^ (p - m) * c ^ m
          ≤ (max (W₀ + Λ) c) ^ (p - m) * (max (W₀ + Λ) c) ^ m :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
              (pow_le_pow_left₀ hc0 (le_max_right _ _) _) (by positivity) (by positivity)
        _ = (max (W₀ + Λ) c) ^ p := by rw [← pow_add, Nat.sub_add_cancel hmp]
    have hmax_sum : (max (W₀ + Λ) c) ^ p ≤ 2 ^ (p + 1) * (W₀ ^ p + c ^ p) := by
      have hsum : (W₀ + Λ) ^ p ≤ 2 ^ p * (W₀ ^ p + Λ ^ p) := by
        have h1 : W₀ + Λ ≤ 2 * max W₀ Λ := by linarith [le_max_left W₀ Λ, le_max_right W₀ Λ]
        calc (W₀ + Λ) ^ p ≤ (2 * max W₀ Λ) ^ p := pow_le_pow_left₀ (by positivity) h1 p
          _ = 2 ^ p * (max W₀ Λ) ^ p := mul_pow _ _ _
          _ ≤ 2 ^ p * (W₀ ^ p + Λ ^ p) := mul_le_mul_of_nonneg_left (by
              rcases le_total W₀ Λ with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
                linarith [pow_nonneg hW0_nn p, pow_nonneg hΛ0 p]) (by positivity)
      have hΛp : Λ ^ p ≤ c ^ p := pow_le_pow_left₀ hΛ0 (by rw [hΛ_eq, sq]; nlinarith) p
      have h1le : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
      rcases le_total (W₀ + Λ) c with h | h
      · rw [max_eq_right h]
        have : c ^ p ≤ 2 ^ (p + 1) * c ^ p :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        nlinarith [pow_nonneg hW0_nn p, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (p + 1)]
      · rw [max_eq_left h, pow_succ]; nlinarith [pow_nonneg hW0_nn p, pow_nonneg hc0 p]
    calc (W₀ + Λ) ^ (p - m) * Λ ^ m
        = c ^ m * ((W₀ + Λ) ^ (p - m) * c ^ m) := by
          rw [hΛ_eq, ← pow_mul, mul_comm 2 m, pow_mul, sq]; ring
      _ ≤ c * (max (W₀ + Λ) c) ^ p := mul_le_mul hcm hmax_le (by positivity) hc0
      _ ≤ c * (2 ^ (p + 1) * (W₀ ^ p + c ^ p)) := mul_le_mul_of_nonneg_left hmax_sum hc0
      _ = 2 ^ (p + 1) * c * (W₀ ^ p + c ^ p) := by ring
  set U : ℝ := (p : ℝ) ^ 4 * Cw ^ 4 * 2 ^ (p + 1) * Real.sqrt Λ * (W₀ ^ p + (Real.sqrt Λ) ^ p)
  have hU_nn : 0 ≤ U := by positivity
  have hterm (c : ℝ) (hc : 0 ≤ c) (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (y : ℝ)
      (hy : |y| ≤ Cw ^ r * Λ ^ r) :
      |c * iteratedDeriv r (fun u : ℝ ↦ u ^ p) (W t) * y| ≤ c * U := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hq_bd := hqp r (W t) hWt_nn
    split_ifs at hq_bd with hrp
    · have hp_le : (p : ℝ) ^ r ≤ (p : ℝ) ^ 4 := pow_le_pow_right₀ (by exact_mod_cast hp) hr4
      have hCw_le : Cw ^ r ≤ Cw ^ 4 := pow_le_pow_right₀ hCw hr4
      have hWt_pow : W t ^ (p - r) ≤ (W₀ + Λ) ^ (p - r) := pow_le_pow_left₀ hWt_nn hWt_le _
      calc |iteratedDeriv r (fun u : ℝ ↦ u ^ p) (W t)| * |y|
          ≤ ((p : ℝ) ^ r * W t ^ (p - r)) * (Cw ^ r * Λ ^ r) :=
            mul_le_mul hq_bd hy (abs_nonneg _) (by positivity)
        _ ≤ ((p : ℝ) ^ 4 * (W₀ + Λ) ^ (p - r)) * (Cw ^ 4 * Λ ^ r) := by gcongr
        _ = (p : ℝ) ^ 4 * Cw ^ 4 * ((W₀ + Λ) ^ (p - r) * Λ ^ r) := by ring
        _ ≤ (p : ℝ) ^ 4 * Cw ^ 4 *
              (2 ^ (p + 1) * Real.sqrt Λ * (W₀ ^ p + (Real.sqrt Λ) ^ p)) :=
            mul_le_mul_of_nonneg_left (hyoung r hr1 hrp) (by positivity)
        _ = U := by dsimp only [U]; ring
    · rw [mul_zero] at hq_bd
      rw [abs_nonpos_iff.mp hq_bd, abs_zero, zero_mul]; exact hU_nn
  obtain ⟨_, _, hd3, hd4, _⟩ := iteratedDeriv_comp_one_to_five hq hW t
  set w1 := iteratedDeriv 1 W t; set w2 := iteratedDeriv 2 W t
  set w3 := iteratedDeriv 3 W t; set w4 := iteratedDeriv 4 W t
  have hw1 : |w1| ≤ Cw * Λ := hWd 1 (by norm_num) (by norm_num)
  have hw2 : |w2| ≤ Cw * Λ := hWd 2 (by norm_num) (by norm_num)
  have hw3 : |w3| ≤ Cw * Λ := hWd 3 (by norm_num) (by norm_num)
  have hw4 : |w4| ≤ Cw * Λ := hWd 4 (by norm_num) (by norm_num)
  intro k hk3 hk4; interval_cases k
  · rw [hd3]
    have t1 := hterm 1 zero_le_one 3 (by norm_num) (by norm_num) (w1 ^ 3)
      (by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hw1 3).trans_eq (mul_pow _ _ _))
    have t2 := hterm 3 (by norm_num) 2 (by norm_num) (by norm_num) (w1 * w2) (by
      rw [abs_mul]; exact (mul_le_mul hw1 hw2 (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have t3 := hterm 1 zero_le_one 1 (by norm_num) (by norm_num) w3 (by simpa using hw3)
    simp only [one_mul] at t1 t3
    rw [show 3 * iteratedDeriv 2 (fun u : ℝ ↦ u ^ p) (W t) * w1 * w2 =
      3 * iteratedDeriv 2 (fun u : ℝ ↦ u ^ p) (W t) * (w1 * w2) by ring]
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
    dsimp only [U] at htri ⊢; linarith
  · rw [hd4]
    have t1 := hterm 1 zero_le_one 4 (by norm_num) (by norm_num) (w1 ^ 4)
      (by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hw1 4).trans_eq (mul_pow _ _ _))
    have t2 := hterm 6 (by norm_num) 3 (by norm_num) (by norm_num) (w1 ^ 2 * w2) (by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw1 2) hw2 (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
    have t3 := hterm 3 (by norm_num) 2 (by norm_num) (by norm_num) (w2 ^ 2)
      (by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hw2 2).trans_eq (mul_pow _ _ _))
    have t4 := hterm 4 (by norm_num) 2 (by norm_num) (by norm_num) (w1 * w3) (by
      rw [abs_mul]; exact (mul_le_mul hw1 hw3 (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have t5 := hterm 1 zero_le_one 1 (by norm_num) (by norm_num) w4 (by simpa using hw4)
    simp only [one_mul] at t1 t5
    rw [show 6 * iteratedDeriv 3 (fun u : ℝ ↦ u ^ p) (W t) * w1 ^ 2 * w2 =
          6 * iteratedDeriv 3 (fun u : ℝ ↦ u ^ p) (W t) * (w1 ^ 2 * w2) by ring,
      show 4 * iteratedDeriv 2 (fun u : ℝ ↦ u ^ p) (W t) * w1 * w3 =
          4 * iteratedDeriv 2 (fun u : ℝ ↦ u ^ p) (W t) * (w1 * w3) by ring]
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3))
      t4)) t5)
    dsimp only [U] at htri ⊢; linarith

private lemma abs_iteratedDeriv_edgeImTrace_pow_det {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (i j : Fin N) (E : ℝ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) {p k : ℕ} (hp : 1 ≤ p) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (t : ℝ) :
    |iteratedDeriv k (fun s : ℝ ↦ (edgeImTrace (A + s • Matrix.symmElementary i j) E η) ^ p) t| ≤
      (15 * (p : ℝ) ^ 4 * (384 * η⁻¹ ^ 4) ^ 4 * 2 ^ (p + 1)) * ((N : ℝ) ^ p + 1) := by
  set B := Matrix.symmElementary i j
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary i j
  have hAt : (A + t • B).IsHermitian := hA.add (hB.smul (IsSelfAdjoint.all t))
  have hW : ContDiff ℝ 5 (fun s : ℝ ↦ edgeImTrace (A + s • B) E η) :=
    (contDiff_edgeImTrace hA hB E hη).of_le (WithTop.coe_le_coe.mpr le_top)
  have hηinv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  have hG (a b : Fin N) : ‖(A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ a b‖ ≤ η⁻¹ := by
    simpa [abs_of_pos hη] using hAt.norm_inv_sub_smul_one_apply_le (z := ⟨E, η⟩)
      (by simp [hη.ne']) a b
  have hWd (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
      |iteratedDeriv r (fun s : ℝ ↦ edgeImTrace (A + s • B) E η) t| ≤ (384 * η⁻¹ ^ 4) * 1 := by
    rw [mul_one]
    refine (abs_iteratedDeriv_edgeImTrace_le hA i j hη (by positivity) (by positivity) hr1
      (fun a _ b _ ↦ hG a b)
      (fun a _ ↦ ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hG a a))).trans ?_
    have hfac : (r.factorial : ℝ) * 2 ^ r ≤ 384 := by interval_cases r <;> norm_num [Nat.factorial]
    have hpow : η⁻¹ ^ (r - 1) * η⁻¹ ≤ η⁻¹ ^ 4 := by
      rw [← pow_succ, Nat.sub_add_cancel hr1]; exact pow_le_pow_right₀ hηinv1 hr4
    calc (r.factorial : ℝ) * 2 ^ r * η⁻¹ ^ (r - 1) * η⁻¹
        = ((r.factorial : ℝ) * 2 ^ r) * (η⁻¹ ^ (r - 1) * η⁻¹) := by ring
      _ ≤ 384 * η⁻¹ ^ 4 := mul_le_mul hfac hpow (by positivity) (by norm_num)
  have hCw_ge : 1 ≤ 384 * η⁻¹ ^ 4 := by have : 1 ≤ η⁻¹ ^ 4 := one_le_pow₀ hηinv1; nlinarith
  simpa [Real.sqrt_one, mul_one, one_pow] using
    abs_iteratedDeriv_pow_le hW hp (W₀ := (N : ℝ)) (Cw := 384 * η⁻¹ ^ 4) (Λ := 1)
      (Nat.cast_nonneg N) hCw_ge zero_le_one le_rfl (edgeImTrace_nonneg hAt E hη)
      ((edgeImTrace_le_card hAt E hη).trans (by linarith)) hWd k hk3 hk4

/-- **Stage-A `L^p` Lindeberg comparison for `edgeImTrace`**: for `p ≥ 1`, `0 < δ < 1/60`,
`0 < φ < 1/4`, letting `α_p := min (1/24) (φ/4) / 2`, there exist `N₀` and `C > 0` such that
for all `N ≥ N₀`, every bounded real symmetric asymptotic Wigner matrix `(H₁, P₁)` with
`‖H₁ ω i j‖ ≤ 2 N^(-φ)` and `∫ ‖H₁ ω i j‖^4 ≤ M₄ N^(-2)`, and every `E` with
`2 + N^(-2/3 + 10 δ) ≤ |E| ≤ 8 √c₂ + 1` and `η_E = (|E| - 2)^(1/4) N^(-1/2 - δ)`,
`E[(edgeImTrace H₁ E η_E)^p] ≤ 2 E[(edgeImTrace H̃ E η_E)^p] + C N^(-p α_p)`. -/
theorem integral_edgeImTrace_pow_lindeberg_le {c₁ c₂ c₃ φ M₄ δ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 4)
    (hM₄ : 0 < M₄) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60) {p : ℕ} (hp : 1 ≤ p) :
    let α_p : ℝ := min (1 / 24) (φ / 4) / 2
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
        {H₁ : Ω₁ → Matrix (Fin N) (Fin N) ℂ},
        IsAsymptoticWignerMatrix H₁ P₁ c₁ c₂ c₃ → IsRealSymmetricEnsemble H₁ →
        (∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ 2 * (N : ℝ) ^ (-φ)) →
        (∀ i j : Fin N, ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁ ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ))) →
        let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H₁ ω i j‖ ^ 2 ∂P₁
        let M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H₁ ω i j).re ^ 3 ∂P₁
        ∀ E : ℝ, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| → |E| ≤ 8 * Real.sqrt c₂ + 1 →
          let η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
          ∫ ω, (edgeImTrace (H₁ ω) E η_E) ^ p ∂P₁ ≤
            2 * ∫ x, (edgeImTrace (symmMatrixOfCoords x) E η_E) ^ p
                ∂twoPointEnsembleMeasure S M₃ +
              C * (N : ℝ) ^ (-(p : ℝ) * α_p) := by
  intro α_p
  set β : ℝ := min (1 / 24) (φ / 4)
  have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 24 := min_le_left _ _; have hβ2 : β ≤ φ / 4 := min_le_right _ _
  have hαp_pos : 0 < α_p := by positivity
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set E₀ : ℝ := 8 * Real.sqrt c₂ + 1
  set C_sup : ℝ := (c₂ + M₄) / (2 * c₁) + Real.sqrt c₂
  set m₃_c : ℝ := C_sup ^ 3 + (c₂ + M₄) / 2; set m₄_c : ℝ := C_sup ^ 4 + M₄
  set W_sum : ℝ := m₃_c / 6 + m₄_c / 24
  set C_w : ℝ := 24 * 16 * 64
  set C_good : ℝ := 15 * (p : ℝ) ^ 4 * C_w ^ 4 * 2 ^ (p + 1)
  set C_det : ℝ := 15 * (p : ℝ) ^ 4 * 384 ^ 4 * 2 ^ (p + 2)
  set D_wll : ℝ := 2 * (p : ℝ) + 14
  obtain ⟨N_base, hN_base1, hbase⟩ := exists_stageA_threshold hc₁ hc₁₂ hc₃ hφ0 hφ1
    (M₄ := M₄) (E₀ := E₀) (by positivity) (D := D_wll) (by positivity)
  have hC4_ev := (tendsto_rpow_atTop hαp_pos).eventually_ge_atTop
    (2 * C_good * W_sum / Real.log 2 + 1)
  have hC5_ev := (tendsto_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).eventually_ge_atTop
    (max (8 * Real.sqrt c₂ + 2) (max C_det 10))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hC4_ev.and hC5_ev)
  refine ⟨max N_base (Nat.ceil X₀), 2 * W_sum * (C_good * 2 ^ (p + 1) + 1), by positivity, ?_⟩
  intro N hN Ω₁ _ P₁ H₁ hW₁ hreal₁ hB₁ h4₁ S M₃ E hE_lo hE_hi η_E
  have hNpos_nat : 1 ≤ N := hN_base1.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hNpos_nat
  obtain ⟨hCsup_B, h64, _, h4βN, hN_wll⟩ := hbase ((le_max_left _ _).trans hN)
  obtain ⟨h4N, h5N⟩ := hX₀ (N : ℝ)
    ((Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right _ _).trans hN))
  set B : ℝ := 2 * (N : ℝ) ^ (-φ)
  have hκ_pos : 0 < |E| - 2 := by linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + 10 * δ)]
  have hηE_pos : 0 < η_E := by dsimp only [η_E]; positivity
  have hηE_lo : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ η_E := eta_ext_lo hN1 hδ0 hE_lo
  have hηE_le1 : η_E ≤ 1 := by
    have hκ_le : |E| - 2 ≤ (N : ℝ) := by
      have : 8 * Real.sqrt c₂ + 2 ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using (le_max_left _ _).trans h5N
      linarith
    calc η_E ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hκ_pos.le hκ_le (by norm_num))
            (by positivity)
      _ = (N : ℝ) ^ (-(1 : ℝ) / 4 - δ) := by rw [← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hIm_msc : (resolventTransform (semicircleReal 0 1) (⟨E, η_E⟩ : ℂ)).im ≤ (N : ℝ) ^ (-β) := by
    refine (im_resolventTransform_semicircleReal_le_div_sqrt_abs (by linarith) hηE_pos).trans ?_
    have hsub : (|E| - 2) ^ ((1 : ℝ) / 4) / (|E| - 2) ^ ((1 : ℝ) / 2) =
        (|E| - 2) ^ (-(1 : ℝ) / 4) := by rw [← Real.rpow_sub hκ_pos]; congr 1; ring
    have hκ_neg : (|E| - 2) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 6 - 5 / 2 * δ) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _)
        (show (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| - 2 by linarith)
        (by norm_num : -(1 : ℝ) / 4 ≤ 0)
      rw [← Real.rpow_mul hNpos.le] at h; exact h.trans_eq (by congr 1; ring)
    have h1 : η_E / (2 * Real.sqrt (|E| - 2)) ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      dsimp only [η_E]; rw [Real.sqrt_eq_rpow]
      calc (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ) /
              (2 * (|E| - 2) ^ ((1 : ℝ) / 2))
          = (1 / 2 : ℝ) * ((|E| - 2) ^ ((1 : ℝ) / 4) / (|E| - 2) ^ ((1 : ℝ) / 2)) *
              (N : ℝ) ^ (-(1 : ℝ) / 2 - δ) := by ring
        _ = (1 / 2 : ℝ) * (|E| - 2) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ) := by rw [hsub]
        _ ≤ 1 * (N : ℝ) ^ ((1 : ℝ) / 6 - 5 / 2 * δ) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ) := by
            gcongr; norm_num
        _ = (N : ℝ) ^ (-(1 : ℝ) / 3 - 7 / 2 * δ) := by
            rw [one_mul, ← Real.rpow_add hNpos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hΛ_le1 : 3 * (N : ℝ) ^ (-β) ≤ 1 := by
    have h3N : (3 : ℝ) ≤ (N : ℝ) ^ β :=
      (by linarith : (3 : ℝ) ≤ (N : ℝ) ^ (β / 4)).trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hmul : 3 * (N : ℝ) ^ (-β) ≤ (N : ℝ) ^ β * (N : ℝ) ^ (-β) :=
      mul_le_mul_of_nonneg_right h3N (by positivity)
    rwa [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero] at hmul
  have hβ_le1 : (N : ℝ) ^ (-β) ≤ 1 := by linarith [Real.rpow_pos_of_pos hNpos (-β)]
  obtain ⟨hprob₁, hprob₂, hS_sym, _, hrow, hlb, hub, hm₁, hm₂, hmom_eq,
    hB₁_sup, hB₂_sup, hm₃_bd, hm₄_bd⟩ := wigner_twoPoint_moment_package hNpos_nat hW₁ hreal₁ hM₄
    hB₁ h4₁
  set μ₁ : GoeUpTri N → Measure ℝ := fun q ↦
    if q.val.1 = q.val.2 then symmTwoPointMeasure (S q.val.1 q.val.2)
    else twoPointMatchMeasure (S q.val.1 q.val.2) (M₃ q.val.1 q.val.2)
  set μ₂ : GoeUpTri N → Measure ℝ := wignerCoordMeasure H₁ P₁
  have _ : ∀ q, IsProbabilityMeasure (μ₁ q) := hprob₁
  have _ : ∀ q, IsProbabilityMeasure (μ₂ q) := hprob₂
  have hB₁_B (q : GoeUpTri N) : ∀ᵐ t ∂(μ₁ q), |t| ≤ B := by
    filter_upwards [hB₁_sup q] with t ht; exact ht.trans hCsup_B
  let e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N := (Fintype.equivFin (GoeUpTri N)).symm
  let M : ℕ := Fintype.card (GoeUpTri N)
  obtain ⟨hhyb0, hhybM, hhyb_prob, hhyb_B, hhyb_mean, hhyb_var⟩ :=
    hybridCoordMeasure_props e S hB₁_B hB₂_sup hm₁ hm₂
  let F : Matrix (Fin N) (Fin N) ℂ → ℝ := fun A ↦ (edgeImTrace A E η_E) ^ p
  have hF_cont : Continuous (fun x : GoeUpTri N → ℝ ↦ F (symmMatrixOfCoords x)) :=
    (continuous_edgeImTrace_coords E hηE_pos.ne').pow p
  have hF_cd (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (q : GoeUpTri N) :
      ContDiff ℝ 4 (fun s : ℝ ↦ F (A + s • Matrix.symmElementary q.val.1 q.val.2)) :=
    ((contDiff_edgeImTrace hA (Matrix.isHermitian_symmElementary q.val.1 q.val.2) E hηE_pos).of_le
      (WithTop.coe_le_coe.mpr le_top)).pow p
  have hF_int (γ : ℕ) (_ : γ ≤ M) :
      Integrable (fun x : GoeUpTri N → ℝ ↦ F (symmMatrixOfCoords x))
        (Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)) := by
    have _ : ∀ q, IsProbabilityMeasure (hybridCoordMeasure μ₁ μ₂ e γ q) := hhyb_prob γ
    exact Integrable.of_bound hF_cont.aestronglyMeasurable ((N : ℝ) ^ p) (ae_of_all _ fun x ↦ by
      have hH := symmMatrixOfCoords_isHermitian x
      rw [Real.norm_of_nonneg (pow_nonneg (edgeImTrace_nonneg hH E hηE_pos) p)]
      exact pow_le_pow_left₀ (edgeImTrace_nonneg hH E hηE_pos)
        (edgeImTrace_le_card hH E hηE_pos) p)
  set Λ : ℝ := 3 * (N : ℝ) ^ (-β)
  have hsqrtΛ : Real.sqrt Λ ≤ 2 * (N : ℝ) ^ (-α_p) := by
    have h3 : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hr : Real.sqrt ((N : ℝ) ^ (-β)) = (N : ℝ) ^ (-α_p) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; dsimp only [α_p, β]; ring
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), hr]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsqrtΛ_pow : (Real.sqrt Λ) ^ p ≤ 2 ^ p * (N : ℝ) ^ (-(p : ℝ) * α_p) := by
    calc (Real.sqrt Λ) ^ p
        ≤ (2 * (N : ℝ) ^ (-α_p)) ^ p := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtΛ p
      _ = 2 ^ p * ((N : ℝ) ^ (-α_p)) ^ p := mul_pow _ _ _
      _ = 2 ^ p * (N : ℝ) ^ (-(p : ℝ) * α_p) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (-α_p)) p, ← Real.rpow_mul hNpos.le]; congr 2; ring
  set Good : Set (GoeUpTri N → ℝ) := wllGoodSet N E₀ β ∩ {x | ∀ q : GoeUpTri N, |x q| ≤ B}
  set M_good : (GoeUpTri N → ℝ) → ℝ := fun x ↦
    C_good * (2 * (N : ℝ) ^ (-α_p)) *
      (F (symmMatrixOfCoords x) + 2 ^ p * (N : ℝ) ^ (-(p : ℝ) * α_p))
  set M_det : ℝ := C_det * (N : ℝ) ^ ((p : ℝ) + 11)
  have hMd_le : M_det * (N : ℝ) ^ (-D_wll) ≤ (N : ℝ) ^ (-(p : ℝ) * α_p) := by
    have hCdet_le : C_det ≤ (N : ℝ) := by
      simpa [Real.rpow_one] using ((le_max_left _ _).trans (le_max_right _ _)).trans h5N
    have hexp : (p : ℝ) + 11 + (-D_wll) + 1 ≤ -(p : ℝ) * α_p := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
      have hα1 : α_p ≤ 1 := by dsimp only [α_p, β]; linarith
      dsimp only [D_wll]; nlinarith
    calc M_det * (N : ℝ) ^ (-D_wll)
        = C_det * ((N : ℝ) ^ ((p : ℝ) + 11) * (N : ℝ) ^ (-D_wll)) := by ring
      _ ≤ (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ ((p : ℝ) + 11) * (N : ℝ) ^ (-D_wll)) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hCdet_le (by positivity)
      _ = (N : ℝ) ^ ((p : ℝ) + 11 + (-D_wll) + 1) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-(p : ℝ) * α_p) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
  let w : GoeUpTri N → ℝ := fun q ↦
    if q.val.1 = q.val.2 then (m₃_c / 6) * (N : ℝ) ^ (-(3 : ℝ) / 2)
    else (m₄_c / 24) * (N : ℝ) ^ (-(2 : ℝ))
  have hw_nn (q : GoeUpTri N) : 0 ≤ w q := by dsimp only [w]; split_ifs <;> positivity
  have hw_sum : ∑ q : GoeUpTri N, w q ≤ W_sum :=
    sum_upperTri_diag_offDiag_le hNpos_nat (by positivity) (by positivity)
  let a : ℕ → ℝ := fun γ ↦
    ∫ x, F (symmMatrixOfCoords x) ∂Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)
  have ha_nn (γ : ℕ) : 0 ≤ a γ :=
    integral_nonneg fun x ↦ pow_nonneg (edgeImTrace_nonneg (symmMatrixOfCoords_isHermitian x) E
      hηE_pos) p
  let α_seq : ℕ → ℝ := fun γ ↦
    if hγ : γ < M then w (e ⟨γ, hγ⟩) * (2 * C_good * (N : ℝ) ^ (-α_p)) else 0
  let β_seq : ℕ → ℝ := fun γ ↦
    if hγ : γ < M then
      w (e ⟨γ, hγ⟩) * ((C_good * 2 ^ (p + 1) + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p))
    else 0
  have hstep (γ : ℕ) (hγ : γ < M) : a (γ + 1) ≤ (1 + α_seq γ) * a γ + β_seq γ := by
    have _ : ∀ q, IsProbabilityMeasure (hybridCoordMeasure μ₁ μ₂ e γ q) := hhyb_prob γ
    set Pγ := Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)
    have hMg_int : Integrable M_good Pγ :=
      ((hF_int γ hγ.le).add (integrable_const _)).const_mul _
    have hMg_nn (x : GoeUpTri N → ℝ) : 0 ≤ M_good x := by
      have : 0 ≤ F (symmMatrixOfCoords x) :=
        pow_nonneg (edgeImTrace_nonneg (symmMatrixOfCoords_isHermitian x) E hηE_pos) p
      dsimp only [M_good]; positivity
    have hts := hybrid_telescoping_step μ₁ μ₂ e (by positivity : 0 ≤ B) hB₁_B hB₂_sup hmom_eq
      (m₃ := m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2)) (m₄ := m₄_c * (N : ℝ) ^ (-(2 : ℝ)))
      (fun q _ ↦ hm₃_bd q) (fun q _ ↦ hm₄_bd q) hF_cd hF_int hγ
      (Good := Good) (M_good := M_good) (M_det := M_det) hMg_int hMg_nn (by positivity)
      (fun x hx t ht ↦ by
        rw [iteratedDeriv_update_eq]
        set q := e ⟨γ, hγ⟩; set A := symmMatrixOfCoords x; set u := t - x q
        have hA := symmMatrixOfCoords_isHermitian x
        have hAt : (A + u • Matrix.symmElementary q.val.1 q.val.2).IsHermitian :=
          hA.add ((Matrix.isHermitian_symmElementary q.val.1 q.val.2).smul (IsSelfAdjoint.all u))
        obtain ⟨hG_bd, hIm_bd, hW_sub⟩ := rankTwo_good_resolvent_bounds hE_hi hηE_lo
          (hηE_le1.trans (by norm_num)) hηE_pos hβ_le1 h64 hIm_msc hx.1 hx.2 q ht
        have hW_cd : ContDiff ℝ 5 (fun s : ℝ ↦
            edgeImTrace (A + s • Matrix.symmElementary q.val.1 q.val.2) E η_E) :=
          (contDiff_edgeImTrace hA
              (Matrix.isHermitian_symmElementary q.val.1 q.val.2) E hηE_pos).of_le
            (WithTop.coe_le_coe.mpr le_top)
        have hWd (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
            |iteratedDeriv r (fun s : ℝ ↦
              edgeImTrace (A + s • Matrix.symmElementary q.val.1 q.val.2) E η_E) u| ≤ C_w * Λ := by
          refine (abs_iteratedDeriv_edgeImTrace_le hA q.val.1 q.val.2 hηE_pos (by norm_num)
            (by positivity) hr1 hG_bd hIm_bd).trans ?_
          have hc : (r.factorial : ℝ) * 2 ^ r * (4 : ℝ) ^ (r - 1) ≤ C_w := by
            interval_cases r <;> norm_num [Nat.factorial, C_w]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        have hk3 : 3 ≤ (if q.val.1 = q.val.2 then 2 else 3) + 1 := by split_ifs <;> norm_num
        have hk4 : (if q.val.1 = q.val.2 then 2 else 3) + 1 ≤ 4 := by split_ifs <;> norm_num
        have hpow_bd := abs_iteratedDeriv_pow_le hW_cd hp (W₀ := edgeImTrace A E η_E) (Cw := C_w)
          (Λ := Λ) (edgeImTrace_nonneg hA E hηE_pos) (by norm_num [C_w]) (by positivity) hΛ_le1
          (edgeImTrace_nonneg hAt E hηE_pos) (by linarith [(abs_le.mp hW_sub).2]) hWd _ hk3 hk4
        refine hpow_bd.trans ?_
        have hnn : 0 ≤ F A + (Real.sqrt Λ) ^ p := by
          have : 0 ≤ F A := pow_nonneg (edgeImTrace_nonneg hA E hηE_pos) p; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrtΛ (by positivity))
          (add_le_add le_rfl hsqrtΛ_pow) hnn (by positivity))
      (fun x t _ ↦ by
        rw [iteratedDeriv_update_eq]
        set q := e ⟨γ, hγ⟩; set A := symmMatrixOfCoords x; set u := t - x q
        have hA := symmMatrixOfCoords_isHermitian x
        have hk3 : 3 ≤ (if q.val.1 = q.val.2 then 2 else 3) + 1 := by split_ifs <;> norm_num
        have hk4 : (if q.val.1 = q.val.2 then 2 else 3) + 1 ≤ 4 := by split_ifs <;> norm_num
        refine (abs_iteratedDeriv_edgeImTrace_pow_det hA q.val.1 q.val.2 E hηE_pos hηE_le1 hp
          hk3 hk4 u).trans ?_
        have hηinv_le : η_E⁻¹ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [inv_le_comm₀ hηE_pos (by positivity), ← Real.rpow_neg hNpos.le, ← neg_div]
          exact hηE_lo
        have hηinv16 : (η_E⁻¹ ^ 4) ^ 4 ≤ (N : ℝ) ^ (11 : ℝ) := by
          calc (η_E⁻¹ ^ 4) ^ 4
              ≤ (((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 4) ^ 4 :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hηinv_le 4) 4
            _ = (N : ℝ) ^ ((32 : ℝ) / 3) := by
                rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
                congr 1; push_cast; ring
            _ ≤ (N : ℝ) ^ (11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have hNp1 : (N : ℝ) ^ p + 1 ≤ 2 * (N : ℝ) ^ (p : ℝ) := by
          rw [Real.rpow_natCast]; have : (1 : ℝ) ≤ (N : ℝ) ^ p := one_le_pow₀ hN1; linarith
        calc 15 * (p : ℝ) ^ 4 * (384 * η_E⁻¹ ^ 4) ^ 4 * 2 ^ (p + 1) * ((N : ℝ) ^ p + 1)
            = 15 * (p : ℝ) ^ 4 * 384 ^ 4 * 2 ^ (p + 1) * (η_E⁻¹ ^ 4) ^ 4 * ((N : ℝ) ^ p + 1) := by
              rw [mul_pow]; ring
          _ ≤ 15 * (p : ℝ) ^ 4 * 384 ^ 4 * 2 ^ (p + 1) * (N : ℝ) ^ (11 : ℝ) *
                (2 * (N : ℝ) ^ (p : ℝ)) := by gcongr
          _ = M_det := by
              dsimp only [M_det, C_det]; rw [Real.rpow_add hNpos, pow_succ 2 (p + 1)]; ring)
    dsimp only at hts
    have hPγ_bad := measureReal_good_compl_le (hybridCoordMeasure μ₁ μ₂ e γ)
      (Good_WLL := wllGoodSet N E₀ β) (hhyb_B γ)
      (hN_wll S _ hS_sym hrow hlb hub (hhyb_B γ) (hhyb_mean γ) (hhyb_var γ))
    have hint_Mg : ∫ x, M_good x ∂Pγ =
        C_good * (2 * (N : ℝ) ^ (-α_p)) * (a γ + 2 ^ p * (N : ℝ) ^ (-(p : ℝ) * α_p)) := by
      dsimp only [M_good, a]
      rw [integral_const_mul, integral_add (hF_int γ hγ.le) (integrable_const _),
        integral_const, probReal_univ, one_smul]
    have hcoeff : (if (e ⟨γ, hγ⟩).val.1 = (e ⟨γ, hγ⟩).val.2 then
          m₃_c * (N : ℝ) ^ (-(3 : ℝ) / 2) / 6 else m₄_c * (N : ℝ) ^ (-(2 : ℝ)) / 24) =
        w (e ⟨γ, hγ⟩) := by dsimp only [w]; split_ifs <;> ring
    change |a γ - a (γ + 1)| ≤ _ at hts
    rw [hint_Mg, hcoeff] at hts
    have hNα_le1 : (N : ℝ) ^ (-α_p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hstep_abs : |a γ - a (γ + 1)| ≤ α_seq γ * a γ + β_seq γ := by
      refine hts.trans ?_
      dsimp only [α_seq, β_seq]; rw [dite_eq_left hγ, dite_eq_left hγ]
      have hbad : M_det * Pγ.real Goodᶜ ≤ (N : ℝ) ^ (-(p : ℝ) * α_p) :=
        (mul_le_mul_of_nonneg_left hPγ_bad (by positivity)).trans hMd_le
      have hconst : C_good * (2 * (N : ℝ) ^ (-α_p)) * (2 ^ p * (N : ℝ) ^ (-(p : ℝ) * α_p)) ≤
          C_good * 2 ^ (p + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p) := by
        calc _ = C_good * 2 ^ (p + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p) * (N : ℝ) ^ (-α_p) := by
              rw [pow_succ]; ring
          _ ≤ C_good * 2 ^ (p + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p) * 1 :=
              mul_le_mul_of_nonneg_left hNα_le1 (by positivity)
          _ = _ := mul_one _
      exact (mul_le_mul_of_nonneg_left (show
        C_good * (2 * (N : ℝ) ^ (-α_p)) * (a γ + 2 ^ p * (N : ℝ) ^ (-(p : ℝ) * α_p)) +
          M_det * Pγ.real Goodᶜ ≤
        (2 * C_good * (N : ℝ) ^ (-α_p)) * a γ +
          (C_good * 2 ^ (p + 1) + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p) by linarith)
        (hw_nn _)).trans_eq (by ring)
    linarith [(abs_le.mp hstep_abs).1]
  have hgron : a M ≤ Real.exp (∑ γ ∈ range M, α_seq γ) * (a 0 + ∑ γ ∈ range M, β_seq γ) := by
    have h := discrete_gronwall (u := fun γ ↦ a (min γ M)) (b := β_seq) (c := α_seq) (n₀ := 0)
      (by simpa using ha_nn 0)
      (fun γ _ ↦ by
        by_cases hγ : γ < M
        · simpa [Nat.min_eq_left hγ.le, Nat.min_eq_left (Nat.succ_le_of_lt hγ)] using hstep γ hγ
        · have hge : M ≤ γ := Nat.le_of_not_lt hγ
          simp [α_seq, β_seq, hγ, Nat.min_eq_right hge,
            Nat.min_eq_right (hge.trans (Nat.le_succ _))])
      (fun γ _ ↦ by
        dsimp only [α_seq]; split_ifs <;> [exact mul_nonneg (hw_nn _) (by positivity); rfl])
      (fun γ _ ↦ by
        dsimp only [β_seq]; split_ifs <;> [exact mul_nonneg (hw_nn _) (by positivity); rfl])
      (Nat.zero_le M)
    simpa [Nat.Ico_zero_eq_range, mul_comm] using h
  have hsum_α : ∑ γ ∈ range M, α_seq γ ≤ Real.log 2 := by
    have heq : ∑ γ ∈ range M, α_seq γ =
        (∑ q : GoeUpTri N, w q) * (2 * C_good * (N : ℝ) ^ (-α_p)) := by
      dsimp only [α_seq, M]
      rw [sum_range_equiv_eq e (fun q ↦ w q * (2 * C_good * (N : ℝ) ^ (-α_p))), ← Finset.sum_mul]
    rw [heq]
    have h4N' : 2 * C_good * W_sum ≤ Real.log 2 * (N : ℝ) ^ α_p :=
      ((div_le_iff₀ (Real.log_pos one_lt_two)).mp (by linarith)).trans_eq (mul_comm _ _)
    calc _ ≤ (2 * C_good * W_sum) * (N : ℝ) ^ (-α_p) :=
          (mul_le_mul_of_nonneg_right hw_sum (by positivity)).trans_eq (by ring)
      _ ≤ (Real.log 2 * (N : ℝ) ^ α_p) * (N : ℝ) ^ (-α_p) :=
          mul_le_mul_of_nonneg_right h4N' (by positivity)
      _ = Real.log 2 := by
          rw [mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hsum_β : ∑ γ ∈ range M, β_seq γ ≤
      W_sum * (C_good * 2 ^ (p + 1) + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p) := by
    have heq : ∑ γ ∈ range M, β_seq γ =
        (∑ q : GoeUpTri N, w q) * ((C_good * 2 ^ (p + 1) + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p)) := by
      dsimp only [β_seq, M]
      rw [sum_range_equiv_eq e
        (fun q ↦ w q * ((C_good * 2 ^ (p + 1) + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p))),
        ← Finset.sum_mul]
    rw [heq]; exact (mul_le_mul_of_nonneg_right hw_sum (by positivity)).trans_eq (by ring)
  have hexp_le2 : Real.exp (∑ γ ∈ range M, α_seq γ) ≤ 2 :=
    (Real.exp_le_exp.mpr hsum_α).trans_eq (Real.exp_log zero_lt_two)
  have ha0 : a 0 = ∫ x, F (symmMatrixOfCoords x) ∂twoPointEnsembleMeasure S M₃ := by
    dsimp only [a]; rw [hhyb0, twoPointEnsembleMeasure_def]
  have haM : a M = ∫ ω, F (H₁ ω) ∂P₁ := by
    dsimp only [a]; rw [hhybM]
    have hmp := measurePreserving_coords_of_real_symm_wigner hW₁ hreal₁
    simpa [hmp.2.2] using (hmp.2.1.hasLaw.integral_comp hF_cont.aestronglyMeasurable).symm
  rw [← haM]
  calc a M ≤ Real.exp (∑ γ ∈ range M, α_seq γ) * (a 0 + ∑ γ ∈ range M, β_seq γ) := hgron
    _ ≤ 2 * (a 0 + W_sum * (C_good * 2 ^ (p + 1) + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p)) :=
        mul_le_mul hexp_le2 (add_le_add le_rfl hsum_β)
          (add_nonneg (ha_nn 0) (Finset.sum_nonneg fun γ _ ↦ by
            dsimp only [β_seq]; split_ifs <;> [exact mul_nonneg (hw_nn _) (by positivity); rfl]))
          zero_le_two
    _ = 2 * ∫ x, (edgeImTrace (symmMatrixOfCoords x) E η_E) ^ p ∂twoPointEnsembleMeasure S M₃ +
          2 * W_sum * (C_good * 2 ^ (p + 1) + 1) * (N : ℝ) ^ (-(p : ℝ) * α_p) := by
        rw [ha0]; ring

/-- **Stage-A transfer of the no-outliers bound**: given a uniform `L^p` outside-spectrum bound
for the matching 2-point ensemble `twoPointEnsembleMeasure S M₃`, the largest eigenvalue of `H₁`
exceeds `2 + N^(-2/3 + 10 δ)` with probability at most `C * N^(-D)`. -/
theorem no_outliers_of_lindeberg {c₁ c₂ c₃ φ M₄ δ δ_tilde C_tilde D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 4)
    (hM₄ : 0 < M₄) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 60)
    (hδt : 0 < δ_tilde) (hCt : 0 < C_tilde) (hD : 0 < D) :
    let p : ℕ := Nat.ceil ((D + 2) / min (min (1 / 24) (φ / 4) / 2) δ_tilde) + 1
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ (hN : 0 < N),
      ∀ {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
        {H₁ : Ω₁ → Matrix (Fin N) (Fin N) ℂ}
        (hW₁ : IsAsymptoticWignerMatrix H₁ P₁ c₁ c₂ c₃),
        IsRealSymmetricEnsemble H₁ →
        (∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ 2 * (N : ℝ) ^ (-φ)) →
        (∀ i j : Fin N, ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁ ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ))) →
        (∀ E : ℝ, 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤ |E| → |E| ≤ 8 * Real.sqrt c₂ + 1 →
          let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H₁ ω i j‖ ^ 2 ∂P₁
          let M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H₁ ω i j).re ^ 3 ∂P₁
          let η_E : ℝ := (|E| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
          ∫ x, (edgeImTrace (symmMatrixOfCoords x) E η_E) ^ p ∂twoPointEnsembleMeasure S M₃ ≤
            C_tilde * (N : ℝ) ^ (-(p : ℝ) * δ_tilde)) →
        P₁.real {ω | 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) ≤
          (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩} ≤ C * (N : ℝ) ^ (-D) := by
  intro p
  set α_p : ℝ := min (1 / 24) (φ / 4) / 2; set γ_min : ℝ := min α_p δ_tilde
  have hγ_pos : 0 < γ_min := lt_min (by positivity) hδt
  have hp1 : 1 ≤ p := Nat.le_add_left 1 _
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  obtain ⟨N_op, hN_op⟩ := measureReal_l2_opNorm_gt_le hc₂ (t := 8 * Real.sqrt c₂)
    (by linarith [Real.sqrt_pos.mpr hc₂]) hφ0 (B₀ := 2) (by norm_num) hD
  obtain ⟨N_lin, C_lin, hC_lin, hN_lin⟩ := integral_edgeImTrace_pow_lindeberg_le
    hc₁ hc₁₂ hc₃ hφ0 hφ1 hM₄ hδ0 hδ1 hp1
  set C_tot : ℝ := 1 + (8 * Real.sqrt c₂ + 2) * 2 ^ p * (2 * C_tilde + C_lin)
  refine ⟨max 1 (max N_op N_lin), C_tot, by positivity, ?_⟩
  intro N hN_ge hN Ω₁ _ P₁ H₁ hW₁ hreal₁ hB₁ h4₁ htilde
  have hN_op' : N_op ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN_ge)
  have hN_lin' : N_lin ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN_ge)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hW_def := hW₁; rw [isAsymptoticWignerMatrix_def] at hW_def
  have _ : IsProbabilityMeasure P₁ := hW_def.2.2.2.2.2.1.isProbabilityMeasure
  have hop_tail : P₁.real {ω | 8 * Real.sqrt c₂ < ‖H₁ ω‖} ≤ (N : ℝ) ^ (-D) :=
    hN_op hN_op' hW₁ hreal₁ hB₁
  set E_min : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ)
  have hlam_le_norm (ω : Ω₁) :
      (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ ‖H₁ ω‖ :=
    (le_abs_self _).trans ((hW₁.isHermitian ω).norm_eigenvalues₀_le_l2_opNorm ⟨0, by simp [hN]⟩)
  by_cases hrange : 8 * Real.sqrt c₂ < E_min
  · have hsub : {ω | E_min ≤ (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩} ⊆
        {ω | 8 * Real.sqrt c₂ < ‖H₁ ω‖} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢; linarith [hlam_le_norm ω]
    have hC1 : (1 : ℝ) ≤ C_tot := by
      dsimp only [C_tot]; linarith [show 0 ≤ (8 * Real.sqrt c₂ + 2) * 2 ^ p *
        (2 * C_tilde + C_lin) by positivity]
    exact ((measureReal_mono hsub).trans hop_tail).trans
      (le_mul_of_one_le_left (by positivity) hC1)
  · push Not at hrange
    set h_step : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
    have hstep_pos : 0 < h_step := Real.rpow_pos_of_pos hNpos _
    have hstep_le1 : h_step ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    set K : ℕ := Nat.ceil ((8 * Real.sqrt c₂ - E_min) / h_step) + 1
    let gridE : Fin K → ℝ := fun m ↦ E_min + (m : ℝ) * h_step
    let gridη : Fin K → ℝ := fun m ↦
      (|gridE m| - 2) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (-(1 : ℝ) / 2 - δ)
    have hE_grid_bounds (m : Fin K) :
        E_min ≤ |gridE m| ∧ |gridE m| ≤ 8 * Real.sqrt c₂ + 1 ∧ h_step ≤ gridη m := by
      have hge : E_min ≤ gridE m := by
        dsimp only [gridE]; linarith [mul_nonneg (Nat.cast_nonneg m.val) hstep_pos.le]
      have hpos : 0 < gridE m := by
        have : 0 < (N : ℝ) ^ (-(2 : ℝ) / 3 + 10 * δ) := Real.rpow_pos_of_pos hNpos _
        dsimp only [E_min] at hge; linarith
      have hm_le : (m : ℝ) ≤ Nat.ceil ((8 * Real.sqrt c₂ - E_min) / h_step) := by
        exact_mod_cast Nat.lt_succ_iff.mp m.isLt
      have hceil_lt := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hrange) hstep_pos.le)
      have hhi : gridE m ≤ 8 * Real.sqrt c₂ + 1 := by
        have h1 : (m : ℝ) * h_step ≤ ((8 * Real.sqrt c₂ - E_min) / h_step + 1) * h_step :=
          mul_le_mul_of_nonneg_right (hm_le.trans hceil_lt.le) hstep_pos.le
        rw [add_mul, div_mul_cancel₀ _ hstep_pos.ne', one_mul] at h1
        dsimp only [gridE]; linarith
      have habs : E_min ≤ |gridE m| := by rwa [abs_of_pos hpos]
      exact ⟨habs, by rwa [abs_of_pos hpos], eta_ext_lo hN1 hδ0 habs⟩
    have hcov : {ω | E_min ≤ (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩} ⊆
        {ω | 8 * Real.sqrt c₂ < ‖H₁ ω‖} ∪
        ⋃ m : Fin K, {ω | (1 / 2 : ℝ) ≤ edgeImTrace (H₁ ω) (gridE m) (gridη m)} := by
      intro ω hω
      simp only [mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
      by_cases hbig : 8 * Real.sqrt c₂ < ‖H₁ ω‖
      · exact Or.inl hbig
      · right; push Not at hbig
        set lam := (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩
        have hlam_hi : lam ≤ 8 * Real.sqrt c₂ := (hlam_le_norm ω).trans hbig
        set m₀ : ℕ := Nat.floor ((lam - E_min) / h_step)
        have hm₀_lt : m₀ < K := by
          have h1 : (lam - E_min) / h_step ≤ (8 * Real.sqrt c₂ - E_min) / h_step :=
            div_le_div_of_nonneg_right (by linarith) hstep_pos.le
          have h2 : m₀ ≤ Nat.ceil ((8 * Real.sqrt c₂ - E_min) / h_step) := by
            exact_mod_cast (Nat.floor_le (div_nonneg (sub_nonneg.mpr hω) hstep_pos.le)).trans
              (h1.trans (Nat.le_ceil _))
          exact Nat.lt_succ_of_le h2
        refine ⟨⟨m₀, hm₀_lt⟩, ?_⟩
        have hfl_le : (m₀ : ℝ) ≤ (lam - E_min) / h_step :=
          Nat.floor_le (div_nonneg (sub_nonneg.mpr hω) hstep_pos.le)
        have hlt_fl : (lam - E_min) / h_step < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hdist : |lam - gridE ⟨m₀, hm₀_lt⟩| ≤ h_step := by
          have hlo := (le_div_iff₀ hstep_pos).mp hfl_le
          have hhi := (div_lt_iff₀ hstep_pos).mp hlt_fl
          dsimp only [gridE]; rw [abs_le]; constructor <;> linarith
        obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_eigenvalues₀ (hW₁.isHermitian ω) ⟨0, by simp [hN]⟩
        exact half_le_edgeImTrace_of_exists_eig (hW₁.isHermitian ω)
          (hstep_pos.trans_le (hE_grid_bounds ⟨m₀, hm₀_lt⟩).2.2)
          ⟨j₀, by rw [hj₀]; exact hdist.trans (hE_grid_bounds ⟨m₀, hm₀_lt⟩).2.2⟩
    have hp_exp : D + 2 ≤ (p : ℝ) * γ_min :=
      (div_le_iff₀ hγ_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    have hmp := measurePreserving_coords_of_real_symm_wigner hW₁ hreal₁
    have hgrid_pt (m : Fin K) :
        P₁.real {ω | (1 / 2 : ℝ) ≤ edgeImTrace (H₁ ω) (gridE m) (gridη m)} ≤
          2 ^ p * (2 * C_tilde + C_lin) * (N : ℝ) ^ (-(D + 2)) := by
      obtain ⟨hm_lo, hm_hi, hm_η⟩ := hE_grid_bounds m
      have hηm_pos : 0 < gridη m := hstep_pos.trans_le hm_η
      set Sm : Set Ω₁ := {ω | (1 / 2 : ℝ) ≤ edgeImTrace (H₁ ω) (gridE m) (gridη m)}
      have hf_meas : Measurable (fun ω ↦ edgeImTrace (H₁ ω) (gridE m) (gridη m)) := by
        have heq : (fun ω ↦ edgeImTrace (H₁ ω) (gridE m) (gridη m)) =
            (fun x ↦ edgeImTrace (symmMatrixOfCoords x) (gridE m) (gridη m)) ∘
              (fun ω q ↦ (H₁ ω q.val.1 q.val.2).re) := funext fun ω ↦ by simp [hmp.2.2 ω]
        rw [heq]
        exact (continuous_edgeImTrace_coords (gridE m) hηm_pos.ne').measurable.comp
          hmp.2.1.measurable
      have hSm_meas : MeasurableSet Sm := measurableSet_le measurable_const hf_meas
      have hfp_int : Integrable (fun ω ↦ (edgeImTrace (H₁ ω) (gridE m) (gridη m)) ^ p) P₁ :=
        Integrable.of_bound (hf_meas.pow_const p).aestronglyMeasurable ((N : ℝ) ^ p)
          (ae_of_all P₁ fun ω ↦ by
            have hH := hW₁.isHermitian ω
            rw [Real.norm_of_nonneg (pow_nonneg (edgeImTrace_nonneg hH _ hηm_pos) p)]
            exact pow_le_pow_left₀ (edgeImTrace_nonneg hH _ hηm_pos)
              (edgeImTrace_le_card hH _ hηm_pos) p)
      have hmarkov : (1 / 2 : ℝ) ^ p * P₁.real Sm ≤
          ∫ ω, (edgeImTrace (H₁ ω) (gridE m) (gridη m)) ^ p ∂P₁ := by
        have hind : ∫ ω, Sm.indicator (fun _ ↦ (1 / 2 : ℝ) ^ p) ω ∂P₁ =
            (1 / 2 : ℝ) ^ p * P₁.real Sm := by
          rw [integral_indicator_const _ hSm_meas, smul_eq_mul, mul_comm]
        rw [← hind]
        refine integral_mono ((integrable_const _).indicator hSm_meas) hfp_int fun ω ↦ ?_
        by_cases hω : ω ∈ Sm
        · rw [Set.indicator_of_mem hω]; exact pow_le_pow_left₀ (by norm_num) hω p
        · rw [Set.indicator_of_notMem hω]
          exact pow_nonneg (edgeImTrace_nonneg (hW₁.isHermitian ω) _ hηm_pos) p
      have hpow1 : (N : ℝ) ^ (-(p : ℝ) * δ_tilde) ≤ (N : ℝ) ^ (-(D + 2)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by
          linarith [mul_le_mul_of_nonneg_left (min_le_right α_p δ_tilde) (Nat.cast_nonneg p)])
      have hpow2 : (N : ℝ) ^ (-(p : ℝ) * α_p) ≤ (N : ℝ) ^ (-(D + 2)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by
          linarith [mul_le_mul_of_nonneg_left (min_le_left α_p δ_tilde) (Nat.cast_nonneg p)])
      have hint_bd : ∫ ω, (edgeImTrace (H₁ ω) (gridE m) (gridη m)) ^ p ∂P₁ ≤
          (2 * C_tilde + C_lin) * (N : ℝ) ^ (-(D + 2)) := by
        calc _ ≤ 2 * (C_tilde * (N : ℝ) ^ (-(p : ℝ) * δ_tilde)) +
                  C_lin * (N : ℝ) ^ (-(p : ℝ) * α_p) :=
              (hN_lin hN_lin' hW₁ hreal₁ hB₁ h4₁ (gridE m) hm_lo hm_hi).trans
                (add_le_add (mul_le_mul_of_nonneg_left (htilde _ hm_lo hm_hi) zero_le_two) le_rfl)
          _ ≤ (2 * C_tilde + C_lin) * (N : ℝ) ^ (-(D + 2)) := by nlinarith
      have h2p : 2 ^ p * ((1 / 2 : ℝ) ^ p * P₁.real Sm) = P₁.real Sm := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      rw [← h2p]
      exact (mul_le_mul_of_nonneg_left (hmarkov.trans hint_bd) (by positivity)).trans_eq (by ring)
    have hK_le : (K : ℝ) ≤ (8 * Real.sqrt c₂ + 2) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hceil_lt := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hrange) hstep_pos.le)
      have h1 : (8 * Real.sqrt c₂ - E_min) / h_step ≤
          8 * Real.sqrt c₂ * (N : ℝ) ^ ((2 : ℝ) / 3) := by
        have hE_pos : 0 ≤ E_min := by
          dsimp only [E_min]; linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3 + 10 * δ)]
        rw [div_eq_mul_inv, show h_step⁻¹ = (N : ℝ) ^ ((2 : ℝ) / 3) by
          dsimp only [h_step]; rw [← Real.rpow_neg hNpos.le]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hN23 : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hN1 (by norm_num)
      have hK_cast : (K : ℝ) = (Nat.ceil ((8 * Real.sqrt c₂ - E_min) / h_step) : ℝ) + 1 := by
        dsimp only [K]; push_cast; rfl
      linarith
    have hunion_le : P₁.real (⋃ m : Fin K,
        {ω | (1 / 2 : ℝ) ≤ edgeImTrace (H₁ ω) (gridE m) (gridη m)}) ≤
        (8 * Real.sqrt c₂ + 2) * 2 ^ p * (2 * C_tilde + C_lin) * (N : ℝ) ^ (-D) := by
      rw [show (⋃ m : Fin K, {ω | (1 / 2 : ℝ) ≤ edgeImTrace (H₁ ω) (gridE m) (gridη m)}) =
          ⋃ m ∈ (Finset.univ : Finset (Fin K)),
            {ω | (1 / 2 : ℝ) ≤ edgeImTrace (H₁ ω) (gridE m) (gridη m)} by simp]
      calc _ ≤ ∑ m : Fin K, P₁.real {ω | (1 / 2 : ℝ) ≤ edgeImTrace (H₁ ω) (gridE m) (gridη m)} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ (K : ℝ) * (2 ^ p * (2 * C_tilde + C_lin) * (N : ℝ) ^ (-(D + 2))) :=
            (Finset.sum_le_sum fun m _ ↦ hgrid_pt m).trans_eq (by simp)
        _ ≤ (8 * Real.sqrt c₂ + 2) * 2 ^ p * (2 * C_tilde + C_lin) *
              ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(D + 2))) :=
            (mul_le_mul_of_nonneg_right hK_le (by positivity)).trans_eq (by ring)
        _ ≤ (8 * Real.sqrt c₂ + 2) * 2 ^ p * (2 * C_tilde + C_lin) * (N : ℝ) ^ (-D) := by
            rw [← Real.rpow_add hNpos]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
    calc P₁.real {ω | E_min ≤ (hW₁.isHermitian ω).eigenvalues₀ ⟨0, by simp [hN]⟩}
        ≤ P₁.real {ω | 8 * Real.sqrt c₂ < ‖H₁ ω‖} +
            P₁.real (⋃ m : Fin K, {ω | (1 / 2 : ℝ) ≤ edgeImTrace (H₁ ω) (gridE m) (gridη m)}) :=
          (measureReal_mono hcov).trans (measureReal_union_le _ _)
      _ ≤ C_tot * (N : ℝ) ^ (-D) := by
          have := add_le_add hop_tail hunion_le; dsimp only [C_tot]; linarith

end EdgeImTraceLindebergAndNoOutliers

/-! ### 3. Bulk-Tail `edgeImTrace` Comparison and Stage-A `twEdgeCut₁` Comparison -/

section BulkTailAndEdgeCutoffComparison

/-- **Bulk-tail Lindeberg comparison for `edgeImTrace`** at scale `η₀ = N^(-2/3)` near the
spectral edge (`|E - 2| ≤ N^(-2/3 + γ₂)`, `0 < γ₂ ≤ 1/6`). -/
theorem integral_im_trace_lindeberg_le {c₁ c₂ c₃ φ M₄ γ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 4)
    (hM₄ : 0 < M₄) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1 / 6) :
    let β : ℝ := min (1 / 24) (φ / 4)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω₁ : Type*} [MeasurableSpace Ω₁]
      {P₁ : Measure Ω₁} {H₁ : Ω₁ → Matrix (Fin N) (Fin N) ℂ},
      IsAsymptoticWignerMatrix H₁ P₁ c₁ c₂ c₃ →
      IsRealSymmetricEnsemble H₁ →
      (∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ 2 * (N : ℝ) ^ (-φ)) →
      (∀ i j : Fin N, ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁ ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ))) →
      let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H₁ ω i j‖ ^ 2 ∂P₁
      let M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H₁ ω i j).re ^ 3 ∂P₁
      ∀ E : ℝ, |E - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
        let η₀ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
        |∫ ω, edgeImTrace (H₁ ω) E η₀ ∂P₁ -
          ∫ x, edgeImTrace (symmMatrixOfCoords x) E η₀ ∂twoPointEnsembleMeasure S M₃| ≤
            C * (N : ℝ) ^ (-β / 2) := by
  intro β
  have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 24 := min_le_left _ _
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set C_sup : ℝ := (c₂ + M₄) / (2 * c₁) + Real.sqrt c₂
  set W_sum : ℝ := (C_sup ^ 3 + (c₂ + M₄) / 2) / 6 + (C_sup ^ 4 + M₄) / 24
  obtain ⟨N₀, hN₀1, hbase⟩ := exists_stageA_threshold hc₁ hc₁₂ hc₃ hφ0 hφ1
    (M₄ := M₄) (E₀ := 3) (by norm_num) (D := 4) (by norm_num)
  refine ⟨N₀, W_sum * 74112, by positivity, ?_⟩
  intro N hN Ω₁ _ P₁ H₁ hW₁ hreal₁ hB₁ h4₁ S M₃ E hE η₀
  have hN1_nat : 1 ≤ N := hN₀1.trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1_nat
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1_nat
  obtain ⟨hCsup_B, h64, h2N, _, hN_wll⟩ := hbase hN
  obtain ⟨hE3, hIm_msc⟩ := im_msc_near_two_le hN1 hγ₂0 hγ₂1 h2N hE
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hNpos _
  have hη₀_le1 : η₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  obtain ⟨_, _, hS_sym, _, hrow, hlb, hub, _, _, _, _, _, _, _⟩ :=
    wigner_twoPoint_moment_package hN1_nat hW₁ hreal₁ hM₄ hB₁ h4₁
  have hcomp := hybrid_lindeberg_const_compare hN1_nat hW₁ hreal₁ hM₄ hB₁ h4₁ hCsup_B
    (D := 4) (Good_WLL := wllGoodSet N 3 β)
    (fun ν _ hBν hmν hvν ↦ hN_wll S ν hS_sym hrow hlb hub hBν hmν hvν)
    (F := fun A ↦ edgeImTrace A E η₀)
    (fun A hA q ↦ (contDiff_edgeImTrace hA (Matrix.isHermitian_symmElementary q.val.1 q.val.2)
      E hη₀_pos).of_le (WithTop.coe_le_coe.mpr le_top))
    (continuous_edgeImTrace_coords E hη₀_pos.ne')
    ⟨(N : ℝ), fun x ↦ by
      have hH := symmMatrixOfCoords_isHermitian x
      rw [abs_of_nonneg (edgeImTrace_nonneg hH E hη₀_pos)]
      exact edgeImTrace_le_card hH E hη₀_pos⟩
    (M_good := 73728 * (N : ℝ) ^ (-β)) (M_det := 384 * (N : ℝ) ^ (3 : ℝ))
    (by positivity) (by positivity)
    (fun x hx hxB q t ht ↦ by
      have hA := symmMatrixOfCoords_isHermitian x
      obtain ⟨hG_bd, hIm_bd, _⟩ := rankTwo_good_resolvent_bounds hE3 le_rfl
        (hη₀_le1.trans (by norm_num)) hη₀_pos
        (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)) h64 hIm_msc hx hxB q ht
      set k : ℕ := (if q.val.1 = q.val.2 then 2 else 3) + 1
      have hk1 : 1 ≤ k := by dsimp only [k]; split_ifs <;> norm_num
      refine (abs_iteratedDeriv_edgeImTrace_le hA q.val.1 q.val.2 hη₀_pos (by norm_num)
        (by positivity) hk1 hG_bd hIm_bd).trans ?_
      have hc : (k.factorial : ℝ) * 2 ^ k * (4 : ℝ) ^ (k - 1) * 3 ≤ 73728 := by
        dsimp only [k]; split_ifs <;> norm_num [Nat.factorial]
      calc (k.factorial : ℝ) * 2 ^ k * (4 : ℝ) ^ (k - 1) * (3 * (N : ℝ) ^ (-β))
          = ((k.factorial : ℝ) * 2 ^ k * (4 : ℝ) ^ (k - 1) * 3) * (N : ℝ) ^ (-β) := by ring
        _ ≤ 73728 * (N : ℝ) ^ (-β) := mul_le_mul_of_nonneg_right hc (by positivity))
    (fun x q t _ ↦ by
      have hA := symmMatrixOfCoords_isHermitian x
      set u := t - x q
      have hAt := hA.add ((Matrix.isHermitian_symmElementary q.val.1 q.val.2).smul
        (IsSelfAdjoint.all u))
      set k : ℕ := (if q.val.1 = q.val.2 then 2 else 3) + 1
      have hk1 : 1 ≤ k := by dsimp only [k]; split_ifs <;> norm_num
      have hk4 : k ≤ 4 := by dsimp only [k]; split_ifs <;> norm_num
      have hG (a b : Fin N) : ‖(symmMatrixOfCoords x + u • Matrix.symmElementary q.val.1 q.val.2 -
          (⟨E, η₀⟩ : ℂ) • 1)⁻¹ a b‖ ≤ η₀⁻¹ := by
        simpa [abs_of_pos hη₀_pos] using hAt.norm_inv_sub_smul_one_apply_le (z := ⟨E, η₀⟩)
          (by simp [hη₀_pos.ne']) a b
      refine (abs_iteratedDeriv_edgeImTrace_le hA q.val.1 q.val.2 hη₀_pos (by positivity)
        (by positivity) hk1 (fun a _ b _ ↦ hG a b)
        (fun a _ ↦ ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hG a a))).trans ?_
      have hc : (k.factorial : ℝ) * 2 ^ k ≤ 384 := by
        dsimp only [k]; split_ifs <;> norm_num [Nat.factorial]
      have hpow : η₀⁻¹ ^ (k - 1) * η₀⁻¹ ≤ (N : ℝ) ^ (3 : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
        calc η₀⁻¹ ^ k ≤ η₀⁻¹ ^ 4 := pow_le_pow_right₀ ((one_le_inv₀ hη₀_pos).mpr hη₀_le1) hk4
          _ = (N : ℝ) ^ ((8 : ℝ) / 3) := by
              dsimp only [η₀]
              rw [← Real.rpow_neg hNpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
              congr 1; push_cast; ring
          _ ≤ (N : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      calc (k.factorial : ℝ) * 2 ^ k * η₀⁻¹ ^ (k - 1) * η₀⁻¹
          = ((k.factorial : ℝ) * 2 ^ k) * (η₀⁻¹ ^ (k - 1) * η₀⁻¹) := by ring
        _ ≤ 384 * (N : ℝ) ^ (3 : ℝ) := mul_le_mul hc hpow (by positivity) (by norm_num))
  refine hcomp.trans ?_
  have h1 : (N : ℝ) ^ (-β) ≤ (N : ℝ) ^ (-β / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h2 : (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(4 : ℝ)) ≤ (N : ℝ) ^ (-β / 2) := by
    rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsum_le : 73728 * (N : ℝ) ^ (-β) + 384 * (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(4 : ℝ)) ≤
      74112 * (N : ℝ) ^ (-β / 2) := by
    have : 384 * (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(4 : ℝ)) =
        384 * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(4 : ℝ))) := by ring
    linarith
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

private lemma rankTwo_vertical_good_resolvent_bounds {N : ℕ} {x : GoeUpTri N → ℝ}
    {β φ γ₂ γ_η E : ℝ} (hN1 : (1 : ℝ) ≤ N) (hβ1 : β ≤ 1 / 24)
    (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ β / 4) (hγη0 : 0 < γ_η) (hγη1 : γ_η ≤ β / 4)
    (hE : |E - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂))
    (h64 : 64 * (N : ℝ) ^ (-φ) ≤ (N : ℝ) ^ (-β))
    (h2N : 2 ≤ (N : ℝ) ^ (1 / 4 - β)) (h4N : 4 ≤ (N : ℝ) ^ (β / 4))
    (hx_wll : x ∈ wllGoodSet N 3 β)
    (hx_B : ∀ q : GoeUpTri N, |x q| ≤ 2 * (N : ℝ) ^ (-φ))
    (p : GoeUpTri N) {t : ℝ} (ht : t ∈ Icc (-(2 * (N : ℝ) ^ (-φ))) (2 * (N : ℝ) ^ (-φ))) :
    let A := symmMatrixOfCoords x; let u := t - x p
    let η₂ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - γ_η)
    let G := (A + u • Matrix.symmElementary p.val.1 p.val.2 - (⟨E, η₂⟩ : ℂ) • 1)⁻¹
    (∀ a ∈ ({p.val.1, p.val.2} : Finset (Fin N)), ∀ b ∈ ({p.val.1, p.val.2} : Finset (Fin N)),
      ‖G a b‖ ≤ 4) ∧
    (∀ a ∈ ({p.val.1, p.val.2} : Finset (Fin N)), |(G a a).im| ≤ 4 * (N : ℝ) ^ (-β + γ_η)) ∧
    (p.val.1 ≠ p.val.2 → ‖G p.val.1 p.val.2‖ ≤ 4 * (N : ℝ) ^ (-β + γ_η)) := by
  intro A u η₂ G
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hA : A.IsHermitian := symmMatrixOfCoords_isHermitian x
  set η₁ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  have hη₁_pos : 0 < η₁ := Real.rpow_pos_of_pos hNpos _
  have hη₂_pos : 0 < η₂ := Real.rpow_pos_of_pos hNpos _
  have hη₂_le_η₁ : η₂ ≤ η₁ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hη₁_le1 : η₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hrat : η₁ / η₂ = (N : ℝ) ^ γ_η := by
    dsimp only [η₁, η₂]; rw [← Real.rpow_sub hNpos]; congr 1; ring
  obtain ⟨hE3, hIm_msc⟩ := im_msc_near_two_le hN1 hγ₂0 (by linarith) h2N hE
  set z₁ : ℂ := ⟨E, η₁⟩; set z₂ : ℂ := ⟨E, η₂⟩
  set G1 := (A - z₁ • 1)⁻¹; set G2 := (A - z₂ • 1)⁻¹
  have hz1_wll := (hx_wll z₁ (by simpa [z₁] using hE3) le_rfl
    (by simpa [z₁] using hη₁_le1.trans (by norm_num))).1
  have hm_lt1 : ‖resolventTransform (semicircleReal 0 1) z₁‖ ≤ 1 :=
    (tw_norm_resTrans_sc_lt_one₁ (z := z₁) hη₁_pos).le
  have hG1_im (a : Fin N) : (G1 a a).im ≤ 2 * (N : ℝ) ^ (-β) := by
    have h1 := hz1_wll a a; simp only [ite_true] at h1
    linarith [im_sub_le_of_norm_sub h1]
  have hG1_off (a b : Fin N) (hab : a ≠ b) : ‖G1 a b‖ ≤ (N : ℝ) ^ (-β) := by
    simpa [hab] using hz1_wll a b
  have hG1_all (a b : Fin N) : ‖G1 a b‖ ≤ 1 + (N : ℝ) ^ (-β) := by
    by_cases hab : a = b
    · subst hab; have h1 := hz1_wll a a; simp only [ite_true] at h1
      calc ‖G1 a a‖ = ‖(G1 a a - resolventTransform (semicircleReal 0 1) z₁) +
              resolventTransform (semicircleReal 0 1) z₁‖ := by ring_nf
        _ ≤ ‖G1 a a - resolventTransform (semicircleReal 0 1) z₁‖ +
              ‖resolventTransform (semicircleReal 0 1) z₁‖ := norm_add_le _ _
        _ ≤ (N : ℝ) ^ (-β) + 1 := add_le_add h1 hm_lt1
        _ = 1 + (N : ℝ) ^ (-β) := add_comm _ _
    · linarith [hG1_off a b hab]
  have hG2_im (a : Fin N) : (G2 a a).im ≤ 2 * (N : ℝ) ^ (-β + γ_η) := by
    calc (G2 a a).im ≤ (η₁ / η₂) * (G1 a a).im :=
          im_inv_sub_smul_one_le_vertical hA E hη₂_pos hη₂_le_η₁ a
      _ ≤ (N : ℝ) ^ γ_η * (2 * (N : ℝ) ^ (-β)) := by
          rw [hrat]; exact mul_le_mul_of_nonneg_left (hG1_im a) (by positivity)
      _ = 2 * (N : ℝ) ^ (-β + γ_η) := by rw [Real.rpow_add hNpos]; ring
  have hG2_sub (a b : Fin N) : ‖G2 a b - G1 a b‖ ≤ 2 * (N : ℝ) ^ (-β + γ_η) := by
    have hnn_b : 0 ≤ (G1 b b).im := (hA.im_inv_sub_smul_one_apply_self_pos (z := z₁) hη₁_pos b).le
    have hprod : (G1 a a).im * (G1 b b).im ≤ (2 * (N : ℝ) ^ (-β)) ^ 2 := by
      rw [sq]; exact mul_le_mul (hG1_im a) (hG1_im b) hnn_b (by positivity)
    calc ‖G2 a b - G1 a b‖
        ≤ (η₁ / η₂) * Real.sqrt ((G1 a a).im * (G1 b b).im) :=
          norm_inv_sub_smul_one_sub_vertical_le hA E hη₂_pos hη₂_le_η₁ a b
      _ ≤ (N : ℝ) ^ γ_η * Real.sqrt ((2 * (N : ℝ) ^ (-β)) ^ 2) := by
          rw [hrat]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by positivity)
      _ = (N : ℝ) ^ γ_η * (2 * (N : ℝ) ^ (-β)) := by rw [Real.sqrt_sq (by positivity)]
      _ = 2 * (N : ℝ) ^ (-β + γ_η) := by rw [Real.rpow_add hNpos]; ring
  have hβ_le_bg : (N : ℝ) ^ (-β) ≤ (N : ℝ) ^ (-β + γ_η) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h4bg_le1 : 4 * (N : ℝ) ^ (-β + γ_η) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right h4N (by positivity : 0 ≤ (N : ℝ) ^ (-β + γ_η))
    rw [← Real.rpow_add hNpos] at h1
    exact h1.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  have hG2_le2 (a b : Fin N) : ‖G2 a b‖ ≤ 2 := by
    calc ‖G2 a b‖ = ‖G1 a b + (G2 a b - G1 a b)‖ := by ring_nf
      _ ≤ ‖G1 a b‖ + ‖G2 a b - G1 a b‖ := norm_add_le _ _
      _ ≤ (1 + (N : ℝ) ^ (-β)) + 2 * (N : ℝ) ^ (-β + γ_η) :=
          add_le_add (hG1_all a b) (hG2_sub a b)
      _ ≤ 2 := by linarith
  have hG2_off (a b : Fin N) (hab : a ≠ b) : ‖G2 a b‖ ≤ 3 * (N : ℝ) ^ (-β + γ_η) := by
    calc ‖G2 a b‖ = ‖G1 a b + (G2 a b - G1 a b)‖ := by ring_nf
      _ ≤ ‖G1 a b‖ + ‖G2 a b - G1 a b‖ := norm_add_le _ _
      _ ≤ (N : ℝ) ^ (-β) + 2 * (N : ℝ) ^ (-β + γ_η) :=
          add_le_add (hG1_off a b hab) (hG2_sub a b)
      _ ≤ 3 * (N : ℝ) ^ (-β + γ_η) := by linarith
  have hu_le : |u| ≤ 4 * (N : ℝ) ^ (-φ) := by
    calc |t - x p| ≤ |t| + |x p| := abs_sub _ _
      _ ≤ 2 * (N : ℝ) ^ (-φ) + 2 * (N : ℝ) ^ (-φ) := add_le_add (abs_le.mpr ht) (hx_B p)
      _ = 4 * (N : ℝ) ^ (-φ) := by ring
  have hstab := rankTwo_resolvent_stability hA p.val.1 p.val.2 (z := z₂) (by simp [z₂, hη₂_pos.ne'])
    (K := 2) (t := u) (by norm_num) (fun a _ b _ ↦ hG2_le2 a b) (by linarith)
  have hAt : (A + u • Matrix.symmElementary p.val.1 p.val.2).IsHermitian :=
    hA.add ((Matrix.isHermitian_symmElementary p.val.1 p.val.2).smul (IsSelfAdjoint.all u))
  refine ⟨fun a ha b hb ↦ (hstab.1 a ha b hb).trans_eq (by norm_num), fun a ha ↦ ?_, fun hne ↦ ?_⟩
  · have hpos : 0 < (G a a).im := hAt.im_inv_sub_smul_one_apply_self_pos (z := z₂) hη₂_pos a
    rw [abs_of_pos hpos]
    linarith [im_sub_le_of_norm_sub (hstab.2 a ha a ha), hG2_im a]
  · calc ‖G p.val.1 p.val.2‖ =
      ‖G2 p.val.1 p.val.2 + (G p.val.1 p.val.2 - G2 p.val.1 p.val.2)‖ := by ring_nf
      _ ≤ ‖G2 p.val.1 p.val.2‖ + ‖G p.val.1 p.val.2 - G2 p.val.1 p.val.2‖ := norm_add_le _ _
      _ ≤ 3 * (N : ℝ) ^ (-β + γ_η) + 4 * |u| * (2 : ℝ) ^ 2 :=
          add_le_add (hG2_off p.val.1 p.val.2 hne) (hstab.2 p.val.1 (by simp) p.val.2 (by simp))
      _ ≤ 4 * (N : ℝ) ^ (-β + γ_η) := by linarith

/-- **Stage-A smooth-cutoff comparison `H₁ ↔ H̃`**: for `β = min (1/24) (φ/4)`, `0 < γ₂ ≤ β/4`,
`0 < γ_η ≤ β/4`, and `E₁, E₂` within `N^(-2/3 + γ₂)` of `2`, the expectations of
`twEdgeCut₁ (edgeResolventInt · E₁ E₂ η₂)` at `η₂ = N^(-2/3 - γ_η)` differ by `≤ C N^(-β/2)`. -/
theorem edgeCutoff_lindeberg_compare {c₁ c₂ c₃ φ M₄ γ₂ γ_η : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 4)
    (hM₄ : 0 < M₄) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ min (1 / 24) (φ / 4) / 4)
    (hγη0 : 0 < γ_η) (hγη1 : γ_η ≤ min (1 / 24) (φ / 4) / 4) :
    let β : ℝ := min (1 / 24) (φ / 4)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
        {H₁ : Ω₁ → Matrix (Fin N) (Fin N) ℂ}, IsAsymptoticWignerMatrix H₁ P₁ c₁ c₂ c₃ →
        IsRealSymmetricEnsemble H₁ →
        (∀ ω (i j : Fin N), ‖H₁ ω i j‖ ≤ 2 * (N : ℝ) ^ (-φ)) →
        (∀ i j : Fin N, ∫ ω, ‖H₁ ω i j‖ ^ 4 ∂P₁ ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ))) →
        let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H₁ ω i j‖ ^ 2 ∂P₁
        let M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H₁ ω i j).re ^ 3 ∂P₁
        ∀ E₁ E₂ : ℝ, |E₁ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
          |E₂ - 2| ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + γ₂) →
          let η₂ : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 - γ_η)
          |∫ ω, twEdgeCut₁ (edgeResolventInt (H₁ ω) E₁ E₂ η₂) ∂P₁ -
            ∫ x, twEdgeCut₁ (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
              ∂twoPointEnsembleMeasure S M₃| ≤ C * (N : ℝ) ^ (-β / 2) := by
  intro β
  have hβ1 : β ≤ 1 / 24 := min_le_left _ _
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set C_sup : ℝ := (c₂ + M₄) / (2 * c₁) + Real.sqrt c₂
  set W_sum : ℝ := (C_sup ^ 3 + (c₂ + M₄) / 2) / 6 + (C_sup ^ 4 + M₄) / 24
  obtain ⟨C_cut, hC_cut, hcut_good⟩ := exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le
  obtain ⟨C_det, hC_det, hcut_det⟩ := exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le_det
  obtain ⟨N₀, hN₀1, hbase⟩ := exists_stageA_threshold hc₁ hc₁₂ hc₃ hφ0 hφ1
    (M₄ := M₄) (E₀ := 3) (by norm_num) (D := 5) (by norm_num)
  refine ⟨N₀, W_sum * (C_cut + C_det), by positivity, ?_⟩
  intro N hN Ω₁ _ P₁ H₁ hW₁ hreal₁ hB₁ h4₁ S M₃ E₁ E₂ hE₁ hE₂ η₂
  have hN1_nat : 1 ≤ N := hN₀1.trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1_nat
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1_nat
  obtain ⟨hCsup_B, h64, h4N, h5N, hN_wll⟩ := hbase hN
  have hη₂_pos : 0 < η₂ := Real.rpow_pos_of_pos hNpos _
  have hη₂_le1 : η₂ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hΛ_le : 4 * (N : ℝ) ^ (-β + γ_η) ≤ (N : ℝ) ^ (-β / 2) := by
    calc 4 * (N : ℝ) ^ (-β + γ_η)
        ≤ (N : ℝ) ^ (β / 4) * (N : ℝ) ^ (-β + γ_η) :=
          mul_le_mul_of_nonneg_right h5N (by positivity)
      _ = (N : ℝ) ^ (β / 4 + (-β + γ_η)) := by rw [← Real.rpow_add hNpos]
      _ ≤ (N : ℝ) ^ (-β / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hΛ_le1 : 4 * (N : ℝ) ^ (-β + γ_η) ≤ 1 :=
    hΛ_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  obtain ⟨_, _, hS_sym, _, hrow, hlb, hub, _, _, _, _, _, _, _⟩ :=
    wigner_twoPoint_moment_package hN1_nat hW₁ hreal₁ hM₄ hB₁ h4₁
  have hcomp := hybrid_lindeberg_const_compare hN1_nat hW₁ hreal₁ hM₄ hB₁ h4₁ hCsup_B
    (D := 5) (Good_WLL := wllGoodSet N 3 β)
    (fun ν _ hBν hmν hvν ↦ hN_wll S ν hS_sym hrow hlb hub hBν hmν hvν)
    (F := fun A ↦ twEdgeCut₁ (edgeResolventInt A E₁ E₂ η₂))
    (fun A hA q ↦ (tw_cd_edgeCut₁.of_le (by norm_num)).comp
      ((contDiff_edgeResolventInt hA (Matrix.isHermitian_symmElementary q.val.1 q.val.2)
        E₁ E₂ hη₂_pos).of_le (WithTop.coe_le_coe.mpr le_top)))
    (tw_cd_edgeCut₁.continuous.comp (continuous_edgeResolventInt_coords E₁ E₂ hη₂_pos.ne'))
    ⟨1, fun x ↦ by
      have hb := edgeCutoff_bounds (edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η₂)
      rw [abs_of_nonneg hb.1]; exact hb.2⟩
    (M_good := C_cut * (N : ℝ) ^ (-β / 2)) (M_det := C_det * (N : ℝ) ^ (4 : ℝ))
    (by positivity) (by positivity)
    (fun x hx hxB q t ht ↦ by
      have hA := symmMatrixOfCoords_isHermitian x
      have hA_re : ∀ a b : Fin N, (symmMatrixOfCoords x a b).im = 0 :=
        (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_symmMatrixOfCoords N) x
      have hE_both : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
          let G := (symmMatrixOfCoords x + (t - x q) • Matrix.symmElementary q.val.1 q.val.2 -
            (⟨E, η₂⟩ : ℂ) • 1)⁻¹
          (∀ a ∈ ({q.val.1, q.val.2} : Finset (Fin N)), ∀ b ∈ ({q.val.1, q.val.2} : Finset (Fin N)),
            ‖G a b‖ ≤ 4) ∧
          (∀ a ∈ ({q.val.1, q.val.2} : Finset (Fin N)), |(G a a).im| ≤ 4 * (N : ℝ) ^ (-β + γ_η)) ∧
          (q.val.1 ≠ q.val.2 → ‖G q.val.1 q.val.2‖ ≤ 4 * (N : ℝ) ^ (-β + γ_η)) := fun E hEm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hEm
        rcases hEm with rfl | rfl
        · exact rankTwo_vertical_good_resolvent_bounds hN1 hβ1 hγ₂0 hγ₂1 hγη0 hγη1
            hE₁ h64 h4N h5N hx hxB q ht
        · exact rankTwo_vertical_good_resolvent_bounds hN1 hβ1 hγ₂0 hγ₂1 hγη0 hγη1
            hE₂ h64 h4N h5N hx hxB q ht
      set k : ℕ := (if q.val.1 = q.val.2 then 2 else 3) + 1
      have hk1 : 1 ≤ k := by dsimp only [k]; split_ifs <;> norm_num
      have hk4 : k ≤ 4 := by dsimp only [k]; split_ifs <;> norm_num
      exact ((hcut_good hA hA_re q.val.1 q.val.2 hη₂_pos (by norm_num : (1 : ℝ) ≤ 4) le_rfl
        (by positivity) hΛ_le1 hE_both).1 k hk1 hk4).trans
        (mul_le_mul_of_nonneg_left hΛ_le hC_cut.le))
    (fun x q t _ ↦ by
      have hA := symmMatrixOfCoords_isHermitian x
      set k : ℕ := (if q.val.1 = q.val.2 then 2 else 3) + 1
      have hk1 : 1 ≤ k := by dsimp only [k]; split_ifs <;> norm_num
      have hk4 : k ≤ 4 := by dsimp only [k]; split_ifs <;> norm_num
      have hbd := hcut_det hA q.val.1 q.val.2 E₁ E₂ hη₂_pos hη₂_le1 hk1 (by omega) (t - x q)
      have hpow : η₂⁻¹ ^ k ≤ (N : ℝ) ^ (4 : ℝ) := by
        calc η₂⁻¹ ^ k ≤ η₂⁻¹ ^ 4 := pow_le_pow_right₀ ((one_le_inv₀ hη₂_pos).mpr hη₂_le1) hk4
          _ = (N : ℝ) ^ (4 * ((2 : ℝ) / 3 + γ_η)) := by
              dsimp only [η₂]
              rw [← Real.rpow_neg hNpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
              congr 1; push_cast; ring
          _ ≤ (N : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      exact hbd.trans (mul_le_mul_of_nonneg_left hpow hC_det.le))
  refine hcomp.trans ?_
  have hdet_le : (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(5 : ℝ)) ≤ (N : ℝ) ^ (-β / 2) := by
    rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsum_le : C_cut * (N : ℝ) ^ (-β / 2) +
      C_det * (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(5 : ℝ)) ≤
      (C_cut + C_det) * (N : ℝ) ^ (-β / 2) := by
    have : C_det * (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(5 : ℝ)) =
        C_det * ((N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(5 : ℝ))) := by ring
    nlinarith [hC_det]
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

end BulkTailAndEdgeCutoffComparison

end ProbabilityTheory
