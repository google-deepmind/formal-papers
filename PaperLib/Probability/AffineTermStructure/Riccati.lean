module

public import PaperLib.Probability.AffineTermStructure.Conservativeness

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Global Riccati Well-Posedness and Marginal Uniqueness for Conservative CBI Processes

Building on `PaperLib.Probability.AffineTermStructure.Conservativeness` and
`PaperLib.Probability.AffineTermStructure.Basic`, this module proves **100% in Lean with
standard axioms** the analytical core of generalized Riccati equations and conservative CBI
semigroups:

1. **Global generalized Riccati well-posedness (`kawazu_watanabe_riccati_global_wellposed`)**:
   global existence, $C^1([0, \infty))$ regularity, nonnegativity, and uniqueness among nonnegative
   forward solutions of $\sigma' = \kappa + \mathcal{R}_P(\sigma)$, $\sigma(0) = \lambda$,
   whenever $\kappa > 0$, $\lambda > 0$, or `P.IsConservative`, together with
   `exists_unique_riccati_psi_pos`, `exists_unique_riccati_psi`, and unconditional bond exponents
   `exists_affineBondExponents_of_cbiParams`.
2. **Consequences for `IsConservativeCBIFamily`**:
   necessity of `params.IsConservative` (`IsConservativeCBIFamily.isConservative`), parameter
   identifiability (`IsConservativeCBIFamily.params_unique`), canonical bond-exponent uniqueness
   (`IsConservativeCBIFamily.eqOn_of_martingale_discountedBondProcess`), and unconditional marginal
   transition-law uniqueness (`IsConservativeCBIFamily.map_eq`).

## Main declarations

* `ProbabilityTheory.kawazu_watanabe_riccati_global_wellposed`,
  `ProbabilityTheory.exists_unique_riccati_psi_pos`,
  `ProbabilityTheory.exists_unique_riccati_psi`,
  `ProbabilityTheory.exists_affineBondExponents_of_cbiParams`.
* `ProbabilityTheory.IsConservativeCBIFamily.isConservative`,
  `ProbabilityTheory.IsConservativeCBIFamily.params_unique`,
  `ProbabilityTheory.IsConservativeCBIFamily.eqOn_of_martingale_discountedBondProcess`,
  `ProbabilityTheory.IsConservativeCBIFamily.map_eq`.

## References

* Michał Barski, Rafał Łochowski, *Affine term structure models driven by independent Lévy
  processes*, arXiv:2402.07503 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Global Generalized Riccati Well-Posedness under standard Lean axioms -/

section RiccatiWellPosedness

private lemma contDiffOn_one_of_riccati_nonneg (P : CBIParams) {κ lam : ℝ} {σ : ℝ → ℝ}
    (hσ : ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) lam σ)
    (hσ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ σ t) :
    ContDiffOn ℝ 1 σ (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hσ.hasDerivWithinAt ht).differentiableWithinAt, ?_⟩
  have hcont_rhs : ContinuousOn (fun t ↦ κ + P.branchingMechanism (σ t)) (Ici 0) :=
    continuousOn_const.add (P.continuousOn_branchingMechanism.comp hσ.continuousOn fun _ ht ↦
      hσ_nn ht)
  refine hcont_rhs.congr fun t ht ↦ ?_
  exact (hσ.hasDerivWithinAt ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)

private lemma riccati_apriori_bounds_on_Icc (P : CBIParams) {κ lam T : ℝ}
    (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) {τ : ℝ → ℝ}
    (hcont : ContinuousOn τ (Icc 0 T)) (h0 : τ 0 = lam)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ τ t)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt τ (κ + P.branchingMechanism (τ t)) t) :
    let A_up : ℝ := max 1 |P.linDrift|
    let C_up : ℝ := κ + (P.branchMeasure (Ioi 1)).toReal
    let U_T : ℝ := Real.exp (A_up * T) * (lam + C_up)
    (∀ t ∈ Icc 0 T, τ t ≤ U_T) ∧
    ∀ {K : ℝ}, 0 ≤ K → (∀ y ∈ Icc 0 (U_T + 1), P.branchingMechanism y ≥ -K * y) →
      ∀ t ∈ Icc 0 T, lam * Real.exp (-K * T) ≤ τ t := by
  intro A_up C_up U_T
  have hA_ge1 : 1 ≤ A_up := le_max_left _ _
  have hA_pos : 0 < A_up := zero_lt_one.trans_le hA_ge1
  have hC_nn : 0 ≤ C_up := add_nonneg hκ ENNReal.toReal_nonneg
  have hupp : ∀ t ∈ Icc 0 T, τ t ≤ U_T := by
    let u : ℝ → ℝ := fun t ↦ Real.exp (-A_up * t) * (τ t + C_up / A_up)
    have hu_cont : ContinuousOn u (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hcont.add continuousOn_const)
    have hu_deriv : ∀ t ∈ Ioo 0 T,
        HasDerivAt u (Real.exp (-A_up * t) *
          ((κ + P.branchingMechanism (τ t)) - A_up * τ t - C_up)) t := fun t ht ↦ by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-A_up * s))
          (-A_up * Real.exp (-A_up * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-A_up)).exp
      have hd := he.mul ((hderiv t ht).add_const (C_up / A_up))
      refine hd.congr_deriv ?_
      have hAne : A_up ≠ 0 := hA_pos.ne'
      field_simp [hAne]; ring
    have hu_anti : AntitoneOn u (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hu_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hu_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(hu_deriv t ht).deriv]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
          have hlin := P.branchingMechanism_le_linear (hnn t (Ioo_subset_Icc_self ht))
          have hdrift : P.linDrift * τ t ≤ A_up * τ t :=
            mul_le_mul_of_nonneg_right
              ((le_abs_self P.linDrift).trans (le_max_right 1 |P.linDrift|))
              (hnn t (Ioo_subset_Icc_self ht))
          dsimp only [C_up]
          linarith)
    intro t ht
    have hle0 := hu_anti ⟨le_rfl, hT⟩ ht ht.1
    dsimp only [u] at hle0
    rw [mul_zero, Real.exp_zero, one_mul, h0] at hle0
    have h1 : τ t + C_up / A_up ≤ Real.exp (A_up * t) * (lam + C_up / A_up) := by
      have hm := mul_le_mul_of_nonneg_left hle0 (Real.exp_pos (A_up * t)).le
      rwa [← mul_assoc, ← Real.exp_add, show A_up * t + -A_up * t = 0 by ring, Real.exp_zero,
        one_mul] at hm
    have h2 : C_up / A_up ≤ C_up := div_le_self hC_nn hA_ge1
    have h3 : Real.exp (A_up * t) ≤ Real.exp (A_up * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA_pos.le)
    have h4 : Real.exp (A_up * t) * (lam + C_up / A_up) ≤ Real.exp (A_up * T) * (lam + C_up) :=
      mul_le_mul h3 (by linarith) (add_nonneg hlam (div_nonneg hC_nn hA_pos.le))
        (Real.exp_pos _).le
    have hdiv_nn : 0 ≤ C_up / A_up := div_nonneg hC_nn hA_pos.le
    dsimp only [U_T]
    linarith
  refine ⟨hupp, fun {K} hK hK_low t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * τ s
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  have hg_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt g (Real.exp (K * s) * ((κ + P.branchingMechanism (τ s)) + K * τ s)) s :=
    fun s hs ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (K * r)) (K * Real.exp (K * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul K).exp
      exact (he.mul (hderiv s hs)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hg_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hg_deriv s hs).deriv]
        refine mul_nonneg (Real.exp_pos _).le ?_
        have hmem : τ s ∈ Icc 0 (U_T + 1) :=
          ⟨hnn s (Ioo_subset_Icc_self hs),
            (hupp s (Ioo_subset_Icc_self hs)).trans (by linarith)⟩
        have hlow := hK_low (τ s) hmem
        linarith)
  have hge0 := hg_mono ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [g] at hge0
  rw [mul_zero, Real.exp_zero, one_mul, h0] at hge0
  have h1 : lam * Real.exp (-K * t) ≤ τ t := by
    have hm := mul_le_mul_of_nonneg_right hge0 (Real.exp_pos (-K * t)).le
    rwa [mul_right_comm, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero,
      one_mul] at hm
  have h2 : Real.exp (-K * T) ≤ Real.exp (-K * t) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  exact (mul_le_mul_of_nonneg_left h2 hlam).trans h1

private lemma abs_clamp_sub_le (a b y₁ y₂ : ℝ) :
    |max a (min b y₁) - max a (min b y₂)| ≤ |y₁ - y₂| := by
  have hclamp : ∀ c z₁ z₂ : ℝ, |min c z₁ - min c z₂| ≤ |z₁ - z₂| ∧
      |max c z₁ - max c z₂| ≤ |z₁ - z₂| := fun c z₁ z₂ ↦ by
    constructor <;> (
      rcases le_total c z₁ with h1 | h1 <;> rcases le_total c z₂ with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2,
          sub_self, abs_zero, abs_nonneg] <;>
        rw [abs_le] <;>
        exact ⟨by linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)],
          by linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]⟩)
  exact (hclamp a (min b y₁) (min b y₂)).2.trans (hclamp b y₁ y₂).1

private lemma Icc_mem_nhdsWithin_Ici_at {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

/-- Case 1 of Riccati well-posedness ($\lambda > 0$, $\kappa \ge 0$, no conservativeness
assumption): global existence, strict positivity on $[0, \infty)$, and uniqueness among nonnegative
global solutions. -/
private theorem exists_unique_pos_riccati_of_pos_init (P : CBIParams) {κ lam : ℝ}
    (hκ : 0 ≤ κ) (hlam : 0 < lam) :
    ∃ σ : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) lam σ ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < σ t) ∧
      ∀ τ : ℝ → ℝ,
        ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) lam τ →
        (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ τ t) →
        EqOn τ σ (Ici 0) := by
  classical
  let A_up : ℝ := max 1 |P.linDrift|
  let C_up : ℝ := κ + (P.branchMeasure (Ioi 1)).toReal
  have hC_nn : 0 ≤ C_up := add_nonneg hκ ENNReal.toReal_nonneg
  let U_nat (N : ℕ) : ℝ := Real.exp (A_up * (N : ℝ)) * (lam + C_up)
  let b_nat (N : ℕ) : ℝ := U_nat N + 1
  have hb_nn : ∀ N : ℕ, 0 ≤ b_nat N := fun N ↦ by dsimp [b_nat, U_nat]; positivity
  have hK_ex : ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ y ∈ Icc 0 (b_nat N), P.branchingMechanism y ≥ -K * y :=
    fun N ↦ P.branchingMechanism_ge_neg_linear_on_Icc (hb_nn N)
  choose K_nat hK_nn hK_low using hK_ex
  let m_nat (N : ℕ) : ℝ := lam * Real.exp (-K_nat N * (N : ℝ))
  let a_nat (N : ℕ) : ℝ := m_nat N / 2
  have hm_pos : ∀ N : ℕ, 0 < m_nat N := fun N ↦ mul_pos hlam (Real.exp_pos _)
  have ha_pos : ∀ N : ℕ, 0 < a_nat N := fun N ↦ half_pos (hm_pos N)
  have hlam_in : ∀ N : ℕ, lam ∈ Ioo (a_nat N) (b_nat N) := fun N ↦ by
    have hm_le_lam : m_nat N ≤ lam :=
      mul_le_of_le_one_right hlam.le
        (Real.exp_le_one_iff.mpr (by nlinarith [hK_nn N, Nat.cast_nonneg (α := ℝ) N]))
    have hlam_le_U : lam ≤ U_nat N := by
      have h1 : 1 ≤ Real.exp (A_up * (N : ℝ)) :=
        Real.one_le_exp (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Nat.cast_nonneg N))
      dsimp [U_nat]; nlinarith
    exact ⟨by dsimp [a_nat]; linarith, by dsimp [b_nat]; linarith⟩
  have hab_nat : ∀ N : ℕ, a_nat N ≤ b_nat N := fun N ↦
    (hlam_in N).1.le.trans (hlam_in N).2.le
  let f_clamp (N : ℕ) (y : ℝ) : ℝ := κ + P.branchingMechanism (max (a_nat N) (min (b_nat N) y))
  have hlip_ex : ∀ N : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ y₁ y₂ : ℝ, |f_clamp N y₁ - f_clamp N y₂| ≤ L * |y₁ - y₂| := fun N ↦ by
    obtain ⟨L, hL_nn, hL⟩ := P.lipschitzOn_branchingMechanism_Icc (ha_pos N) (hab_nat N)
    refine ⟨L, hL_nn, fun y₁ y₂ ↦ ?_⟩
    have hm1 : max (a_nat N) (min (b_nat N) y₁) ∈ Icc (a_nat N) (b_nat N) :=
      ⟨le_max_left _ _, max_le (hab_nat N) (min_le_left _ _)⟩
    have hm2 : max (a_nat N) (min (b_nat N) y₂) ∈ Icc (a_nat N) (b_nat N) :=
      ⟨le_max_left _ _, max_le (hab_nat N) (min_le_left _ _)⟩
    dsimp only [f_clamp]
    rw [add_sub_add_left_eq_sub]
    exact (hL _ hm1 _ hm2).trans (mul_le_mul_of_nonneg_left (abs_clamp_sub_le _ _ _ _) hL_nn)
  choose L_nat hL_nn hL_lip using hlip_ex
  have hsol_ex : ∀ N : ℕ, ∃ σN : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ y ↦ f_clamp N y) lam σN := fun N ↦
    ODE.exists_isGlobalODESolutionIci (f := fun _ y ↦ f_clamp N y) (L := fun _ ↦ L_nat N)
      continuousOn_const (fun _ ↦ continuousOn_const)
      (fun _ _ u v ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hL_lip N u v) lam
  choose σ_nat hσ_nat using hsol_ex
  have hσ_in : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc 0 (N : ℝ) → σ_nat N t ∈ Ioo (a_nat N) (b_nat N) := by
    intro N t ht
    by_contra hnot
    let B_exit : Set ℝ := {s ∈ Icc 0 (N : ℝ) | σ_nat N s ∉ Ioo (a_nat N) (b_nat N)}
    have hB_ne : B_exit.Nonempty := ⟨t, ht, hnot⟩
    have hB_bdd : BddBelow B_exit := ⟨0, fun s hs ↦ hs.1.1⟩
    let σ_ext : ℝ → ℝ := fun r ↦ σ_nat N (max r 0)
    have hcont_ext : Continuous σ_ext :=
      (hσ_nat N).continuousOn.comp_continuous (continuous_id.max continuous_const)
        fun r ↦ le_max_right r 0
    have hB_closed : IsClosed B_exit := by
      have heq_set : B_exit = Icc 0 (N : ℝ) ∩ σ_ext ⁻¹' (Ioo (a_nat N) (b_nat N))ᶜ := by
        ext s; simp only [B_exit, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage,
          mem_compl_iff, σ_ext]
        exact ⟨fun ⟨hs, hns⟩ ↦ ⟨hs, by rwa [max_eq_left hs.1]⟩,
          fun ⟨hs, hns⟩ ↦ ⟨hs, by rwa [max_eq_left hs.1] at hns⟩⟩
      rw [heq_set]
      exact isClosed_Icc.inter (isOpen_Ioo.isClosed_compl.preimage hcont_ext)
    let t_s : ℝ := sInf B_exit
    have ht_mem : t_s ∈ B_exit := hB_closed.csInf_mem hB_ne hB_bdd
    have ht_pos : 0 < t_s := lt_of_le_of_ne ht_mem.1.1 fun h0 ↦
      ht_mem.2 (h0 ▸ (hσ_nat N).apply_zero.symm ▸ hlam_in N)
    have h_before : ∀ s ∈ Ico 0 t_s, σ_nat N s ∈ Ioo (a_nat N) (b_nat N) := fun s hs ↦ by
      by_contra hns
      exact not_lt_of_ge (csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans ht_mem.1.2⟩, hns⟩) hs.2
    have h_on_Icc : ∀ s ∈ Icc 0 t_s, σ_nat N s ∈ Icc (a_nat N) (b_nat N) := fun s hs ↦ by
      have hsub_cl : Icc 0 t_s ⊆ σ_ext ⁻¹' Icc (a_nat N) (b_nat N) := by
        rw [← closure_Ico ht_pos.ne]
        refine (IsClosed.closure_subset_iff (isClosed_Icc.preimage hcont_ext)).mpr fun r hr ↦ ?_
        simp only [mem_preimage, σ_ext, max_eq_left hr.1]
        exact Ioo_subset_Icc_self (h_before r hr)
      have hm := hsub_cl hs
      simpa [σ_ext, max_eq_left hs.1] using hm
    have hap := riccati_apriori_bounds_on_Icc P hκ hlam.le ht_pos.le
      ((hσ_nat N).continuousOn_Icc t_s) (hσ_nat N).apply_zero
      (fun s hs ↦ (ha_pos N).le.trans (h_on_Icc s hs).1)
      (fun s hs ↦ by
        have hab_s := h_on_Icc s (Ioo_subset_Icc_self hs)
        have hclamp_eq : f_clamp N (σ_nat N s) = κ + P.branchingMechanism (σ_nat N s) := by
          simp [f_clamp, min_eq_right hab_s.2, max_eq_right hab_s.1]
        rw [← hclamp_eq]
        exact (hσ_nat N).hasDerivAt hs.1)
    have hU_mono : Real.exp (A_up * t_s) * (lam + C_up) ≤ U_nat N := by
      dsimp only [U_nat]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht_mem.1.2 (zero_le_one.trans (le_max_left _ _))))
        (add_nonneg hlam.le hC_nn)
    have hupp_ts : σ_nat N t_s < b_nat N := by
      have h1 := hap.1 t_s ⟨ht_pos.le, le_rfl⟩
      dsimp only [b_nat]; linarith
    have hK_mono : ∀ y ∈ Icc 0 (Real.exp (A_up * t_s) * (lam + C_up) + 1),
        P.branchingMechanism y ≥ -K_nat N * y :=
      fun y hy ↦ hK_low N y ⟨hy.1, hy.2.trans (by dsimp [b_nat]; linarith)⟩
    have hlow_ts : a_nat N < σ_nat N t_s := by
      have h1 := hap.2 (hK_nn N) hK_mono t_s ⟨ht_pos.le, le_rfl⟩
      have hm_le : m_nat N ≤ lam * Real.exp (-K_nat N * t_s) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hK_nn N, ht_mem.1.2])) hlam.le
      have hm_p := hm_pos N
      dsimp only [a_nat]; linarith
    exact ht_mem.2 ⟨hlow_ts, hupp_ts⟩
  let K_lip (M : ℕ) : ℝ≥0 := ⟨L_nat M, hL_nn M⟩
  have huniq_M : ∀ (M : ℕ) {τ : ℝ → ℝ},
      ContinuousOn τ (Icc 0 (M : ℝ)) → τ 0 = lam →
      (∀ t ∈ Icc 0 (M : ℝ), 0 ≤ τ t) →
      (∀ t ∈ Icc 0 (M : ℝ), HasDerivWithinAt τ (κ + P.branchingMechanism (τ t)) (Icc 0 (M : ℝ)) t) →
      EqOn τ (σ_nat M) (Icc 0 (M : ℝ)) := by
    intro M τ hτ_cont hτ0 hτ_nn hτ_deriv
    have hap := riccati_apriori_bounds_on_Icc P hκ hlam.le (Nat.cast_nonneg M)
      hτ_cont hτ0 hτ_nn (fun s hs ↦
        (hτ_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    have hτ_in : ∀ s ∈ Icc 0 (M : ℝ), τ s ∈ Icc (a_nat M) (b_nat M) := fun s hs ↦ by
      have h1 := hap.1 s hs
      have h2 := hap.2 (hK_nn M) (hK_low M) s hs
      have hm_p := hm_pos M
      exact ⟨by dsimp [a_nat, m_nat] at *; linarith,
        by dsimp [b_nat, U_nat] at *; linarith⟩
    have hLip : ∀ s ∈ Ico 0 (M : ℝ), LipschitzOnWith (K_lip M) (fun y ↦ f_clamp M y) univ :=
      fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        exact hL_lip M y₁ y₂
    intro t ht
    have hdist := _root_.dist_le_of_trajectories_ODE_of_mem
      (v := fun _ y ↦ f_clamp M y) (δ := 0) hLip hτ_cont
      (fun s hs ↦ by
        have hab_s := hτ_in s (Ico_subset_Icc_self hs)
        have hclamp_eq : f_clamp M (τ s) = κ + P.branchingMechanism (τ s) := by
          simp [f_clamp, min_eq_right hab_s.2, max_eq_right hab_s.1]
        rw [hclamp_eq]
        exact ((hτ_deriv s (Ico_subset_Icc_self hs)).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_at hs.2))
      (fun _ _ ↦ trivial)
      ((hσ_nat M).continuousOn_Icc (M : ℝ))
      (fun s hs ↦ (hσ_nat M).hasDerivWithinAt_Ici hs.1)
      (fun _ _ ↦ trivial)
      (by simp [hτ0, (hσ_nat M).apply_zero]) t ht
    rw [zero_mul] at hdist
    exact dist_le_zero.mp hdist
  have hagree : ∀ {M N : ℕ}, M ≤ N → EqOn (σ_nat M) (σ_nat N) (Icc 0 (M : ℝ)) := by
    intro M N hMN t ht
    symm
    refine huniq_M M ((hσ_nat N).continuousOn.mono
      (Icc_subset_Ici_self : Icc 0 (M : ℝ) ⊆ Ici 0)) (hσ_nat N).apply_zero
      (fun s hs ↦ (ha_pos N).le.trans
        (hσ_in N ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hMN)⟩).1.le)
      (fun s hs ↦ ?_) ht
    have hsN : s ∈ Icc 0 (N : ℝ) := ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hMN)⟩
    have hab_s := Ioo_subset_Icc_self (hσ_in N hsN)
    have hclamp_eq : f_clamp N (σ_nat N s) = κ + P.branchingMechanism (σ_nat N s) := by
      simp [f_clamp, min_eq_right hab_s.2, max_eq_right hab_s.1]
    rw [← hclamp_eq]
    exact (hσ_nat N).hasDerivWithinAt_Icc (M : ℝ) hs
  let σ : ℝ → ℝ := fun t ↦ σ_nat (⌈max t 0⌉₊ + 1) t
  have hσ_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc 0 (N : ℝ) → σ t = σ_nat N t := fun N t ht ↦ by
    let M : ℕ := ⌈max t 0⌉₊ + 1
    have htM : t ∈ Icc 0 (M : ℝ) :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    rcases le_total M N with hMN | hNM
    · exact hagree hMN htM
    · exact (hagree hNM ht).symm
  have hlt_ceil : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  have hσ_ode : ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) lam σ := by
    refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · let N : ℕ := ⌈t⌉₊ + 1
      have htlt : t < (N : ℝ) := hlt_ceil t
      exact (((hσ_nat N).continuousOn_Icc (N : ℝ) t ⟨ht, htlt.le⟩).congr
        (fun s hs ↦ hσ_eq N hs) (hσ_eq N ⟨ht, htlt.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsWithin_Ici_at htlt)
    · rw [hσ_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, (hσ_nat 0).apply_zero]
    · let N : ℕ := ⌈t⌉₊ + 1
      have htlt : t < (N : ℝ) := hlt_ceil t
      have hxt : σ t = σ_nat N t := hσ_eq N ⟨ht, htlt.le⟩
      have hab_t := Ioo_subset_Icc_self (hσ_in N ⟨ht, htlt.le⟩)
      have hclamp_eq : f_clamp N (σ_nat N t) = κ + P.branchingMechanism (σ_nat N t) := by
        simp [f_clamp, min_eq_right hab_t.2, max_eq_right hab_t.1]
      dsimp only
      rw [hxt, ← hclamp_eq]
      exact (((hσ_nat N).hasDerivWithinAt_Icc (N : ℝ) ⟨ht, htlt.le⟩).congr
        (fun s hs ↦ hσ_eq N hs) hxt).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_at htlt)
  have hσ_pos : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < σ t := fun t ht ↦ by
    let N : ℕ := ⌈t⌉₊ + 1
    have htN : t ∈ Icc 0 (N : ℝ) := ⟨ht, (hlt_ceil t).le⟩
    rw [hσ_eq N htN]
    exact (ha_pos N).trans (hσ_in N htN).1
  refine ⟨σ, hσ_ode, hσ_pos, fun τ hτ hτ_nn t ht ↦ ?_⟩
  let N : ℕ := ⌈t⌉₊ + 1
  have htN : t ∈ Icc 0 (N : ℝ) := ⟨ht, (hlt_ceil t).le⟩
  rw [hσ_eq N htN]
  exact huniq_M N (hτ.continuousOn_Icc (N : ℝ)) hτ.apply_zero
    (fun s hs ↦ hτ_nn hs.1) (fun s hs ↦ hτ.hasDerivWithinAt_Icc (N : ℝ) hs) htN

/-- Case 2 of Riccati well-posedness ($\kappa > 0$, $\lambda = 0$, no conservativeness
assumption): local integral inversion on $[0, \delta]$ glued at $t_* = F(\delta)$ to Case 1. -/
private theorem exists_unique_riccati_of_pos_kappa_zero_init (P : CBIParams) {κ : ℝ} (hκ : 0 < κ) :
    ∃ σ : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) 0 σ ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ σ t) ∧
      ∀ τ : ℝ → ℝ,
        ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) 0 τ →
        (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ τ t) →
        EqOn τ σ (Ici 0) := by
  have hcont0 : ContinuousWithinAt P.branchingMechanism (Ici 0) 0 :=
    P.continuousOn_branchingMechanism 0 le_rfl
  have hnhds : Ioo (-κ / 2) κ ∈ 𝓝 (P.branchingMechanism 0) := by
    rw [P.branchingMechanism_zero]
    exact Ioo_mem_nhds (by linarith) hκ
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hcont0 hnhds)
  let δ : ℝ := r₀ / 2
  have hδ_pos : 0 < δ := half_pos hr₀_pos
  have hg_bounds_Icc : ∀ u ∈ Icc 0 δ, κ / 2 ≤ κ + P.branchingMechanism u ∧
      κ + P.branchingMechanism u ≤ 2 * κ := fun u hu ↦ by
    have hm : u ∈ Metric.ball (0 : ℝ) r₀ ∩ Ici 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
          dsimp [δ] at hu; linarith [hu.2], hu.1⟩
    have hR := hr₀_sub hm
    exact ⟨by linarith [hR.1], by linarith [hR.2]⟩
  let g_pos : ℝ → ℝ := fun u ↦ κ + P.branchingMechanism (max 0 (min δ u))
  have hg_cont : Continuous g_pos :=
    continuous_const.add (P.continuousOn_branchingMechanism.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦ le_max_left _ _)
  have hg_bd : ∀ u : ℝ, κ / 2 ≤ g_pos u ∧ g_pos u ≤ 2 * κ := fun u ↦
    hg_bounds_Icc (max 0 (min δ u)) ⟨le_max_left _ _, max_le hδ_pos.le (min_le_left _ _)⟩
  have hginv_cont : Continuous (fun u ↦ (g_pos u)⁻¹) :=
    hg_cont.inv₀ fun u ↦ (lt_of_lt_of_le (half_pos hκ) (hg_bd u).1).ne'
  have hginv_pos : ∀ u : ℝ, (2 * κ)⁻¹ ≤ (g_pos u)⁻¹ := fun u ↦
    (inv_le_inv₀ (by linarith) (lt_of_lt_of_le (half_pos hκ) (hg_bd u).1)).mpr (hg_bd u).2
  let F : ℝ → ℝ := fun u ↦ ∫ y in (0 : ℝ)..u, (g_pos y)⁻¹
  have hF_sderiv : ∀ u : ℝ, HasStrictDerivAt F ((g_pos u)⁻¹) u := fun u ↦
    hginv_cont.integral_hasStrictDerivAt 0 u
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun u ↦
    (hF_sderiv u).hasDerivAt.continuousAt
  have hF0 : F 0 = 0 := by simp [F]
  have hF_strictMono : StrictMono F :=
    strictMono_of_deriv_pos fun u ↦ by
      rw [(hF_sderiv u).hasDerivAt.deriv]
      exact (inv_pos.mpr (by linarith : 0 < 2 * κ)).trans_le (hginv_pos u)
  have hF_surj : Surjective F := by
    refine hF_cont.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop
        (f₁ := fun u : ℝ ↦ u * (2 * κ)⁻¹) ?_
        (tendsto_id.atTop_mul_const (inv_pos.mpr (by linarith)))
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u (hu : 0 ≤ u)
      have hconst := intervalIntegral.integral_mono_on (μ := volume) hu
        (continuous_const.intervalIntegrable 0 u)
        (hginv_cont.intervalIntegrable 0 u) fun y _ ↦ hginv_pos y
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hconst
      exact hconst
    · refine tendsto_atBot_mono' atBot
        (f₂ := F) (f₁ := fun u : ℝ ↦ u * (2 * κ)⁻¹) ?_
        (tendsto_id.atBot_mul_const (inv_pos.mpr (by linarith : 0 < 2 * κ)))
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with u (hu : u ≤ 0)
      have hconst := intervalIntegral.integral_mono_on (μ := volume) hu
        (continuous_const.intervalIntegrable u 0)
        (hginv_cont.intervalIntegrable u 0) fun y _ ↦ hginv_pos y
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hconst
      have hsymm : F u = -∫ y in u..0, (g_pos y)⁻¹ := by
        dsimp only [F]
        rw [intervalIntegral.integral_symm u 0]
      rw [hsymm]
      linarith
  let eF : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F hF_strictMono hF_surj
  let G : ℝ → ℝ := eF.symm
  have hG_cont : Continuous G := eF.symm.continuous
  have hFG : ∀ t : ℝ, F (G t) = t := fun t ↦ eF.apply_symm_apply t
  have hGF : ∀ u : ℝ, G (F u) = u := fun u ↦ eF.symm_apply_apply u
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g_pos (G t)) t := fun t ↦ by
    have hs := HasStrictDerivAt.of_local_left_inverse (hG_cont.continuousAt)
      (hF_sderiv (G t))
      ((inv_pos.mpr (by linarith : 0 < 2 * κ)).trans_le (hginv_pos (G t))).ne'
      (Eventually.of_forall hFG)
    simpa only [inv_inv] using hs.hasDerivAt
  let t_s : ℝ := F δ
  have ht_s_pos : 0 < t_s := by rw [← hF0]; exact hF_strictMono hδ_pos
  have hG0 : G 0 = 0 := by
    have h := hGF 0
    rw [hF0] at h
    exact h
  have hG_ts : G t_s = δ := hGF δ
  have hG_in_Icc : ∀ t ∈ Icc 0 t_s, G t ∈ Icc 0 δ := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · rw [← hG0]; exact eF.symm.monotone ht.1
    · rw [← hG_ts]; exact eF.symm.monotone ht.2
  obtain ⟨σ_δ, hσ_δ_ode, hσ_δ_pos, hσ_δ_uniq⟩ :=
    exists_unique_pos_riccati_of_pos_init P hκ.le hδ_pos
  let σ : ℝ → ℝ := fun t ↦ if t ≤ t_s then G t else σ_δ (t - t_s)
  have hσ_eq_G : EqOn σ G (Iic t_s) := fun t (ht : t ≤ t_s) ↦ by simp [σ, ht]
  have hσ_eq_shift : EqOn σ (fun t ↦ σ_δ (t - t_s)) (Ici t_s) := fun t (ht : t_s ≤ t) ↦ by
    rcases eq_or_lt_of_le ht with rfl | hgt
    · simp [σ, hG_ts, hσ_δ_ode.apply_zero]
    · simp [σ, not_le.mpr hgt]
  have hσ_cont : ContinuousOn σ (Ici 0) := by
    have hcont_all : ContinuousOn σ (Iic t_s ∪ Ici t_s) := by
      refine ContinuousOn.union_of_isClosed (hG_cont.continuousOn.congr hσ_eq_G)
        (?_) isClosed_Iic isClosed_Ici
      refine (hσ_δ_ode.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun t (ht : t ∈ Ici t_s) ↦ sub_nonneg.mpr ht).congr hσ_eq_shift
    rw [Iic_union_Ici] at hcont_all
    exact hcont_all.mono (subset_univ _)
  have hσ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ σ t := fun t ht ↦ by
    by_cases hle : t ≤ t_s
    · simp only [σ, hle, ↓reduceIte]
      exact (hG_in_Icc t ⟨ht, hle⟩).1
    · have hgt : t_s < t := not_le.mp hle
      simp only [σ, hle, ↓reduceIte]
      exact (hσ_δ_pos (sub_nonneg.mpr hgt.le)).le
  have hσ_ode : ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) 0 σ := by
    refine ⟨hσ_cont, by simp [σ, ht_s_pos.le, hG0], fun t ht ↦ ?_⟩
    rcases lt_trichotomy t t_s with hlt | rfl | hgt
    · have hev : σ =ᶠ[𝓝 t] G := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact hσ_eq_G hs.le
      have hab := hG_in_Icc t ⟨ht, hlt.le⟩
      have hd : HasDerivAt σ (κ + P.branchingMechanism (σ t)) t := by
        rw [hσ_eq_G hlt.le]
        have hg_eq : g_pos (G t) = κ + P.branchingMechanism (G t) := by
          simp [g_pos, min_eq_right hab.2, max_eq_right hab.1]
        rw [← hg_eq]
        exact (hG_deriv t).congr_of_eventuallyEq hev
      exact hd.hasDerivWithinAt
    · have h_left : HasDerivWithinAt σ (κ + P.branchingMechanism δ) (Iic t_s) t_s := by
        have hg_eq : g_pos (G t_s) = κ + P.branchingMechanism δ := by
          simp [g_pos, hG_ts, max_eq_right hδ_pos.le]
        exact (((hG_deriv t_s).hasDerivWithinAt (s := Iic t_s)).congr hσ_eq_G
          (by simp [σ, hG_ts])).congr_deriv hg_eq
      have h_right : HasDerivWithinAt σ (κ + P.branchingMechanism δ) (Ici t_s) t_s := by
        have hsub_deriv : HasDerivWithinAt (fun x : ℝ ↦ x - t_s) 1 (Ici t_s) t_s :=
          (hasDerivWithinAt_id t_s (Ici t_s)).sub_const t_s
        have hcomp : HasDerivWithinAt (fun s : ℝ ↦ σ_δ (s - t_s))
            ((κ + P.branchingMechanism (σ_δ (t_s - t_s))) * 1) (Ici t_s) t_s :=
          HasDerivWithinAt.comp (h := fun x : ℝ ↦ x - t_s) (h₂ := σ_δ) t_s
            (hσ_δ_ode.hasDerivWithinAt (show t_s - t_s ∈ Ici (0 : ℝ) by simp))
            hsub_deriv (fun s (hs : s ∈ Ici t_s) ↦ mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hs)))
        rw [sub_self, hσ_δ_ode.apply_zero, mul_one] at hcomp
        exact hcomp.congr hσ_eq_shift (hσ_eq_shift le_rfl)
      have hunion := h_left.union h_right
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      have hst : σ t_s = δ := by simp [σ, hG_ts]
      rw [hst]
      exact hunion.hasDerivWithinAt
    · have hev : σ =ᶠ[𝓝 t] fun s ↦ σ_δ (s - t_s) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact hσ_eq_shift hs.le
      have hpos_sub : 0 < t - t_s := sub_pos.mpr hgt
      have hd_shift : HasDerivAt (fun s : ℝ ↦ σ_δ (s - t_s))
          (κ + P.branchingMechanism (σ_δ (t - t_s))) t :=
        ((hσ_δ_ode.hasDerivAt hpos_sub).comp t ((hasDerivAt_id' t).sub_const t_s)).congr_deriv
          (by ring)
      have hst : σ t = σ_δ (t - t_s) := hσ_eq_shift hgt.le
      rw [hst]
      exact (hd_shift.congr_of_eventuallyEq hev).hasDerivWithinAt
  refine ⟨σ, hσ_ode, hσ_nn, fun τ hτ hτ_nn ↦ ?_⟩
  have hFτ_id : ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Icc 0 T, τ s ∈ Icc 0 δ) →
      ∀ s ∈ Icc 0 T, F (τ s) = s := by
    intro T hT hτ_Icc
    let h_diff : ℝ → ℝ := fun s ↦ F (τ s) - s
    have hh_cont : ContinuousOn h_diff (Icc 0 T) :=
      (hF_cont.comp_continuousOn (hτ.continuousOn_Icc T)).sub continuousOn_id
    have hh_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt h_diff 0 s := fun s hs ↦ by
      have hab := hτ_Icc s (Ioo_subset_Icc_self hs)
      have hg_eq : g_pos (τ s) = κ + P.branchingMechanism (τ s) := by
        simp [g_pos, min_eq_right hab.2, max_eq_right hab.1]
      have hpos_g : κ + P.branchingMechanism (τ s) ≠ 0 :=
        (lt_of_lt_of_le (half_pos hκ) (hg_bounds_Icc (τ s) hab).1).ne'
      have hdF : HasDerivAt (fun r ↦ F (τ r))
          ((g_pos (τ s))⁻¹ * (κ + P.branchingMechanism (τ s))) s :=
        (hF_sderiv (τ s)).hasDerivAt.comp s (hτ.hasDerivAt hs.1)
      rw [hg_eq, inv_mul_cancel₀ hpos_g] at hdF
      exact (hdF.sub (hasDerivAt_id' s)).congr_deriv (by ring)
    have hh_mono : MonotoneOn h_diff (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hh_cont
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hh_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hh_deriv s hs).deriv])
    have hh_anti : AntitoneOn h_diff (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hh_cont
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hh_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hh_deriv s hs).deriv])
    have hh0 : h_diff 0 = 0 := by simp [h_diff, hτ.apply_zero, hF0]
    intro s hs
    have h1 := hh_mono ⟨le_rfl, hT⟩ hs hs.1
    have h2 := hh_anti ⟨le_rfl, hT⟩ hs hs.1
    dsimp only [h_diff] at h1 h2 hh0
    linarith
  have hτ_on_ts : ∀ s ∈ Icc 0 t_s, τ s = G s := by
    let S_δ : Set ℝ := {s ∈ Icc 0 t_s | δ ≤ τ s}
    by_cases hS_ne : S_δ.Nonempty
    · have hS_bdd : BddBelow S_δ := ⟨0, fun s hs ↦ hs.1.1⟩
      let τ_ext : ℝ → ℝ := fun r ↦ τ (max r 0)
      have hτ_ext_cont : Continuous τ_ext :=
        hτ.continuousOn.comp_continuous (continuous_id.max continuous_const)
          fun r ↦ le_max_right r 0
      have hS_closed : IsClosed S_δ := by
        have heq_set : S_δ = Icc 0 t_s ∩ τ_ext ⁻¹' Ici δ := by
          ext s; simp only [S_δ, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Ici,
            τ_ext]
          exact ⟨fun ⟨hs, hds⟩ ↦ ⟨hs, by rwa [max_eq_left hs.1]⟩,
            fun ⟨hs, hds⟩ ↦ ⟨hs, by rwa [max_eq_left hs.1] at hds⟩⟩
        rw [heq_set]
        exact isClosed_Icc.inter (isClosed_Ici.preimage hτ_ext_cont)
      let t₁ : ℝ := sInf S_δ
      have ht₁_mem : t₁ ∈ S_δ := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
        have : δ ≤ τ 0 := h0 ▸ ht₁_mem.2
        linarith [hτ.apply_zero, hδ_pos]
      have h_lt_before : ∀ s ∈ Ico 0 t₁, τ s < δ := fun s hs ↦ by
        by_contra hge
        exact not_lt_of_ge
          (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hge⟩) hs.2
      have h_le_Icc : ∀ s ∈ Icc 0 t₁, τ s ∈ Icc 0 δ := fun s hs ↦ by
        refine ⟨hτ_nn hs.1, ?_⟩
        have hsub_cl : Icc 0 t₁ ⊆ τ_ext ⁻¹' Iic δ := by
          rw [← closure_Ico ht₁_pos.ne]
          refine (IsClosed.closure_subset_iff (isClosed_Iic.preimage hτ_ext_cont)).mpr
            fun r hr ↦ ?_
          simp only [mem_preimage, mem_Iic, τ_ext, max_eq_left hr.1]
          exact (h_lt_before r hr).le
        have hm := hsub_cl hs
        simpa [τ_ext, max_eq_left hs.1] using hm
      have hFt₁ : F (τ t₁) = t₁ := hFτ_id ht₁_pos.le h_le_Icc t₁ ⟨ht₁_pos.le, le_rfl⟩
      have hτt₁_eq : τ t₁ = δ := le_antisymm (h_le_Icc t₁ ⟨ht₁_pos.le, le_rfl⟩).2 ht₁_mem.2
      have ht₁_eq_ts : t₁ = t_s := by rw [← hFt₁, hτt₁_eq]
      intro s hs
      rw [← ht₁_eq_ts] at hs
      have hFs := hFτ_id ht₁_pos.le h_le_Icc s hs
      have hG_Fs := congrArg G hFs
      rwa [hGF] at hG_Fs
    · have hS_empty : S_δ = ∅ := Set.not_nonempty_iff_eq_empty.mp hS_ne
      have h_le_all : ∀ s ∈ Icc 0 t_s, τ s ∈ Icc 0 δ := fun s hs ↦
        ⟨hτ_nn hs.1, le_of_lt (not_le.mp fun hge ↦ by
          have hm : s ∈ S_δ := ⟨hs, hge⟩
          rw [hS_empty] at hm
          exact hm)⟩
      intro s hs
      have hFs := hFτ_id ht_s_pos.le h_le_all s hs
      have hG_Fs := congrArg G hFs
      rwa [hGF] at hG_Fs
  have hτ_ts : τ t_s = δ := (hτ_on_ts t_s ⟨ht_s_pos.le, le_rfl⟩).trans hG_ts
  let τ_shift : ℝ → ℝ := fun r ↦ τ (t_s + r)
  have hτ_shift_ode :
      ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) δ τ_shift := by
    refine ⟨hτ.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun r (hr : 0 ≤ r) ↦ add_nonneg ht_s_pos.le hr,
      by simp [τ_shift, hτ_ts], fun r (hr : 0 ≤ r) ↦ ?_⟩
    have hpos_sum : 0 < t_s + r := add_pos_of_pos_of_nonneg ht_s_pos hr
    have hd : HasDerivAt τ_shift (κ + P.branchingMechanism (τ_shift r)) r :=
      ((hτ.hasDerivAt hpos_sum).comp r ((hasDerivAt_id' r).const_add t_s)).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  have hshift_eq := hσ_δ_uniq τ_shift hτ_shift_ode fun r hr ↦
    hτ_nn (add_nonneg ht_s_pos.le hr)
  intro t ht
  by_cases hle : t ≤ t_s
  · rw [hτ_on_ts t ⟨ht, hle⟩, hσ_eq_G hle]
  · have hgt : t_s < t := not_le.mp hle
    have hsub_nn : 0 ≤ t - t_s := sub_nonneg.mpr hgt.le
    have heq := hshift_eq hsub_nn
    dsimp only [τ_shift] at heq
    rw [add_sub_cancel] at heq
    rw [heq, hσ_eq_shift hgt.le]

/-- Case 3 of Riccati well-posedness ($\kappa = 0$, $\lambda = 0$ under `P.IsConservative`):
any nonnegative global forward solution of $\tau' = \mathcal{R}_P(\tau)$, $\tau(0) = 0$, vanishes
identically on $[0, \infty)$. -/
private theorem eq_zero_of_riccati_zero_of_isConservative (P : CBIParams)
    (hcons : P.IsConservative) {τ : ℝ → ℝ}
    (hτ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) 0 τ)
    (hτ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ τ t) :
    EqOn τ 0 (Ici 0) := by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact hτ.apply_zero
  · by_contra hne
    have hτT_pos : 0 < τ T := lt_of_le_of_ne (hτ_nn hT) (Ne.symm hne)
    by_cases hex_pos : ∃ y₁ > 0, 0 < P.branchingMechanism y₁
    · obtain ⟨y₁, hy₁_pos, hRy₁_pos⟩ := hex_pos
      have hR_pos_Ioc : ∀ y ∈ Ioc 0 y₁, 0 < P.branchingMechanism y := fun y ⟨hy0, hy_le⟩ ↦ by
        let θ : ℝ := y / y₁
        have hθ0 : 0 < θ := div_pos hy0 hy₁_pos
        have hθ1 : θ ≤ 1 := (div_le_one hy₁_pos).mpr hy_le
        have hc := P.concaveOn_branchingMechanism.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy₁_pos.le)
          (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
        simp only [smul_eq_mul, mul_zero, zero_add, P.branchingMechanism_zero] at hc
        rw [div_mul_cancel₀ y hy₁_pos.ne'] at hc
        exact (mul_pos hθ0 hRy₁_pos).trans_le hc
      let Z_set : Set ℝ := {s ∈ Icc 0 T | τ s = 0}
      have hZ_ne : Z_set.Nonempty := ⟨0, ⟨le_rfl, hT⟩, hτ.apply_zero⟩
      have hZ_bdd : BddAbove Z_set := ⟨T, fun s hs ↦ hs.1.2⟩
      let τ_ext : ℝ → ℝ := fun r ↦ τ (max r 0)
      have hτ_ext_cont : Continuous τ_ext :=
        hτ.continuousOn.comp_continuous (continuous_id.max continuous_const)
          fun r ↦ le_max_right r 0
      have hZ_closed : IsClosed Z_set := by
        have heq_set : Z_set = Icc 0 T ∩ τ_ext ⁻¹' {0} := by
          ext s; simp only [Z_set, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage,
            mem_singleton_iff, τ_ext]
          exact ⟨fun ⟨hs, hz⟩ ↦ ⟨hs, by rwa [max_eq_left hs.1]⟩,
            fun ⟨hs, hz⟩ ↦ ⟨hs, by rwa [max_eq_left hs.1] at hz⟩⟩
        rw [heq_set]
        exact isClosed_Icc.inter (isClosed_singleton.preimage hτ_ext_cont)
      let t₀ : ℝ := sSup Z_set
      have ht₀_mem : t₀ ∈ Z_set := hZ_closed.csSup_mem hZ_ne hZ_bdd
      have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦
        hτT_pos.ne' (heq ▸ ht₀_mem.2)
      have hτ_pos_after : ∀ s ∈ Ioc t₀ T, 0 < τ s := fun s hs ↦
        lt_of_le_of_ne (hτ_nn (ht₀_mem.1.1.trans hs.1.le)) fun hz ↦
          not_lt_of_ge (le_csSup hZ_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hz.symm⟩) hs.1
      have hcont_t₀ : ContinuousWithinAt τ (Icc 0 T) t₀ := (hτ.continuousOn_Icc T) t₀ ht₀_mem.1
      have hnhds_y₁ : Iio y₁ ∈ 𝓝 (τ t₀) := by rw [ht₀_mem.2]; exact Iio_mem_nhds hy₁_pos
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hcont_t₀ hnhds_y₁)
      let t₂ : ℝ := min T (t₀ + r₁ / 2)
      have ht₀_lt_t₂ : t₀ < t₂ := lt_min ht₀_lt_T (by linarith)
      have hτ_in_y₁ : ∀ s ∈ Ioc t₀ t₂, τ s ∈ Ioc 0 y₁ := fun s hs ↦ by
        have hs_T : s ∈ Ioc t₀ T := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
        refine ⟨hτ_pos_after s hs_T, le_of_lt (hr₁_sub ⟨?_, ht₀_mem.1.1.trans hs.1.le, hs_T.2⟩)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2.trans (min_le_right T (t₀ + r₁ / 2))]
      have hstrict : StrictMonoOn τ (Icc t₀ t₂) :=
        strictMonoOn_of_deriv_pos (convex_Icc t₀ t₂)
          (hτ.continuousOn.mono fun s hs ↦ ht₀_mem.1.1.trans hs.1)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hτ.hasDerivAt (ht₀_mem.1.1.trans_lt hs.1)).deriv]
            exact hR_pos_Ioc (τ s) (hτ_in_y₁ s (Ioo_subset_Ioc_self hs)))
      let ε : ℝ := τ t₂
      have hε_pos : 0 < ε := by
        rw [← ht₀_mem.2]
        exact hstrict ⟨le_rfl, ht₀_lt_t₂.le⟩ ⟨ht₀_lt_t₂.le, le_rfl⟩ ht₀_lt_t₂
      have him_eq : τ '' Ioo t₀ t₂ = Ioo 0 ε := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨s, hs, rfl⟩
          exact ⟨ht₀_mem.2 ▸ hstrict ⟨le_rfl, ht₀_lt_t₂.le⟩ (Ioo_subset_Icc_self hs) hs.1,
            hstrict (Ioo_subset_Icc_self hs) ⟨ht₀_lt_t₂.le, le_rfl⟩ hs.2⟩
        · have hsub := intermediate_value_Ioo ht₀_lt_t₂.le
            (hτ.continuousOn.mono fun s hs ↦ ht₀_mem.1.1.trans hs.1)
          rwa [ht₀_mem.2] at hsub
      have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        measurableSet_Ioo
        (fun s (hs : s ∈ Ioo t₀ t₂) ↦
          (hτ.hasDerivAt (ht₀_mem.1.1.trans_lt hs.1)).hasDerivWithinAt)
        (hstrict.mono Ioo_subset_Icc_self).injOn
        (fun y ↦ (ENNReal.ofReal (max 0 (P.branchingMechanism y)))⁻¹)
      rw [him_eq] at hjac
      have hunit : ∫⁻ s in Ioo t₀ t₂,
          ENNReal.ofReal |P.branchingMechanism (τ s)| *
            (ENNReal.ofReal (max 0 (P.branchingMechanism (τ s))))⁻¹ =
          ENNReal.ofReal (t₂ - t₀) := by
        have hcongr : ∫⁻ s in Ioo t₀ t₂,
            ENNReal.ofReal |P.branchingMechanism (τ s)| *
              (ENNReal.ofReal (max 0 (P.branchingMechanism (τ s))))⁻¹ =
            ∫⁻ _ in Ioo t₀ t₂, (1 : ℝ≥0∞) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hr_pos : 0 < P.branchingMechanism (τ s) :=
            hR_pos_Ioc (τ s) (hτ_in_y₁ s (Ioo_subset_Ioc_self hs))
          rw [abs_of_pos hr_pos, max_eq_right hr_pos.le]
          exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
        rw [hcongr, setLIntegral_one, Real.volume_Ioo]
      rw [hunit] at hjac
      exact ENNReal.ofReal_ne_top (hjac.symm.trans (hcons hε_pos))
    · push Not at hex_pos
      have hR_nonpos : ∀ y ≥ 0, P.branchingMechanism y ≤ 0 := fun y hy ↦ by
        rcases eq_or_lt_of_le hy with rfl | hyp
        · simp
        · exact hex_pos y hyp
      have hanti : AntitoneOn τ (Icc 0 T) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (hτ.continuousOn_Icc T)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hτ.hasDerivAt hs.1).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hτ.hasDerivAt hs.1).deriv]
            exact hR_nonpos (τ s) (hτ_nn hs.1.le))
      have hle0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
      linarith [hτ.apply_zero]

/-- **Kawazu–Watanabe & Filipović Global Generalized Riccati Well-Posedness**:
for any admissible `P : CBIParams`, $\kappa \ge 0$, and $\lambda \ge 0$ satisfying
$\kappa > 0 \lor \lambda > 0 \lor P.\mathrm{IsConservative}$, there exists a $C^1$ nonnegative
global forward ODE solution $\sigma$ on $[0, \infty)$ of
$\sigma'(t) = \kappa + \mathcal{R}_P(\sigma(t))$, $\sigma(0) = \lambda$, and any two nonnegative
global forward solutions on $[0, \infty)$ coincide on $[0, \infty)$. -/
theorem kawazu_watanabe_riccati_global_wellposed
    (P : CBIParams) {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : 0 ≤ lam)
    (huniq : 0 < κ ∨ 0 < lam ∨ P.IsConservative) :
    ∃ σ : ℝ → ℝ,
      ContDiffOn ℝ 1 σ (Ici 0) ∧
      ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) lam σ ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ σ t) ∧
      ∀ τ : ℝ → ℝ,
        ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + P.branchingMechanism y) lam τ →
        (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ τ t) →
        EqOn τ σ (Ici 0) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · have hcons : P.IsConservative := by
        rcases huniq with h | h | hc
        · exact absurd h (lt_irrefl 0)
        · exact absurd h (lt_irrefl 0)
        · exact hc
      have h0_ode : ODE.IsGlobalODESolutionIci
          (fun _ y ↦ (0 : ℝ) + P.branchingMechanism y) 0 (fun _ ↦ 0) :=
        ⟨continuousOn_const, rfl, fun t _ ↦ by
          simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)⟩
      refine ⟨fun _ ↦ 0, contDiffOn_const, h0_ode, fun _ _ ↦ le_rfl, fun τ hτ hτ_nn ↦ ?_⟩
      exact eq_zero_of_riccati_zero_of_isConservative P hcons
        (by simpa only [zero_add] using hτ) hτ_nn
    · obtain ⟨σ, hσ_ode, hσ_nn, hσ_uniq⟩ := exists_unique_riccati_of_pos_kappa_zero_init P hκ_pos
      exact ⟨σ, contDiffOn_one_of_riccati_nonneg P hσ_ode hσ_nn, hσ_ode, hσ_nn, hσ_uniq⟩
  · obtain ⟨σ, hσ_ode, hσ_pos, hσ_uniq⟩ := exists_unique_pos_riccati_of_pos_init P hκ hlam_pos
    have hσ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ σ t := fun _ ht ↦ (hσ_pos ht).le
    exact ⟨σ, contDiffOn_one_of_riccati_nonneg P hσ_ode hσ_nn, hσ_ode, hσ_nn, hσ_uniq⟩

/-- For every admissible `P : CBIParams` and strictly positive spectral parameter $u > 0$ (without
any conservativeness assumption), the homogeneous generalized Riccati equation
$\psi'(t) = \mathcal{R}_P(\psi(t))$, $\psi(0) = u$, admits a $C^1$ strictly positive global forward
ODE solution on $[0, \infty)$, unique among nonnegative global solutions. -/
theorem exists_unique_riccati_psi_pos (P : CBIParams) {u : ℝ} (hu : 0 < u) :
    ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ 1 ψ (Ici 0) ∧
      ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) u ψ ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < ψ t) ∧
      ∀ τ : ℝ → ℝ,
        ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) u τ →
        (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ τ t) →
        EqOn τ ψ (Ici 0) := by
  obtain ⟨ψ, hψ_ode, hψ_pos, hψ_uniq⟩ := exists_unique_pos_riccati_of_pos_init P le_rfl hu
  have hψ_ode' : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) u ψ := by
    simpa only [zero_add] using hψ_ode
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Ici 0) :=
    contDiffOn_one_of_riccati_nonneg P hψ_ode fun _ ht ↦ (hψ_pos ht).le
  refine ⟨ψ, hψ_c1, hψ_ode', hψ_pos, fun τ hτ hτ_nn ↦ ?_⟩
  exact hψ_uniq τ (by simpa only [zero_add] using hτ) hτ_nn

/-- For every conservative `P : CBIParams` and spectral parameter $u \ge 0$, the homogeneous
generalized Riccati equation $\psi'(t) = \mathcal{R}_P(\psi(t))$, $\psi(0) = u$, admits a $C^1$
nonnegative global forward ODE solution on $[0, \infty)$, unique among nonnegative global solutions.
-/
theorem exists_unique_riccati_psi (P : CBIParams) (hcons : P.IsConservative)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ 1 ψ (Ici 0) ∧
      ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) u ψ ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ ψ t) ∧
      ∀ τ : ℝ → ℝ,
        ODE.IsGlobalODESolutionIci (fun _ y ↦ P.branchingMechanism y) u τ →
        (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ τ t) →
        EqOn τ ψ (Ici 0) := by
  simpa only [zero_add] using
    kawazu_watanabe_riccati_global_wellposed P le_rfl hu (Or.inr (Or.inr hcons))

/-- Unconditional canonical $C^1$ nonnegative affine bond-pricing exponents $(A, B)$ solving
$B' = 1 + \mathcal{R}_P(B)$, $B(0) = 0$, and $A(v) = \int_0^v \mathcal{F}_P(B(u))\,\mathrm{d}u$
for any admissible `P : CBIParams`. -/
theorem exists_affineBondExponents_of_cbiParams (P : CBIParams) :
    ∃ A B : ℝ → ℝ,
      ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
      A 0 = 0 ∧ B 0 = 0 ∧
      ODE.IsGlobalODESolutionIci (fun _ y ↦ 1 + P.branchingMechanism y) 0 B ∧
      (∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ A v ∧ 0 ≤ B v) ∧
      (∀ v ≥ 0, A v = ∫ u in (0 : ℝ)..v, P.immigrationMechanism (B u)) ∧
      ∀ τ : ℝ → ℝ,
        ODE.IsGlobalODESolutionIci (fun _ y ↦ 1 + P.branchingMechanism y) 0 τ →
        (∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ τ v) →
        EqOn τ B (Ici 0) := by
  obtain ⟨B, hB_c1, hB_ode, hB_nn, hB_uniq⟩ :=
    kawazu_watanabe_riccati_global_wellposed P zero_le_one le_rfl (Or.inl zero_lt_one)
  let A : ℝ → ℝ := fun v ↦ ∫ u in (0 : ℝ)..v, P.immigrationMechanism (B u)
  have hFB_cont : ContinuousOn (fun u ↦ P.immigrationMechanism (B u)) (Ici 0) :=
    P.continuousOn_immigrationMechanism.comp hB_ode.continuousOn fun _ hu ↦ hB_nn hu
  have hA_c1 : ContDiffOn ℝ 1 A (Ici 0) := by
    let g : ℝ → ℝ := fun u ↦ P.immigrationMechanism (B (max u 0))
    have hg_cont : Continuous g :=
      hFB_cont.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
    let G : ℝ → ℝ := fun v ↦ ∫ u in (0 : ℝ)..v, g u
    have hG_deriv : ∀ v, HasDerivAt G (g v) v := fun v ↦
      (hg_cont.integral_hasStrictDerivAt 0 v).hasDerivAt
    have hG_c1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
      ⟨fun v ↦ (hG_deriv v).differentiableAt,
        by rwa [show deriv G = g from funext fun v ↦ (hG_deriv v).deriv]⟩
    refine hG_c1.contDiffOn.congr fun v hv ↦ intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hv] at hu
    simp [g, max_eq_left hu.1]
  refine ⟨A, B, hA_c1, hB_c1, by simp [A], hB_ode.apply_zero, hB_ode,
    fun v hv ↦ ⟨?_, hB_nn hv⟩, fun _ _ ↦ rfl, hB_uniq⟩
  exact intervalIntegral.integral_nonneg hv fun u hu ↦ P.immigrationMechanism_nonneg (hB_nn hu.1)

end RiccatiWellPosedness

/-! ### 3. Conservativeness Necessity, Parameter Uniqueness, and Marginal Law Uniqueness -/

section CBISemigroupUniqueness

/-- Every parameter tuple `params : CBIParams` admitting a conservative CBI family
`IsConservativeCBIFamily params ℱ P R` satisfies Kawazu–Watanabe conservativeness
`params.IsConservative`. -/
theorem IsConservativeCBIFamily.isConservative
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : IsConservativeCBIFamily params ℱ P R) :
    params.IsConservative := by
  intro ε hε
  by_contra hlt_top
  push Not at hlt_top
  have hfin := hlt_top.lt_top
  have hex_y₁ : ∃ y₁ ∈ Ioo 0 ε, 0 < params.branchingMechanism y₁ := by
    by_contra hnone
    push Not at hnone
    have htop_int :
        ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (params.branchingMechanism y)))⁻¹ = ∞ := by
      have hcongr : ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (params.branchingMechanism y)))⁻¹ =
          ∫⁻ _ in Ioo 0 ε, (∞ : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        rw [max_eq_left (hnone y hy), ENNReal.ofReal_zero, ENNReal.inv_zero]
      rw [hcongr, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr hε).ne']
    exact hfin.ne htop_int
  obtain ⟨y₁, ⟨hy₁_pos, hy₁_lt⟩, hRy₁_pos⟩ := hex_y₁
  have hR_pos_Ioc : ∀ y ∈ Ioc 0 y₁, 0 < params.branchingMechanism y := fun y ⟨hy0, hy_le⟩ ↦ by
    let θ : ℝ := y / y₁
    have hθ0 : 0 < θ := div_pos hy0 hy₁_pos
    have hθ1 : θ ≤ 1 := (div_le_one hy₁_pos).mpr hy_le
    have hc := params.concaveOn_branchingMechanism.2 (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr hy₁_pos.le) (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, mul_zero, zero_add, params.branchingMechanism_zero] at hc
    rw [div_mul_cancel₀ y hy₁_pos.ne'] at hc
    exact (mul_pos hθ0 hRy₁_pos).trans_le hc
  have hinv_int : IntegrableOn (fun y : ℝ ↦ (params.branchingMechanism y)⁻¹)
      (Ioo 0 y₁) volume := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (params.branchingMechanism y)⁻¹) (Ioo 0 y₁) :=
      (params.continuousOn_branchingMechanism.mono fun y (hy : y ∈ Ioo 0 y₁) ↦ hy.1.le).inv₀
        fun y hy ↦ (hR_pos_Ioc y (Ioo_subset_Ioc_self hy)).ne'
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [HasFiniteIntegral]
    have hmono_set : ∫⁻ y in Ioo 0 y₁,
        (ENNReal.ofReal (max 0 (params.branchingMechanism y)))⁻¹ < ∞ :=
      (lintegral_mono_set (Ioo_subset_Ioo_right hy₁_lt.le)).trans_lt hfin
    refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans_lt hmono_set
    have hr := hR_pos_Ioc y (Ioo_subset_Ioc_self hy)
    rw [Real.eNorm_eq_ofReal (inv_pos.mpr hr).le, ENNReal.ofReal_inv_of_pos hr,
      max_eq_right hr.le]
  let T_hit : ℝ := (∫ y in Ioo 0 y₁, (params.branchingMechanism y)⁻¹) + 1
  have hT_nn_int : 0 ≤ ∫ y in Ioo 0 y₁, (params.branchingMechanism y)⁻¹ :=
    setIntegral_nonneg measurableSet_Ioo fun y hy ↦
      (inv_pos.mpr (hR_pos_Ioc y (Ioo_subset_Ioc_self hy))).le
  have hT_pos : 0 < T_hit := by dsimp [T_hit]; linarith
  let lam_seq (n : ℕ) : ℝ := y₁ / ((n : ℝ) + 2)
  have hlam_pos : ∀ n : ℕ, 0 < lam_seq n := fun n ↦ div_pos hy₁_pos (by positivity)
  have hlam_lt : ∀ n : ℕ, lam_seq n < y₁ := fun n ↦
    div_lt_self hy₁_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hψ_ge_y₁ : ∀ n : ℕ, ∀ {ψ : ℝ → ℝ},
      ODE.IsGlobalODESolutionIci (fun _ y ↦ params.branchingMechanism y) (lam_seq n) ψ →
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < ψ t) →
      y₁ ≤ ψ T_hit := by
    intro n ψ hψ hψ_pos
    by_contra hlt
    push Not at hlt
    have hψ_lt_all : ∀ s ∈ Icc 0 T_hit, ψ s < y₁ := by
      intro s hs
      by_contra hge_s
      push Not at hge_s
      let A_ge : Set ℝ := {r ∈ Icc s T_hit | y₁ ≤ ψ r}
      have hA_ne : A_ge.Nonempty := ⟨s, ⟨le_rfl, hs.2⟩, hge_s⟩
      have hA_bdd : BddAbove A_ge := ⟨T_hit, fun r hr ↦ hr.1.2⟩
      let ψ_ext : ℝ → ℝ := fun r ↦ ψ (max r 0)
      have hψ_ext_cont : Continuous ψ_ext :=
        hψ.continuousOn.comp_continuous (continuous_id.max continuous_const)
          fun r ↦ le_max_right r 0
      have hA_closed : IsClosed A_ge := by
        have heq_set : A_ge = Icc s T_hit ∩ ψ_ext ⁻¹' Ici y₁ := by
          ext r; simp only [A_ge, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Ici,
            ψ_ext]
          exact ⟨fun ⟨hr, hyr⟩ ↦ ⟨hr, by rwa [max_eq_left (hs.1.trans hr.1)]⟩,
            fun ⟨hr, hyr⟩ ↦ ⟨hr, by rwa [max_eq_left (hs.1.trans hr.1)] at hyr⟩⟩
        rw [heq_set]
        exact isClosed_Icc.inter (isClosed_Ici.preimage hψ_ext_cont)
      let s₀ : ℝ := sSup A_ge
      have hs₀_mem : s₀ ∈ A_ge := hA_closed.csSup_mem hA_ne hA_bdd
      have hs₀_lt_T : s₀ < T_hit := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦
        not_lt_of_ge (heq ▸ hs₀_mem.2) hlt
      have hψ_s₀_eq : ψ s₀ = y₁ := by
        refine le_antisymm ?_ hs₀_mem.2
        by_contra hgt
        push Not at hgt
        have hcont_s₀ : ContinuousWithinAt ψ (Icc s T_hit) s₀ :=
          (hψ.continuousOn.mono fun r (hr : r ∈ Icc s T_hit) ↦ hs.1.trans hr.1) s₀ hs₀_mem.1
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hcont_s₀ (Ioi_mem_nhds hgt))
        let s₁ : ℝ := min T_hit (s₀ + δ / 2)
        have hs₀_lt_s₁ : s₀ < s₁ := lt_min hs₀_lt_T (by linarith)
        have hs₁_A : s₁ ∈ A_ge := ⟨⟨hs₀_mem.1.1.trans hs₀_lt_s₁.le, min_le_left _ _⟩,
          (hδ_sub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₀_lt_s₁)]
                      linarith [min_le_right T_hit (s₀ + δ / 2)],
            hs₀_mem.1.1.trans hs₀_lt_s₁.le, min_le_left _ _⟩).le⟩
        exact not_lt_of_ge (le_csSup hA_bdd hs₁_A) hs₀_lt_s₁
      have hd_right : HasDerivWithinAt ψ (params.branchingMechanism y₁) (Ioi s₀) s₀ := by
        rw [← hψ_s₀_eq]
        exact (hψ.hasDerivWithinAt_Ici (hs.1.trans hs₀_mem.1.1)).mono Ioi_subset_Ici_self
      have hslope : Tendsto (slope ψ s₀) (𝓝[>] s₀) (𝓝 (params.branchingMechanism y₁)) :=
        (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s₀)).mp hd_right
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
        (hslope.eventually (Ioi_mem_nhds hRy₁_pos))
      let s₂ : ℝ := min T_hit (s₀ + η / 2)
      have hs₀_lt_s₂ : s₀ < s₂ := lt_min hs₀_lt_T (by linarith)
      have hsl_pos : 0 < slope ψ s₀ s₂ := hη_sub
        ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₀_lt_s₂)]
            linarith [min_le_right T_hit (s₀ + η / 2)], hs₀_lt_s₂⟩
      rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hs₀_lt_s₂), hψ_s₀_eq,
        sub_pos] at hsl_pos
      exact not_lt_of_ge
        (le_csSup hA_bdd ⟨⟨hs₀_mem.1.1.trans hs₀_lt_s₂.le, min_le_left _ _⟩, hsl_pos.le⟩)
        hs₀_lt_s₂
    have hstrict : StrictMonoOn ψ (Icc 0 T_hit) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 T_hit) (hψ.continuousOn_Icc T_hit)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hψ.hasDerivAt hs.1).deriv]
          exact hR_pos_Ioc (ψ s)
            ⟨hψ_pos hs.1.le, (hψ_lt_all s (Ioo_subset_Icc_self hs)).le⟩
    have hψ_im : ψ '' uIcc 0 T_hit ⊆ Icc (lam_seq n) (ψ T_hit) := by
      rw [uIcc_of_le hT_pos.le]
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hψ.apply_zero ▸ hstrict.monotoneOn ⟨le_rfl, hT_pos.le⟩ hs hs.1,
        hstrict.monotoneOn hs ⟨hT_pos.le, le_rfl⟩ hs.2⟩
    have hinv_cont_sub : ContinuousOn (fun y : ℝ ↦ (params.branchingMechanism y)⁻¹)
        (ψ '' uIcc 0 T_hit) :=
      ((params.continuousOn_branchingMechanism.mono
        fun y (hy : y ∈ Icc (lam_seq n) (ψ T_hit)) ↦ (hlam_pos n).le.trans hy.1).inv₀
        fun y hy ↦ (hR_pos_Ioc y ⟨(hlam_pos n).trans_le hy.1,
          hy.2.trans hlt.le⟩).ne').mono hψ_im
    have hψ_cont_u : ContinuousOn ψ (uIcc 0 T_hit) := by
      rw [uIcc_of_le hT_pos.le]; exact hψ.continuousOn_Icc T_hit
    have hψ'_cont_u : ContinuousOn (fun s ↦ params.branchingMechanism (ψ s)) (uIcc 0 T_hit) :=
      params.continuousOn_branchingMechanism.comp hψ_cont_u fun s hs ↦ by
        rw [uIcc_of_le hT_pos.le] at hs; exact (hψ_pos hs.1).le
    have hsubst := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := T_hit)
      hψ_cont_u
      (fun s hs ↦ by
        rw [min_eq_left hT_pos.le, max_eq_right hT_pos.le] at hs
        exact (hψ.hasDerivAt hs.1).hasDerivWithinAt)
      hψ'_cont_u hinv_cont_sub
    have hlhs_T : ∫ s in (0 : ℝ)..T_hit,
        ((fun y ↦ (params.branchingMechanism y)⁻¹) ∘ ψ) s *
          params.branchingMechanism (ψ s) = T_hit := by
      have hcongr : ∫ s in (0 : ℝ)..T_hit,
          ((fun y ↦ (params.branchingMechanism y)⁻¹) ∘ ψ) s *
            params.branchingMechanism (ψ s) = ∫ _ in (0 : ℝ)..T_hit, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hT_pos.le] at hs
        have hne : params.branchingMechanism (ψ s) ≠ 0 :=
          (hR_pos_Ioc (ψ s) ⟨hψ_pos hs.1, (hψ_lt_all s hs).le⟩).ne'
        dsimp only [Function.comp_apply]
        exact inv_mul_cancel₀ hne
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [hlhs_T, hψ.apply_zero,
      intervalIntegral.integral_of_le (hψ.apply_zero ▸
        hstrict.monotoneOn ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le)] at hsubst
    have hsub_set : Ioc (lam_seq n) (ψ T_hit) ⊆ Ioo 0 y₁ := fun y hy ↦
      ⟨(hlam_pos n).trans hy.1, hy.2.trans_lt hlt⟩
    have hmono_int : ∫ y in Ioc (lam_seq n) (ψ T_hit), (params.branchingMechanism y)⁻¹ ≤
        ∫ y in Ioo 0 y₁, (params.branchingMechanism y)⁻¹ :=
      setIntegral_mono_set hinv_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
          (inv_pos.mpr (hR_pos_Ioc y (Ioo_subset_Ioc_self hy))).le)
        (Filter.Eventually.of_forall hsub_set)
    dsimp only [T_hit] at hsubst
    linarith
  let t_nn : ℝ≥0 := ⟨T_hit, hT_pos.le⟩
  let : IsProbabilityMeasure (P 1) := hCBI.markov.isProbabilityMeasure zero_le_one
  have hRHS_le : ∀ n : ℕ,
      ∫ ω, Real.exp (-lam_seq n * R t_nn ω) ∂(P 1) ≤ Real.exp (-y₁) := fun n ↦ by
    obtain ⟨ψ_n, _, hψ_ode, hψ_pos, _⟩ := exists_unique_riccati_psi_pos params (hlam_pos n)
    have hlap := hCBI.laplacePricing le_rfl (hlam_pos n).le ψ_n
      (by simpa only [zero_add] using hψ_ode) (fun _ ht ↦ (hψ_pos ht).le) zero_le_one t_nn
    simp only [zero_mul, neg_zero, zero_sub, mul_one] at hlap
    simp_rw [neg_mul]
    rw [hlap]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t_nn : ℝ), params.immigrationMechanism (ψ_n s) :=
      intervalIntegral.integral_nonneg t_nn.coe_nonneg fun s hs ↦
        params.immigrationMechanism_nonneg (hψ_pos hs.1).le
    have hge : y₁ ≤ ψ_n (t_nn : ℝ) := hψ_ge_y₁ n hψ_ode hψ_pos
    exact Real.exp_le_exp.mpr (by linarith)
  have hlam_tend0 : Tendsto lam_seq atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ y₁ * (1 / ((n : ℝ) + 1 + 1))) atTop (𝓝 (y₁ * 0)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h1 := h0.const_mul y₁
      simpa [Nat.cast_add, Nat.cast_one] using h1
    rw [mul_zero] at hdiv
    refine hdiv.congr fun n ↦ ?_
    dsimp [lam_seq]; ring
  have hLHS_tend1 : Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-lam_seq n * R t_nn ω) ∂(P 1))
      atTop (𝓝 1) := by
    have hmeas_R : Measurable (R t_nn) :=
      ((hCBI.markov.stronglyAdapted t_nn).mono (ℱ.le t_nn)).measurable
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (ω : Ω) ↦ Real.exp (-lam_seq n * R t_nn ω))
      (f := fun _ ↦ (1 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
      (fun n ↦ (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).measurable.comp hmeas_R |>.aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ by
        filter_upwards [hCBI.markov.ae_nonneg zero_le_one] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hlam_pos n, hω t_nn]))
      (ae_of_all _ fun ω ↦ by
        have htend := (Real.continuous_exp.continuousAt.tendsto.comp
          (hlam_tend0.neg.mul_const (R t_nn ω)))
        simp only [neg_zero, zero_mul, Real.exp_zero, Function.comp_def] at htend
        exact htend)
    simpa [probReal_univ] using hlim
  have h1_le : 1 ≤ Real.exp (-y₁) :=
    le_of_tendsto_of_tendsto' hLHS_tend1 tendsto_const_nhds hRHS_le
  have hexp_lt1 : Real.exp (-y₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy₁_pos)
  linarith

/-- Uniqueness of the CBI parameter tuple for any conservative CBI family: if
`IsConservativeCBIFamily P₁ ℱ P R` and `IsConservativeCBIFamily P₂ ℱ P R` hold on the same
filtered family, then `P₁ = P₂`. -/
theorem IsConservativeCBIFamily.params_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P₁ P₂ : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (h₁ : IsConservativeCBIFamily P₁ ℱ P R)
    (h₂ : IsConservativeCBIFamily P₂ ℱ P R) :
    P₁ = P₂ := by
  have heq_both : ∀ lam > 0,
      P₁.branchingMechanism lam = P₂.branchingMechanism lam ∧
      P₁.immigrationMechanism lam = P₂.immigrationMechanism lam := by
    intro lam hlam
    obtain ⟨ψ₁, _, hψ₁_ode, hψ₁_pos, _⟩ := exists_unique_riccati_psi_pos P₁ hlam
    obtain ⟨ψ₂, _, hψ₂_ode, hψ₂_pos, _⟩ := exists_unique_riccati_psi_pos P₂ hlam
    have hlap_eq : ∀ (x : ℝ), 0 ≤ x → ∀ (t : ℝ), 0 ≤ t →
        (∫ s in (0 : ℝ)..t, P₁.immigrationMechanism (ψ₁ s)) + ψ₁ t * x =
          (∫ s in (0 : ℝ)..t, P₂.immigrationMechanism (ψ₂ s)) + ψ₂ t * x := by
      intro x hx t ht
      let t_nn : ℝ≥0 := ⟨t, ht⟩
      have hl₁ := h₁.laplacePricing le_rfl hlam.le ψ₁
        (by simpa only [zero_add] using hψ₁_ode) (fun _ hs ↦ (hψ₁_pos hs).le) hx t_nn
      have hl₂ := h₂.laplacePricing le_rfl hlam.le ψ₂
        (by simpa only [zero_add] using hψ₂_ode) (fun _ hs ↦ (hψ₂_pos hs).le) hx t_nn
      have hexp := hl₁.symm.trans hl₂
      have hexp' :
          Real.exp (-(∫ s in (0 : ℝ)..t, P₁.immigrationMechanism (ψ₁ s)) - ψ₁ t * x) =
            Real.exp (-(∫ s in (0 : ℝ)..t, P₂.immigrationMechanism (ψ₂ s)) - ψ₂ t * x) := hexp
      linarith [Real.exp_injective hexp']
    have hint_eq : EqOn
        (fun t ↦ ∫ s in (0 : ℝ)..t, P₁.immigrationMechanism (ψ₁ s))
        (fun t ↦ ∫ s in (0 : ℝ)..t, P₂.immigrationMechanism (ψ₂ s)) (Ici 0) := fun t ht ↦ by
      have h0 := hlap_eq 0 le_rfl t ht
      simpa using h0
    have hψ_eq : EqOn ψ₁ ψ₂ (Ici 0) := fun t ht ↦ by
      have h0 := hlap_eq 0 le_rfl t ht
      have h1 := hlap_eq 1 zero_le_one t ht
      linarith
    have hd_ψ : P₁.branchingMechanism lam = P₂.branchingMechanism lam := by
      have hd1 : HasDerivWithinAt ψ₁ (P₁.branchingMechanism lam) (Ici 0) 0 := by
        simpa [hψ₁_ode.apply_zero] using hψ₁_ode.hasDerivWithinAt le_rfl
      have hd2 : HasDerivWithinAt ψ₁ (P₂.branchingMechanism lam) (Ici 0) 0 := by
        have h := hψ₂_ode.hasDerivWithinAt (t := 0) le_rfl
        rw [hψ₂_ode.apply_zero] at h
        exact h.congr hψ_eq (hψ_eq (mem_Ici.mpr le_rfl))
      exact (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv (Ici 0) hd1 hd2
    have hd_F : P₁.immigrationMechanism lam = P₂.immigrationMechanism lam := by
      have hderiv_I : ∀ (Q : CBIParams) (ψ : ℝ → ℝ),
          ODE.IsGlobalODESolutionIci (fun _ y ↦ Q.branchingMechanism y) lam ψ →
          (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < ψ t) →
          HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, Q.immigrationMechanism (ψ s))
            (Q.immigrationMechanism lam) (Ici 0) 0 := by
        intro Q ψ hψ hψ_pos
        let g : ℝ → ℝ := fun s ↦ Q.immigrationMechanism (ψ (max s 0))
        have hg_cont : Continuous g :=
          (Q.continuousOn_immigrationMechanism.comp hψ.continuousOn
            fun _ hs ↦ (hψ_pos hs).le).comp_continuous (continuous_id.max continuous_const)
            fun s ↦ le_max_right s 0
        have hd : HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g 0) (Ici 0) 0 :=
          (hg_cont.integral_hasStrictDerivAt 0 0).hasDerivAt.hasDerivWithinAt
        have hg0 : g 0 = Q.immigrationMechanism lam := by simp [g, hψ.apply_zero]
        rw [hg0] at hd
        refine hd.congr (fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_) (by simp)
        rw [uIcc_of_le ht] at hs
        simp [g, max_eq_left hs.1]
      have hd1 := hderiv_I P₁ ψ₁ hψ₁_ode hψ₁_pos
      have hd2 : HasDerivWithinAt
          (fun t ↦ ∫ s in (0 : ℝ)..t, P₁.immigrationMechanism (ψ₁ s))
          (P₂.immigrationMechanism lam) (Ici 0) 0 :=
        (hderiv_I P₂ ψ₂ hψ₂_ode hψ₂_pos).congr
          (fun t (ht : t ∈ Ici 0) ↦ hint_eq ht) (hint_eq (mem_Ici.mpr le_rfl))
      exact (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv (Ici 0) hd1 hd2
    exact ⟨hd_ψ, hd_F⟩
  exact CBIParams.ext_of_mechanisms_eq
    (fun lam hl ↦ (heq_both lam hl).1) (fun lam hl ↦ (heq_both lam hl).2)

/-- If $((\mathcal{F}_t), P, R)$ is a conservative CBI family with parameters `params` and
$(A', B')$ with $A'(0) = B'(0) = 0$ makes `discountedBondProcess R A' B' T` a true
$(\mathcal{F}_t)$-martingale under each $P_x$ ($x \ge 0$, $T \ge 0$), then $(A', B')$ agrees on
$[0, \infty)$ with any canonical Riccati bond exponent pair $(A, B)$, and hence
`discountedBondProcess R A B T` is also a true $(\mathcal{F}_t)$-martingale under each $P_x$. -/
theorem IsConservativeCBIFamily.eqOn_of_martingale_discountedBondProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : IsConservativeCBIFamily params ℱ P R)
    {A B : ℝ → ℝ}
    (hB_ode : ODE.IsGlobalODESolutionIci (fun _ y ↦ 1 + params.branchingMechanism y) 0 B)
    (hB_nn : ∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ B v)
    (hA_eq : ∀ v ≥ 0, A v = ∫ u in (0 : ℝ)..v, params.immigrationMechanism (B u))
    {A' B' : ℝ → ℝ} (hA'0 : A' 0 = 0) (hB'0 : B' 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R A' B' T) ℱ (P x)) :
    EqOn A' A (Ici 0) ∧ EqOn B' B (Ici 0) ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (discountedBondProcess R A B T) ℱ (P x) := by
  have hexp_eq : ∀ (x : ℝ), 0 ≤ x → ∀ (v : ℝ), 0 ≤ v →
      A' v + B' v * x = A v + B v * x := by
    intro x hx v hv
    let : IsProbabilityMeasure (P x) := hCBI.markov.isProbabilityMeasure hx
    let T : ℝ≥0 := ⟨v, hv⟩
    have hset := (hmart hx T).setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hset
    change ∫ ω, discountedBondProcess R A' B' T 0 ω ∂(P x) =
      ∫ ω, discountedBondProcess R A' B' T T ω ∂(P x) at hset
    have h0_eval : ∫ ω, discountedBondProcess R A' B' T 0 ω ∂(P x) =
        Real.exp (-A' v - B' v * x) := by
      have hcongr : (fun ω ↦ discountedBondProcess R A' B' T 0 ω) =ᵐ[P x]
          fun _ ↦ Real.exp (-A' v - B' v * x) := by
        filter_upwards [hCBI.markov.ae_init hx] with ω hω
        rw [discountedBondProcess_zero, hω]
        rfl
      rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hT_eval : ∫ ω, discountedBondProcess R A' B' T T ω ∂(P x) =
        Real.exp (-A v - B v * x) := by
      have h1 : ∀ ω, discountedBondProcess R A' B' T T ω =
          Real.exp (-(1 * ∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω) - 0 * R T ω) := fun ω ↦ by
        rw [discountedBondProcess_of_le R A' B' le_rfl, sub_self, hA'0, hB'0]
        ring_nf
      simp_rw [h1]
      have hlap := hCBI.laplacePricing zero_le_one le_rfl B hB_ode hB_nn hx T
      have hT_coe : (T : ℝ) = v := rfl
      rw [hT_coe, ← hA_eq v hv] at hlap
      exact hlap
    rw [hT_eval, h0_eval] at hset
    linarith [Real.exp_injective hset]
  have hA_on : EqOn A' A (Ici 0) := fun v hv ↦ by simpa using hexp_eq 0 le_rfl v hv
  have hB_on : EqOn B' B (Ici 0) := fun v hv ↦ by
    have h0 := hexp_eq 0 le_rfl v hv
    have h1 := hexp_eq 1 zero_le_one v hv
    linarith
  refine ⟨hA_on, hB_on, fun x hx T ↦ ?_⟩
  have hproc_eq : discountedBondProcess R A B T = discountedBondProcess R A' B' T := by
    ext t ω
    by_cases ht : t ≤ T
    · have hsub : 0 ≤ (T : ℝ) - (t : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)
      simp [discountedBondProcess_of_le _ _ _ ht, hA_on hsub, hB_on hsub]
    · have hgt : T < t := not_le.mp ht
      simp [discountedBondProcess_of_gt _ _ _ hgt,
        hA_on (mem_Ici.mpr le_rfl), hB_on (mem_Ici.mpr le_rfl)]
  rw [hproc_eq]
  exact hmart hx T

private lemma marginal_Iio_zero_of_markov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ((P x).map (R t)) (Iio 0) = 0 := by
  rw [Measure.map_apply (((hM.stronglyAdapted t).mono (ℱ.le t)).measurable) measurableSet_Iio]
  refine measure_mono_null (fun ω (hω : R t ω < 0) ↦ ?_) (ae_iff.mp (hM.ae_nonneg hx))
  simp only [mem_ofPred_eq, not_forall, not_le]
  exact ⟨t, hω⟩

private lemma map_toNNReal_toReal_eq_self {μ : Measure ℝ} (h0 : μ (Iio 0) = 0) :
    (μ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = μ := by
  rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  change ∀ᵐ a ∂μ, ((a.toNNReal : ℝ≥0) : ℝ) = a
  rw [ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) h0
  by_contra hy_nn
  exact hy (Real.coe_toNNReal y (not_lt.mp hy_nn))

private lemma integral_exp_map_toNNReal_cbi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {params : CBIParams} {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hC : IsConservativeCBIFamily params ℱ P R) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0)
    {n : ℕ} {ψ : ℝ → ℝ}
    (hψ_ode : ODE.IsGlobalODESolutionIci (fun _ y ↦ params.branchingMechanism y) (n : ℝ) ψ)
    (hψ_nn : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ ψ s) :
    ∫ z : ℝ≥0, Real.exp (-(n : ℝ) * (z : ℝ)) ∂(((P x).map (R t)).map Real.toNNReal) =
      Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (ψ s)) -
        ψ (t : ℝ) * x) := by
  have hmR : Measurable (R t) := ((hC.markov.stronglyAdapted t).mono (ℱ.le t)).measurable
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop),
    integral_map hmR.aemeasurable (by fun_prop)]
  have hcongr : (fun ω ↦ Real.exp (-(n : ℝ) * ((R t ω).toNNReal : ℝ))) =ᵐ[P x]
      fun ω ↦ Real.exp (-(0 * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - (n : ℝ) * R t ω) := by
    filter_upwards [hC.markov.ae_nonneg hx] with ω hω
    rw [Real.coe_toNNReal _ (hω t), zero_mul, neg_zero, zero_sub, neg_mul]
  rw [integral_congr_ae hcongr]
  exact hC.laplacePricing le_rfl (Nat.cast_nonneg n) ψ
    (by simpa only [zero_add] using hψ_ode) hψ_nn hx t

/-- **Unconditional Marginal Transition-Law Uniqueness for Conservative CBI Families**:
any two conservative CBI families sharing the same parameter tuple `params : CBIParams` have
identical marginal laws $(P_1(x)) \circ R_1(t)^{-1} = (P_2(x)) \circ R_2(t)^{-1}$ for all
$x \ge 0$ and $t \ge 0$ (proved under standard Lean axioms via positive-parameter Riccati
existence and Laplace determinacy on $\mathbb{R}_{\ge 0}$). -/
theorem IsConservativeCBIFamily.map_eq
    {params : CBIParams}
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {ℱ₁ : Filtration ℝ≥0 mΩ₁}
    {P₁ : ℝ → Measure Ω₁} {R₁ : ℝ≥0 → Ω₁ → ℝ}
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₂ : ℝ → Measure Ω₂} {R₂ : ℝ≥0 → Ω₂ → ℝ}
    (h₁ : IsConservativeCBIFamily params ℱ₁ P₁ R₁)
    (h₂ : IsConservativeCBIFamily params ℱ₂ P₂ R₂)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    (P₁ x).map (R₁ t) = (P₂ x).map (R₂ t) := by
  let : IsProbabilityMeasure (P₁ x) := h₁.markov.isProbabilityMeasure hx
  let : IsProbabilityMeasure (P₂ x) := h₂.markov.isProbabilityMeasure hx
  have hm₁ : Measurable (R₁ t) := ((h₁.markov.stronglyAdapted t).mono (ℱ₁.le t)).measurable
  have hm₂ : Measurable (R₂ t) := ((h₂.markov.stronglyAdapted t).mono (ℱ₂.le t)).measurable
  let μ₁ : Measure ℝ := (P₁ x).map (R₁ t)
  let μ₂ : Measure ℝ := (P₂ x).map (R₂ t)
  let : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr ‹_›
  let : IsProbabilityMeasure μ₂ := (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr ‹_›
  let : IsProbabilityMeasure (μ₁.map Real.toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff continuous_real_toNNReal.measurable.aemeasurable).mpr ‹_›
  let : IsProbabilityMeasure (μ₂.map Real.toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff continuous_real_toNNReal.measurable.aemeasurable).mpr ‹_›
  have hnn_eq : μ₁.map Real.toNNReal = μ₂.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [probReal_univ]
    · obtain ⟨ψ, _, hψ_ode, hψ_pos, _⟩ :=
        exists_unique_riccati_psi_pos params (Nat.cast_pos.mpr hn_pos)
      have hψ_nn : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ ψ s := fun _ hs ↦ (hψ_pos hs).le
      exact (integral_exp_map_toNNReal_cbi h₁ hx t hψ_ode hψ_nn).trans
        (integral_exp_map_toNNReal_cbi h₂ hx t hψ_ode hψ_nn).symm
  rw [← map_toNNReal_toReal_eq_self (marginal_Iio_zero_of_markov h₁.markov hx t),
    ← map_toNNReal_toReal_eq_self (marginal_Iio_zero_of_markov h₂.markov hx t), hnn_eq]

end CBISemigroupUniqueness

end ProbabilityTheory
