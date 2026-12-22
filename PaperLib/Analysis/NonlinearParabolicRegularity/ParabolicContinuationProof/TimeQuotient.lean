module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SpaceTimeHierarchy

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient

/-!
# Time-Difference-Quotient Uniqueness for Nonlinear Parabolic `C^{2, 1/2}` Solutions

Provides the Hölder coefficient lifts, uniform difference-quotient convergence lemma, and the
base (`m = 0`) time-quotient identification `w₁ = timeDerivL w₀` via Hadamard FTC and
`Uniqueness.parabolic_dirichlet_abs_bound`.

## Main declarations

* `TauCeti.PDE.clm_bootJet_decomp`, `TauCeti.PDE.fderiv_bootJet_decomp`
* `TauCeti.PDE.exists_fixed_linear_coeffs`, `TauCeti.PDE.linearOp_holder_lift`
* `TauCeti.PDE.uniform_diffQuot_tendsto_of_hasDerivWithinAt`
* `TauCeti.PDE.hasDerivWithinAt_timeExtension_shift`, `TauCeti.PDE.exists_fderiv_global_bounds'`
* `TauCeti.PDE.timeExtension_sub_eq_integral'`, `TauCeti.PDE.timeDerivL_eq_of_nonlinear_step`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology Finset TauCeti ParabolicSpaceTime
open ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

/-! ### Section 1: Holder coefficient lifts, linear operator evaluation, and uniform MVT -/

section TimeBootstrapHelpersLocal

private lemma half_pos_nn' : (0 : ℝ≥0) < 1 / 2 := by norm_num

private lemma half_le_one_nn' : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num

/-- Matrix partial derivative along `R` equals `fderiv F_ext` on `Matrix.single i j 1`. -/
lemma matrixPartialDeriv_fderiv_eq'
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext)
    (q : EuclideanSpace ℝ (Fin n) × BootJet4 n) (i j : Fin n) :
    matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 i j =
      fderiv ℝ F_ext q (0, 0, 0, Matrix.single i j (1 : ℝ)) := by
  rw [matrixPartialDeriv_apply]
  let e_ij : EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    (0, 0, 0, Matrix.single i j (1 : ℝ))
  have hfd0 : HasFDerivAt F_ext (fderiv ℝ F_ext q) (q + (0 : ℝ) • e_ij) := by
    rw [zero_smul, add_zero]; exact (hF_cd.differentiable (by simp) q).hasFDerivAt
  have hd := (hfd0.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const e_ij).const_add q)).deriv
  rw [one_smul] at hd
  have heq_fn : (fun s : ℝ ↦ F_ext (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j (1 : ℝ))) =
      (F_ext ∘ fun s : ℝ ↦ q + id s • e_ij) := by
    ext s; simp only [Function.comp_def, id_eq]; congr 1
    apply Prod.ext; · simp [e_ij]
    apply Prod.ext; · simp [e_ij]
    apply Prod.ext; · simp [e_ij]
    simp [e_ij]
  rw [heq_fn, hd]
  rfl

/-- Basis decomposition of a continuous linear functional
`L : EuclideanSpace ℝ (Fin n) × BootJet4 n →L[ℝ] ℝ` on vertical 2-jet increments
`(0, v_z, v_p, v_R)`. -/
lemma clm_bootJet_decomp (L : EuclideanSpace ℝ (Fin n) × BootJet4 n →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n) × BootJet4 n) (hv0 : v.1 = 0) :
    L v =
      (∑ i : Fin n, ∑ j : Fin n,
        L (0, 0, 0, Matrix.single i j 1) * v.2.2.2 i j) +
      (∑ i : Fin n, L (0, 0, EuclideanSpace.single i 1, 0) * v.2.2.1 i) +
      L (0, 1, 0, 0) * v.2.1 := by
  have hv_eq : v =
      (∑ i : Fin n, ∑ j : Fin n,
        v.2.2.2 i j • ((0, 0, 0, Matrix.single i j (1 : ℝ)) :
          EuclideanSpace ℝ (Fin n) × BootJet4 n)) +
      (∑ i : Fin n,
        v.2.2.1 i • ((0, 0, EuclideanSpace.single i (1 : ℝ), 0) :
          EuclideanSpace ℝ (Fin n) × BootJet4 n)) +
      v.2.1 • ((0, (1 : ℝ), 0, 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n) := by
    apply Prod.ext
    · simpa [Prod.fst_sum] using hv0
    apply Prod.ext
    · simp [Prod.snd_sum, Prod.fst_sum]
    apply Prod.ext
    · ext k
      simp [Prod.snd_sum, Prod.fst_sum, Pi.single_apply]
    · ext i' j'
      simp [Prod.snd_sum, Matrix.sum_apply, Matrix.single_apply, ite_and]
  conv_lhs => rw [hv_eq]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Basis decomposition of `fderiv ℝ F_ext q` on vertical 2-jet increments. -/
lemma fderiv_bootJet_decomp {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (q v : EuclideanSpace ℝ (Fin n) × BootJet4 n) (hv0 : v.1 = 0) :
    fderiv ℝ F_ext q v =
      (∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ F_ext q (0, 0, 0, Matrix.single i j 1) * v.2.2.2 i j) +
      (∑ i : Fin n, fderiv ℝ F_ext q (0, 0, EuclideanSpace.single i 1, 0) * v.2.2.1 i) +
      fderiv ℝ F_ext q (0, 1, 0, 0) * v.2.1 :=
  clm_bootJet_decomp (fderiv ℝ F_ext q) v hv0

/-- Lifts a smooth compactly supported spatial function to `HolderSpace (1 / 2)` on `slab 0 τ`. -/
lemma holderSpace_of_spatial_smooth_cpt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {τ : ℝ} {φ : EuclideanSpace ℝ (Fin n) → Y}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ) :
    ∃ φH : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) Y,
      ∀ p, φH p = φ p.val.space := by
  obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_cd.continuous
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ_cpt (hφ_cd.of_le (by simp))
    one_ne_zero
  let K : ℝ := max (2 * max M 0) L
  have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  let fBCF : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ φ p.val.space)
      (hφ_cd.continuous.comp (continuous_space.comp continuous_subtypeVal))
      (max M 0) fun p ↦ (hM _).trans (le_max_left _ _)
  have hhold : HolderWith K.toNNReal (1 / 2 : ℝ≥0) (fBCF : _ → Y) := by
    intro p q
    rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal K hK0, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), ← ENNReal.ofReal_mul hK0]
    apply ENNReal.ofReal_le_ofReal
    change ‖φ p.val.space - φ q.val.space‖ ≤ K * dist p q ^ (1 / 2 : ℝ)
    by_cases h1 : 1 ≤ dist p q
    · have hp : ‖φ p.val.space‖ ≤ max M 0 := (hM _).trans (le_max_left _ _)
      have hq : ‖φ q.val.space‖ ≤ max M 0 := (hM _).trans (le_max_left _ _)
      calc ‖φ p.val.space - φ q.val.space‖
          ≤ ‖φ p.val.space‖ + ‖φ q.val.space‖ := norm_sub_le _ _
        _ ≤ 2 * max M 0 := by linarith
        _ ≤ K * 1 := by simp [K]
        _ ≤ K * dist p q ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 (by norm_num)) hK0
    · push Not at h1
      have hdx : dist p.val.space q.val.space ≤ dist p q := by
        rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
        exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have hpow : dist p q ≤ dist p q ^ (1 / 2 : ℝ) := by
        calc dist p q = dist p q ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist p q ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h1.le (by norm_num) (by norm_num)
      have hlip : ‖φ p.val.space - φ q.val.space‖ ≤ (L : ℝ) * dist p.val.space q.val.space := by
        simpa [dist_eq_norm] using hL.dist_le_mul p.val.space q.val.space
      calc ‖φ p.val.space - φ q.val.space‖
          ≤ (L : ℝ) * dist p q := hlip.trans (mul_le_mul_of_nonneg_left hdx L.coe_nonneg)
        _ ≤ K * dist p q := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
        _ ≤ K * dist p q ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow hK0
  exact ⟨HolderSpace.ofBoundedContinuousFunction fBCF hhold.memHolder, fun p ↦ by
    rw [HolderSpace.ofBoundedContinuousFunction_apply]; rfl⟩

/-- Packages `bootJetOf u` on `closure Q × [0, τ]` into `HolderSpace (1 / 2)`. -/
lemma exists_bootJetCutH {Q U_ok : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_ok) (hcl : closure Q ⊆ U_ok)
    {τ : ℝ} (hτ : 0 < τ)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ∃ J_u : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
        (EuclideanSpace ℝ (Fin n) × BootJet4 n),
      ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ, J_u (slabMk x t) = bootJetOf u x t := by
  obtain ⟨θ_Q, hθ_cd, _, hθ_one, hθ_cpt, _⟩ :=
    hQ.isCompact_closure.exists_contDiff_cutoff hU hcl
  let φ_x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun x ↦ (θ_Q x • x, 0, 0, 0)
  have hφ_cd : ContDiff ℝ ∞ φ_x := (hθ_cd.smul contDiff_id).prodMk contDiff_const
  have hφ_cpt : HasCompactSupport φ_x := by
    refine HasCompactSupport.of_support_subset_isCompact hθ_cpt.isCompact fun x hx ↦ ?_
    apply subset_tsupport θ_Q
    intro h0
    apply hx
    simp [φ_x, h0]
  obtain ⟨xH, hxH⟩ := holderSpace_of_spatial_smooth_cpt hφ_cd hφ_cpt
  refine ⟨xH + δJetHolder u, fun x hx t ↦ ?_⟩
  have hθ1 : θ_Q x = 1 := interior_subset (hθ_one hx)
  rw [HolderSpace.add_apply, hxH, space_slabMk, δJetHolder_apply, δJet_slabMk]
  simp [φ_x, hθ1, bootJetOf_apply, jet4Of_apply]

/-- Lifts the linearized coefficients `(a_u, b_u, c_u)` of `F_ext` at `bootJetOf u` to
`HolderSpace (1 / 2)` on `slab 0 τ`. -/
theorem exists_fixed_linear_coeffs {Q U_ok : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_ok) (hcl : closure Q ⊆ U_ok)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {τ : ℝ} (hτ : 0 < τ)
    (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ∃ (a_u : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
      (b_u : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
      (c_u : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ),
      (∀ i j, ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        a_u i j (slabMk x t) = fderiv ℝ F_ext (bootJetOf u x t) (0, 0, 0, Matrix.single i j 1)) ∧
      (∀ i, ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        b_u i (slabMk x t) =
          fderiv ℝ F_ext (bootJetOf u x t) (0, 0, EuclideanSpace.single i 1, 0)) ∧
      (∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ,
        c_u (slabMk x t) = fderiv ℝ F_ext (bootJetOf u x t) (0, 1, 0, 0)) := by
  obtain ⟨J_u, hJu⟩ := exists_bootJetCutH hQ hU hcl hτ u
  have ha_ex : ∀ i j : Fin n, ∃ φ : HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ∀ p, φ p = fderiv ℝ F_ext (J_u p) (0, 0, 0, Matrix.single i j 1) := fun i j ↦ by
    have hG : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × BootJet4 n ↦
        fderiv ℝ F_ext q (0, 0, 0, Matrix.single i j 1)) :=
      (((hF_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp))
    exact holderSpace_comp_contDiff_of_finiteDimensional hG J_u
  have hb_ex : ∀ i : Fin n, ∃ φ : HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ∀ p, φ p = fderiv ℝ F_ext (J_u p) (0, 0, EuclideanSpace.single i 1, 0) := fun i ↦ by
    have hG : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × BootJet4 n ↦
        fderiv ℝ F_ext q (0, 0, EuclideanSpace.single i 1, 0)) :=
      (((hF_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp))
    exact holderSpace_comp_contDiff_of_finiteDimensional hG J_u
  have hc_ex : ∃ φ : HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ∀ p, φ p = fderiv ℝ F_ext (J_u p) (0, 1, 0, 0) := by
    have hG : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × BootJet4 n ↦
        fderiv ℝ F_ext q (0, 1, 0, 0)) :=
      (((hF_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp))
    exact holderSpace_comp_contDiff_of_finiteDimensional hG J_u
  choose a_u ha_u using fun i j ↦ ha_ex i j
  choose b_u hb_u using fun i ↦ hb_ex i
  obtain ⟨c_u, hc_u⟩ := hc_ex
  refine ⟨a_u, b_u, c_u, fun i j x hx t ↦ ?_, fun i x hx t ↦ ?_, fun x hx t ↦ ?_⟩
  · rw [ha_u, hJu x hx t]
  · rw [hb_u, hJu x hx t]
  · rw [hc_u, hJu x hx t]

/-- Evaluates the linear parabolic operator `(a, b, c)` on `P` in `HolderSpace (1 / 2)`. -/
theorem linearOp_holder_lift {τ : ℝ} {hτ : 0 < τ}
    (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (b : Fin n → HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (c : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ)
    (P : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    ∃ LP : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ∀ p, LP p = timeDerivL P p -
        (∑ i : Fin n, ∑ j : Fin n, a i j p *
          spatialSecondFDerivL P p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i : Fin n, b i p * spatialFDerivL P p (EuclideanSpace.single i 1) +
        c p * P p) := by
  let L := euclideanParabolicOperatorL (ht := hτ) half_le_one_nn' a b c
  exact ⟨L P, fun p ↦ by rw [euclideanParabolicOperatorL_apply]⟩

/-- Uniform forward difference-quotient convergence on compact `K × [0, τ']` from continuous
time derivative on `K × [0, τ₁]`. -/
theorem uniform_diffQuot_tendsto_of_hasDerivWithinAt
    {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} (hK : IsCompact K) {τ₁ : ℝ}
    {F F' : X → ℝ → Y}
    (hF'_cont : ContinuousOn (uncurry F') (K ×ˢ Icc 0 τ₁))
    (hF_deriv : ∀ x ∈ K, ∀ s ∈ Icc 0 τ₁, HasDerivWithinAt (F x) (F' x s) (Icc 0 τ₁) s) :
    ∀ ε > 0, ∃ δ > 0, ∀ {τ' : ℝ}, 0 < τ' → τ' < τ₁ → ∀ {h : ℝ}, 0 < h → h < min δ (τ₁ - τ') →
      ∀ x ∈ K, ∀ t ∈ Icc 0 τ', ‖h⁻¹ • (F x (t + h) - F x t) - F' x t‖ ≤ ε := by
  intro ε hε
  have huc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hF'_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ, hδ_pos, fun {τ'} _ hτ'_lt {h} hh hh_lt x hx t ht ↦ ?_⟩
  have hh_δ : h < δ := hh_lt.trans_le (min_le_left _ _)
  have hh_τ : h < τ₁ - τ' := hh_lt.trans_le (min_le_right _ _)
  have hsub : Icc t (t + h) ⊆ Icc 0 τ₁ := fun s hs ↦ ⟨ht.1.trans hs.1, by linarith [hs.2, ht.2]⟩
  let ψ : ℝ → Y := fun s ↦ F x s - s • F' x t
  have hψ_deriv : ∀ s ∈ Icc t (t + h),
      HasDerivWithinAt ψ (F' x s - F' x t) (Icc t (t + h)) s := fun s hs ↦ by
    have hd1 := (hF_deriv x hx s (hsub hs)).mono hsub
    have hd2 : HasDerivWithinAt (fun r : ℝ ↦ r • F' x t) (F' x t) (Icc t (t + h)) s := by
      simpa using (hasDerivWithinAt_id s (Icc t (t + h))).smul_const (F' x t)
    exact hd1.sub hd2
  have hψ_bd : ∀ s ∈ Icc t (t + h), ‖F' x s - F' x t‖ ≤ ε := fun s hs ↦ by
    have hdist : dist (x, s) (x, t) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1), max_eq_right
        (sub_nonneg.mpr hs.1)]
      exact (sub_le_iff_le_add'.mpr hs.2).trans_lt hh_δ
    rw [← dist_eq_norm]
    exact (hδ (x, s) ⟨hx, hsub hs⟩ (x, t) ⟨hx, ht.1, ht.2.trans hτ'_lt.le⟩ hdist).le
  have hmvt := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hψ_deriv hψ_bd (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have hψ_eq : ψ (t + h) - ψ t = (F x (t + h) - F x t) - h • F' x t := by
    dsimp only [ψ]; rw [add_smul]; abel
  rw [hψ_eq, show (t + h) - t = h by ring, Real.norm_of_nonneg hh.le] at hmvt
  calc ‖h⁻¹ • (F x (t + h) - F x t) - F' x t‖
      = ‖h⁻¹ • ((F x (t + h) - F x t) - h • F' x t)‖ := by
        congr 1; simp only [smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    _ = h⁻¹ * ‖(F x (t + h) - F x t) - h • F' x t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    _ ≤ h⁻¹ * (ε * h) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hh.le)
    _ = ε := by field_simp

end TimeBootstrapHelpersLocal

/-! ### Section 2: Time-difference-quotient identification (`w (m + 1) = timeDerivL (w m)`) -/

section TimeQuotientUniqueness

/-- Time derivative of shifted `timeExtension hτ₁.le w x (· + h)` on `[0, τ']`. -/
theorem hasDerivWithinAt_timeExtension_shift
    {τ₁ τ' h : ℝ} (hτ₁ : 0 < τ₁) (hh : 0 < h) (hτ' : τ' + h ≤ τ₁)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc 0 τ') :
    HasDerivWithinAt (fun s ↦ timeExtension hτ₁.le w x (s + h))
      (timeDerivL w (slabMk x ⟨t + h, by linarith [ht.1], by linarith [ht.2]⟩))
      (Icc 0 τ') t := by
  have ht_h : t + h ∈ Icc 0 τ₁ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd_w := w.hasTimeDerivWithinAt x ⟨t + h, ht_h⟩
  have hd_sh : HasDerivWithinAt (fun s : ℝ ↦ s + h) 1 (Icc 0 τ') t :=
    (hasDerivWithinAt_id t (Icc 0 τ')).add_const h
  have hmaps : MapsTo (fun s : ℝ ↦ s + h) (Icc 0 τ') (Icc 0 τ₁) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simpa only [Function.comp_def, mul_one] using hd_w.comp t hd_sh hmaps

private lemma exists_bound_of_compactSupport' {E G : Type*} [TopologicalSpace E]
    [NormedAddCommGroup G] {φ : E → G} (hc : Continuous φ) (hcs : HasCompactSupport φ) :
    ∃ M ≥ 0, ∀ q, ‖φ q‖ ≤ M := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨q₀, -, hq₀⟩ := hcs.isCompact.exists_isMaxOn hne hc.continuousOn.norm
    refine ⟨max 0 ‖φ q₀‖, le_max_left _ _, fun q ↦ ?_⟩
    by_cases hq : q ∈ tsupport φ
    · exact (hq₀ hq).trans (le_max_right _ _)
    · simp [image_eq_zero_of_notMem_tsupport hq]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, fun q ↦ ?_⟩
    have hq : q ∉ tsupport φ := by simp [hne]
    simp [image_eq_zero_of_notMem_tsupport hq]

/-- Global sup bounds on `H`, `fderiv ℝ H`, and `fderiv ℝ (fderiv ℝ H)` for compactly
supported `C^∞` maps. -/
theorem exists_fderiv_global_bounds' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} (hH_cd : ContDiff ℝ ∞ H) (hH_cs : HasCompactSupport H) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ q, ‖H q‖ ≤ M₀) ∧ (∀ q, ‖fderiv ℝ H q‖ ≤ M₁) ∧
      (∀ q, ‖fderiv ℝ (fderiv ℝ H) q‖ ≤ M₂) := by
  obtain ⟨M₀, hM₀, h0⟩ := exists_bound_of_compactSupport' hH_cd.continuous hH_cs
  obtain ⟨M₁, hM₁, h1⟩ := exists_bound_of_compactSupport'
    (hH_cd.fderiv_right (m := ∞) (by simp)).continuous (hH_cs.fderiv ℝ)
  obtain ⟨M₂, hM₂, h2⟩ := exists_bound_of_compactSupport'
    ((hH_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
    ((hH_cs.fderiv ℝ).fderiv ℝ)
  exact ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, h0, h1, h2⟩

private lemma fderiv_lipschitz_of_bounds' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} (hH_cd : ContDiff ℝ ∞ H) {M₂ : ℝ}
    (hbd : ∀ q, ‖fderiv ℝ (fderiv ℝ H) q‖ ≤ M₂) (v q₁ q₂ : E) :
    |fderiv ℝ H q₁ v - fderiv ℝ H q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂ := by
  rw [← Real.norm_eq_abs, ← _root_.sub_apply, dist_eq_norm]
  have hmvt : ‖fderiv ℝ H q₁ - fderiv ℝ H q₂‖ ≤ M₂ * ‖q₁ - q₂‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ ((hH_cd.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ ↦ hbd z) convex_univ (mem_univ q₂) (mem_univ q₁)
  exact ((fderiv ℝ H q₁ - fderiv ℝ H q₂).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right hmvt (norm_nonneg v)).trans_eq (by ring))

/-- Fundamental theorem of calculus for `timeExtension hτ.le w x s - timeExtension hτ.le w x 0`. -/
theorem timeExtension_sub_eq_integral'
    {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    timeExtension hτ.le w x s - timeExtension hτ.le w x 0 =
      ∫ r in (0 : ℝ)..s, timeExtension hτ.le (timeDerivL w) x r := by
  have hcont : ContinuousOn (timeExtension hτ.le w x) (Icc 0 s) :=
    ((continuous_timeExtension hτ.le (valueL w).continuous).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hderiv : ∀ r ∈ Ioo 0 s, HasDerivWithinAt (timeExtension hτ.le w x)
      (timeExtension hτ.le (timeDerivL w) x r) (Ioi r) r := fun r hr ↦ by
    have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.le.trans hs.2⟩
    have hd := ((w.hasTimeDerivWithinAt x ⟨r, hr_Icc⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))).hasDerivWithinAt (s := Ioi r)
    rwa [← timeExtension_of_mem hτ.le (timeDerivL w) x ⟨r, hr_Icc⟩] at hd
  have hint_r :
      IntervalIntegrable (timeExtension hτ.le (timeDerivL w) x) MeasureTheory.volume 0 s :=
    ((continuous_timeExtension hτ.le (timeDerivL w).continuous).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 hcont hderiv hint_r).symm

private lemma intervalIntegrable_finset_sum' {ι : Type*} {a b : ℝ} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, g i θ) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hg x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma hessianMatrix_sub' {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessianMatrix (f - g) x = hessianMatrix f x - hessianMatrix g x := by
  rw [sub_eq_add_neg, hessianMatrix_add (g := -g) hf hg.neg, hessianMatrix_neg, sub_eq_add_neg]

private lemma timeQuotient_hstep_bd
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (w₀ w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (hw₀_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w₀ (slabMk x t) = g x)
    (hw₀_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL w₀ (slabMk x t) = F_ext (bootJetOf w₀ x t))
    (hw₀_t0_eq : ∀ x ∈ closure Q,
      w₁ (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) =
        timeDerivL w₀ (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩))
    (hw₁_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w₁ (slabMk x t) = 0)
    (hw₁_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL w₁ (slabMk x t) -
        (∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 0, 0, Matrix.single i j 1) *
              spatialSecondFDerivL w₁ (slabMk x t)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin n,
            fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 0, EuclideanSpace.single i 1, 0) *
              spatialFDerivL w₁ (slabMk x t) (EuclideanSpace.single i 1) +
          fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 1, 0, 0) * w₁ (slabMk x t)) = 0)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF_bd1 : ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ F_ext q (0, 1, 0, 0)| ≤ M₁)
    (hF_lip : ∀ v q₁ q₂ : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    {δ_par : ℝ} (hpar_thick : ∀ x ∈ closure Q, ∀ s : Icc (0 : ℝ) τ₁,
      ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      dist q (bootJetOf w₀ x s) ≤ δ_par → ∀ ξ : EuclideanSpace ℝ (Fin n),
        0 ≤ (matrixPartialDeriv
          (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ)
    {K_w₀ : ℝ} (hKw₀_nn : 0 ≤ K_w₀)
    (hJ_time_hold : ∀ y, ∀ s₁ s₂ : Icc (0 : ℝ) τ₁,
      dist (bootJetOf w₀ y s₁) (bootJetOf w₀ y s₂) ≤ K_w₀ * |s₁.val - s₂.val| ^ (1 / 4 : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Q)
    {t₀ τ' : ℝ} (hτ'_pos : 0 < τ') (hτ'_lt : τ' < τ₁) (ht₀_mem : t₀ ∈ Icc 0 τ')
    {h : ℝ} (hh : 0 < h) (hh_τ : τ' + h ≤ τ₁) (hKh : K_w₀ * h ^ (1 / 4 : ℝ) ≤ δ_par) :
    |h⁻¹ * (timeExtension hτ₁.le w₀ x (t₀ + h) - timeExtension hτ₁.le w₀ x t₀) -
      w₁ (slabMk x ⟨t₀, ht₀_mem.1, ht₀_mem.2.trans hτ'_lt.le⟩)| ≤
      Real.exp (M₁ * τ') *
        (‖timeDerivL w₀‖ * h ^ (1 / 4 : ℝ) +
          τ' * (((n : ℝ) ^ 2 + n + 1) * (M₂ * K_w₀) * (((n : ℝ) + 2) * ‖w₁‖) *
            h ^ (1 / 4 : ℝ))) := by
  let q_h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    h⁻¹ * (timeExtension hτ₁.le w₀ y (s + h) - timeExtension hτ₁.le w₀ y s)
  let δ_h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    q_h y s - timeExtension hτ₁.le w₁ y s
  let dt_δ_h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    h⁻¹ * (timeExtension hτ₁.le (timeDerivL w₀) y (s + h) -
      timeExtension hτ₁.le (timeDerivL w₀) y s) -
    timeExtension hτ₁.le (timeDerivL w₁) y s
  let J_ex : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun y s ↦ bootJetOf w₀ y (projIcc 0 τ₁ hτ₁.le s)
  let seg : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) × BootJet4 n :=
    fun y s θ ↦ (1 - θ) • J_ex y s + θ • J_ex y (s + h)
  let a_h : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun y s ↦
    Matrix.of fun i j ↦ ∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (seg y s θ) (0, 0, 0, Matrix.single i j 1)
  let b_h : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun y s ↦
    ∑ i : Fin n, (∫ θ in (0 : ℝ)..1,
      fderiv ℝ F_ext (seg y s θ) (0, 0, EuclideanSpace.single i 1, 0)) •
        EuclideanSpace.single i (1 : ℝ)
  let c_h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
    ∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext (seg y s θ) (0, 1, 0, 0)
  have hseg_cont : ∀ y s, Continuous (fun θ : ℝ ↦ fderiv ℝ F_ext (seg y s θ)) := fun y s ↦
    (hF_cd.fderiv_right (m := ∞) (by simp)).continuous.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have ha_pos : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ', ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (a_h y s).toQuadraticForm' ξ := fun y hy s hs ξ ↦ by
    have hs_mem : s ∈ Icc 0 τ₁ := ⟨hs.1.le, hs.2.trans (by linarith)⟩
    have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hq_eq : (a_h y s).toQuadraticForm' ξ =
        ∫ θ in (0 : ℝ)..1, (matrixPartialDeriv (fun R ↦ F_ext
          ((seg y s θ).1, (seg y s θ).2.1, (seg y s θ).2.2.1, R))
          (seg y s θ).2.2.2).toQuadraticForm' ξ := by
      simp only [toQuadraticForm'_eq_doubleSum, a_h, Matrix.of_apply,
        matrixPartialDeriv_fderiv_eq' hF_cd]
      have hint_ij : ∀ i j, IntervalIntegrable (fun θ ↦
          fderiv ℝ F_ext (seg y s θ) (0, 0, 0, Matrix.single i j 1) * ξ i * ξ j)
          MeasureTheory.volume 0 1 := fun i j ↦
        (((((hseg_cont y s).clm_apply continuous_const).mul continuous_const).mul
          continuous_const).intervalIntegrable 0 1)
      rw [intervalIntegral.integral_finsetSum fun i _ ↦
        intervalIntegrable_finset_sum' Finset.univ _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    rw [hq_eq]
    refine intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦ ?_
    have hdist_seg : dist (seg y s θ) (bootJetOf w₀ y ⟨s, hs_mem⟩) ≤ δ_par := by
      have hJ_s : J_ex y s = bootJetOf w₀ y ⟨s, hs_mem⟩ := by
        dsimp only [J_ex]; congr 1; exact projIcc_of_mem hτ₁.le hs_mem
      have hJ_sh : J_ex y (s + h) = bootJetOf w₀ y ⟨s + h, hsh_mem⟩ := by
        dsimp only [J_ex]; congr 1; exact projIcc_of_mem hτ₁.le hsh_mem
      rw [← hJ_s, dist_eq_norm]
      have hsub_seg : seg y s θ - J_ex y s = θ • (J_ex y (s + h) - J_ex y s) := by
        dsimp only [seg]; module
      rw [hsub_seg, norm_smul, Real.norm_of_nonneg hθ.1, hJ_s, hJ_sh, ← dist_eq_norm]
      calc θ * dist (bootJetOf w₀ y ⟨s + h, hsh_mem⟩) (bootJetOf w₀ y ⟨s, hs_mem⟩)
          ≤ 1 * (K_w₀ * |(s + h) - s| ^ (1 / 4 : ℝ)) :=
            mul_le_mul hθ.2 (hJ_time_hold y ⟨s + h, hsh_mem⟩ ⟨s, hs_mem⟩)
              dist_nonneg zero_le_one
        _ = K_w₀ * h ^ (1 / 4 : ℝ) := by
            rw [one_mul, add_sub_cancel_left, abs_of_pos hh]
        _ ≤ δ_par := hKh
    exact hpar_thick y (subset_closure hy) ⟨s, hs_mem⟩ (seg y s θ) hdist_seg ξ
  have hc_le : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ', c_h y s ≤ M₁ := fun y _ s _ ↦ by
    have hint : IntervalIntegrable (fun θ ↦ fderiv ℝ F_ext (seg y s θ) (0, 1, 0, 0))
        MeasureTheory.volume 0 1 :=
      (((hseg_cont y s).clm_apply continuous_const).intervalIntegrable 0 1)
    refine (intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
      fun θ _ ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, sub_zero, one_smul])
    exact (le_abs_self _).trans (hF_bd1 _)
  have hδ_cont : ContinuousOn (uncurry δ_h) (closure Q ×ˢ Icc 0 τ') := by
    have hc_ex : ∀ w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁,
        Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ timeExtension hτ₁.le w p.1 p.2) :=
      fun w ↦ (continuous_timeExtension hτ₁.le (valueL w).continuous).comp
        (continuous_snd.prodMk continuous_fst)
    refine (((((hc_ex w₀).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      (hc_ex w₀)).const_smul h⁻¹).sub (hc_ex w₁)).continuousOn
  have hδ_c2 : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ', ContDiffAt ℝ 2 (fun z ↦ δ_h z s) y :=
    fun y _ s hs ↦ by
      have hs_mem : s ∈ Icc 0 τ₁ := ⟨hs.1.le, hs.2.trans (by linarith)⟩
      have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have heq_z : (fun z ↦ δ_h z s) = fun z ↦
          h⁻¹ * (w₀ (slabMk z ⟨s + h, hsh_mem⟩) - w₀ (slabMk z ⟨s, hs_mem⟩)) -
          w₁ (slabMk z ⟨s, hs_mem⟩) := funext fun z ↦ by
        simp only [δ_h, q_h, timeExtension_of_mem hτ₁.le w₀ z ⟨s + h, hsh_mem⟩,
          timeExtension_of_mem hτ₁.le w₀ z ⟨s, hs_mem⟩,
          timeExtension_of_mem hτ₁.le w₁ z ⟨s, hs_mem⟩]
      rw [heq_z]
      exact ((((w₀.contDiff_spatialSlice ⟨s + h, hsh_mem⟩).contDiffAt).sub
        ((w₀.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt)).const_smul h⁻¹).sub
        ((w₁.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt)
  have hδ_dt : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ',
      HasDerivWithinAt (δ_h y) (dt_δ_h y s) (Icc 0 τ') s := fun y _ s hs ↦ by
    have hs_sub : Icc 0 τ' ⊆ Icc 0 τ₁ := Icc_subset_Icc_right (by linarith)
    have hs_mem : s ∈ Icc 0 τ₁ := hs_sub (Ioc_subset_Icc_self hs)
    have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd_sh := hasDerivWithinAt_timeExtension_shift hτ₁ hh hh_τ w₀ y
      (Ioc_subset_Icc_self hs)
    have hd_s := (w₀.hasTimeDerivWithinAt y ⟨s, hs_mem⟩).mono hs_sub
    have hd_w1 := (w₁.hasTimeDerivWithinAt y ⟨s, hs_mem⟩).mono hs_sub
    rw [← timeExtension_of_mem hτ₁.le (timeDerivL w₀) y ⟨s + h, hsh_mem⟩] at hd_sh
    rw [← timeExtension_of_mem hτ₁.le (timeDerivL w₀) y ⟨s, hs_mem⟩] at hd_s
    rw [← timeExtension_of_mem hτ₁.le (timeDerivL w₁) y ⟨s, hs_mem⟩] at hd_w1
    exact ((hd_sh.sub hd_s).const_mul h⁻¹).sub hd_w1
  have hδ_init : ∀ y ∈ closure Q, |δ_h y 0| ≤ ‖timeDerivL w₀‖ * h ^ (1 / 4 : ℝ) :=
    fun y hy ↦ by
      have hh_mem : h ∈ Icc 0 τ₁ := ⟨hh.le, by linarith [hτ'_lt]⟩
      have ht0_mem : (0 : ℝ) ∈ Icc 0 τ₁ := left_mem_Icc.mpr hτ₁.le
      have hsub := timeExtension_sub_eq_integral' hτ₁ w₀ y hh_mem
      have hint_te :
          IntervalIntegrable (timeExtension hτ₁.le (timeDerivL w₀) y) MeasureTheory.volume 0 h :=
        ((continuous_timeExtension hτ₁.le (timeDerivL w₀).continuous).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 h
      have h1 : δ_h y 0 = h⁻¹ * ∫ r in (0 : ℝ)..h,
          (timeExtension hτ₁.le (timeDerivL w₀) y r -
            timeDerivL w₀ (slabMk y ⟨0, ht0_mem⟩)) := by
        dsimp only [δ_h, q_h]
        rw [zero_add, hsub, timeExtension_of_mem hτ₁.le w₁ y ⟨0, ht0_mem⟩,
          hw₀_t0_eq y hy]
        have h_int_sub :
            ∫ r in (0 : ℝ)..h, (timeExtension hτ₁.le (timeDerivL w₀) y r -
              timeDerivL w₀ (slabMk y ⟨0, ht0_mem⟩)) =
            (∫ r in (0 : ℝ)..h, timeExtension hτ₁.le (timeDerivL w₀) y r) -
              h * timeDerivL w₀ (slabMk y ⟨0, ht0_mem⟩) := by
          rw [intervalIntegral.integral_sub hint_te intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [h_int_sub, mul_sub]
        have hne : h ≠ 0 := hh.ne'
        field_simp [hne]
      rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have hint_n : IntervalIntegrable (fun r ↦
          ‖timeExtension hτ₁.le (timeDerivL w₀) y r -
            timeDerivL w₀ (slabMk y ⟨0, ht0_mem⟩)‖) MeasureTheory.volume 0 h :=
        ((((continuous_timeExtension hτ₁.le (timeDerivL w₀).continuous).comp
          (continuous_id.prodMk continuous_const)).sub
          continuous_const).norm).intervalIntegrable 0 h
      have hni := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := h)
        (f := fun r ↦ timeExtension hτ₁.le (timeDerivL w₀) y r -
          timeDerivL w₀ (slabMk y ⟨0, ht0_mem⟩)) hh.le
      have hmono : (∫ r in (0 : ℝ)..h, ‖timeExtension hτ₁.le (timeDerivL w₀) y r -
          timeDerivL w₀ (slabMk y ⟨0, ht0_mem⟩)‖) ≤
          ∫ _ in (0 : ℝ)..h, ‖timeDerivL w₀‖ * h ^ (1 / 4 : ℝ) := by
        refine intervalIntegral.integral_mono_on hh.le hint_n intervalIntegrable_const
          fun r hr ↦ ?_
        have hr_mem : r ∈ Icc 0 τ₁ := ⟨hr.1, hr.2.trans hh_mem.2⟩
        rw [timeExtension_of_mem hτ₁.le (timeDerivL w₀) y ⟨r, hr_mem⟩]
        have hhd := holderSpace_norm_sub_le (timeDerivL w₀) (slabMk y ⟨r, hr_mem⟩)
          (slabMk y ⟨0, ht0_mem⟩)
        have hpd : dist (slabMk y ⟨r, hr_mem⟩) (slabMk y ⟨0, ht0_mem⟩) ^ ((1 / 2 : ℝ≥0) : ℝ) =
            r ^ (1 / 4 : ℝ) := by
          rw [dist_slab_eq_parabolicDist, parabolicDist_def]
          simp only [space_slabMk, time_slabMk, sub_self, norm_zero, zero_add, sub_zero,
            abs_of_nonneg hr.1, Real.sqrt_eq_rpow, NNReal.coe_div, NNReal.coe_one,
            NNReal.coe_ofNat]
          rw [← Real.rpow_mul hr.1]
          norm_num
        rw [hpd] at hhd
        exact hhd.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr.1 hr.2 (by norm_num)) (norm_nonneg _))
      calc h⁻¹ * |∫ r in (0 : ℝ)..h, _|
          = h⁻¹ * ‖∫ r in (0 : ℝ)..h, _‖ := by simp only [Real.norm_eq_abs]
        _ ≤ h⁻¹ * (∫ _ in (0 : ℝ)..h, ‖timeDerivL w₀‖ * h ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hni.trans hmono) (inv_nonneg.mpr hh.le)
        _ = ‖timeDerivL w₀‖ * h ^ (1 / 4 : ℝ) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            field_simp [hh.ne']
  have hδ_lat : ∀ y ∈ frontier Q, ∀ s ∈ Icc 0 τ',
      |δ_h y s| ≤ ‖timeDerivL w₀‖ * h ^ (1 / 4 : ℝ) := fun y hy s hs ↦ by
    have hs_mem : s ∈ Icc 0 τ₁ := ⟨hs.1, hs.2.trans (by linarith)⟩
    have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    dsimp only [δ_h, q_h]
    rw [timeExtension_of_mem hτ₁.le w₀ y ⟨s + h, hsh_mem⟩,
      timeExtension_of_mem hτ₁.le w₀ y ⟨s, hs_mem⟩,
      timeExtension_of_mem hτ₁.le w₁ y ⟨s, hs_mem⟩,
      hw₀_bc y hy ⟨s + h, hsh_mem⟩, hw₀_bc y hy ⟨s, hs_mem⟩, hw₁_bc y hy ⟨s, hs_mem⟩,
      sub_self, mul_zero, sub_self, abs_zero]
    positivity
  let M_rhs : ℝ := ((n : ℝ) ^ 2 + n + 1) * (M₂ * K_w₀) * (((n : ℝ) + 2) * ‖w₁‖) *
    h ^ (1 / 4 : ℝ)
  have hMrhs_nn : 0 ≤ M_rhs := by dsimp only [M_rhs]; positivity
  have hδ_rhs : ∀ y ∈ Q, ∀ s ∈ Ioc 0 τ',
      |dt_δ_h y s - (∑ i, ∑ j, a_h y s i j * hessianMatrix (fun z ↦ δ_h z s) y i j) -
        inner ℝ (b_h y s) (gradient (fun z ↦ δ_h z s) y) - c_h y s * δ_h y s| ≤ M_rhs :=
    fun y hy s hs ↦ by
      have hs_mem : s ∈ Icc 0 τ₁ := ⟨hs.1.le, hs.2.trans (by linarith)⟩
      have hsh_mem : s + h ∈ Icc 0 τ₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hJ_s : J_ex y s = bootJetOf w₀ y ⟨s, hs_mem⟩ := by
        dsimp only [J_ex]; congr 1; exact projIcc_of_mem hτ₁.le hs_mem
      have hJ_sh : J_ex y (s + h) = bootJetOf w₀ y ⟨s + h, hsh_mem⟩ := by
        dsimp only [J_ex]; congr 1; exact projIcc_of_mem hτ₁.le hsh_mem
      have h_qh_eq : (fun z ↦ q_h z s) = fun z ↦
          h⁻¹ * (w₀ (slabMk z ⟨s + h, hsh_mem⟩) - w₀ (slabMk z ⟨s, hs_mem⟩)) :=
        funext fun z ↦ by
          simp only [q_h, timeExtension_of_mem hτ₁.le w₀ z ⟨s + h, hsh_mem⟩,
            timeExtension_of_mem hτ₁.le w₀ z ⟨s, hs_mem⟩]
      have h_δh_eq : (fun z ↦ δ_h z s) = fun z ↦
          q_h z s - w₁ (slabMk z ⟨s, hs_mem⟩) := funext fun z ↦ by
        simp only [δ_h, timeExtension_of_mem hτ₁.le w₁ z ⟨s, hs_mem⟩]
      have hgrad_qh : gradient (fun z ↦ q_h z s) y =
          h⁻¹ • (gradient (fun z ↦ w₀ (slabMk z ⟨s + h, hsh_mem⟩)) y -
            gradient (fun z ↦ w₀ (slabMk z ⟨s, hs_mem⟩)) y) := by
        rw [h_qh_eq]
        have hd1 := (w₀.hasSpatialFDerivAt ⟨s + h, hsh_mem⟩ y).differentiableAt
        have hd2 := (w₀.hasSpatialFDerivAt ⟨s, hs_mem⟩ y).differentiableAt
        have hfn : (fun z ↦ h⁻¹ * (w₀ (slabMk z ⟨s + h, hsh_mem⟩) -
            w₀ (slabMk z ⟨s, hs_mem⟩))) =
            h⁻¹ • ((fun z ↦ w₀ (slabMk z ⟨s + h, hsh_mem⟩)) -
              (fun z ↦ w₀ (slabMk z ⟨s, hs_mem⟩))) := rfl
        rw [hfn, ← gradOfCLM_fderiv, fderiv_const_smul (hd1.sub hd2), map_smul, gradOfCLM_fderiv,
          gradient_sub hd1 hd2]
      have hhess_qh : hessianMatrix (fun z ↦ q_h z s) y =
          h⁻¹ • (hessianMatrix (fun z ↦ w₀ (slabMk z ⟨s + h, hsh_mem⟩)) y -
            hessianMatrix (fun z ↦ w₀ (slabMk z ⟨s, hs_mem⟩)) y) := by
        rw [h_qh_eq]
        have hc1 := (w₀.contDiff_spatialSlice ⟨s + h, hsh_mem⟩).contDiffAt (x := y)
        have hc2 := (w₀.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt (x := y)
        have hfn : (fun z ↦ h⁻¹ * (w₀ (slabMk z ⟨s + h, hsh_mem⟩) -
            w₀ (slabMk z ⟨s, hs_mem⟩))) =
            h⁻¹ • ((fun z ↦ w₀ (slabMk z ⟨s + h, hsh_mem⟩)) -
              (fun z ↦ w₀ (slabMk z ⟨s, hs_mem⟩))) := rfl
        rw [hfn, hessianMatrix_smul, hessianMatrix_sub' hc1 hc2]
      have hgrad_δ : gradient (fun z ↦ δ_h z s) y =
          gradient (fun z ↦ q_h z s) y - gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y := by
        rw [h_δh_eq]
        have hd_q : DifferentiableAt ℝ (fun z ↦ q_h z s) y := by
          rw [h_qh_eq]
          exact (((w₀.hasSpatialFDerivAt ⟨s + h, hsh_mem⟩ y).differentiableAt.sub
            (w₀.hasSpatialFDerivAt ⟨s, hs_mem⟩ y).differentiableAt).const_mul h⁻¹)
        exact gradient_sub hd_q (w₁.hasSpatialFDerivAt ⟨s, hs_mem⟩ y).differentiableAt
      have hhess_δ : hessianMatrix (fun z ↦ δ_h z s) y =
          hessianMatrix (fun z ↦ q_h z s) y -
            hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y := by
        rw [h_δh_eq]
        have hc_q : ContDiffAt ℝ 2 (fun z ↦ q_h z s) y := by
          rw [h_qh_eq]
          exact (((w₀.contDiff_spatialSlice ⟨s + h, hsh_mem⟩).contDiffAt.sub
            (w₀.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt).const_smul h⁻¹)
        exact hessianMatrix_sub' hc_q (w₁.contDiff_spatialSlice ⟨s, hs_mem⟩).contDiffAt
      have hftc_F : timeDerivL w₀ (slabMk y ⟨s + h, hsh_mem⟩) -
          timeDerivL w₀ (slabMk y ⟨s, hs_mem⟩) =
          ∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext (seg y s θ) (J_ex y (s + h) - J_ex y s) := by
        rw [hw₀_pde y (subset_closure hy) ⟨s + h, hsh_mem⟩,
          hw₀_pde y (subset_closure hy) ⟨s, hs_mem⟩, ← hJ_s, ← hJ_sh]
        have hderiv_seg : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun θ ↦ F_ext (seg y s θ))
            (fderiv ℝ F_ext (seg y s θ) (J_ex y (s + h) - J_ex y s)) θ := fun θ _ ↦ by
          have hline : HasDerivAt (fun θ : ℝ ↦ seg y s θ) (J_ex y (s + h) - J_ex y s) θ := by
            have h1 : seg y s = fun θ ↦ J_ex y s + θ • (J_ex y (s + h) - J_ex y s) :=
              funext fun θ ↦ by
                dsimp only [seg]; rw [sub_smul, one_smul, smul_sub]; abel
            rw [h1]
            have hd := ((hasDerivAt_id θ).smul_const
              (J_ex y (s + h) - J_ex y s)).const_add (J_ex y s)
            rwa [one_smul] at hd
          exact (hF_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hline
        have hint_seg : IntervalIntegrable
            (fun θ ↦ fderiv ℝ F_ext (seg y s θ) (J_ex y (s + h) - J_ex y s))
            MeasureTheory.volume 0 1 :=
          ((hseg_cont y s).clm_apply continuous_const).intervalIntegrable 0 1
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ hθ ↦ hderiv_seg θ (by simpa [Set.uIcc_of_le zero_le_one] using hθ))
          hint_seg
        simpa [seg] using hi.symm
      have hdt_qh : h⁻¹ * (timeExtension hτ₁.le (timeDerivL w₀) y (s + h) -
          timeExtension hτ₁.le (timeDerivL w₀) y s) =
          (∑ i : Fin n, ∑ j : Fin n, a_h y s i j * hessianMatrix (fun z ↦ q_h z s) y i j) +
            inner ℝ (b_h y s) (gradient (fun z ↦ q_h z s) y) + c_h y s * q_h y s := by
        rw [timeExtension_of_mem hτ₁.le (timeDerivL w₀) y ⟨s + h, hsh_mem⟩,
          timeExtension_of_mem hτ₁.le (timeDerivL w₀) y ⟨s, hs_mem⟩, hftc_F,
          ← smul_eq_mul, ← intervalIntegral.integral_smul]
        have h_in : (fun θ : ℝ ↦
            h⁻¹ • fderiv ℝ F_ext (seg y s θ) (J_ex y (s + h) - J_ex y s)) = fun θ ↦
            (∑ i : Fin n, ∑ j : Fin n,
              fderiv ℝ F_ext (seg y s θ) (0, 0, 0, Matrix.single i j 1) *
                hessianMatrix (fun z ↦ q_h z s) y i j) +
            (∑ i : Fin n, fderiv ℝ F_ext (seg y s θ) (0, 0, EuclideanSpace.single i 1, 0) *
              gradient (fun z ↦ q_h z s) y i) +
            fderiv ℝ F_ext (seg y s θ) (0, 1, 0, 0) * q_h y s := by
          ext θ
          rw [← map_smul]
          have hv0 : (h⁻¹ • (J_ex y (s + h) - J_ex y s)).1 = 0 := by
            rw [Prod.smul_fst, Prod.fst_sub, hJ_sh, hJ_s, bootJetOf_apply, bootJetOf_apply,
              sub_self, smul_zero]
          rw [fderiv_bootJet_decomp (seg y s θ) _ hv0]
          have hv_val : (h⁻¹ • (J_ex y (s + h) - J_ex y s)).2.1 = q_h y s := by
            simp only [q_h, timeExtension_of_mem hτ₁.le w₀ y ⟨s + h, hsh_mem⟩,
              timeExtension_of_mem hτ₁.le w₀ y ⟨s, hs_mem⟩, hJ_sh, hJ_s, bootJetOf_apply,
              jet4Of_apply, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub, Prod.fst_sub,
              smul_eq_mul]
          have hv_gr : (h⁻¹ • (J_ex y (s + h) - J_ex y s)).2.2.1 =
              gradient (fun z ↦ q_h z s) y := by
            rw [hgrad_qh, hJ_sh, hJ_s]; rfl
          have hv_hs : (h⁻¹ • (J_ex y (s + h) - J_ex y s)).2.2.2 =
              hessianMatrix (fun z ↦ q_h z s) y := by
            rw [hhess_qh, hJ_sh, hJ_s]; rfl
          rw [hv_val, hv_gr, hv_hs]
        rw [h_in]
        have hi_a : ∀ i j : Fin n, IntervalIntegrable (fun θ ↦
            fderiv ℝ F_ext (seg y s θ) (0, 0, 0, Matrix.single i j 1) *
              hessianMatrix (fun z ↦ q_h z s) y i j) MeasureTheory.volume 0 1 := fun i j ↦
          (((hseg_cont y s).clm_apply continuous_const).mul
            continuous_const).intervalIntegrable 0 1
        have hi_b : ∀ i : Fin n, IntervalIntegrable (fun θ ↦
            fderiv ℝ F_ext (seg y s θ) (0, 0, EuclideanSpace.single i 1, 0) *
              gradient (fun z ↦ q_h z s) y i) MeasureTheory.volume 0 1 := fun i ↦
          (((hseg_cont y s).clm_apply continuous_const).mul
            continuous_const).intervalIntegrable 0 1
        have hi_c : IntervalIntegrable (fun θ ↦
            fderiv ℝ F_ext (seg y s θ) (0, 1, 0, 0) * q_h y s) MeasureTheory.volume 0 1 :=
          (((hseg_cont y s).clm_apply continuous_const).mul
            continuous_const).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add
          ((intervalIntegrable_finset_sum' Finset.univ _ fun i _ ↦
              intervalIntegrable_finset_sum' Finset.univ _ fun j _ ↦ hi_a i j).add
            (intervalIntegrable_finset_sum' Finset.univ _ fun i _ ↦ hi_b i)) hi_c,
          intervalIntegral.integral_add
            (intervalIntegrable_finset_sum' Finset.univ _ fun i _ ↦
              intervalIntegrable_finset_sum' Finset.univ _ fun j _ ↦ hi_a i j)
            (intervalIntegrable_finset_sum' Finset.univ _ fun i _ ↦ hi_b i),
          intervalIntegral.integral_finsetSum fun i _ ↦
            intervalIntegrable_finset_sum' Finset.univ _ fun j _ ↦ hi_a i j,
          intervalIntegral.integral_finsetSum fun i _ ↦ hi_b i]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [intervalIntegral.integral_finsetSum fun j _ ↦ hi_a i j]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [intervalIntegral.integral_mul_const]; rfl
          · rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hbi : b_h y s i = ∫ θ in (0 : ℝ)..1,
                fderiv ℝ F_ext (seg y s θ) (0, 0, EuclideanSpace.single i 1, 0) := by
              simp [b_h, Pi.single_apply]
            rw [RCLike.inner_apply, conj_trivial, hbi, intervalIntegral.integral_mul_const,
              mul_comm]
        · rw [intervalIntegral.integral_mul_const]
      have hw1_s := hw₁_pde y (subset_closure hy) ⟨s, hs_mem⟩
      have hgrad_w1 : ∀ i,
          spatialFDerivL w₁ (slabMk y ⟨s, hs_mem⟩) (EuclideanSpace.single i 1) =
          gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i := fun i ↦ by
        have hgd : gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y =
            gradOfCLM (spatialFDerivL w₁ (slabMk y ⟨s, hs_mem⟩)) := by
          rw [← gradOfCLM_fderiv, w₁.fderiv_eq]
        rw [hgd, gradOfCLM_apply]
      have hhess_w1 : ∀ i j, spatialSecondFDerivL w₁ (slabMk y ⟨s, hs_mem⟩)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i j := fun i j ↦ by
        rw [hessianMatrix_apply, w₁.fderiv_fderiv_eq]
      have hb_dot : inner ℝ (b_h y s) (gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y) =
          ∑ i : Fin n, b_h y s i * gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      have hb_δ : inner ℝ (b_h y s) (gradient (fun z ↦ δ_h z s) y) =
          inner ℝ (b_h y s) (gradient (fun z ↦ q_h z s) y) -
            ∑ i : Fin n, b_h y s i * gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i := by
        rw [hgrad_δ, inner_sub_right, hb_dot]
      have hres_eq : dt_δ_h y s -
          (∑ i, ∑ j, a_h y s i j * hessianMatrix (fun z ↦ δ_h z s) y i j) -
          inner ℝ (b_h y s) (gradient (fun z ↦ δ_h z s) y) - c_h y s * δ_h y s =
          -((∑ i : Fin n, ∑ j : Fin n,
            (fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 0, 0, Matrix.single i j 1) -
              a_h y s i j) * hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i j) +
          (∑ i : Fin n,
            (fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 0, EuclideanSpace.single i 1, 0) -
              b_h y s i) * gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i) +
          (fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 1, 0, 0) - c_h y s) *
            w₁ (slabMk y ⟨s, hs_mem⟩)) := by
        have hd_eq : dt_δ_h y s = h⁻¹ * (timeExtension hτ₁.le (timeDerivL w₀) y (s + h) -
            timeExtension hτ₁.le (timeDerivL w₀) y s) -
            timeDerivL w₁ (slabMk y ⟨s, hs_mem⟩) := by
          simp only [dt_δ_h, timeExtension_of_mem hτ₁.le (timeDerivL w₁) y ⟨s, hs_mem⟩]
        have hδ_val : δ_h y s = q_h y s - w₁ (slabMk y ⟨s, hs_mem⟩) := by
          simp only [δ_h, timeExtension_of_mem hτ₁.le w₁ y ⟨s, hs_mem⟩]
        rw [hd_eq, hdt_qh, hhess_δ, hb_δ, hδ_val]
        simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
        have htw1 : timeDerivL w₁ (slabMk y ⟨s, hs_mem⟩) =
            ∑ i : Fin n, ∑ j : Fin n,
              fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 0, 0, Matrix.single i j 1) *
                hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i j +
            ∑ i : Fin n,
              fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 0, EuclideanSpace.single i 1, 0) *
                gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i +
            fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 1, 0, 0) *
              w₁ (slabMk y ⟨s, hs_mem⟩) := by
          have h1 := sub_eq_zero.mp hw1_s
          simp_rw [hgrad_w1, hhess_w1] at h1
          exact h1
        rw [htw1]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      have hcoeff_bd : ∀ v : EuclideanSpace ℝ (Fin n) × BootJet4 n, ‖v‖ ≤ 1 →
          |fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) v -
            ∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext (seg y s θ) v| ≤
            M₂ * K_w₀ * h ^ (1 / 4 : ℝ) := fun v hv ↦ by
        have hint : IntervalIntegrable (fun θ ↦ fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) v -
            fderiv ℝ F_ext (seg y s θ) v) MeasureTheory.volume 0 1 :=
          (continuous_const.sub ((hseg_cont y s).clm_apply continuous_const)).intervalIntegrable
            0 1
        have hconst : fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) v =
            ∫ _ in (0 : ℝ)..1, fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) v := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
        have h_sub_int :
            (∫ _ in (0 : ℝ)..1, fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) v) -
              (∫ θ in (0 : ℝ)..1, fderiv ℝ F_ext (seg y s θ) v) =
            ∫ θ in (0 : ℝ)..1, (fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) v -
              fderiv ℝ F_ext (seg y s θ) v) :=
          (intervalIntegral.integral_sub intervalIntegrable_const
            (((hseg_cont y s).clm_apply continuous_const).intervalIntegrable 0 1)).symm
        rw [hconst, h_sub_int]
        have hint_n : IntervalIntegrable (fun θ ↦
            ‖fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) v - fderiv ℝ F_ext (seg y s θ) v‖)
            MeasureTheory.volume 0 1 := hint.norm
        refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm
          zero_le_one).trans ?_
        refine (intervalIntegral.integral_mono_on zero_le_one hint_n intervalIntegrable_const
          fun θ hθ ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, sub_zero, one_smul])
        have hdist : dist (bootJetOf w₀ y ⟨s, hs_mem⟩) (seg y s θ) ≤
            K_w₀ * h ^ (1 / 4 : ℝ) := by
          rw [dist_comm, dist_eq_norm, ← hJ_s]
          have hsub_seg : seg y s θ - J_ex y s = θ • (J_ex y (s + h) - J_ex y s) := by
            dsimp only [seg]; module
          rw [hsub_seg, norm_smul, Real.norm_of_nonneg hθ.1, hJ_s, hJ_sh, ← dist_eq_norm]
          calc θ * dist (bootJetOf w₀ y ⟨s + h, hsh_mem⟩) (bootJetOf w₀ y ⟨s, hs_mem⟩)
              ≤ 1 * (K_w₀ * |(s + h) - s| ^ (1 / 4 : ℝ)) :=
                mul_le_mul hθ.2 (hJ_time_hold y ⟨s + h, hsh_mem⟩ ⟨s, hs_mem⟩) dist_nonneg
                  zero_le_one
            _ = K_w₀ * h ^ (1 / 4 : ℝ) := by
                rw [one_mul, add_sub_cancel_left, abs_of_pos hh]
        rw [Real.norm_eq_abs]
        calc |fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) v -
              fderiv ℝ F_ext (seg y s θ) v|
            ≤ M₂ * ‖v‖ * dist (bootJetOf w₀ y ⟨s, hs_mem⟩) (seg y s θ) :=
              hF_lip v _ _
          _ ≤ M₂ * 1 * (K_w₀ * h ^ (1 / 4 : ℝ)) := by gcongr
          _ = M₂ * K_w₀ * h ^ (1 / 4 : ℝ) := by ring
      have hjet_bd := norm_jet4Of_le_of_parabolicC2 w₁ y ⟨s, hs_mem⟩
      have hw1_val_bd : |w₁ (slabMk y ⟨s, hs_mem⟩)| ≤ ((n : ℝ) + 2) * ‖w₁‖ := by
        have h := (le_max_left _ _ :
          ‖w₁ (slabMk y ⟨s, hs_mem⟩)‖ ≤ ‖jet4Of w₁ y ⟨s, hs_mem⟩‖).trans hjet_bd
        simpa [Real.norm_eq_abs] using h
      have hw1_gr_bd : ∀ i, |gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i| ≤
          ((n : ℝ) + 2) * ‖w₁‖ := fun i ↦ by
        have h1 : |gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i| ≤
            ‖gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y) i
        exact h1.trans <|
          ((le_max_left _ _).trans (le_max_right _ _) :
            ‖gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y‖ ≤ ‖jet4Of w₁ y ⟨s, hs_mem⟩‖).trans
            hjet_bd
      have hw1_hs_bd : ∀ i j, |hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i j| ≤
          ((n : ℝ) + 2) * ‖w₁‖ := fun i j ↦ by
        have h1 : |hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i j| ≤
            ‖hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y‖ := by
          simpa [Real.norm_eq_abs] using
            Matrix.norm_apply_le_norm (hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y)
        exact h1.trans <|
          ((le_max_right _ _).trans (le_max_right _ _) :
            ‖hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y‖ ≤
              ‖jet4Of w₁ y ⟨s, hs_mem⟩‖).trans hjet_bd
      have h_eij : ∀ i j : Fin n,
          ‖((0, 0, 0, Matrix.single i j (1 : ℝ)) :
            EuclideanSpace ℝ (Fin n) × BootJet4 n)‖ ≤ 1 := fun i j ↦ by
        simp only [Prod.norm_def, norm_zero, norm_nonneg, sup_of_le_right]
        rw [Matrix.norm_le_iff zero_le_one]
        intro i' j'
        simp only [Matrix.single_apply]
        split_ifs <;> norm_num
      have h_ei : ∀ i : Fin n,
          ‖((0, 0, EuclideanSpace.single i (1 : ℝ), 0) :
            EuclideanSpace ℝ (Fin n) × BootJet4 n)‖ ≤ 1 := fun i ↦ by
        simp [Prod.norm_def, PiLp.norm_single]
      have h_e0 : ‖((0, (1 : ℝ), 0, 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n)‖ ≤ 1 := by
        simp [Prod.norm_def]
      have ha_d : ∀ i j : Fin n,
          |fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 0, 0, Matrix.single i j 1) -
            a_h y s i j| ≤ M₂ * K_w₀ * h ^ (1 / 4 : ℝ) := fun i j ↦
        hcoeff_bd _ (h_eij i j)
      have hb_d : ∀ i : Fin n,
          |fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 0, EuclideanSpace.single i 1, 0) -
            b_h y s i| ≤ M₂ * K_w₀ * h ^ (1 / 4 : ℝ) := fun i ↦ by
        have hbi : b_h y s i = ∫ θ in (0 : ℝ)..1,
            fderiv ℝ F_ext (seg y s θ) (0, 0, EuclideanSpace.single i 1, 0) := by
          simp [b_h, Pi.single_apply]
        rw [hbi]; exact hcoeff_bd _ (h_ei i)
      have hc_d : |fderiv ℝ F_ext (bootJetOf w₀ y ⟨s, hs_mem⟩) (0, 1, 0, 0) - c_h y s| ≤
          M₂ * K_w₀ * h ^ (1 / 4 : ℝ) := hcoeff_bd _ h_e0
      rw [hres_eq, abs_neg]
      calc |(_ + _) + _|
          ≤ (∑ i : Fin n, ∑ j : Fin n, |(fderiv ℝ F_ext _ _ - a_h y s i j) *
              hessianMatrix (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i j|) +
            (∑ i : Fin n, |(fderiv ℝ F_ext _ _ - b_h y s i) *
              gradient (fun z ↦ w₁ (slabMk z ⟨s, hs_mem⟩)) y i|) +
            |(fderiv ℝ F_ext _ _ - c_h y s) * w₁ (slabMk y ⟨s, hs_mem⟩)| := by
            refine (abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                  Finset.abs_sum_le_sum_abs _ _))
                (Finset.abs_sum_le_sum_abs _ _))) le_rfl)
        _ ≤ (∑ _i : Fin n, ∑ _j : Fin n,
              (M₂ * K_w₀ * h ^ (1 / 4 : ℝ)) * (((n : ℝ) + 2) * ‖w₁‖)) +
            (∑ _i : Fin n,
              (M₂ * K_w₀ * h ^ (1 / 4 : ℝ)) * (((n : ℝ) + 2) * ‖w₁‖)) +
            (M₂ * K_w₀ * h ^ (1 / 4 : ℝ)) * (((n : ℝ) + 2) * ‖w₁‖) := by
            gcongr with i _ j _ i _
            · rw [abs_mul]; exact mul_le_mul (ha_d i j) (hw1_hs_bd i j) (abs_nonneg _)
                (by positivity)
            · rw [abs_mul]; exact mul_le_mul (hb_d i) (hw1_gr_bd i) (abs_nonneg _)
                (by positivity)
            · rw [abs_mul]; exact mul_le_mul hc_d hw1_val_bd (abs_nonneg _) (by positivity)
        _ = M_rhs := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              M_rhs]
            ring
  have hbd := parabolic_dirichlet_abs_bound hQ.isOpen hQ.isBounded
    ha_pos hc_le (by positivity) hMrhs_nn hδ_cont hδ_c2 hδ_dt hδ_init hδ_lat hδ_rhs
    x hx t₀ ht₀_mem
  have hbd' : |δ_h x t₀| ≤ Real.exp (M₁ * τ') * (‖timeDerivL w₀‖ * h ^ (1 / 4 : ℝ) +
      τ' * M_rhs) := by
    refine hbd.trans ?_
    rw [max_eq_left hM₁, sub_zero]
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀_mem.2 hM₁))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht₀_mem.2 hMrhs_nn))
      (add_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hh.le _))
        (mul_nonneg ht₀_mem.1 hMrhs_nn))
      (Real.exp_pos _).le
  simpa only [δ_h, q_h, timeExtension_of_mem hτ₁.le w₁ x
    ⟨t₀, ht₀_mem.1, ht₀_mem.2.trans hτ'_lt.le⟩] using hbd'

/-- Base (`m = 0`) time-quotient uniqueness: identifies `w₁ = timeDerivL w₀` on
`closure Q × [0, τ₁]`. -/
theorem timeDerivL_eq_of_nonlinear_step
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsSmoothBoundedDomain Q)
    {V_jet : Set (EuclideanSpace ℝ (Fin n) × BootJet4 n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {F_ext : EuclideanSpace ℝ (Fin n) × BootJet4 n → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    (hF_eq : ∀ q ∈ V_jet, F_ext q = F q.1 q.2.1 q.2.2.1 q.2.2.2)
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_c2 : ∀ x ∈ closure Q, ContDiffAt ℝ 2 u₀ x)
    {τ₁ lam₁ Lam₁ : ℝ} (hτ₁ : 0 < τ₁) (hlam₁ : 0 < lam₁)
    (w₀ w₁ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ₁)
    (hw₀_init : ∀ x ∈ closure Q, w₀ (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) = u₀ x)
    (hw₀_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w₀ (slabMk x t) = g x)
    (hw₀_mem : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, bootJetOf w₀ x t ∈ V_jet)
    (hw₀_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL w₀ (slabMk x t) = F_ext (bootJetOf w₀ x t))
    (hw₀_par : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (x, w₀ (slabMk x t),
        gradient (fun y ↦ w₀ (slabMk y t)) x, R))
        (hessianMatrix (fun y ↦ w₀ (slabMk y t)) x)))
    (hw₁_init : ∀ x ∈ closure Q,
      w₁ (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) = uCoeff F u₀ 1 x)
    (hw₁_bc : ∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) τ₁, w₁ (slabMk x t) = 0)
    (hw₁_pde : ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁,
      timeDerivL w₁ (slabMk x t) -
        (∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 0, 0, Matrix.single i j 1) *
              spatialSecondFDerivL w₁ (slabMk x t)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i : Fin n,
            fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 0, EuclideanSpace.single i 1, 0) *
              spatialFDerivL w₁ (slabMk x t) (EuclideanSpace.single i 1) +
          fderiv ℝ F_ext (bootJetOf w₀ x t) (0, 1, 0, 0) * w₁ (slabMk x t)) = 0) :
    ∀ x ∈ closure Q, ∀ t : Icc (0 : ℝ) τ₁, w₁ (slabMk x t) = timeDerivL w₀ (slabMk x t) := by
  obtain ⟨_, M₁, M₂, _, hM₁, hM₂, _, hF_bd1, hF_bd2⟩ := exists_fderiv_global_bounds' hF_cd hF_cs
  let δ_par : ℝ := lam₁ / (2 * ((n : ℝ) ^ 2 * M₂ + 1))
  have hδ_par : 0 < δ_par := by positivity
  have hpar_thick : ∀ x ∈ closure Q, ∀ s : Icc (0 : ℝ) τ₁,
      ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n,
      dist q (bootJetOf w₀ x s) ≤ δ_par → ∀ ξ : EuclideanSpace ℝ (Fin n),
        0 ≤ (matrixPartialDeriv
          (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ :=
    fun x hx s q hq ξ ↦ by
      let q₀ := bootJetOf w₀ x s
      have hq₀_par : lam₁ * ‖ξ‖ ^ 2 ≤ (matrixPartialDeriv
          (fun R ↦ F_ext (q₀.1, q₀.2.1, q₀.2.2.1, R)) q₀.2.2.2).toQuadraticForm' ξ := by
        rw [toQuadraticForm'_eq_doubleSum]
        exact ((isUniformlyParabolicMatrix_iff).mp (hw₀_par x hx s)).2.2.2 ξ |>.1
      have hdiff_sum : |(matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R))
            q.2.2.2).toQuadraticForm' ξ -
          (matrixPartialDeriv (fun R ↦ F_ext (q₀.1, q₀.2.1, q₀.2.2.1, R))
            q₀.2.2.2).toQuadraticForm' ξ| ≤ (n : ℝ) ^ 2 * M₂ * δ_par * ‖ξ‖ ^ 2 := by
        rw [toQuadraticForm'_eq_doubleSum, toQuadraticForm'_eq_doubleSum, ← Finset.sum_sub_distrib]
        calc |∑ i : Fin n, (∑ j : Fin n, _ - ∑ j : Fin n, _)|
            ≤ ∑ i : Fin n, |∑ j : Fin n, _ - ∑ j : Fin n, _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                |(matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 i j -
                  matrixPartialDeriv (fun R ↦ F_ext (q₀.1, q₀.2.1, q₀.2.2.1, R)) q₀.2.2.2 i j) *
                  ξ i * ξ j| := Finset.sum_le_sum fun i _ ↦ by
                rw [← Finset.sum_sub_distrib]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                exact le_of_eq (congrArg abs (by ring))
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, (M₂ * δ_par) * ‖ξ‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_mul]
                have hd : |matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2 i j -
                    matrixPartialDeriv (fun R ↦ F_ext (q₀.1, q₀.2.1, q₀.2.2.1, R)) q₀.2.2.2 i j| ≤
                    M₂ * δ_par := by
                  rw [matrixPartialDeriv_fderiv_eq' hF_cd, matrixPartialDeriv_fderiv_eq' hF_cd]
                  have he_n :
                      ‖((0, 0, 0, Matrix.single i j (1 : ℝ)) :
                        EuclideanSpace ℝ (Fin n) × BootJet4 n)‖ ≤ 1 := by
                    simp only [Prod.norm_def, norm_zero, norm_nonneg, sup_of_le_right]
                    rw [Matrix.norm_le_iff zero_le_one]
                    intro i' j'
                    simp only [Matrix.single_apply]
                    split_ifs <;> norm_num
                  calc |fderiv ℝ F_ext q (0, 0, 0, Matrix.single i j 1) -
                        fderiv ℝ F_ext q₀ (0, 0, 0, Matrix.single i j 1)|
                      ≤ M₂ * ‖((0, 0, 0, Matrix.single i j (1 : ℝ)) :
                          EuclideanSpace ℝ (Fin n) × BootJet4 n)‖ *
                          dist q q₀ :=
                        fderiv_lipschitz_of_bounds' hF_cd hF_bd2 _ q q₀
                    _ ≤ M₂ * 1 * δ_par := by gcongr
                    _ = M₂ * δ_par := by rw [mul_one]
                have hxi : |ξ i| ≤ ‖ξ‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
                have hxj : |ξ j| ≤ ‖ξ‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
                calc |matrixPartialDeriv _ _ i j - matrixPartialDeriv _ _ i j| * |ξ i| * |ξ j|
                    ≤ (M₂ * δ_par) * ‖ξ‖ * ‖ξ‖ := by gcongr
                  _ = (M₂ * δ_par) * ‖ξ‖ ^ 2 := by ring
          _ = (n : ℝ) ^ 2 * M₂ * δ_par * ‖ξ‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hhalf : (n : ℝ) ^ 2 * M₂ * δ_par ≤ lam₁ / 2 := by
        dsimp only [δ_par]
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [hlam₁]
      have h1 := (abs_sub_le_iff.mp hdiff_sum).2
      nlinarith [sq_nonneg ‖ξ‖]
  let K_w₀ : ℝ := ((n : ℝ) + 6) * ‖w₀‖
  have hKw₀_nn : 0 ≤ K_w₀ := by positivity
  have hJ_time_hold : ∀ y, ∀ s₁ s₂ : Icc (0 : ℝ) τ₁,
      dist (bootJetOf w₀ y s₁) (bootJetOf w₀ y s₂) ≤ K_w₀ * |s₁.val - s₂.val| ^ (1 / 4 : ℝ) := by
    intro y s₁ s₂
    rw [dist_eq_norm, bootJetOf_apply, bootJetOf_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    have h1 := holder_jet4Of_le_of_parabolicC2 w₀ y y s₁ s₂
    have hpd :
        parabolicDist (y, s₁.val) (y, s₂.val) ^ (1 / 2 : ℝ) = |s₁.val - s₂.val| ^ (1 / 4 : ℝ) := by
      simp only [parabolicDist_def, sub_self, norm_zero, zero_add, Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul (abs_nonneg _)]
      norm_num
    rwa [hpd] at h1
  -- Time-0 initial compatibility for `w₀`
  have hw₀_t0_eq : ∀ x ∈ closure Q,
      timeDerivL w₀ (slabMk x ⟨0, left_mem_Icc.mpr hτ₁.le⟩) = uCoeff F u₀ 1 x := fun x hx ↦ by
    let t0 : Icc (0 : ℝ) τ₁ := ⟨0, left_mem_Icc.mpr hτ₁.le⟩
    have hgrad_hess := eqOn_grad_hess_of_eqOn_closure hQ.isOpen
      (fun y _ ↦ (w₀.contDiff_spatialSlice t0).contDiffAt.of_le (by simp))
      (fun y hy ↦ hu₀_c2 y hy)
      (fun y hy ↦ hw₀_init y hy)
    have hJ0 : bootJetOf w₀ x t0 = (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) := by
      rw [bootJetOf_apply, jet4Of_apply, hw₀_init x hx, hgrad_hess.1 x hx, hgrad_hess.2 x hx]
    rw [hw₀_pde x hx t0, hF_eq _ (hw₀_mem x hx t0), hJ0, uCoeff_succ]
    simp only [List.replicate_zero, qbPDeriv_nil, nlOp_apply, nlCompatPoly_zero]
  -- Prove pointwise equality for `t₀ ∈ Ico 0 τ₁`, then extend to `t = τ₁` by continuity.
  have hIco : ∀ x ∈ closure Q, ∀ t₀ (ht₀ : t₀ ∈ Ico (0 : ℝ) τ₁),
      w₁ (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩) =
        timeDerivL w₀ (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩) := by
    intro x hx t₀ ht₀
    let τ' : ℝ := max ((t₀ + τ₁) / 2) (τ₁ / 2)
    have hτ'_pos : 0 < τ' := lt_of_lt_of_le (half_pos hτ₁) (le_max_right _ _)
    have hτ'_lt : τ' < τ₁ := max_lt (by linarith [ht₀.2]) (by linarith)
    have ht₀_mem : t₀ ∈ Icc 0 τ' := ⟨ht₀.1, le_trans (by linarith [ht₀.2]) (le_max_left _ _)⟩
    let h_cap : ℝ := min ((τ₁ - τ') / 2) ((δ_par / (K_w₀ + 1)) ^ 4)
    have hh_cap : 0 < h_cap := lt_min (by linarith) (by positivity)
    have hstep_bd : ∀ {h : ℝ}, 0 < h → h ≤ h_cap →
        |h⁻¹ * (timeExtension hτ₁.le w₀ x (t₀ + h) - timeExtension hτ₁.le w₀ x t₀) -
          w₁ (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩)| ≤
          Real.exp (M₁ * τ') *
            (‖timeDerivL w₀‖ * h ^ (1 / 4 : ℝ) +
              τ' * (((n : ℝ) ^ 2 + n + 1) * (M₂ * K_w₀) * (((n : ℝ) + 2) * ‖w₁‖) *
                h ^ (1 / 4 : ℝ))) := fun {h} hh hh_le ↦ by
      have hh_τ : τ' + h ≤ τ₁ := by
        have := hh_le.trans (min_le_left _ _); linarith
      have hKh : K_w₀ * h ^ (1 / 4 : ℝ) ≤ δ_par := by
        have h1 : h ≤ (δ_par / (K_w₀ + 1)) ^ 4 := hh_le.trans (min_le_right _ _)
        have h2 : h ^ (1 / 4 : ℝ) ≤ δ_par / (K_w₀ + 1) := by
          calc h ^ (1 / 4 : ℝ) ≤ ((δ_par / (K_w₀ + 1)) ^ 4) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow hh.le h1 (by norm_num)
            _ = δ_par / (K_w₀ + 1) := by
                rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
                norm_num
        calc K_w₀ * h ^ (1 / 4 : ℝ) ≤ (K_w₀ + 1) * (δ_par / (K_w₀ + 1)) := by gcongr; linarith
          _ = δ_par := by field_simp
      have hF_bd1' : ∀ q : EuclideanSpace ℝ (Fin n) × BootJet4 n,
          |fderiv ℝ F_ext q (0, 1, 0, 0)| ≤ M₁ := fun q ↦ by
        have h10 : ‖((0, (1 : ℝ), 0, 0) : EuclideanSpace ℝ (Fin n) × BootJet4 n)‖ ≤ 1 := by
          simp [Prod.norm_def]
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ F_ext q).le_opNorm _).trans
          ((mul_le_mul (hF_bd1 q) h10 (norm_nonneg _) hM₁).trans_eq (mul_one _))
      exact timeQuotient_hstep_bd hQ hF_cd hτ₁ w₀ w₁ hw₀_bc hw₀_pde
        (fun y hy ↦ by rw [hw₁_init y hy, hw₀_t0_eq y hy]) hw₁_bc hw₁_pde
        hM₁ hM₂ hF_bd1' (fderiv_lipschitz_of_bounds' hF_cd hF_bd2) hpar_thick hKw₀_nn hJ_time_hold
        hx hτ'_pos hτ'_lt ht₀_mem hh hh_τ hKh
    let h_seq : ℕ → ℝ := fun k ↦ h_cap / (k + 1)
    have hh_pos : ∀ k, 0 < h_seq k := fun k ↦ div_pos hh_cap (Nat.cast_add_one_pos k)
    have hh_le : ∀ k, h_seq k ≤ h_cap := fun k ↦
      div_le_self hh_cap.le (by exact_mod_cast Nat.succ_pos k)
    have htend_h0 : Tendsto h_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_h : Tendsto h_seq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend_h0, Eventually.of_forall hh_pos⟩
    have hpow0 : Tendsto (fun k : ℕ ↦ h_seq k ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have h0r : (0 : ℝ) ^ (1 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      rw [← h0r]
      exact (Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp htend_h0
    have htend_rhs : Tendsto (fun k : ℕ ↦ Real.exp (M₁ * τ') *
        (‖timeDerivL w₀‖ * h_seq k ^ (1 / 4 : ℝ) +
          τ' * (((n : ℝ) ^ 2 + n + 1) * (M₂ * K_w₀) * (((n : ℝ) + 2) * ‖w₁‖) *
            h_seq k ^ (1 / 4 : ℝ)))) atTop (𝓝 0) := by
      let C_rhs : ℝ := Real.exp (M₁ * τ') * (‖timeDerivL w₀‖ +
        τ' * (((n : ℝ) ^ 2 + n + 1) * (M₂ * K_w₀) * (((n : ℝ) + 2) * ‖w₁‖)))
      have heq : (fun k : ℕ ↦ Real.exp (M₁ * τ') *
          (‖timeDerivL w₀‖ * h_seq k ^ (1 / 4 : ℝ) +
            τ' * (((n : ℝ) ^ 2 + n + 1) * (M₂ * K_w₀) * (((n : ℝ) + 2) * ‖w₁‖) *
              h_seq k ^ (1 / 4 : ℝ)))) = fun k ↦ C_rhs * h_seq k ^ (1 / 4 : ℝ) :=
        funext fun k ↦ by dsimp only [C_rhs]; ring
      rw [heq, ← mul_zero C_rhs]
      exact tendsto_const_nhds.mul hpow0
    have htend_dq : Tendsto (fun k : ℕ ↦
        (h_seq k)⁻¹ * (timeExtension hτ₁.le w₀ x (t₀ + h_seq k) - timeExtension hτ₁.le w₀ x t₀))
        atTop (𝓝 (timeDerivL w₀ (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩))) := by
      have htend_shift : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] (0 : ℝ))
          (𝓝[Icc 0 τ₁ \ {t₀}] t₀) := by
        have h_add : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] (0 : ℝ)) (𝓝 t₀) := by
          simpa using (tendsto_const_nhds (x := t₀)).add
            ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
        refine tendsto_nhdsWithin_iff.mpr ⟨h_add, ?_⟩
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht₀.2))] with h hh1 hh2
        simp only [Set.mem_Ioi, Set.mem_Iio] at hh1 hh2
        exact ⟨⟨by linarith [ht₀.1, hh1], by linarith⟩, ne_of_gt (by linarith)⟩
      have hd := (hasDerivWithinAt_iff_tendsto_slope.mp
        (w₀.hasTimeDerivWithinAt x ⟨t₀, Ico_subset_Icc_self ht₀⟩)).comp htend_shift
      have hd' : Tendsto (fun k : ℕ ↦
          (h_seq k)⁻¹ • (timeExtension hτ₁.le w₀ x (t₀ + h_seq k) -
            timeExtension hτ₁.le w₀ x t₀))
          atTop (𝓝 (timeDerivL w₀ (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩))) := by
        convert hd.comp htend_h using 1
        ext k
        simp [Function.comp_def, slope_def_module, add_sub_cancel_left]
      simpa only [smul_eq_mul] using hd'
    have htend_diff : Tendsto (fun k : ℕ ↦
        (h_seq k)⁻¹ * (timeExtension hτ₁.le w₀ x (t₀ + h_seq k) - timeExtension hτ₁.le w₀ x t₀) -
          w₁ (slabMk x ⟨t₀, Ico_subset_Icc_self ht₀⟩)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [Real.norm_eq_abs]
      exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ hstep_bd (hh_pos k) (hh_le k)) htend_rhs
    have hlim := tendsto_nhds_unique (htend_dq.sub tendsto_const_nhds) htend_diff
    exact (sub_eq_zero.mp hlim).symm
  intro x hx t
  rcases lt_or_eq_of_le t.property.2 with hlt | heq
  · exact hIco x hx t.val ⟨t.property.1, hlt⟩
  · have hcl : t.val ∈ closure (Ico (0 : ℝ) τ₁) := by
      rw [closure_Ico hτ₁.ne]; exact ⟨t.property.1, t.property.2⟩
    have hc1 : ContinuousWithinAt (fun s : ℝ ↦ w₁ (slabMk x (projIcc 0 τ₁ hτ₁.le s)))
        (Ico 0 τ₁) t.val := by
      simpa only [Function.comp_def, id_eq, timeExtension_def] using
        ((continuous_timeExtension hτ₁.le (valueL w₁).continuous).comp
          (continuous_id.prodMk continuous_const)).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun s : ℝ ↦ timeDerivL w₀ (slabMk x (projIcc 0 τ₁ hτ₁.le s)))
        (Ico 0 τ₁) t.val := by
      simpa only [Function.comp_def, id_eq, timeExtension_def] using
        ((continuous_timeExtension hτ₁.le (timeDerivL w₀).continuous).comp
          (continuous_id.prodMk continuous_const)).continuousWithinAt
    have heq_on : EqOn
        (fun s : ℝ ↦ w₁ (slabMk x (projIcc 0 τ₁ hτ₁.le s)))
        (fun s : ℝ ↦ timeDerivL w₀ (slabMk x (projIcc 0 τ₁ hτ₁.le s)))
        (Ico 0 τ₁) := fun s hs ↦ by
      dsimp only
      have hpr : projIcc 0 τ₁ hτ₁.le s = ⟨s, Ico_subset_Icc_self hs⟩ :=
        projIcc_of_mem hτ₁.le (Ico_subset_Icc_self hs)
      rw [hpr]; exact hIco x hx s hs
    have hne : (𝓝[Ico 0 τ₁] t.val).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hres := tendsto_nhds_unique hc1 (hc2.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦
      (heq_on hs).symm))
    have hpr_t : projIcc 0 τ₁ hτ₁.le t.val = t := projIcc_of_mem hτ₁.le t.property
    simpa only [hpr_t] using hres


end TimeQuotientUniqueness

end TauCeti.PDE

end
