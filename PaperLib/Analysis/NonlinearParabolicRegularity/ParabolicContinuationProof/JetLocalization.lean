module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation.Basic
public import TauCeti.Analysis.PDE.Parabolic.Holder.Translation
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Jet Localization, Hadamard Difference Quotients, and Spatial `ParabolicC2` Operations

Provides the reusable analytic primitives for the interior and boundary spatial regularity
bootstrap of `C^{2, 1/2}` parabolic solutions:

1. **Smooth compactly supported jet extension and thickening**
   (`exists_global_smooth_jet_extension`, `exists_parabolic_thickening`): extends `F` from a
   neighborhood of compact `K_tube ⊆ Ω_jet` to a global `C^∞` compactly supported function `F̃` on
   `BootJetSpace n`, and produces a uniform parabolicity thickening radius `δ_par > 0`.
2. **Hadamard segment integral and `HolderSpace` bounds** (`holderSpace_intervalIntegral_slab`,
   `hadamard_diffQuot_holderSpace`): bounds `HolderSpace α` norms of interval integrals and
   Hadamard difference quotients `Δ_h (H ∘ Y)` uniformly in `h`.
3. **`ParabolicC2HolderSpace` spatial operations** (`diffQuotSpatial`,
   `norm_diffQuotSpatial_sub_le`, `norm_diffQuotSpatial_holder_bounds`,
   `constTimeSmoothParabolicC2`): uniform `HolderSpace` bounds on spatial difference quotients
   (built over `TauCeti.ParabolicC2HolderSpace.translateLIE`), and time-independent `C³` compactly
   supported `ParabolicC2` lifts.

## Main declarations

* `TauCeti.PDE.BootJetSpace`
* `TauCeti.PDE.exists_global_smooth_jet_extension`, `TauCeti.PDE.exists_parabolic_thickening`
* `TauCeti.PDE.holderSpace_intervalIntegral_slab`, `TauCeti.PDE.hadamard_diffQuot_holderSpace`
* `TauCeti.PDE.diffQuotSpatial`
* `TauCeti.PDE.norm_diffQuotSpatial_sub_le`, `TauCeti.PDE.norm_diffQuotSpatial_holder_bounds`
* `TauCeti.PDE.constTimeSmoothParabolicC2`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

/-! ### Section 1: Global smooth jet cutoff extension and parabolicity thickening -/

section JetCutoff

/-- Ambient 2-jet space `ℝⁿ × ℝ × ℝⁿ × ℝ^{n×n}`. -/
abbrev BootJetSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ

private lemma contDiffAt_smoothTransition_real (x : ℝ) :
    ContDiffAt ℝ ∞ Real.smoothTransition x :=
  Real.smoothTransition.contDiff.contDiffAt

/-- Given an open set `Ω_jet ⊆ BootJetSpace n`, a compact `K_tube ⊆ Ω_jet`, and a `C^∞` map `F`
on `Ω_jet`, constructs a global `C^∞` compactly supported function `F̃ : BootJetSpace n → ℝ` and
`δ_jet > 0` such that `thickening δ_jet K_tube ⊆ Ω_jet` and `F̃` agrees with `F` on
`thickening δ_jet K_tube`. -/
theorem exists_global_smooth_jet_extension {n : ℕ}
    {Ω_jet : Set (BootJetSpace n)} {K_tube : Set (BootJetSpace n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΩ : IsOpen Ω_jet) (hK_comp : IsCompact K_tube) (hK_sub : K_tube ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : BootJetSpace n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet) :
    ∃ (F_ext : BootJetSpace n → ℝ) (δ_jet : ℝ),
      0 < δ_jet ∧
      ContDiff ℝ ∞ F_ext ∧
      HasCompactSupport F_ext ∧
      Metric.thickening δ_jet K_tube ⊆ Ω_jet ∧
      ∀ q ∈ Metric.thickening δ_jet K_tube, F_ext q = F q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  classical
  let F_unc : BootJetSpace n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2
  let U_of : BootJetSpace n → Set (BootJetSpace n) := fun q ↦
    if hq : q ∈ K_tube then
      let f := (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
        (hΩ.mem_nhds (hK_sub hq))).choose
      {q' | 1 / 2 < f q'}
    else ∅
  have hU_open : ∀ q, IsOpen (U_of q) := fun q ↦ by
    dsimp only [U_of]
    split_ifs with hq
    · exact isOpen_lt continuous_const
        (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
          (hΩ.mem_nhds (hK_sub hq))).choose_spec.2.2.1.continuous
    · exact isOpen_empty
  have hK_cov : K_tube ⊆ ⋃ q ∈ K_tube, U_of q := fun q hq ↦ by
    refine mem_biUnion hq ?_
    dsimp only [U_of]
    simp only [hq, ↓reduceDIte]
    have hfq :=
      (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
        (hΩ.mem_nhds (hK_sub hq))).choose_spec.2.2.2.2
    change 1 / 2 < _
    linarith
  obtain ⟨s_set, hs_sub, hs_fin, hs_cov⟩ :=
    hK_comp.elim_finite_subcover_image (fun q _ ↦ hU_open q) hK_cov
  let s : Finset (BootJetSpace n) := hs_fin.toFinset
  have hs_mem_sub : ∀ j ∈ s, j ∈ K_tube := fun j hj ↦ hs_sub (hs_fin.mem_toFinset.mp hj)
  let f_j : s → BootJetSpace n → ℝ := fun j ↦
    (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (hΩ.mem_nhds (hK_sub (hs_mem_sub j.val j.property)))).choose
  have hf_ts : ∀ j : s, tsupport (f_j j) ⊆ Ω_jet := fun j ↦
    (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (hΩ.mem_nhds (hK_sub (hs_mem_sub j.val j.property)))).choose_spec.1
  have hf_cs : ∀ j : s, HasCompactSupport (f_j j) := fun j ↦
    (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (hΩ.mem_nhds (hK_sub (hs_mem_sub j.val j.property)))).choose_spec.2.1
  have hf_cd : ∀ j : s, ContDiff ℝ ∞ (f_j j) := fun j ↦
    (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (hΩ.mem_nhds (hK_sub (hs_mem_sub j.val j.property)))).choose_spec.2.2.1
  have hf_nn : ∀ j : s, ∀ q, 0 ≤ f_j j q := fun j q ↦
    ((exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (hΩ.mem_nhds (hK_sub (hs_mem_sub j.val j.property)))).choose_spec.2.2.2.1 ⟨q, rfl⟩).1
  let S : BootJetSpace n → ℝ := fun q ↦ ∑ j : s, f_j j q
  have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun j _ ↦ hf_cd j
  have hS_gt : ∀ q ∈ K_tube, 1 / 2 < S q := fun q hq ↦ by
    obtain ⟨j₀, hj₀s, hj₀mem⟩ := mem_iUnion₂.mp (hs_cov hq)
    have hj₀_fin : j₀ ∈ s := hs_fin.mem_toFinset.mpr hj₀s
    have hq_mem : 1 / 2 < f_j ⟨j₀, hj₀_fin⟩ q := by
      dsimp only [U_of] at hj₀mem
      simpa only [hs_sub hj₀s, ↓reduceDIte, mem_ofPred_eq] using hj₀mem
    have hle : f_j ⟨j₀, hj₀_fin⟩ q ≤ S q :=
      Finset.single_le_sum (fun j _ ↦ hf_nn j q) (Finset.mem_univ (⟨j₀, hj₀_fin⟩ : s))
    linarith
  let η : BootJetSpace n → ℝ := fun q ↦ Real.smoothTransition (2 * S q)
  have hη_cd : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hS_cd)
  have hη_supp_sub : tsupport η ⊆ Ω_jet := by
    let K_supp : Set (BootJetSpace n) := ⋃ j : s, tsupport (f_j j)
    have hK_supp_closed : IsClosed K_supp := isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _
    have hK_supp_sub : K_supp ⊆ Ω_jet := iUnion_subset hf_ts
    have hsupp : support η ⊆ K_supp := fun q hq ↦ by
      by_contra hnot
      have h0 : ∀ j : s, f_j j q = 0 := fun j ↦
        image_eq_zero_of_notMem_tsupport fun hj ↦ hnot (mem_iUnion.mpr ⟨j, hj⟩)
      have hS0 : S q = 0 := Finset.sum_eq_zero fun j _ ↦ h0 j
      have hη0 : η q = 0 := by simp [η, hS0, Real.smoothTransition.zero_of_nonpos]
      exact hq hη0
    exact (closure_minimal hsupp hK_supp_closed).trans hK_supp_sub
  have hη_cs : HasCompactSupport η := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun j ↦ (hf_cs j).isCompact) fun q hq ↦ ?_
    by_contra hnot
    have h0 : ∀ j : s, f_j j q = 0 := fun j ↦
      image_eq_zero_of_notMem_tsupport fun hj ↦ hnot (mem_iUnion.mpr ⟨j, hj⟩)
    have hS0 : S q = 0 := Finset.sum_eq_zero fun j _ ↦ h0 j
    exact hq (by simp [η, hS0, Real.smoothTransition.zero_of_nonpos])
  let V_one : Set (BootJetSpace n) := {q | 1 / 2 < S q} ∩ Ω_jet
  have hV_open : IsOpen V_one := (isOpen_lt continuous_const hS_cd.continuous).inter hΩ
  have hK_V : K_tube ⊆ V_one := fun q hq ↦ ⟨hS_gt q hq, hK_sub hq⟩
  obtain ⟨δ_jet, hδ_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hV_open hK_V
  let F_ext : BootJetSpace n → ℝ := fun q ↦ if q ∈ Ω_jet then η q * F_unc q else 0
  have hF_ext_cd : ContDiff ℝ ∞ F_ext := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ tsupport η
    · have hqΩ : q ∈ Ω_jet := hη_supp_sub hq
      have hev : F_ext =ᶠ[𝓝 q] fun p ↦ η p * F_unc p :=
        Filter.eventually_of_mem (hΩ.mem_nhds hqΩ) fun p hp ↦ by simp [F_ext, hp]
      exact (hη_cd.contDiffAt.mul (hF_sm.contDiffAt (hΩ.mem_nhds hqΩ))).congr_of_eventuallyEq hev
    · have hopen : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
      have hev : F_ext =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hq) fun p hp ↦ by
          have hη0 : η p = 0 := image_eq_zero_of_notMem_tsupport hp
          dsimp only [F_ext]; split_ifs <;> simp [hη0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hF_ext_cs : HasCompactSupport F_ext := by
    refine HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun q hq ↦ ?_
    rw [mem_support] at hq
    dsimp only [F_ext] at hq
    split_ifs at hq with hΩq
    · exact subset_tsupport η (left_ne_zero_of_mul hq)
    · exact absurd rfl hq
  refine ⟨F_ext, δ_jet, hδ_pos, hF_ext_cd, hF_ext_cs, hthick.trans inter_subset_right,
    fun q hq ↦ ?_⟩
  have hqV := hthick hq
  have hS_ge : (1 : ℝ) / 2 < S q := hqV.1
  have hη1 : η q = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [F_ext, F_unc, hqV.2, hη1]

/-- Uniform parabolicity of `matrixPartialDeriv` of `F_ext` on a `δ_par`-thickening of `K_tube`,
given uniform parabolicity `(lam₁, Lam₁)` on `K_tube`. -/
theorem exists_parabolic_thickening {n : ℕ}
    {K_tube : Set (BootJetSpace n)} {F_ext : BootJetSpace n → ℝ}
    {lam₁ Lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    (hK_comp : IsCompact K_tube) (hF_cd : ContDiff ℝ ∞ F_ext)
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2)) :
    ∃ δ_par > 0, ∀ q₀ ∈ K_tube, ∀ q : BootJetSpace n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2 := by
  let A_of : BootJetSpace n → Matrix (Fin n) (Fin n) ℝ := fun q ↦
    matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2
  have hA_eq : ∀ q : BootJetSpace n, ∀ i j : Fin n,
      A_of q i j = fderiv ℝ F_ext q (0, 0, 0, Matrix.single i j 1) := fun q i j ↦ by
    dsimp only [A_of]
    rw [matrixPartialDeriv_apply]
    let e_ij : BootJetSpace n := (0, 0, 0, Matrix.single i j (1 : ℝ))
    let ι : ℝ →L[ℝ] BootJetSpace n := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e_ij
    let hγ := (ι.hasFDerivAt (x := (0 : ℝ))).const_add q
    let hfd := (hF_cd.differentiable (by simp) q).hasFDerivAt
    have hcomp : deriv (fun s : ℝ ↦ F_ext (q + ι s)) 0 = fderiv ℝ F_ext q e_ij := by
      have h0 : q + ι 0 = q := by simp [ι]
      have hfd0 : HasFDerivAt F_ext (fderiv ℝ F_ext q) (q + ι 0) := by rwa [h0]
      have hd := (hfd0.comp (0 : ℝ) hγ).hasDerivAt.deriv
      change deriv (F_ext ∘ fun s : ℝ ↦ q + ι s) 0 = (fderiv ℝ F_ext q ∘SL ι) 1 at hd
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ι,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using hd
    have heq_fn :
        (fun s : ℝ ↦
          F_ext (q.1, q.2.1, q.2.2.1, q.2.2.2 + s • Matrix.single i j (1 : ℝ))) =
        fun s : ℝ ↦ F_ext (q + ι s) := by
      ext s; congr 1
      apply Prod.ext; · simp [ι, e_ij]
      apply Prod.ext; · simp [ι, e_ij]
      apply Prod.ext; · simp [ι, e_ij]
      simp [ι, e_ij]
    rw [heq_fn, hcomp]
  have hA_cont : Continuous A_of := by
    change Continuous (fun q i j ↦ A_of q i j)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    have heq : (fun q ↦ A_of q i j) = fun q ↦ fderiv ℝ F_ext q (0, 0, 0, Matrix.single i j 1) :=
      funext fun q ↦ hA_eq q i j
    rw [heq]
    have hcont_fd : Continuous (fderiv ℝ F_ext) := hF_cd.continuous_fderiv (by simp)
    exact Continuous.clm_apply hcont_fd continuous_const
  have hmin_pos : 0 < min (lam₁ / 2) Lam₁ := lt_min (half_pos hlam₁) (hlam₁.trans_le hLam₁)
  let ε_A : ℝ := min (lam₁ / 2) Lam₁ / (2 * ((n : ℝ) ^ 2 + 1))
  have hεA_pos : 0 < ε_A := div_pos hmin_pos (by positivity)
  have hA_diff_pt : ∀ q₀ : BootJetSpace n, ∃ δ > 0, ∀ q : BootJetSpace n,
      dist q q₀ < δ → dist (A_of q) (A_of q₀) < ε_A := fun q₀ ↦
    Metric.continuousAt_iff.mp hA_cont.continuousAt ε_A hεA_pos
  choose δ_pt hδ_pt_pos hδ_pt using hA_diff_pt
  obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover
    (fun q₀ : K_tube ↦ ball q₀.val (δ_pt q₀.val / 2))
    (fun _ ↦ isOpen_ball)
    fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (half_pos (hδ_pt_pos q))⟩
  by_cases hs_ne : s.Nonempty
  · let δ_min : ℝ := s.inf' hs_ne (fun q₀ ↦ δ_pt q₀.val / 2)
    have hδ_pos : 0 < δ_min := (Finset.lt_inf'_iff hs_ne).mpr fun q₀ _ ↦ half_pos (hδ_pt_pos q₀.val)
    refine ⟨δ_min, hδ_pos, fun q₀ hq₀ q hdist ξ ↦ ?_⟩
    obtain ⟨q₁, hq₁_s, hq₀_ball⟩ := mem_iUnion₂.mp (hs_cov hq₀)
    have hq₀_lt : dist q₀ q₁.val < δ_pt q₁.val :=
      (mem_ball.mp hq₀_ball).trans (half_lt_self (hδ_pt_pos q₁.val))
    have hq_lt : dist q q₁.val < δ_pt q₁.val := by
      have hmin_le : δ_min ≤ δ_pt q₁.val / 2 := Finset.inf'_le _ hq₁_s
      calc dist q q₁.val ≤ dist q q₀ + dist q₀ q₁.val := dist_triangle _ _ _
        _ ≤ δ_min + dist q₀ q₁.val := add_le_add hdist le_rfl
        _ < δ_pt q₁.val / 2 + δ_pt q₁.val / 2 :=
            add_lt_add_of_le_of_lt hmin_le (mem_ball.mp hq₀_ball)
        _ = δ_pt q₁.val := add_halves _
    have h1 : dist (A_of q) (A_of q₁.val) < ε_A := hδ_pt q₁.val q hq_lt
    have h2 : dist (A_of q₀) (A_of q₁.val) < ε_A := hδ_pt q₁.val q₀ hq₀_lt
    have hnorm_diff : dist (A_of q) (A_of q₀) ≤ 2 * ε_A := by
      calc dist (A_of q) (A_of q₀) ≤ dist (A_of q) (A_of q₁.val) + dist (A_of q₁.val) (A_of q₀) :=
            dist_triangle _ _ _
        _ = dist (A_of q) (A_of q₁.val) + dist (A_of q₀) (A_of q₁.val) := by
            rw [dist_comm (A_of q₁.val)]
        _ ≤ ε_A + ε_A := add_le_add h1.le h2.le
        _ = 2 * ε_A := by ring
    have hsum_diff : ∑ i : Fin n, ∑ j : Fin n, |A_of q i j - A_of q₀ i j| ≤
        min (lam₁ / 2) Lam₁ := by
      have hpt : ∀ i j : Fin n, |A_of q i j - A_of q₀ i j| ≤ 2 * ε_A := fun i j ↦ by
        have h1' : ‖(A_of q - A_of q₀) i‖ ≤ ‖A_of q - A_of q₀‖ := norm_le_pi_norm _ i
        have h2' : ‖(A_of q - A_of q₀) i j‖ ≤ ‖(A_of q - A_of q₀) i‖ := norm_le_pi_norm _ j
        exact (Real.norm_eq_abs _).symm.trans_le
          ((h2'.trans h1').trans (dist_eq_norm (A_of q) (A_of q₀) ▸ hnorm_diff))
      calc ∑ i : Fin n, ∑ j : Fin n, |A_of q i j - A_of q₀ i j|
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 * ε_A :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hpt _ _
        _ = (n : ℝ) ^ 2 * (2 * ε_A) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ ((n : ℝ) ^ 2 + 1) * (2 * ε_A) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = min (lam₁ / 2) Lam₁ := by dsimp only [ε_A]; field_simp
    have hquad_diff : |(A_of q - A_of q₀).toQuadraticForm' ξ| ≤ min (lam₁ / 2) Lam₁ * ‖ξ‖ ^ 2 := by
      have hpos : (A_of q - A_of q₀).toQuadraticForm' ξ ≤
          (∑ i : Fin n, ∑ j : Fin n, |(A_of q - A_of q₀) i j|) * ‖ξ‖ ^ 2 :=
        Matrix.toQuadraticForm'_le_sum_abs_mul_sq _ ξ
      have hneg : -((A_of q - A_of q₀).toQuadraticForm' ξ) ≤
          (∑ i : Fin n, ∑ j : Fin n, |(A_of q - A_of q₀) i j|) * ‖ξ‖ ^ 2 := by
        have h := Matrix.toQuadraticForm'_le_sum_abs_mul_sq (-(A_of q - A_of q₀)) ξ
        rw [Matrix.toQuadraticForm'_neg, _root_.neg_apply] at h
        simpa only [Matrix.neg_apply, abs_neg] using h
      exact (abs_le.mpr ⟨by linarith, hpos⟩).trans
        (mul_le_mul_of_nonneg_right hsum_diff (sq_nonneg _))
    obtain ⟨_, _, _, hq₀_quad⟩ := isUniformlyParabolicMatrix_iff.mp (hK_par q₀ hq₀)
    have hsplit : (A_of q).toQuadraticForm' ξ =
        (A_of q₀).toQuadraticForm' ξ +
          (A_of q - A_of q₀).toQuadraticForm' ξ := by
      have h : (A_of q₀ + (A_of q - A_of q₀)).toQuadraticForm' ξ =
          (A_of q₀).toQuadraticForm' ξ + (A_of q - A_of q₀).toQuadraticForm' ξ := by
        rw [Matrix.toQuadraticForm'_add, _root_.add_apply]
      rwa [add_sub_cancel] at h
    have hq₀_bounds := hq₀_quad ξ
    simp only [mul_assoc, ← Matrix.toQuadraticForm'_apply_eq_sum_sum] at hq₀_bounds
    have hq₀_lo : lam₁ * ‖ξ‖ ^ 2 ≤ (A_of q₀).toQuadraticForm' ξ := hq₀_bounds.1
    have hq₀_hi : (A_of q₀).toQuadraticForm' ξ ≤ Lam₁ * ‖ξ‖ ^ 2 := hq₀_bounds.2
    have habs := abs_le.mp hquad_diff
    have hm1 : min (lam₁ / 2) Lam₁ * ‖ξ‖ ^ 2 ≤ (lam₁ / 2) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hm2 : min (lam₁ / 2) Lam₁ * ‖ξ‖ ^ 2 ≤ Lam₁ * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    change lam₁ / 2 * ‖ξ‖ ^ 2 ≤ (A_of q).toQuadraticForm' ξ ∧
        (A_of q).toQuadraticForm' ξ ≤ 2 * Lam₁ * ‖ξ‖ ^ 2
    constructor
    · linarith
    · linarith
  · refine ⟨1, zero_lt_one, fun q₀ hq₀ ↦ ?_⟩
    exfalso; obtain ⟨q₁, hq₁, _⟩ := mem_iUnion₂.mp (hs_cov hq₀); exact hs_ne ⟨q₁, hq₁⟩

end JetCutoff

/-! ### Section 2: Interval integrals and Hadamard difference quotients in `HolderSpace` -/

section HadamardHolder

private lemma mkSlabHolderWith {n : ℕ} {E : Type} [NormedAddCommGroup E] {α : ℝ≥0} {a b : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {H : ℝ} (hH : 0 ≤ H)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    HolderWith H.toNNReal α
      (fun p : slab (E := EuclideanSpace ℝ (Fin n)) a b ↦ g p.val.space p.val.time) := by
  intro p q
  rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal H hH,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α), ← ENNReal.ofReal_mul hH]
  apply ENNReal.ofReal_le_ofReal
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_eq_norm]
  simpa only [parabolicDist_def] using
    hhold p.val.space p.val.time (mem_slab.mp p.property)
      q.val.space q.val.time (mem_slab.mp q.property)

private def mkSlabBCFOn {n : ℕ} {E : Type} [NormedAddCommGroup E] {α : ℝ≥0} {a b : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ g p.val.space p.val.time) ((mkSlabHolderWith hH hhold).continuous hα) M
    (fun p ↦ hbd p.val.space p.val.time (mem_slab.mp p.property))

private def mkSlabHolderOn {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}
    {a b : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ} (hH : 0 ≤ H)
    (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) E :=
  HolderSpace.ofBoundedContinuousFunction (mkSlabBCFOn hα hH hbd hhold)
    (by simpa only [mkSlabBCFOn, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
      (mkSlabHolderWith hH hhold).memHolder)

private lemma mkSlabHolderOn_apply {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {a b : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ}
    (hH : 0 ≤ H) (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    mkSlabHolderOn hα hH hbd hhold p = g p.val.space p.val.time := by
  rw [mkSlabHolderOn, HolderSpace.ofBoundedContinuousFunction_apply]; rfl

private lemma norm_mkSlabHolderOn_le {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {a b : ℝ} (hα : 0 < α) {g : EuclideanSpace ℝ (Fin n) → ℝ → E} {M H : ℝ}
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hbd : ∀ y, ∀ t ∈ Icc a b, ‖g y t‖ ≤ M)
    (hhold : ∀ y₁, ∀ t₁ ∈ Icc a b, ∀ y₂, ∀ t₂ ∈ Icc a b,
      ‖g y₁ t₁ - g y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    ‖mkSlabHolderOn hα hH hbd hhold‖ ≤ M + H := by
  rw [HolderSpace.norm_def, mkSlabHolderOn,
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have hsup : ‖mkSlabBCFOn hα hH hbd hhold‖ ≤ M :=
    (BoundedContinuousFunction.norm_le hM).2 fun p ↦
      hbd p.val.space p.val.time (mem_slab.mp p.property)
  have hsemi : (nnHolderNorm α (mkSlabBCFOn hα hH hbd hhold : _ → _) : ℝ) ≤ H :=
    (NNReal.coe_le_coe.mpr (mkSlabHolderWith hH hhold).nnholderNorm_le).trans
      (by rw [Real.coe_toNNReal H hH])
  linarith

/-- Interval integral `p ↦ ∫ θ in 0..1, g θ p` of a uniformly bounded and uniformly `α`-Hölder
family `g : ℝ → slab 0 τ → ℝ` belongs to `HolderSpace α (slab 0 τ) ℝ` with norm at most `M + H`. -/
theorem holderSpace_intervalIntegral_slab {n : ℕ} {α : ℝ≥0} (hα : 0 < α) {τ : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hg_cont : ∀ y, ∀ t ∈ Icc (0 : ℝ) τ, ContinuousOn (fun θ ↦ g θ y t) (Icc 0 1))
    (hg_bd : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y, ∀ t ∈ Icc (0 : ℝ) τ, |g θ y t| ≤ M)
    (hg_hold : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y₁, ∀ t₁ ∈ Icc (0 : ℝ) τ,
      ∀ y₂, ∀ t₂ ∈ Icc (0 : ℝ) τ,
        |g θ y₁ t₁ - g θ y₂ t₂| ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :
    ∃ G : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        G p = ∫ θ in (0 : ℝ)..1, g θ p.val.space p.val.time) ∧
      ‖G‖ ≤ M + H := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ ∫ θ in (0 : ℝ)..1, g θ y t
  have hf_bd : ∀ y, ∀ t ∈ Icc (0 : ℝ) τ, ‖f y t‖ ≤ M := fun y t ht ↦ by
    rw [Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) (f := fun θ ↦ g θ y t) fun θ hθ ↦ by
        rw [Real.norm_eq_abs]
        exact hg_bd θ (Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using hθ)) y t ht
    simpa [f, Real.norm_eq_abs] using hnorm
  have hf_hold : ∀ y₁, ∀ t₁ ∈ Icc (0 : ℝ) τ, ∀ y₂, ∀ t₂ ∈ Icc (0 : ℝ) τ,
      ‖f y₁ t₁ - f y₂ t₂‖ ≤ H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ t₁ ht₁ y₂ t₂ ht₂
    rw [Real.norm_eq_abs]
    have hi1 : IntervalIntegrable (fun θ ↦ g θ y₁ t₁) MeasureTheory.volume 0 1 :=
      (hg_cont y₁ t₁ ht₁).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun θ ↦ g θ y₂ t₂) MeasureTheory.volume 0 1 :=
      (hg_cont y₂ t₂ ht₂).intervalIntegrable_of_Icc zero_le_one
    dsimp only [f]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
      (f := fun θ ↦ g θ y₁ t₁ - g θ y₂ t₂) fun θ hθ ↦ by
        rw [Real.norm_eq_abs]
        exact hg_hold θ (Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using hθ))
          y₁ t₁ ht₁ y₂ t₂ ht₂
    simpa [Real.norm_eq_abs] using hnorm
  refine ⟨mkSlabHolderOn hα hH hf_bd hf_hold, fun p ↦ ?_,
    norm_mkSlabHolderOn_le hα hM hH hf_bd hf_hold⟩
  rw [mkSlabHolderOn_apply]

/-- Hadamard integral representation and uniform `HolderSpace` bound for a difference quotient
`p ↦ h⁻¹ * (H (Y₁ p) - H (Y₀ p))` where `Y₁ p - Y₀ p = h • ΔY p`, given `C²` regularity of `H`
on `closedBall 0 R_Y` and `HolderSpace` bounds on `Y₀`, `Y₁`, `ΔY`. -/
theorem hadamard_diffQuot_holderSpace {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : 0 < α) {τ : ℝ}
    {H : E → ℝ} {R_Y M₁ M₂ H_Y M_d H_d : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hHY : 0 ≤ H_Y) (hMd : 0 ≤ M_d) (hHd : 0 ≤ H_d)
    (hH_cd : ∀ y ∈ closedBall (0 : E) R_Y, ContDiffAt ℝ 2 H y)
    (hH_d1 : ∀ y ∈ closedBall (0 : E) R_Y, ‖fderiv ℝ H y‖ ≤ M₁)
    (hH_d2 : ∀ y ∈ closedBall (0 : E) R_Y, ‖fderiv ℝ (fderiv ℝ H) y‖ ≤ M₂)
    {Y₀ Y₁ ΔY : EuclideanSpace ℝ (Fin n) → ℝ → E} {h : ℝ} (hh : h ≠ 0)
    (hY_rel : ∀ x, ∀ t ∈ Icc (0 : ℝ) τ, Y₁ x t - Y₀ x t = h • ΔY x t)
    (hY₀_bd : ∀ x, ∀ t ∈ Icc (0 : ℝ) τ, ‖Y₀ x t‖ ≤ R_Y)
    (hY₁_bd : ∀ x, ∀ t ∈ Icc (0 : ℝ) τ, ‖Y₁ x t‖ ≤ R_Y)
    (hY₀_h : ∀ x₁, ∀ t₁ ∈ Icc (0 : ℝ) τ, ∀ x₂, ∀ t₂ ∈ Icc (0 : ℝ) τ,
      ‖Y₀ x₁ t₁ - Y₀ x₂ t₂‖ ≤ H_Y * parabolicDist (x₁, t₁) (x₂, t₂) ^ (α : ℝ))
    (hY₁_h : ∀ x₁, ∀ t₁ ∈ Icc (0 : ℝ) τ, ∀ x₂, ∀ t₂ ∈ Icc (0 : ℝ) τ,
      ‖Y₁ x₁ t₁ - Y₁ x₂ t₂‖ ≤ H_Y * parabolicDist (x₁, t₁) (x₂, t₂) ^ (α : ℝ))
    (hΔ_bd : ∀ x, ∀ t ∈ Icc (0 : ℝ) τ, ‖ΔY x t‖ ≤ M_d)
    (hΔ_h : ∀ x₁, ∀ t₁ ∈ Icc (0 : ℝ) τ, ∀ x₂, ∀ t₂ ∈ Icc (0 : ℝ) τ,
      ‖ΔY x₁ t₁ - ΔY x₂ t₂‖ ≤ H_d * parabolicDist (x₁, t₁) (x₂, t₂) ^ (α : ℝ)) :
    ∃ G : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        G p = h⁻¹ * (H (Y₁ p.val.space p.val.time) - H (Y₀ p.val.space p.val.time))) ∧
      ‖G‖ ≤ M₁ * M_d + (M₁ * H_d + M₂ * H_Y * M_d) := by
  let seg : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → E :=
    fun θ x t ↦ Y₀ x t + θ • (Y₁ x t - Y₀ x t)
  have hseg_mem : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x, ∀ t ∈ Icc (0 : ℝ) τ,
      seg θ x t ∈ closedBall (0 : E) R_Y := fun θ hθ x t ht ↦ by
    have heq : seg θ x t = (1 - θ) • Y₀ x t + θ • Y₁ x t := by
      dsimp only [seg]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [mem_closedBall_zero_iff, heq]
    calc ‖(1 - θ) • Y₀ x t + θ • Y₁ x t‖
        ≤ ‖(1 - θ) • Y₀ x t‖ + ‖θ • Y₁ x t‖ := norm_add_le _ _
      _ = (1 - θ) * ‖Y₀ x t‖ + θ * ‖Y₁ x t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]),
            Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * R_Y + θ * R_Y :=
          add_le_add (mul_le_mul_of_nonneg_left (hY₀_bd x t ht) (by linarith [hθ.2]))
            (mul_le_mul_of_nonneg_left (hY₁_bd x t ht) hθ.1)
      _ = R_Y := by ring
  have hseg_hold : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x₁, ∀ t₁ ∈ Icc (0 : ℝ) τ,
      ∀ x₂, ∀ t₂ ∈ Icc (0 : ℝ) τ,
      ‖seg θ x₁ t₁ - seg θ x₂ t₂‖ ≤ H_Y * parabolicDist (x₁, t₁) (x₂, t₂) ^ (α : ℝ) := by
    intro θ hθ x₁ t₁ ht₁ x₂ t₂ ht₂
    have heq : seg θ x₁ t₁ - seg θ x₂ t₂ =
        (1 - θ) • (Y₀ x₁ t₁ - Y₀ x₂ t₂) + θ • (Y₁ x₁ t₁ - Y₁ x₂ t₂) := by
      dsimp only [seg]; rw [sub_smul, one_smul, smul_sub, smul_sub]
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg, smul_add, smul_neg]
      abel
    rw [heq]
    calc ‖(1 - θ) • (Y₀ x₁ t₁ - Y₀ x₂ t₂) + θ • (Y₁ x₁ t₁ - Y₁ x₂ t₂)‖
        ≤ (1 - θ) * ‖Y₀ x₁ t₁ - Y₀ x₂ t₂‖ + θ * ‖Y₁ x₁ t₁ - Y₁ x₂ t₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]),
            Real.norm_of_nonneg hθ.1]
      _ ≤ (1 - θ) * (H_Y * parabolicDist (x₁, t₁) (x₂, t₂) ^ (α : ℝ)) +
            θ * (H_Y * parabolicDist (x₁, t₁) (x₂, t₂) ^ (α : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hY₀_h x₁ t₁ ht₁ x₂ t₂ ht₂) (by linarith [hθ.2]))
            (mul_le_mul_of_nonneg_left (hY₁_h x₁ t₁ ht₁ x₂ t₂ ht₂) hθ.1)
      _ = H_Y * parabolicDist (x₁, t₁) (x₂, t₂) ^ (α : ℝ) := by ring
  let g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun θ x t ↦ fderiv ℝ H (seg θ x t) (ΔY x t)
  have hg_cont : ∀ y, ∀ t ∈ Icc (0 : ℝ) τ, ContinuousOn (fun θ ↦ g θ y t) (Icc 0 1) := by
    intro y t ht θ hθ
    have hseg_c : ContinuousAt (fun s : ℝ ↦ seg s y t) θ :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hfd_c : ContinuousAt (fderiv ℝ H) (seg θ y t) :=
      ((hH_cd _ (hseg_mem θ hθ y t ht)).fderiv_right (m := 1) (by decide)).continuousAt
    exact (ContinuousAt.clm_apply (hfd_c.comp (x := θ) hseg_c)
      continuousAt_const).continuousWithinAt
  have hg_bd : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y, ∀ t ∈ Icc (0 : ℝ) τ, |g θ y t| ≤ M₁ * M_d := by
    intro θ hθ y t ht
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ H (seg θ y t) (ΔY y t)‖
        ≤ ‖fderiv ℝ H (seg θ y t)‖ * ‖ΔY y t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₁ * M_d := mul_le_mul (hH_d1 _ (hseg_mem θ hθ y t ht)) (hΔ_bd y t ht)
          (norm_nonneg _) hM₁
  have hg_hold : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ y₁, ∀ t₁ ∈ Icc (0 : ℝ) τ,
      ∀ y₂, ∀ t₂ ∈ Icc (0 : ℝ) τ,
      |g θ y₁ t₁ - g θ y₂ t₂| ≤
        (M₁ * H_d + M₂ * H_Y * M_d) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro θ hθ y₁ t₁ ht₁ y₂ t₂ ht₂
    have hsplit : g θ y₁ t₁ - g θ y₂ t₂ =
        fderiv ℝ H (seg θ y₁ t₁) (ΔY y₁ t₁ - ΔY y₂ t₂) +
        (fderiv ℝ H (seg θ y₁ t₁) - fderiv ℝ H (seg θ y₂ t₂)) (ΔY y₂ t₂) := by
      dsimp only [g]
      simp [ContinuousLinearMap.map_sub]
    have hterm1 : |fderiv ℝ H (seg θ y₁ t₁) (ΔY y₁ t₁ - ΔY y₂ t₂)| ≤
        M₁ * H_d * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ H (seg θ y₁ t₁) (ΔY y₁ t₁ - ΔY y₂ t₂)‖
          ≤ ‖fderiv ℝ H (seg θ y₁ t₁)‖ * ‖ΔY y₁ t₁ - ΔY y₂ t₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₁ * (H_d * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :=
            mul_le_mul (hH_d1 _ (hseg_mem θ hθ y₁ t₁ ht₁)) (hΔ_h y₁ t₁ ht₁ y₂ t₂ ht₂)
              (norm_nonneg _) hM₁
        _ = M₁ * H_d * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by ring
    have hfd_lip : ‖fderiv ℝ H (seg θ y₁ t₁) - fderiv ℝ H (seg θ y₂ t₂)‖ ≤
        M₂ * ‖seg θ y₁ t₁ - seg θ y₂ t₂‖ := by
      let γ : ℝ → E := fun s ↦ seg θ y₂ t₂ + s • (seg θ y₁ t₁ - seg θ y₂ t₂)
      have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ closedBall (0 : E) R_Y := fun s hs ↦ by
        have heq : γ s = (1 - s) • seg θ y₂ t₂ + s • seg θ y₁ t₁ := by
          dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]
          simp only [sub_eq_add_neg]; abel
        rw [mem_closedBall_zero_iff, heq]
        calc ‖(1 - s) • seg θ y₂ t₂ + s • seg θ y₁ t₁‖
            ≤ (1 - s) * ‖seg θ y₂ t₂‖ + s * ‖seg θ y₁ t₁‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
                Real.norm_of_nonneg hs.1]
          _ ≤ (1 - s) * R_Y + s * R_Y :=
              add_le_add (mul_le_mul_of_nonneg_left
                  (mem_closedBall_zero_iff.mp (hseg_mem θ hθ y₂ t₂ ht₂)) (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left
                  (mem_closedBall_zero_iff.mp (hseg_mem θ hθ y₁ t₁ ht₁)) hs.1)
          _ = R_Y := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ ↦ fderiv ℝ H (γ s))
        (f' := fun s : ℝ ↦ fderiv ℝ (fderiv ℝ H) (γ s) (seg θ y₁ t₁ - seg θ y₂ t₂))
        (s := Icc 0 1) (C := M₂ * ‖seg θ y₁ t₁ - seg θ y₂ t₂‖)
        (fun s hs ↦ by
          have hd := ((hH_cd _ (hγ_mem s hs)).fderiv_right (m := 1) (by decide)).differentiableAt
            one_ne_zero
          have hline : HasDerivAt γ (seg θ y₁ t₁ - seg θ y₂ t₂) s := by
            simpa [γ] using ((hasDerivAt_id s).smul_const
              (seg θ y₁ t₁ - seg θ y₂ t₂)).const_add (seg θ y₂ t₂)
          exact (hd.hasFDerivAt.comp_hasDerivAt s hline).hasDerivWithinAt)
        (fun s hs ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hH_d2 _ (hγ_mem s hs)) (norm_nonneg _)))
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simpa [γ] using hmvt
    have hterm2 : |(fderiv ℝ H (seg θ y₁ t₁) - fderiv ℝ H (seg θ y₂ t₂)) (ΔY y₂ t₂)| ≤
        M₂ * H_Y * M_d * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
      rw [← Real.norm_eq_abs]
      calc ‖(fderiv ℝ H (seg θ y₁ t₁) - fderiv ℝ H (seg θ y₂ t₂)) (ΔY y₂ t₂)‖
          ≤ ‖fderiv ℝ H (seg θ y₁ t₁) - fderiv ℝ H (seg θ y₂ t₂)‖ * ‖ΔY y₂ t₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * ‖seg θ y₁ t₁ - seg θ y₂ t₂‖) * M_d :=
            mul_le_mul hfd_lip (hΔ_bd y₂ t₂ ht₂) (norm_nonneg _)
              (mul_nonneg hM₂ (norm_nonneg _))
        _ ≤ (M₂ * (H_Y * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))) * M_d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hseg_hold θ hθ y₁ t₁ ht₁ y₂ t₂ ht₂) hM₂) hMd
        _ = M₂ * H_Y * M_d * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by ring
    rw [hsplit]
    calc |fderiv ℝ H (seg θ y₁ t₁) (ΔY y₁ t₁ - ΔY y₂ t₂) +
          (fderiv ℝ H (seg θ y₁ t₁) - fderiv ℝ H (seg θ y₂ t₂)) (ΔY y₂ t₂)|
        ≤ |fderiv ℝ H (seg θ y₁ t₁) (ΔY y₁ t₁ - ΔY y₂ t₂)| +
          |(fderiv ℝ H (seg θ y₁ t₁) - fderiv ℝ H (seg θ y₂ t₂)) (ΔY y₂ t₂)| := abs_add_le _ _
      _ ≤ (M₁ * H_d + M₂ * H_Y * M_d) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
          linarith
  obtain ⟨G, hG_eq, hG_norm⟩ := holderSpace_intervalIntegral_slab hα (mul_nonneg hM₁ hMd)
    (by positivity) hg_cont hg_bd hg_hold
  refine ⟨G, fun p ↦ ?_, hG_norm⟩
  rw [hG_eq p]
  have hp_mem := mem_slab.mp p.property
  have hpath : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ H (seg s p.val.space p.val.time))
      (fderiv ℝ H (seg θ p.val.space p.val.time)
        (Y₁ p.val.space p.val.time - Y₀ p.val.space p.val.time)) θ :=
    fun θ hθ ↦ by
      have hθ' : θ ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hθ
      have hH_fd : HasFDerivAt H (fderiv ℝ H (seg θ p.val.space p.val.time))
          (seg θ p.val.space p.val.time) :=
        ((hH_cd _ (hseg_mem θ hθ' p.val.space p.val.time hp_mem)).differentiableAt
          (by decide)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ seg s p.val.space p.val.time)
          (Y₁ p.val.space p.val.time - Y₀ p.val.space p.val.time) θ := by
        simpa [seg] using ((hasDerivAt_id θ).smul_const
          (Y₁ p.val.space p.val.time - Y₀ p.val.space p.val.time)).const_add
            (Y₀ p.val.space p.val.time)
      exact hH_fd.comp_hasDerivAt θ hline
  have hint_path : IntervalIntegrable
      (fun θ ↦ fderiv ℝ H (seg θ p.val.space p.val.time)
        (Y₁ p.val.space p.val.time - Y₀ p.val.space p.val.time))
      MeasureTheory.volume 0 1 := by
    have heq : (fun θ ↦ fderiv ℝ H (seg θ p.val.space p.val.time)
        (Y₁ p.val.space p.val.time - Y₀ p.val.space p.val.time)) =
        fun θ ↦ h * g θ p.val.space p.val.time := by
      ext θ; dsimp only [g]; rw [hY_rel p.val.space p.val.time hp_mem, map_smul, smul_eq_mul]
    rw [heq]
    exact ((hg_cont p.val.space p.val.time hp_mem).intervalIntegrable_of_Icc
      zero_le_one).const_mul h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpath hint_path
  have h01 : seg 0 p.val.space p.val.time = Y₀ p.val.space p.val.time ∧
      seg 1 p.val.space p.val.time = Y₁ p.val.space p.val.time := by simp [seg]
  rw [h01.1, h01.2] at hftc
  have heq : (fun θ ↦ fderiv ℝ H (seg θ p.val.space p.val.time)
      (Y₁ p.val.space p.val.time - Y₀ p.val.space p.val.time)) =
      fun θ ↦ h * g θ p.val.space p.val.time := by
    ext θ; dsimp only [g]; rw [hY_rel p.val.space p.val.time hp_mem, map_smul, smul_eq_mul]
  rw [heq, intervalIntegral.integral_const_mul] at hftc
  rw [← hftc]
  field_simp [hh]

end HadamardHolder

/-! ### Section 3: `ParabolicC2HolderSpace` spatial operations and Seeley reflection -/

section ParabolicC2Operations

variable {n : ℕ}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

/-- Spatial difference quotient `h⁻¹ • (u(x + h e_s, t) - u(x, t))` in `ParabolicC2HolderSpace`. -/
def diffQuotSpatial {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n) (h : ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab :=
  h⁻¹ • (translateLIE α ℝ hab (h • EuclideanSpace.single s 1) u - u)

/-- Pointwise evaluation of `diffQuotSpatial s h u`. -/
@[simp] lemma diffQuotSpatial_apply {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n) (h : ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    diffQuotSpatial s h u p =
      h⁻¹ * (u (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) - u p) := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp [diffQuotSpatial, smul_eq_mul]

/-- Spatial first-derivative evaluation of `diffQuotSpatial s h u`. -/
@[simp] lemma spatialFDerivL_diffQuotSpatial {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n) (h : ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) (v : EuclideanSpace ℝ (Fin n)) :
    spatialFDerivL (diffQuotSpatial s h u) p v =
      h⁻¹ * (spatialFDerivL u
        (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) v -
        spatialFDerivL u p v) := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp [diffQuotSpatial, smul_eq_mul]

/-- Spatial second-derivative evaluation of `diffQuotSpatial s h u`. -/
@[simp] lemma spatialSecondFDerivL_diffQuotSpatial {α : ℝ≥0} {a b : ℝ} {hab : a < b}
    (s : Fin n) (h : ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) (v w : EuclideanSpace ℝ (Fin n)) :
    spatialSecondFDerivL (diffQuotSpatial s h u) p v w =
      h⁻¹ * (spatialSecondFDerivL u
        (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) v w -
        spatialSecondFDerivL u p v w) := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp [diffQuotSpatial, HolderSpace.sub_apply, HolderSpace.smul_apply, smul_eq_mul]

/-- Time-derivative evaluation of `diffQuotSpatial s h u`. -/
@[simp] lemma timeDerivL_diffQuotSpatial {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n) (h : ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    timeDerivL (diffQuotSpatial s h u) p =
      h⁻¹ * (timeDerivL u (slabMk (p.val.space + h • EuclideanSpace.single s 1) (slabTime p)) -
        timeDerivL u p) := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp [diffQuotSpatial, HolderSpace.sub_apply, HolderSpace.smul_apply, smul_eq_mul]

/-- Uniform `C⁰` approximation of the directional derivative `∂_{e_s} u` by `diffQuotSpatial s h u`:
`‖diffQuotSpatial s h u - ∂_{e_s} u‖_{C⁰} ≤ ‖spatialSecondFDerivL u‖ * |h|`. -/
lemma norm_diffQuotSpatial_sub_le {α : ℝ≥0} {a b : ℝ} {hab : a < b} (s : Fin n) {h : ℝ}
    (hh : h ≠ 0) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    |diffQuotSpatial s h u p - spatialFDerivL u p (EuclideanSpace.single s 1)| ≤
      ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * |h| := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  let f : ℝ → ℝ := fun θ ↦ u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
    θ * h * spatialFDerivL u p e_s
  have hf_d : ∀ θ : ℝ, HasDerivAt f
      (h * (spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s -
        spatialFDerivL u p e_s)) θ := fun θ ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ p.val.space + (τ * h) • e_s) (h • e_s) θ := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ * h) h θ := by simpa using (hasDerivAt_id θ).mul_const h
      simpa using (h1.smul_const e_s).const_add p.val.space
    have hu_d := (u.hasSpatialFDerivAt (slabTime p) (p.val.space + (θ * h) • e_s)).comp_hasDerivAt θ
      hline
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * h * spatialFDerivL u p e_s)
        (h * spatialFDerivL u p e_s) θ := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ * h) h θ := by simpa using (hasDerivAt_id θ).mul_const h
      exact h1.mul_const _
    have hsub := hu_d.sub hlin
    have hderiv_eq :
        (spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p))) (h • e_s) -
          h * (spatialFDerivL u p) e_s =
        h * ((spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p))) e_s -
          (spatialFDerivL u p) e_s) := by
      rw [map_smul, smul_eq_mul]; ring
    exact hsub.congr_deriv hderiv_eq
  have hbd : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖h * (spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s -
        spatialFDerivL u p e_s)‖ ≤
        |h| * (‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * |h|) := fun θ hθ ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    have h_mvt : ‖spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
        spatialFDerivL u p‖ ≤
        ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * ‖(θ * h) • e_s‖ := by
      have h1 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun y ↦ spatialFDerivL u (slabMk y (slabTime p)))
        (f' := fun y ↦ spatialSecondFDerivL u (slabMk y (slabTime p)))
        (s := univ) (C := ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖)
        (fun y _ ↦ (u.hasSpatialSecondFDerivAt (slabTime p) y).hasFDerivWithinAt)
        (fun y _ ↦ by
          rw [← HolderSpace.toBoundedContinuousFunction_apply]
          exact (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm _)
        convex_univ (mem_univ p.val.space) (mem_univ (p.val.space + (θ * h) • e_s))
      simpa [slabMk_space_slabTime, add_sub_cancel_left] using h1
    calc |spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s -
          spatialFDerivL u p e_s|
        = ‖(spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
            spatialFDerivL u p) e_s‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
            spatialFDerivL u p‖ * ‖e_s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * ‖(θ * h) • e_s‖) * 1 := by
          gcongr; simp [e_s]
      _ = ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * (|θ| * |h|) := by
          rw [mul_one, norm_smul, Real.norm_eq_abs, abs_mul]; simp [e_s]
      _ ≤ ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * (1 * |h|) := by
          gcongr
          rw [abs_of_nonneg hθ.1]; exact hθ.2
      _ = ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * |h| := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ _ ↦ (hf_d θ).hasDerivWithinAt) (fun θ hθ ↦ hbd θ hθ) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hf0 : f 0 = u p := by simp [f, slabMk_space_slabTime]
  have hf1 : f 1 = u (slabMk (p.val.space + h • e_s) (slabTime p)) -
      h * spatialFDerivL u p e_s := by simp [f]
  rw [hf0, hf1, sub_zero, Real.norm_eq_abs] at hmvt
  have hmvt' : |(valueL u) (slabMk (p.val.space + h • e_s) (slabTime p)) -
      h * ((spatialFDerivL u) p) e_s - (valueL u) p| ≤
      |h| * (‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * |h|) := by
    simpa [Real.norm_eq_abs] using hmvt
  have heq : diffQuotSpatial s h u p - spatialFDerivL u p e_s =
      h⁻¹ * (u (slabMk (p.val.space + h • e_s) (slabTime p)) -
        h * spatialFDerivL u p e_s - u p) := by
    rw [diffQuotSpatial_apply]; field_simp [hh]; ring
  rw [heq, abs_mul, abs_inv]
  have hdiv := mul_le_mul_of_nonneg_left hmvt' (inv_nonneg.mpr (abs_nonneg h))
  rwa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul] at hdiv

private lemma norm_diffQuotSpatial_le {α : ℝ≥0}
    {τ : ℝ} (hτ : 0 < τ) (s : Fin n) {h : ℝ} (hh : h ≠ 0)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    |diffQuotSpatial s h u p| ≤ ‖spatialFDerivL u‖ := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ : ℝ ↦ u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)))
    (f' := fun θ : ℝ ↦ h * spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s)
    (s := Icc 0 1) (C := |h| * ‖spatialFDerivL u‖)
    (fun θ _ ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ p.val.space + (τ * h) • e_s) (h • e_s) θ := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ * h) h θ :=
          by simpa using (hasDerivAt_id θ).mul_const h
        simpa using (h1.smul_const e_s).const_add p.val.space
      have hd := (u.hasSpatialFDerivAt (slabTime p) (p.val.space + (θ * h) • e_s)).comp_hasDerivAt
        θ hline
      have hde : spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) (h • e_s) =
          h * spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s := by
        rw [map_smul, smul_eq_mul]
      exact (hd.congr_deriv hde).hasDerivWithinAt)
    (fun θ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
      have h1 : |spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s| ≤
          ‖spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p))‖ * ‖e_s‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p))‖ ≤
          ‖spatialFDerivL u‖ := (spatialFDerivL u).norm_coe_le_norm _
      calc |spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s|
          ≤ ‖spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p))‖ * ‖e_s‖ := h1
        _ ≤ ‖spatialFDerivL u‖ * 1 := mul_le_mul h2 he_norm.le (norm_nonneg _) (norm_nonneg _)
        _ = ‖spatialFDerivL u‖ := mul_one _)
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [zero_mul, zero_smul, add_zero, slabMk_space_slabTime, one_mul, sub_zero,
    Real.norm_eq_abs, abs_one, mul_one] at hmvt
  rw [diffQuotSpatial_apply, abs_mul, abs_inv]
  have hdiv := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))
  simpa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), e_s] using hdiv

private lemma holder_diffQuotSpatial_le {α : ℝ≥0} (hα1 : α ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (s : Fin n) {h : ℝ} (hh : h ≠ 0)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p q : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    |diffQuotSpatial s h u p - diffQuotSpatial s h u q| ≤
      ‖spatialFDerivHolderL hα1 u‖ * dist p q ^ (α : ℝ) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  have hshift_dist : ∀ θ : ℝ,
      dist (slabMk (p.val.space + (θ * h) • e_s) (slabTime p))
           (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) = dist p q := fun θ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, ParabolicSpaceTime.dist_eq, ParabolicSpaceTime.dist_eq,
      space_slabMk, space_slabMk, time_slabMk, time_slabMk, dist_eq_norm, dist_eq_norm]
    congr 2
    · rw [show (p.val.space + (θ * h) • e_s) - (q.val.space + (θ * h) • e_s) =
          p.val.space - q.val.space by abel]
    · simp only [coe_slabTime]
  let g : ℝ → ℝ := fun θ ↦
    u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
    u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q))
  let g' : ℝ → ℝ := fun θ ↦ h * (
    spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s -
    spatialFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) e_s)
  have hg_d : ∀ θ, HasDerivAt g (g' θ) θ := fun θ ↦ by
    have hp_l : HasDerivAt (fun τ : ℝ ↦ p.val.space + (τ * h) • e_s) (h • e_s) θ := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ * h) h θ := by simpa using (hasDerivAt_id θ).mul_const h
      simpa using (h1.smul_const e_s).const_add p.val.space
    have hq_l : HasDerivAt (fun τ : ℝ ↦ q.val.space + (τ * h) • e_s) (h • e_s) θ := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ * h) h θ := by simpa using (hasDerivAt_id θ).mul_const h
      simpa using (h1.smul_const e_s).const_add q.val.space
    have h1 := (u.hasSpatialFDerivAt (slabTime p) (p.val.space + (θ * h) • e_s)).comp_hasDerivAt
      θ hp_l
    have h2 := (u.hasSpatialFDerivAt (slabTime q) (q.val.space + (θ * h) • e_s)).comp_hasDerivAt
      θ hq_l
    have hsub := h1.sub h2
    have heq' : spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) (h • e_s) -
        spatialFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) (h • e_s) = g' θ := by
      dsimp only [g']; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    exact hsub.congr_deriv heq'
  have hg_bd : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖g' θ‖ ≤ |h| * (‖spatialFDerivHolderL hα1 u‖ * dist p q ^ (α : ℝ)) := fun θ _ ↦ by
    rw [Real.norm_eq_abs]; dsimp only [g']; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    calc |spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s -
          spatialFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) e_s|
        = ‖(spatialFDerivHolderL hα1 u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
            spatialFDerivHolderL hα1 u
              (slabMk (q.val.space + (θ * h) • e_s) (slabTime q))) e_s‖ := by
          simp [Real.norm_eq_abs, spatialFDerivHolderL_apply]
      _ ≤ ‖spatialFDerivHolderL hα1 u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
            spatialFDerivHolderL hα1 u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q))‖ *
            ‖e_s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖spatialFDerivHolderL hα1 u‖ * dist p q ^ (α : ℝ)) * 1 := by
          refine mul_le_mul ?_ he_norm.le (norm_nonneg _) (by positivity)
          rw [← hshift_dist θ]
          simpa [dist_eq_norm, coe_nnNorm] using
            (spatialFDerivHolderL hα1 u).holderWith_nnnorm.dist_le _ _
      _ = ‖spatialFDerivHolderL hα1 u‖ * dist p q ^ (α : ℝ) := mul_one _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ _ ↦ (hg_d θ).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg01 : g 1 - g 0 = (u (slabMk (p.val.space + h • e_s) (slabTime p)) - u p) -
      (u (slabMk (q.val.space + h • e_s) (slabTime q)) - u q) := by
    dsimp only [g]; simp [slabMk_space_slabTime]; ring
  rw [hg01, sub_zero, Real.norm_eq_abs] at hmvt
  simp only [Real.norm_eq_abs, abs_one, mul_one] at hmvt
  have heq : diffQuotSpatial s h u p - diffQuotSpatial s h u q = h⁻¹ *
      ((u (slabMk (p.val.space + h • e_s) (slabTime p)) - u p) -
       (u (slabMk (q.val.space + h • e_s) (slabTime q)) - u q)) := by
    rw [diffQuotSpatial_apply, diffQuotSpatial_apply]; ring
  rw [heq, abs_mul, abs_inv]
  have hdiv := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))
  simpa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), e_s] using hdiv

private lemma norm_spatialFDeriv_diffQuotSpatial_le {α : ℝ≥0}
    {τ : ℝ} (hτ : 0 < τ) (s : Fin n) {h : ℝ} (hh : h ≠ 0)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    ‖spatialFDerivL (diffQuotSpatial s h u) p‖ ≤
      ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [Real.norm_eq_abs, spatialFDerivL_diffQuotSpatial]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ : ℝ ↦ spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) v)
    (f' := fun θ : ℝ ↦ h * spatialSecondFDerivL u
      (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s v)
    (s := Icc 0 1)
    (C := |h| * (‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * ‖v‖))
    (fun θ _ ↦ by
      have hline : HasDerivAt (fun τ : ℝ ↦ p.val.space + (τ * h) • e_s) (h • e_s) θ := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ * h) h θ :=
          by simpa using (hasDerivAt_id θ).mul_const h
        simpa using (h1.smul_const e_s).const_add p.val.space
      have h_clm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp
        (p.val.space + (θ * h) • e_s)
        (u.hasSpatialSecondFDerivAt (slabTime p) (p.val.space + (θ * h) • e_s))
      have hd := h_clm.comp_hasDerivAt θ hline
      have hde : ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)))) (h • e_s) =
          h * spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s v := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_smul,
          smul_eq_mul]
      exact (hd.congr_deriv hde).hasDerivWithinAt)
    (fun θ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
      calc |spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s v|
          = ‖spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s v‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p))‖ *
              ‖e_s‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * 1 * ‖v‖ := by
            gcongr
            · rw [← HolderSpace.toBoundedContinuousFunction_apply]
              exact (spatialSecondFDerivL u).toBoundedContinuousFunction.norm_coe_le_norm _
            · exact he_norm.le
        _ = ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ * ‖v‖ := by ring)
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [zero_mul, zero_smul, add_zero, slabMk_space_slabTime, one_mul, sub_zero,
    Real.norm_eq_abs, abs_one, mul_one] at hmvt
  rw [abs_mul, abs_inv]
  have hdiv := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))
  simpa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), e_s] using hdiv

private lemma holder_spatialFDeriv_diffQuotSpatial_le {α : ℝ≥0}
    {τ : ℝ} (hτ : 0 < τ) (s : Fin n) {h : ℝ} (hh : h ≠ 0)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p q : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    ‖spatialFDerivL (diffQuotSpatial s h u) p -
        spatialFDerivL (diffQuotSpatial s h u) q‖ ≤
      ‖spatialSecondFDerivL u‖ * dist p q ^ (α : ℝ) := by
  let e_s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single s 1
  have he_norm : ‖e_s‖ = 1 := by simp [e_s]
  have hshift_dist : ∀ θ : ℝ,
      dist (slabMk (p.val.space + (θ * h) • e_s) (slabTime p))
           (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) = dist p q := fun θ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, ParabolicSpaceTime.dist_eq, ParabolicSpaceTime.dist_eq,
      space_slabMk, space_slabMk, time_slabMk, time_slabMk, dist_eq_norm, dist_eq_norm]
    congr 2
    · rw [show (p.val.space + (θ * h) • e_s) - (q.val.space + (θ * h) • e_s) =
          p.val.space - q.val.space by abel]
    · simp only [coe_slabTime]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply, spatialFDerivL_diffQuotSpatial,
    spatialFDerivL_diffQuotSpatial]
  let g : ℝ → ℝ := fun θ ↦
    spatialFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) v -
    spatialFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) v
  let g' : ℝ → ℝ := fun θ ↦ h * (
    spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s v -
    spatialSecondFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) e_s v)
  have hg_d : ∀ θ, HasDerivAt g (g' θ) θ := fun θ ↦ by
    have hp_l : HasDerivAt (fun τ : ℝ ↦ p.val.space + (τ * h) • e_s) (h • e_s) θ := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ * h) h θ := by simpa using (hasDerivAt_id θ).mul_const h
      simpa using (h1.smul_const e_s).const_add p.val.space
    have hq_l : HasDerivAt (fun τ : ℝ ↦ q.val.space + (τ * h) • e_s) (h • e_s) θ := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ * h) h θ := by simpa using (hasDerivAt_id θ).mul_const h
      simpa using (h1.smul_const e_s).const_add q.val.space
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp
      (p.val.space + (θ * h) • e_s)
      (u.hasSpatialSecondFDerivAt (slabTime p) (p.val.space + (θ * h) • e_s))).comp_hasDerivAt
      θ hp_l
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp
      (q.val.space + (θ * h) • e_s)
      (u.hasSpatialSecondFDerivAt (slabTime q) (q.val.space + (θ * h) • e_s))).comp_hasDerivAt
      θ hq_l
    have hsub := h1.sub h2
    have heq' : ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)))) (h • e_s) -
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (spatialSecondFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)))) (h • e_s) =
        g' θ := by
      dsimp only [g']
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_smul,
        smul_eq_mul]
      ring
    exact hsub.congr_deriv heq'
  have hg_bd : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖g' θ‖ ≤ |h| * (‖spatialSecondFDerivL u‖ * dist p q ^ (α : ℝ) * ‖v‖) := fun θ _ ↦ by
    rw [Real.norm_eq_abs]; dsimp only [g']; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    calc |spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) e_s v -
          spatialSecondFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q)) e_s v|
        = ‖(spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
            spatialSecondFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q))) e_s v‖ := by
          simp [Real.norm_eq_abs]
      _ ≤ ‖spatialSecondFDerivL u (slabMk (p.val.space + (θ * h) • e_s) (slabTime p)) -
            spatialSecondFDerivL u (slabMk (q.val.space + (θ * h) • e_s) (slabTime q))‖ *
            ‖e_s‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ (‖spatialSecondFDerivL u‖ * dist p q ^ (α : ℝ)) * 1 * ‖v‖ := by
          gcongr
          · rw [← hshift_dist θ]
            simpa [dist_eq_norm, coe_nnNorm] using
              (spatialSecondFDerivL u).holderWith_nnnorm.dist_le _ _
          · exact he_norm.le
      _ = ‖spatialSecondFDerivL u‖ * dist p q ^ (α : ℝ) * ‖v‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ _ ↦ (hg_d θ).hasDerivWithinAt) hg_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg01 : g 1 - g 0 =
      (spatialFDerivL u (slabMk (p.val.space + h • e_s) (slabTime p)) v - spatialFDerivL u p v) -
      (spatialFDerivL u (slabMk (q.val.space + h • e_s) (slabTime q)) v -
        spatialFDerivL u q v) := by
    dsimp only [g]; simp [slabMk_space_slabTime]; ring
  rw [hg01, sub_zero, Real.norm_eq_abs] at hmvt
  simp only [Real.norm_eq_abs, abs_one, mul_one] at hmvt
  have heq : h⁻¹ * (spatialFDerivL u (slabMk (p.val.space + h • e_s) (slabTime p)) v -
        spatialFDerivL u p v) -
      h⁻¹ * (spatialFDerivL u (slabMk (q.val.space + h • e_s) (slabTime q)) v -
        spatialFDerivL u q v) = h⁻¹ * (g 1 - g 0) := by
    rw [hg01]; ring
  rw [heq, hg01, abs_mul, abs_inv]
  have hdiv := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))
  simpa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), e_s] using hdiv

/-- Uniform `HolderSpace α` bound on `valueHolderL (diffQuotSpatial s h u)` and
`spatialFDerivHolderL (diffQuotSpatial s h u)` for `u ∈ ParabolicC2HolderSpace α`. -/
lemma norm_diffQuotSpatial_holder_bounds {α : ℝ≥0} (hα1 : α ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (s : Fin n) {h : ℝ} (hh : h ≠ 0)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    (∀ p, |diffQuotSpatial s h u p| ≤ ‖spatialFDerivL u‖) ∧
    (∀ p q, |diffQuotSpatial s h u p - diffQuotSpatial s h u q| ≤
      ‖spatialFDerivHolderL hα1 u‖ * dist p q ^ (α : ℝ)) ∧
    (∀ p, ‖spatialFDerivL (diffQuotSpatial s h u) p‖ ≤
      ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖) ∧
    (∀ p q, ‖spatialFDerivL (diffQuotSpatial s h u) p -
        spatialFDerivL (diffQuotSpatial s h u) q‖ ≤
      ‖spatialSecondFDerivL u‖ * dist p q ^ (α : ℝ)) :=
  ⟨norm_diffQuotSpatial_le hτ s hh u, holder_diffQuotSpatial_le hα1 hτ s hh u,
    norm_spatialFDeriv_diffQuotSpatial_le hτ s hh u,
    holder_spatialFDeriv_diffQuotSpatial_le hτ s hh u⟩

private lemma exists_bound_of_compactSupport_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F}
    (hcs : HasCompactSupport f) (hc : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc
  exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩

/-- Lifts a `C^∞` compactly supported spatial function `χ : ℝⁿ → ℝ` to a time-independent element
of `ParabolicC2HolderSpace α (Euc n) ℝ hτ` with `0 < α ≤ 1`. -/
def constTimeSmoothParabolicC2 {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {a b : ℝ} (hab : a < b) {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ_cd : ContDiff ℝ 3 χ) (hχ_cs : HasCompactSupport χ) :
    { w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab //
      (∀ p, w p = χ p.val.space) ∧
      (∀ p, spatialFDerivL w p = fderiv ℝ χ p.val.space) ∧
      (∀ p, spatialSecondFDerivL w p = fderiv ℝ (fderiv ℝ χ) p.val.space) ∧
      timeDerivL w = 0 } := by
  have h1_cd : ContDiff ℝ 2 (fderiv ℝ χ) := hχ_cd.fderiv_right (m := 2) (by decide)
  have h1_cs : HasCompactSupport (fderiv ℝ χ) := hχ_cs.fderiv ℝ
  have h2_cd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := h1_cd.fderiv_right (m := 1) (by decide)
  have h2_cs : HasCompactSupport (fderiv ℝ (fderiv ℝ χ)) := h1_cs.fderiv ℝ
  have h3_cd : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ χ))) :=
    (h2_cd.fderiv_right (m := 0) (by decide)).continuous
  have h3_cs : HasCompactSupport (fderiv ℝ (fderiv ℝ (fderiv ℝ χ))) := h2_cs.fderiv ℝ
  let hb0 := exists_bound_of_compactSupport_norm hχ_cs hχ_cd.continuous
  let hb1 := exists_bound_of_compactSupport_norm h1_cs h1_cd.continuous
  let hb2 := exists_bound_of_compactSupport_norm h2_cs h2_cd.continuous
  let hb3 := exists_bound_of_compactSupport_norm h3_cs h3_cd
  let M₀ := Classical.choose hb0
  let M₁ := Classical.choose hb1
  let M₂ := Classical.choose hb2
  let M₃ := Classical.choose hb3
  have hM₂ : 0 ≤ M₂ := (Classical.choose_spec hb2).1
  have hM₃ : 0 ≤ M₃ := (Classical.choose_spec hb3).1
  have h0 : ∀ x, |χ x| ≤ M₀ := fun x ↦ by
    simpa [Real.norm_eq_abs] using (Classical.choose_spec hb0).2 x
  have h1 : ∀ x, ‖fderiv ℝ χ x‖ ≤ M₁ := (Classical.choose_spec hb1).2
  have h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ M₂ := (Classical.choose_spec hb2).2
  have h3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ)) x‖ ≤ M₃ := (Classical.choose_spec hb3).2
  let u_bcf : slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ χ p.val.space)
      (hχ_cd.continuous.comp lipschitzWith_slabSpace.continuous) M₀ fun p ↦ by
        rw [Real.norm_eq_abs]; exact h0 p.val.space
  let ux_bcf : slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ fderiv ℝ χ p.val.space)
      (h1_cd.continuous.comp lipschitzWith_slabSpace.continuous) M₁ fun p ↦ h1 p.val.space
  let H₂ : ℝ := max (2 * M₂) M₃
  have hH₂ : 0 ≤ H₂ := le_trans (by positivity) (le_max_left _ _)
  let uxx_hs : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b)
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    mkSlabHolderOn hα hH₂ (fun y _ _ ↦ h2 y) fun y₁ t₁ _ y₂ t₂ _ ↦ by
      have hdist : ‖y₁ - y₂‖ ≤ parabolicDist (y₁, t₁) (y₂, t₂) := by
        rw [parabolicDist_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      by_cases hle : ‖y₁ - y₂‖ ≤ 1
      · have hlip : ‖fderiv ℝ (fderiv ℝ χ) y₁ - fderiv ℝ (fderiv ℝ χ) y₂‖ ≤ M₃ * ‖y₁ - y₂‖ :=
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun y _ ↦ h2_cd.differentiable one_ne_zero y)
            (fun y _ ↦ h3 y) (mem_univ y₂) (mem_univ y₁)
        have hrpow : ‖y₁ - y₂‖ ≤ ‖y₁ - y₂‖ ^ (α : ℝ) := by
          by_cases h0' : ‖y₁ - y₂‖ = 0
          · rw [h0', Real.zero_rpow (NNReal.coe_pos.mpr hα).ne']
          · exact (Real.rpow_one ‖y₁ - y₂‖).symm.trans_le
              (Real.rpow_le_rpow_of_exponent_ge
                (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0')) hle (by exact_mod_cast hα1))
        calc ‖fderiv ℝ (fderiv ℝ χ) y₁ - fderiv ℝ (fderiv ℝ χ) y₂‖
            ≤ M₃ * ‖y₁ - y₂‖ := hlip
          _ ≤ H₂ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
              mul_le_mul (le_max_right _ _)
                (hrpow.trans (Real.rpow_le_rpow (norm_nonneg _) hdist (NNReal.coe_nonneg α)))
                (norm_nonneg _) hH₂
      · push Not at hle
        have htri : ‖fderiv ℝ (fderiv ℝ χ) y₁ - fderiv ℝ (fderiv ℝ χ) y₂‖ ≤ 2 * M₂ :=
          (norm_sub_le _ _).trans (by linarith [h2 y₁, h2 y₂])
        have h1le : 1 ≤ parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
          Real.one_le_rpow (hle.le.trans hdist) (NNReal.coe_nonneg α)
        calc ‖fderiv ℝ (fderiv ℝ χ) y₁ - fderiv ℝ (fderiv ℝ χ) y₂‖
            ≤ 2 * M₂ * 1 := by linarith
          _ ≤ H₂ * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
              mul_le_mul (le_max_left _ _) h1le zero_le_one hH₂
  let w := ParabolicC2HolderSpace.mk (hab := hab) u_bcf ux_bcf uxx_hs 0
    (fun t x ↦ by
      have hfd := (hχ_cd.differentiable (by decide) x).hasFDerivAt
      simpa [u_bcf, ux_bcf] using hfd)
    (fun t x ↦ by
      have hfd := (h1_cd.differentiable (by decide) x).hasFDerivAt
      simpa [ux_bcf, uxx_hs, mkSlabHolderOn_apply] using hfd)
    (fun x t ↦ by
      simpa [timeExtension_def, u_bcf] using hasDerivWithinAt_const (t : ℝ) (Icc a b) (χ x))
  refine ⟨w, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · dsimp only [w]; rw [← valueL_apply, valueL_mk]; rfl
  · dsimp only [w]; rw [spatialFDerivL_mk]; rfl
  · dsimp only [w]; rw [spatialSecondFDerivL_mk, mkSlabHolderOn_apply]
  · dsimp only [w]; exact timeDerivL_mk _ _ _ _ _ _ _

end ParabolicC2Operations

end TauCeti.PDE
