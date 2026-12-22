module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.MatrixCone
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Parabolic 2-Jet Compactness, Concavity, and Differentiated PDEs

This module provides jet-space compactness, matrix symmetrization, first-order concavity,
second-difference mean-value and gradient-interpolation bounds, and differentiated parabolic
supersolution inequalities for the Evans–Krylov local oscillation contraction and `C^{2,β}`
estimate.

## Main declarations

* `TauCeti.PDE.parabolicJetSubset`, `TauCeti.PDE.isCompact_parabolicJetSubset`,
  `TauCeti.PDE.parabolicJetSubset_fin2_witness`: compact subset of `K_jet` consisting of symmetric,
  uniformly parabolic 2-jets, with nontrivial `n = 2` positive and negative witnesses.
* `TauCeti.PDE.exists_bound_and_lipschitz_on_compact`,
  `TauCeti.PDE.exists_jet_thickening_constants`: quantitative thickening and Lipschitz/derivative
  bounds on compact jet sets.
* `TauCeti.PDE.symPart`, `TauCeti.PDE.isUniformlyParabolic_symPart_of_close`,
  `TauCeti.PDE.fderiv_matrix_eq_sum_matrixPartialDeriv`, `TauCeti.PDE.concave_first_order_le`:
  matrix symmetrization, matrix partial-derivative expansion, and first-order concavity inequality.
* `TauCeti.PDE.second_diff_eq_quadForm_hessian`, `TauCeti.PDE.norm_gradient_sub_le_sqrt_time`,
  `TauCeti.PDE.norm_gradient_sub_le_rpow_time`, `TauCeti.PDE.norm_gradient_sub_space_le`,
  `TauCeti.PDE.abs_val_sub_space_le`, `TauCeti.PDE.abs_val_sub_time_le`: second-difference MVT and
  gradient/value interpolation bounds in space and time.
* `TauCeti.PDE.time_deriv_supersol_pde`, `TauCeti.PDE.second_diff_supersol_pde`: linearized
  parabolic supersolution inequalities for `M₀ + ∂_t u` and spatial second-difference quotients.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet5 (n : ℕ) := Euc n × ℝ × ℝ × Euc n × Mat n

variable {n : ℕ}

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by simp

private lemma natCast_ne_infty (k : ℕ) : (k : WithTop ℕ∞) ≠ ∞ := by simp

private lemma mat_basis_decomp (M : Mat n) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma euc_basis_decomp (v : Euc n) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_jet5_single_eq_matrixPartialDeriv
    {F : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ} {q : Jet5 n}
    (hF_diff : DifferentiableAt ℝ
      (fun p : Jet5 n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) q) (i j : Fin n) :
    fderiv ℝ (fun p : Jet5 n ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) q
        (0, 0, 0, 0, Matrix.single i j 1) =
      matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2 i j := by
  let F_flat : Jet5 n → ℝ := fun p ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  rw [matrixPartialDeriv_apply]
  have hmat : HasDerivAt (fun s : ℝ ↦ q.2.2.2.2 + s • Matrix.single i j (1 : ℝ))
      (Matrix.single i j 1) (0 : ℝ) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add q.2.2.2.2
    rwa [one_smul] at h
  have hline : HasDerivAt
      (fun s : ℝ ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2 + s • Matrix.single i j (1 : ℝ)))
      (0, 0, 0, 0, Matrix.single i j 1) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) q.1).prodMk ((hasDerivAt_const (0 : ℝ) q.2.1).prodMk
      ((hasDerivAt_const (0 : ℝ) q.2.2.1).prodMk
        ((hasDerivAt_const (0 : ℝ) q.2.2.2.1).prodMk hmat)))
  have hF' : HasFDerivAt F_flat (fderiv ℝ F_flat q)
      (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2 + (0 : ℝ) • Matrix.single i j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hF_diff.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℝ) hline).deriv.symm

/-! ### Compact uniformly parabolic jet subset and jet thickening -/

/-- The subset of `K_jet` consisting of jets with symmetric Hessian matrix and `(lam₀, Lam₀)`-
uniformly parabolic linearization `matrixPartialDeriv F`. -/
def parabolicJetSubset
    (K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (lam₀ Lam₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ) :=
  K_jet ∩ {q | q.2.2.2.2.IsSymm ∧
    IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2)}

/-- Membership characterization for `parabolicJetSubset`. -/
@[simp] theorem mem_parabolicJetSubset
    {K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ : ℝ}
    {q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ} :
    q ∈ parabolicJetSubset K_jet F lam₀ Lam₀ ↔
      q ∈ K_jet ∧ q.2.2.2.2.IsSymm ∧
        IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2) := by
  rfl

/-- `parabolicJetSubset` is a subset of `K_jet`. -/
theorem parabolicJetSubset_subset
    (K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (lam₀ Lam₀ : ℝ) :
    parabolicJetSubset K_jet F lam₀ Lam₀ ⊆ K_jet :=
  Set.inter_subset_left

/-- Concrete nontrivial (`n = 2`) positive and negative witnesses for `parabolicJetSubset` with the
heat operator `F _ _ _ _ R = Matrix.trace R`: the zero-Hessian jet belongs to
`parabolicJetSubset Set.univ F (1 / 2) 2`, whereas a jet with a nonsymmetric `2 × 2` Hessian does
not. -/
theorem parabolicJetSubset_fin2_witness :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ _ _ R ↦ Matrix.trace R
    ((0, 0, 0, 0, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
        parabolicJetSubset Set.univ F (1 / 2) 2) ∧
      ((0, 0, 0, 0, Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0) ∉
        parabolicJetSubset Set.univ F (1 / 2) 2) := by
  intro F
  refine ⟨?_, ?_⟩
  · rw [mem_parabolicJetSubset]
    refine ⟨Set.mem_univ _, Matrix.isSymm_zero, ?_⟩
    have htr : matrixPartialDeriv (F 0 0 0 0) (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      matrixPartialDeriv_trace_mul (A := 1) (fun M ↦ by
        simp [F, Matrix.trace, Matrix.one_apply]) 0
    rw [htr]
    simpa only [one_smul] using
      isUniformlyParabolicMatrix_smul_one (n := 2) (c := 1) (by norm_num) (by norm_num)
        (by norm_num)
  · rw [mem_parabolicJetSubset]
    intro ⟨_, hsym, _⟩
    have h01 := hsym.apply (0 : Fin 2) (1 : Fin 2)
    norm_num at h01

/-- A real-valued function on a real normed space that is `C^1` at every point of a compact set `K`
is bounded and Lipschitz on `K` with nonnegative constants. -/
theorem exists_bound_and_lipschitz_on_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {G : E → ℝ} (hK : IsCompact K)
    (hG : ∀ q ∈ K, ContDiffAt ℝ (1 : ℕ) G q) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ q ∈ K, |G q| ≤ M) ∧
      ∀ q₁ ∈ K, ∀ q₂ ∈ K, |G q₁ - G q₂| ≤ L * ‖q₁ - q₂‖ := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn fun q hq ↦
    (hG q hq).continuousAt.continuousWithinAt
  have hloc : LocallyLipschitzOn K G := fun q hq ↦ by
    obtain ⟨L₀, t, ht, hlip⟩ := (hG q hq).exists_lipschitzOnWith
    exact ⟨L₀, t, nhdsWithin_le_nhds ht, hlip⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨max M₀ 0, L, le_max_right _ _, L.coe_nonneg,
    fun q hq ↦ (Real.norm_eq_abs _).symm.trans_le ((hM₀ q hq).trans (le_max_left _ _)),
    fun q₁ hq₁ q₂ hq₂ ↦ by simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul q₁ hq₁ q₂ hq₂⟩

private lemma continuousOn_matrixPartialDeriv_local {Ω : Set (Jet5 n)}
    {F : Euc n → ℝ → ℝ → Euc n → Mat n → ℝ} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω) :
    ContinuousOn
      (fun q : Jet5 n ↦ matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2) Ω := by
  let F_flat : Jet5 n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  let dir : Jet5 n := (0, 0, 0, 0, Matrix.single i j 1)
  have heval : ContinuousOn (fun q ↦ fderiv ℝ F_flat q dir) Ω := fun q hq ↦
    (((hF q hq).contDiffAt (hΩ.mem_nhds hq)).fderiv_right (m := 0) (by simp)).clm_apply
      contDiffAt_const |>.continuousAt.continuousWithinAt
  refine heval.congr fun q hq ↦ ?_
  exact (fderiv_jet5_single_eq_matrixPartialDeriv
    (((hF q hq).contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)) i j).symm

/-- `parabolicJetSubset K_jet F lam₀ Lam₀` is compact whenever `K_jet ⊆ Ω_jet` is compact and
`F` is smooth on the open set `Ω_jet`. -/
theorem isCompact_parabolicJetSubset
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ : ℝ}
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet) :
    IsCompact (parabolicJetSubset K_jet F lam₀ Lam₀) := by
  have hct : Continuous (fun M : Mat n ↦ M.transpose) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  have hcm : Continuous (fun q : Jet5 n ↦ q.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hsym_cl : IsClosed {M : Mat n | M.IsSymm} := isClosed_eq hct continuous_id
  have hpar_cl : IsClosed {A : Mat n | IsUniformlyParabolicMatrix lam₀ Lam₀ A} := by
    by_cases hll : 0 < lam₀ ∧ lam₀ ≤ Lam₀
    · have heq : {A : Mat n | IsUniformlyParabolicMatrix lam₀ Lam₀ A} =
          {A : Mat n | A.IsSymm} ∩
            ⋂ ξ : Euc n, {A : Mat n | lam₀ * ‖ξ‖ ^ 2 ≤ quadForm A ξ ∧
              quadForm A ξ ≤ Lam₀ * ‖ξ‖ ^ 2} := by
        ext A; simp [isUniformlyParabolicMatrix_iff, hll.1, hll.2, quadForm_eq]
      rw [heq]
      refine hsym_cl.inter (isClosed_iInter fun ξ ↦ ?_)
      have hq : Continuous (fun A : Mat n ↦ quadForm A ξ) := by
        have hq_eq : (fun A : Mat n ↦ quadForm A ξ) =
            fun A ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j := funext fun A ↦ quadForm_eq A ξ
        rw [hq_eq]
        fun_prop
      exact (isClosed_le continuous_const hq).inter (isClosed_le hq continuous_const)
    · have hempty : {A : Mat n | IsUniformlyParabolicMatrix lam₀ Lam₀ A} = ∅ := by
        ext A; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hll ⟨(isUniformlyParabolicMatrix_iff.mp h).1,
          (isUniformlyParabolicMatrix_iff.mp h).2.1⟩
      rw [hempty]; exact isClosed_empty
  have hG : ContinuousOn
      (fun q : Jet5 n ↦ matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2) K_jet :=
    (continuousOn_matrixPartialDeriv_local hΩ hF_sm).mono hK_sub
  have hcl1 : IsClosed (K_jet ∩ {q : Jet5 n |
      IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2)}) :=
    hG.preimage_isClosed_of_isClosed hK_jet.isClosed hpar_cl
  have hcl : IsClosed (parabolicJetSubset K_jet F lam₀ Lam₀) := by
    have heq : parabolicJetSubset K_jet F lam₀ Lam₀ =
        (K_jet ∩ {q : Jet5 n | IsUniformlyParabolicMatrix lam₀ Lam₀
          (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2)}) ∩
        {q : Jet5 n | q.2.2.2.2.IsSymm} := by
      ext q; simp only [mem_parabolicJetSubset, mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact hcl1.inter (hsym_cl.preimage hcm)
  exact hK_jet.of_isClosed_subset hcl (parabolicJetSubset_subset K_jet F lam₀ Lam₀)

/-- Quantitative thickening of a compact subset `K_p ⊆ Ω_jet`: uniform radius `ρ_jet > 0` and
Lipschitz/derivative constants `L_F, L_DF ≥ 0` for `F` and `matrixPartialDeriv F`. -/
theorem exists_jet_thickening_constants
    {Ω_jet K_p : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hΩ : IsOpen Ω_jet) (hK_p : IsCompact K_p) (hK_sub : K_p ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet) :
    ∃ (ρ_jet L_F L_DF : ℝ), 0 < ρ_jet ∧ 0 ≤ L_F ∧ 0 ≤ L_DF ∧
      ∀ q ∈ K_p,
        (∀ q' : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
            Matrix (Fin n) (Fin n) ℝ, dist q' q ≤ ρ_jet →
          q' ∈ Ω_jet ∧
          |F q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2 -
            F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2| ≤ L_F * dist q' q ∧
          ‖matrixPartialDeriv (F q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1) q'.2.2.2.2 -
            matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2‖ ≤
              L_DF * dist q' q) ∧
        |fderiv ℝ (fun p : _ × _ × _ × _ × _ ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          q (0, 1, 0, 0, 0)| ≤ L_F ∧
        |fderiv ℝ (fun p : _ × _ × _ × _ × _ ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          q (0, 0, 1, 0, 0)| ≤ L_F ∧
        ‖∑ i : Fin n,
          (fderiv ℝ (fun p : _ × _ × _ × _ × _ ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
            q (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
            EuclideanSpace.single i (1 : ℝ)‖ ≤ L_F := by
  let F_flat : Jet5 n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  by_cases hne : K_p.Nonempty
  · have hrad : ∀ q ∈ K_p, ∃ r > 0, closedBall q (2 * r) ⊆ Ω_jet := by
      intro q hq
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ q (hK_sub hq)
      refine ⟨δ / 3, by linarith, fun p hp ↦ hball ?_⟩
      rw [mem_ball]; rw [mem_closedBall] at hp; linarith
    choose r hr_pos hr_sub using fun q : K_p ↦ hrad q.val q.property
    have hcov : K_p ⊆ ⋃ q : K_p, ball q.val (r q) := fun q hq ↦
      mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hr_pos ⟨q, hq⟩)⟩
    obtain ⟨S, hS_cov⟩ := hK_p.elim_finite_subcover (fun q : K_p ↦ ball q.val (r q))
      (fun _ ↦ isOpen_ball) hcov
    have hS_ne : S.Nonempty := by
      rcases hne with ⟨q₀, hq₀⟩
      obtain ⟨s, hs, _⟩ := mem_iUnion₂.mp (hS_cov hq₀)
      exact ⟨s, hs⟩
    let ρ_jet : ℝ := S.inf' hS_ne (fun q ↦ r q)
    have hρ_pos : 0 < ρ_jet := (Finset.lt_inf'_iff hS_ne).mpr fun q _ ↦ hr_pos q
    let K_thick : Set (Jet5 n) := ⋃ q ∈ S, closedBall q.val (2 * r q)
    have hKt_cpt : IsCompact K_thick :=
      S.isCompact_biUnion fun q _ ↦ isCompact_closedBall q.val (2 * r q)
    have hKt_sub : K_thick ⊆ Ω_jet := by
      intro p hp
      obtain ⟨q, _, hqp⟩ := mem_iUnion₂.mp hp
      exact hr_sub q hqp
    have hdir_cd : ∀ dir : Jet5 n, ∀ p ∈ K_thick,
        ContDiffAt ℝ (1 : ℕ) (fun q ↦ fderiv ℝ F_flat q dir) p := fun dir p hp ↦
      ((((hF_sm p (hKt_sub hp)).contDiffAt (hΩ.mem_nhds (hKt_sub hp))).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiffAt_const).of_le (natCast_le_infty 1)
    obtain ⟨_, L_1, _, hL1_nn, _, hL1_lip⟩ := exists_bound_and_lipschitz_on_compact hKt_cpt
      fun p hp ↦ ((hF_sm p (hKt_sub hp)).contDiffAt (hΩ.mem_nhds (hKt_sub hp))).of_le
        (natCast_le_infty 1)
    obtain ⟨M_t, _, hMt_nn, _, hMt_bd, _⟩ := exists_bound_and_lipschitz_on_compact hKt_cpt
      (hdir_cd (0, 1, 0, 0, 0))
    obtain ⟨M_z, _, hMz_nn, _, hMz_bd, _⟩ := exists_bound_and_lipschitz_on_compact hKt_cpt
      (hdir_cd (0, 0, 1, 0, 0))
    have hMp_ex : ∀ i : Fin n, ∃ M ≥ 0, ∀ p ∈ K_thick,
        |fderiv ℝ F_flat p (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)| ≤ M := fun i ↦ by
      obtain ⟨M, _, hM0, _, hM_bd, _⟩ := exists_bound_and_lipschitz_on_compact hKt_cpt
        (hdir_cd (0, 0, 0, EuclideanSpace.single i 1, 0))
      exact ⟨M, hM0, hM_bd⟩
    choose M_p hMp_nn hMp_bd using hMp_ex
    have hLij_ex : ∀ i j : Fin n, ∃ L ≥ 0, ∀ q₁ ∈ K_thick, ∀ q₂ ∈ K_thick,
        |fderiv ℝ F_flat q₁ (0, 0, 0, 0, Matrix.single i j 1) -
          fderiv ℝ F_flat q₂ (0, 0, 0, 0, Matrix.single i j 1)| ≤ L * ‖q₁ - q₂‖ := fun i j ↦ by
      obtain ⟨_, L, _, hL0, _, hL_lip⟩ := exists_bound_and_lipschitz_on_compact hKt_cpt
        (hdir_cd (0, 0, 0, 0, Matrix.single i j 1))
      exact ⟨L, hL0, hL_lip⟩
    choose L_ij hLij_nn hLij_lip using hLij_ex
    let L_F : ℝ := max (max L_1 M_t) (max M_z (∑ i : Fin n, M_p i))
    let L_DF : ℝ := ∑ i : Fin n, ∑ j : Fin n, L_ij i j
    have hLF_nn : 0 ≤ L_F := (hL1_nn.trans (le_max_left _ _)).trans (le_max_left _ _)
    have hLDF_nn : 0 ≤ L_DF :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hLij_nn i j
    refine ⟨ρ_jet, L_F, L_DF, hρ_pos, hLF_nn, hLDF_nn, fun q hq ↦ ?_⟩
    obtain ⟨q₀, hq₀S, hqq₀⟩ := mem_iUnion₂.mp (hS_cov hq)
    have hq_in_B : q ∈ closedBall q₀.val (2 * r q₀) := by
      rw [mem_closedBall]; rw [mem_ball] at hqq₀; linarith [hr_pos q₀]
    have hq_Kt : q ∈ K_thick := subset_biUnion_of_mem hq₀S hq_in_B
    refine ⟨fun q' hdist ↦ ?_,
      (hMt_bd q hq_Kt).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (hMz_bd q hq_Kt).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
    · have hq'_in_B : q' ∈ closedBall q₀.val (2 * r q₀) := by
        rw [mem_closedBall]
        have hρ_le : ρ_jet ≤ r q₀ := Finset.inf'_le (fun s ↦ r s) hq₀S
        rw [mem_ball] at hqq₀
        linarith [dist_triangle q' q q₀.val]
      have hq'_Kt : q' ∈ K_thick := subset_biUnion_of_mem hq₀S hq'_in_B
      have hq'_Ω : q' ∈ Ω_jet := hKt_sub hq'_Kt
      have hq_Ω : q ∈ Ω_jet := hK_sub hq
      refine ⟨hq'_Ω, ?_, ?_⟩
      · calc |F_flat q' - F_flat q|
            ≤ L_1 * ‖q' - q‖ := hL1_lip q' hq'_Kt q hq_Kt
          _ ≤ L_F * dist q' q := by
              rw [dist_eq_norm]
              exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
                (norm_nonneg _)
      · rw [Matrix.norm_le_iff (mul_nonneg hLDF_nn dist_nonneg)]
        intro i j
        rw [Matrix.sub_apply, Real.norm_eq_abs,
          ← fderiv_jet5_single_eq_matrixPartialDeriv
            (((hF_sm q' hq'_Ω).contDiffAt (hΩ.mem_nhds hq'_Ω)).differentiableAt (by simp)) i j,
          ← fderiv_jet5_single_eq_matrixPartialDeriv
            (((hF_sm q hq_Ω).contDiffAt (hΩ.mem_nhds hq_Ω)).differentiableAt (by simp)) i j]
        have hle_ij : L_ij i j ≤ L_DF :=
          (Finset.single_le_sum (fun b _ ↦ hLij_nn i b) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hLij_nn a b)
              (Finset.mem_univ i))
        calc |fderiv ℝ F_flat q' (0, 0, 0, 0, Matrix.single i j 1) -
                fderiv ℝ F_flat q (0, 0, 0, 0, Matrix.single i j 1)|
            ≤ L_ij i j * ‖q' - q‖ := hLij_lip i j q' hq'_Kt q hq_Kt
          _ ≤ L_DF * dist q' q := by
              rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hle_ij (norm_nonneg _)
    · calc ‖∑ i : Fin n,
              (fderiv ℝ F_flat q (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
                EuclideanSpace.single i (1 : ℝ)‖
          ≤ ∑ i : Fin n,
              ‖(fderiv ℝ F_flat q (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
                EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, M_p i := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
              exact hMp_bd i q hq_Kt
        _ ≤ L_F := (le_max_right _ _).trans (le_max_right _ _)
  · refine ⟨1, 0, 0, zero_lt_one, le_rfl, le_rfl, fun q hq ↦ (hne ⟨q, hq⟩).elim⟩

/-! ### Symmetrization and first-order concavity inequality -/

/-- Symmetric part `½ (A + Aᵀ)` of a square real matrix. -/
def symPart (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := (2⁻¹ : ℝ) • (A + Aᵀ)

/-- Defining formula for `symPart`. -/
theorem symPart_def (A : Matrix (Fin n) (Fin n) ℝ) : symPart A = (2⁻¹ : ℝ) • (A + Aᵀ) := by rfl

/-- Entry formula for `symPart`. -/
@[simp] theorem symPart_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symPart A i j = (2⁻¹ : ℝ) * (A i j + A j i) := by rfl

/-- The symmetric part of the zero matrix is zero. -/
@[simp] theorem symPart_zero : symPart (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Taking the symmetric part is invariant under transposition. -/
@[simp] theorem symPart_transpose (A : Matrix (Fin n) (Fin n) ℝ) : symPart Aᵀ = symPart A := by
  ext i j; simp [add_comm]

/-- The symmetric part of a symmetric matrix is the matrix itself. -/
theorem symPart_eq_self_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symPart A = A := by
  ext i j; simp only [symPart_apply, hA.apply j i]; ring

/-- `symPart A` is symmetric. -/
theorem symPart_isSymm (A : Matrix (Fin n) (Fin n) ℝ) : (symPart A).IsSymm := by
  ext i j; simp only [transpose_apply, symPart_apply]; ring

/-- Frobenius inner product with a symmetric matrix depends only on `symPart`. -/
theorem sum_symPart_mul_of_isSymm (A H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) :
    ∑ i : Fin n, ∑ j : Fin n, symPart A i j * H i j =
      ∑ i : Fin n, ∑ j : Fin n, A i j * H i j := by
  have hT : ∑ i : Fin n, ∑ j : Fin n, A j i * H i j =
      ∑ i : Fin n, ∑ j : Fin n, A i j * H i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hH.apply j i]
  have hadd : ∑ i : Fin n, ∑ j : Fin n, symPart A i j * H i j =
      (2⁻¹ : ℝ) * ((∑ i, ∑ j, A i j * H i j) + (∑ i, ∑ j, A j i * H i j)) := by
    simp only [symPart_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hadd, hT]; ring

/-- Quadratic form of `symPart A` equals the quadratic form of `A`. -/
theorem quadForm_symPart (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadForm (symPart A) ξ = quadForm A ξ := by
  have h1 : quadForm (symPart A) ξ = ∑ i, ∑ j, symPart A i j * (rankOne ξ) i j := by
    simp only [quadForm_eq, rankOne_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : quadForm A ξ = ∑ i, ∑ j, A i j * (rankOne ξ) i j := by
    simp only [quadForm_eq, rankOne_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_symPart_mul_of_isSymm A (rankOne ξ) (rankOne_isSymm ξ), h2]

/-- In dimension `n > 0`, perturbing a `(lam₀, Lam₀)`-uniformly parabolic matrix by at most
`lam₀ / (2 n²)` in elementwise norm yields a `(lam₀ / 2, Lam₀ + lam₀ / 2)`-uniformly parabolic
symmetrization. -/
theorem isUniformlyParabolic_symPart_of_close {lam₀ Lam₀ : ℝ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hB : IsUniformlyParabolicMatrix lam₀ Lam₀ B)
    (hclose : ‖A - B‖ ≤ lam₀ / (2 * (n : ℝ) ^ 2)) :
    IsUniformlyParabolicMatrix (lam₀ / 2) (Lam₀ + lam₀ / 2) (symPart A) := by
  obtain ⟨hlam, hLam, _, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hB
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine isUniformlyParabolicMatrix_iff.mpr
    ⟨half_pos hlam, by linarith, symPart_isSymm A, fun ξ ↦ ?_⟩
  have hqA : ∑ i, ∑ j, symPart A i j * ξ i * ξ j = quadForm A ξ := by
    rw [← quadForm_eq, quadForm_symPart]
  have hqB : ∑ i, ∑ j, B i j * ξ i * ξ j = quadForm B ξ := (quadForm_eq B ξ).symm
  have hdiff : |quadForm A ξ - quadForm B ξ| ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := by
    have hsub : quadForm A ξ - quadForm B ξ = ∑ i, ∑ j, (A - B) i j * ξ i * ξ j := by
      simp only [quadForm_eq, ← Finset.sum_sub_distrib, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub]
    calc |∑ i : Fin n, ∑ j : Fin n, (A - B) i j * ξ i * ξ j|
        ≤ ∑ i : Fin n, |∑ j : Fin n, (A - B) i j * ξ i * ξ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(A - B) i j * ξ i * ξ j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (lam₀ / (2 * (n : ℝ) ^ 2)) * ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hab : |(A - B) i j| ≤ lam₀ / (2 * (n : ℝ) ^ 2) :=
              (Matrix.norm_apply_le_norm (A - B)).trans hclose
            have hξi : |ξ i| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
            have hξj : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
            have hc0 : 0 ≤ lam₀ / (2 * (n : ℝ) ^ 2) := by positivity
            rw [abs_mul, abs_mul, sq]
            exact (mul_le_mul (mul_le_mul hab hξi (abs_nonneg _) hc0) hξj (abs_nonneg _)
              (mul_nonneg hc0 (norm_nonneg _))).trans_eq (by ring)
      _ = (lam₀ / 2) * ‖ξ‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  rw [hqA]
  rcases abs_le.mp hdiff with ⟨hd1, hd2⟩
  have hqξ := hquad ξ
  rw [hqB] at hqξ
  exact ⟨by linarith [hqξ.1], by linarith [hqξ.2]⟩

/-- Fréchet derivative of a differentiable real-valued function on `n × n` matrices expressed via
`matrixPartialDeriv`. -/
theorem fderiv_matrix_eq_sum_matrixPartialDeriv {G : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hG : DifferentiableAt ℝ G R)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ G R H = ∑ i : Fin n, ∑ j : Fin n, matrixPartialDeriv G R i j * H i j := by
  conv_lhs => rw [mat_basis_decomp H]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, matrixPartialDeriv_apply]
  have hline : HasDerivAt (fun s : ℝ ↦ R + s • Matrix.single i j (1 : ℝ))
      (Matrix.single i j 1) (0 : ℝ) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single i j (1 : ℝ))).const_add R
    rwa [one_smul] at h
  have hG' : HasFDerivAt G (fderiv ℝ G R) (R + (0 : ℝ) • Matrix.single i j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hG.hasFDerivAt
  have hderiv : deriv (fun s : ℝ ↦ G (R + s • Matrix.single i j (1 : ℝ))) 0 =
      fderiv ℝ G R (Matrix.single i j 1) :=
    (hG'.comp_hasDerivAt (0 : ℝ) hline).deriv
  rw [hderiv]

/-- First-order concavity inequality at a symmetric matrix `R` for a real-valued function
differentiable at `R` and concave along the segment to a symmetric matrix `R'`. -/
theorem concave_first_order_le {G : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {R R' : Matrix (Fin n) (Fin n) ℝ}
    (hG : DifferentiableAt ℝ G R) (hR : R.IsSymm) (hR' : R'.IsSymm)
    (hconc : ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - θ) * G R + θ * G R' ≤ G ((1 - θ) • R + θ • R')) :
    G R' - G R ≤ ∑ i : Fin n, ∑ j : Fin n, symPart (matrixPartialDeriv G R) i j * (R' - R) i j := by
  have hdiff_symm : (R' - R).IsSymm := hR'.sub hR
  rw [sum_symPart_mul_of_isSymm _ _ hdiff_symm, ← fderiv_matrix_eq_sum_matrixPartialDeriv hG]
  have hline : HasDerivAt (fun θ : ℝ ↦ R + θ • (R' - R)) (R' - R) (0 : ℝ) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (R' - R)).const_add R
    rwa [one_smul] at h
  have hG' : HasFDerivAt G (fderiv ℝ G R) (R + (0 : ℝ) • (R' - R)) := by
    simpa only [zero_smul, add_zero] using hG.hasFDerivAt
  have hcomp : HasDerivAt (fun θ : ℝ ↦ G (R + θ • (R' - R))) (fderiv ℝ G R (R' - R)) (0 : ℝ) :=
    hG'.comp_hasDerivAt (0 : ℝ) hline
  have htend : Tendsto (fun θ : ℝ ↦ (G (R + θ • (R' - R)) - G R) / θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ G R (R' - R))) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have h2 : Tendsto (fun θ : ℝ ↦ θ⁻¹ • (G (R + (0 + θ) • (R' - R)) - G (R + (0 : ℝ) • (R' - R))))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ G R (R' - R))) :=
      h1.mono_left (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt hx)
    refine h2.congr fun θ ↦ ?_
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
  have hseg : (1 - θ) • R + θ • R' = R + θ • (R' - R) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hc := hconc θ ⟨hθ.1.le, hθ.2.le⟩
  rw [hseg] at hc
  rw [le_div_iff₀ hθ.1]
  linarith

/-! ### Directional calculus, second-difference MVT, and time-gradient interpolation -/

private lemma hasDerivAt_slice_line {f : Euc n → ℝ} {x v : Euc n} {s : ℝ}
    (hf : DifferentiableAt ℝ f (x + s • v)) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • v)) (⟪gradient f (x + s • v), v⟫) s := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
    have h := ((hasDerivAt_id' s).smul_const v).const_add x
    rwa [one_smul] at h
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt s hline
  have hinner : fderiv ℝ f (x + s • v) v = ⟪gradient f (x + s • v), v⟫ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rwa [hinner] at hcomp

private lemma fderiv_snd_eq_sum_hessianMatrix {f : Euc n → ℝ} {y : Euc n} (v w : Euc n) :
    fderiv ℝ (fderiv ℝ f) y v w = ∑ i : Fin n, ∑ j : Fin n, hessianMatrix f y i j * v i * w j := by
  conv_lhs => rw [euc_basis_decomp v]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [euc_basis_decomp w]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, hessianMatrix_apply]
  ring

private lemma hasDerivAt_inner_gradient_line {f : Euc n → ℝ} {x v w : Euc n} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f (x + s • v)) :
    HasDerivAt (fun τ : ℝ ↦ ⟪gradient f (x + τ • v), w⟫)
      (∑ i : Fin n, ∑ j : Fin n, hessianMatrix f (x + s • v) i j * v i * w j) s := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) (x + s • v) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have happ : HasFDerivAt (fun y : Euc n ↦ fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) (x + s • v)))
      (x + s • v) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x + s • v) hfd_diff.hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
    have h := ((hasDerivAt_id' s).smul_const v).const_add x
    rwa [one_smul] at h
  have hcomp := happ.comp_hasDerivAt s hline
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
  · change fderiv ℝ (fderiv ℝ f) (x + s • v) v w = _
    exact fderiv_snd_eq_sum_hessianMatrix v w
  · change ⟪gradient f (x + τ • v), w⟫ = fderiv ℝ f (x + τ • v) w
    rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- Second-order mean-value theorem expressing a centered second difference as a directional
Hessian quadratic form at an intermediate point. -/
theorem second_diff_eq_quadForm_hessian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} {h : ℝ}
    (hh : 0 < h) (hf : ∀ s ∈ Icc (-h) h, ContDiffAt ℝ 2 f (x + s • v)) :
    ∃ c ∈ Ioo (-h) h,
      (f (x + h • v) + f (x - h • v) - 2 * f x) / h ^ 2 =
        quadForm (hessianMatrix f (x + c • v)) v := by
  let φ : ℝ → ℝ := fun s ↦ f (x + s • v)
  let φ' : ℝ → ℝ := fun s ↦ ⟪gradient f (x + s • v), v⟫
  have hφ_deriv : ∀ s ∈ Icc (-h) h, HasDerivAt φ (φ' s) s := fun s hs ↦
    hasDerivAt_slice_line ((hf s hs).differentiableAt (by decide))
  have hφ'_deriv : ∀ s ∈ Icc (-h) h, HasDerivAt φ' (quadForm (hessianMatrix f (x + s • v)) v) s :=
    fun s hs ↦ by
      rw [quadForm_eq]; exact hasDerivAt_inner_gradient_line (hf s hs)
  let ψ : ℝ → ℝ := fun s ↦ φ s + φ (-s) - 2 * φ 0
  let ψ' : ℝ → ℝ := fun s ↦ φ' s - φ' (-s)
  have hψ_deriv : ∀ s ∈ Icc 0 h, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
    have h1 := hφ_deriv s ⟨by linarith [hs.1], hs.2⟩
    have h2 := (hφ_deriv (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
    have h3 : HasDerivAt (fun τ : ℝ ↦ φ τ + φ (-τ) - 2 * φ 0) (φ' s + φ' (-s) * (-1)) s :=
      (h1.add h2).sub_const (2 * φ 0)
    exact h3.congr_deriv (by dsimp only [ψ']; ring)
  have hψ_cont : ContinuousOn ψ (Icc 0 h) := fun s hs ↦
    (hψ_deriv s hs).continuousAt.continuousWithinAt
  have hg_deriv : ∀ s ∈ Ioo 0 h, HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := fun s _ ↦ by
    simpa using hasDerivAt_pow 2 s
  obtain ⟨s₁, hs₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ ψ' hh hψ_cont
    (fun s hs ↦ hψ_deriv s ⟨hs.1.le, hs.2.le⟩) (fun τ ↦ τ ^ 2) (fun τ ↦ 2 * τ)
    (continuous_pow 2).continuousOn hg_deriv
  have hs₁_neg : -s₁ < s₁ := by linarith [hs₁.1]
  have hφ'_cont : ContinuousOn φ' (Icc (-s₁) s₁) := fun s hs ↦
    (hφ'_deriv s ⟨by linarith [hs.1, hs₁.2],
      by linarith [hs.2, hs₁.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ'
    (fun s ↦ quadForm (hessianMatrix f (x + s • v)) v) hs₁_neg hφ'_cont
    (fun s hs ↦ hφ'_deriv s ⟨by linarith [hs.1, hs₁.2], by linarith [hs.2, hs₁.2]⟩)
  refine ⟨c, ⟨by linarith [hc.1, hs₁.2], by linarith [hc.2, hs₁.2]⟩, ?_⟩
  have hψ0 : ψ 0 = 0 := by simp only [ψ, neg_zero]; ring
  have hψh : ψ h = f (x + h • v) + f (x - h • v) - 2 * f x := by
    simp only [ψ, φ, neg_smul, zero_smul, add_zero, sub_eq_add_neg]
  rw [hψ0, hψh, sub_zero, zero_pow two_ne_zero, sub_zero] at hratio
  have h2s₁ : s₁ - -s₁ = 2 * s₁ := by ring
  rw [h2s₁] at hc_eq
  rw [hc_eq]
  have hne_h : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hne_s : 2 * s₁ ≠ 0 := by linarith [hs₁.1]
  rw [div_eq_div_iff hne_h hne_s]
  simpa only [ψ', mul_comm (h ^ 2)] using hratio.symm

private lemma gradient_time_mvt_core {u : Euc n → ℝ → ℝ} {x : Euc n} {t₁ t₂ h : ℝ}
    (ht : t₁ ≠ t₂) (hh : 0 < h)
    (hu : ∀ z ∈ closedBall x h ×ˢ uIcc t₁ t₂, ContDiffAt ℝ 2 (uncurry u) z) :
    ∃ (e : Euc n) (y_D : Euc n) (τ : ℝ),
      ‖e‖ ≤ 1 ∧ y_D ∈ closedBall x h ∧ τ ∈ uIcc t₁ t₂ ∧
      ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖ ≤
        (|t₁ - t₂| / h) * |deriv (u (x + h • e)) τ - deriv (u x) τ| +
        h * (∑ i : Fin n, ∑ j : Fin n,
          |hessianMatrix (fun y ↦ u y t₁) y_D i j - hessianMatrix (fun y ↦ u y t₂) y_D i j|) := by
  let g : Euc n := gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x
  by_cases hg0 : g = 0
  · refine ⟨0, x, t₁, by simp, mem_closedBall_self hh.le, left_mem_uIcc, ?_⟩
    change ‖g‖ ≤ _; rw [hg0, norm_zero]
    exact add_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) hh.le) (abs_nonneg _))
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let e : Euc n := ‖g‖⁻¹ • g
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hg_pos).le, inv_mul_cancel₀ hg_pos.ne']
    have hge : ⟪g, e⟫ = ‖g‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hg_pos.ne', one_mul]
    have hmem_ball : ∀ s ∈ Icc 0 h, x + s • e ∈ closedBall x h := fun s hs ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1,
        he_norm, mul_one]; exact hs.2
    have hcd_slice : ∀ s ∈ Icc 0 h, ∀ t ∈ uIcc t₁ t₂,
        ContDiffAt ℝ 2 (fun y ↦ u y t) (x + s • e) := fun s hs t ht' ↦
      (hu (x + s • e, t) ⟨hmem_ball s hs, ht'⟩).comp (x + s • e)
        (contDiffAt_id.prodMk contDiffAt_const)
    let ψ : ℝ → ℝ := fun s ↦ u (x + s • e) t₁ - u (x + s • e) t₂
    let ψ' : ℝ → ℝ := fun s ↦
      ⟪gradient (fun y ↦ u y t₁) (x + s • e), e⟫ - ⟪gradient (fun y ↦ u y t₂) (x + s • e), e⟫
    let ψ'' : ℝ → ℝ := fun s ↦
      (∑ i, ∑ j, hessianMatrix (fun y ↦ u y t₁) (x + s • e) i j * e i * e j) -
      (∑ i, ∑ j, hessianMatrix (fun y ↦ u y t₂) (x + s • e) i j * e i * e j)
    have hψ_d : ∀ s ∈ Icc 0 h, HasDerivAt ψ (ψ' s) s := fun s hs ↦
      (hasDerivAt_slice_line ((hcd_slice s hs t₁ left_mem_uIcc).differentiableAt (by decide))).sub
        (hasDerivAt_slice_line ((hcd_slice s hs t₂ right_mem_uIcc).differentiableAt (by decide)))
    have hψ'_d : ∀ s ∈ Icc 0 h, HasDerivAt ψ' (ψ'' s) s := fun s hs ↦
      (hasDerivAt_inner_gradient_line (hcd_slice s hs t₁ left_mem_uIcc)).sub
        (hasDerivAt_inner_gradient_line (hcd_slice s hs t₂ right_mem_uIcc))
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hh
      (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hψ_d s ⟨hs.1.le, hs.2.le⟩)
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hs₁.1
      (fun s hs ↦ (hψ'_d s ⟨hs.1, hs.2.trans hs₁.2.le⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hψ'_d s ⟨hs.1.le, hs.2.le.trans hs₁.2.le⟩)
    let φ : ℝ → ℝ := fun t ↦ u (x + h • e) t - u x t
    let φ' : ℝ → ℝ := fun t ↦ deriv (u (x + h • e)) t - deriv (u x) t
    have hφ_d : ∀ t ∈ uIcc t₁ t₂, HasDerivAt φ (φ' t) t := fun t ht' ↦ by
      have hd1 : DifferentiableAt ℝ (u (x + h • e)) t :=
        ((hu (x + h • e, t) ⟨hmem_ball h ⟨hh.le, le_rfl⟩, ht'⟩).comp t
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
      have hd2 : DifferentiableAt ℝ (u x) t :=
        ((hu (x, t) ⟨mem_closedBall_self hh.le, ht'⟩).comp t
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
      exact hd1.hasDerivAt.sub hd2.hasDerivAt
    have hmin_lt : min t₁ t₂ < max t₁ t₂ := min_lt_max.mpr ht
    obtain ⟨τ, hτ, hτ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hmin_lt
      (fun t ht' ↦ (hφ_d t ht').continuousAt.continuousWithinAt)
      (fun t ht' ↦ hφ_d t ⟨ht'.1.le, ht'.2.le⟩)
    have hφ_abs : |φ t₁ - φ t₂| = |t₁ - t₂| * |φ' τ| := by
      have hmax_sub : max t₁ t₂ - min t₁ t₂ = |t₁ - t₂| := by
        rcases le_total t₁ t₂ with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hφ_swap : |φ (max t₁ t₂) - φ (min t₁ t₂)| = |φ t₁ - φ t₂| := by
        rcases le_total t₁ t₂ with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm]
        · rw [max_eq_left hle, min_eq_right hle]
      rw [← hφ_swap, ← hmax_sub]
      have hpos : 0 < max t₁ t₂ - min t₁ t₂ := sub_pos.mpr hmin_lt
      have heq : φ (max t₁ t₂) - φ (min t₁ t₂) = (max t₁ t₂ - min t₁ t₂) * φ' τ := by
        rw [hτ_eq, mul_div_cancel₀ _ hpos.ne']
      rw [heq, abs_mul, abs_of_pos hpos]
    have hψ0 : ψ' 0 = ‖g‖ := by
      simp only [ψ', zero_smul, add_zero, ← inner_sub_left]; exact hge
    have hψ_diff : ψ h - ψ 0 = φ t₁ - φ t₂ := by
      simp only [ψ, φ, zero_smul, add_zero]; ring
    have hnorm_eq : ‖g‖ = (φ t₁ - φ t₂) / h - s₁ * ψ'' s₂ := by
      rw [sub_zero] at hs₁_eq hs₂_eq
      have h1 : ψ' s₁ - ψ' 0 = s₁ * ψ'' s₂ := by rw [hs₂_eq, mul_div_cancel₀ _ hs₁.1.ne']
      have h2 : ψ' s₁ = (φ t₁ - φ t₂) / h := by rw [← hψ_diff]; exact hs₁_eq
      linarith [hψ0, h1, h2]
    have hψ''_bd : |ψ'' s₂| ≤ ∑ i : Fin n, ∑ j : Fin n,
        |hessianMatrix (fun y ↦ u y t₁) (x + s₂ • e) i j -
          hessianMatrix (fun y ↦ u y t₂) (x + s₂ • e) i j| := by
      have hrew : ψ'' s₂ = ∑ i : Fin n, ∑ j : Fin n,
          (hessianMatrix (fun y ↦ u y t₁) (x + s₂ • e) i j -
            hessianMatrix (fun y ↦ u y t₂) (x + s₂ • e) i j) * e i * e j := by
        simp only [ψ'', ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      have hei : |e i| ≤ 1 := by
        have h := PiLp.norm_apply_le e i; rwa [Real.norm_eq_abs, he_norm] at h
      have hej : |e j| ≤ 1 := by
        have h := PiLp.norm_apply_le e j; rwa [Real.norm_eq_abs, he_norm] at h
      rw [abs_mul, abs_mul]
      calc |hessianMatrix (fun y ↦ u y t₁) (x + s₂ • e) i j -
              hessianMatrix (fun y ↦ u y t₂) (x + s₂ • e) i j| * |e i| * |e j|
          ≤ |hessianMatrix (fun y ↦ u y t₁) (x + s₂ • e) i j -
              hessianMatrix (fun y ↦ u y t₂) (x + s₂ • e) i j| * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hei (abs_nonneg _)) hej (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    refine ⟨e, x + s₂ • e, τ, he_norm.le, hmem_ball s₂ ⟨hs₂.1.le, hs₂.2.le.trans hs₁.2.le⟩,
      ⟨hτ.1.le, hτ.2.le⟩, ?_⟩
    change ‖g‖ ≤ _
    have h1 : ‖g‖ ≤ |(φ t₁ - φ t₂) / h| + |s₁ * ψ'' s₂| := by
      have htri := abs_sub ((φ t₁ - φ t₂) / h) (s₁ * ψ'' s₂)
      rw [← hnorm_eq, abs_of_pos hg_pos] at htri; exact htri
    have h2 : |(φ t₁ - φ t₂) / h| = (|t₁ - t₂| / h) * |φ' τ| := by
      rw [abs_div, abs_of_pos hh, hφ_abs, mul_div_right_comm]
    have h3 : |s₁ * ψ'' s₂| ≤ h * (∑ i : Fin n, ∑ j : Fin n,
        |hessianMatrix (fun y ↦ u y t₁) (x + s₂ • e) i j -
          hessianMatrix (fun y ↦ u y t₂) (x + s₂ • e) i j|) := by
      rw [abs_mul, abs_of_pos hs₁.1]
      exact mul_le_mul hs₁.2.le hψ''_bd (abs_nonneg _) hh.le
    linarith

/-- Two-step mean-value bound for the time increment of the spatial gradient under `C^{2;1}`
bounds: `‖∇ u(x, t₁) - ∇ u(x, t₂)‖ ≤ 4 M₂ √|t₁ - t₂|`. -/
theorem norm_gradient_sub_le_sqrt_time {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t₁ t₂ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hu : ∀ z ∈ closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂, ContDiffAt ℝ 2 (uncurry u) z)
    (hbd : ∀ z ∈ closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂,
      |deriv (u z.1) z.2| ≤ M₂ ∧
        (∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j|) ≤ M₂) :
    ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖ ≤ 4 * M₂ * √|t₁ - t₂| := by
  by_cases ht : t₁ = t₂
  · subst ht
    rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM₂) (Real.sqrt_nonneg _)
  · have habs_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr ht)
    have hh : 0 < √|t₁ - t₂| := Real.sqrt_pos.mpr habs_pos
    obtain ⟨e, y_D, τ, he_norm, hy_D, hτ, hcore⟩ := gradient_time_mvt_core ht hh hu
    have hxh : x + √|t₁ - t₂| • e ∈ closedBall x (√|t₁ - t₂|) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_of_le_one_right hh.le he_norm
    have hdt : |deriv (u (x + √|t₁ - t₂| • e)) τ - deriv (u x) τ| ≤ 2 * M₂ := by
      have h1 := (hbd (x + √|t₁ - t₂| • e, τ) ⟨hxh, hτ⟩).1
      have h2 := (hbd (x, τ) ⟨mem_closedBall_self hh.le, hτ⟩).1
      linarith [abs_sub (deriv (u (x + √|t₁ - t₂| • e)) τ) (deriv (u x) τ)]
    have hhess : ∑ i : Fin n, ∑ j : Fin n,
        |hessianMatrix (fun y ↦ u y t₁) y_D i j - hessianMatrix (fun y ↦ u y t₂) y_D i j| ≤
          2 * M₂ := by
      have h1 := (hbd (y_D, t₁) ⟨hy_D, left_mem_uIcc⟩).2
      have h2 := (hbd (y_D, t₂) ⟨hy_D, right_mem_uIcc⟩).2
      calc ∑ i : Fin n, ∑ j : Fin n,
            |hessianMatrix (fun y ↦ u y t₁) y_D i j - hessianMatrix (fun y ↦ u y t₂) y_D i j|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              (|hessianMatrix (fun y ↦ u y t₁) y_D i j| +
                |hessianMatrix (fun y ↦ u y t₂) y_D i j|) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_sub _ _
        _ = (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t₁) y_D i j|) +
              (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t₂) y_D i j|) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ 2 * M₂ := by linarith
    have hdiv : |t₁ - t₂| / √|t₁ - t₂| = √|t₁ - t₂| := by
      rw [div_eq_iff hh.ne', Real.mul_self_sqrt habs_pos.le]
    rw [hdiv] at hcore
    nlinarith

/-- Two-step mean-value interpolation bound for the time `((1 + β) / 2)`-Hölder seminorm of `∇ u`
from parabolic `β`-Hölder bounds on `∂_t u` and `D² u`. -/
theorem norm_gradient_sub_le_rpow_time {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t₁ t₂ β H : ℝ}
    (hH : 0 ≤ H) (hβ : 0 < β)
    (hu : ∀ z ∈ closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂, ContDiffAt ℝ 2 (uncurry u) z)
    (hdt : ∀ z₁ ∈ closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂,
      ∀ z₂ ∈ closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ H * parabolicDist z₁ z₂ ^ β)
    (hhess : ∀ z₁ ∈ closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂,
      ∀ z₂ ∈ closedBall x (√|t₁ - t₂|) ×ˢ uIcc t₁ t₂, ∀ i j : Fin n,
      |hessianMatrix (fun y ↦ u y z₁.2) z₁.1 i j - hessianMatrix (fun y ↦ u y z₂.2) z₂.1 i j| ≤
        H * parabolicDist z₁ z₂ ^ β) :
    ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖ ≤
      (1 + (n : ℝ) ^ 2) * H * |t₁ - t₂| ^ ((1 + β) / 2) := by
  by_cases ht : t₁ = t₂
  · subst ht
    rw [sub_self, norm_zero, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hH) (Real.rpow_nonneg le_rfl _)
  · have habs_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr ht)
    have hh : 0 < √|t₁ - t₂| := Real.sqrt_pos.mpr habs_pos
    obtain ⟨e, y_D, τ, he_norm, hy_D, hτ, hcore⟩ := gradient_time_mvt_core ht hh hu
    have hxh : x + √|t₁ - t₂| • e ∈ closedBall x (√|t₁ - t₂|) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_of_le_one_right hh.le he_norm
    have hp1 : parabolicDist (x + √|t₁ - t₂| • e, τ) (x, τ) ≤ √|t₁ - t₂| := by
      rw [parabolicDist_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
        sub_self, abs_zero, Real.sqrt_zero, add_zero]
      exact mul_le_of_le_one_right hh.le he_norm
    have hp2 : parabolicDist (y_D, t₁) (y_D, t₂) = √|t₁ - t₂| := by
      rw [parabolicDist_def, sub_self, norm_zero, zero_add]
    have hdt_bd : |deriv (u (x + √|t₁ - t₂| • e)) τ - deriv (u x) τ| ≤ H * (√|t₁ - t₂|) ^ β := by
      calc |deriv (u (x + √|t₁ - t₂| • e)) τ - deriv (u x) τ|
          ≤ H * parabolicDist (x + √|t₁ - t₂| • e, τ) (x, τ) ^ β :=
            hdt (x + √|t₁ - t₂| • e, τ) ⟨hxh, hτ⟩ (x, τ) ⟨mem_closedBall_self hh.le, hτ⟩
        _ ≤ H * (√|t₁ - t₂|) ^ β :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hp1 hβ.le) hH
    have hhess_bd : ∑ i : Fin n, ∑ j : Fin n,
        |hessianMatrix (fun y ↦ u y t₁) y_D i j - hessianMatrix (fun y ↦ u y t₂) y_D i j| ≤
          (n : ℝ) ^ 2 * (H * (√|t₁ - t₂|) ^ β) := by
      calc ∑ i : Fin n, ∑ j : Fin n,
            |hessianMatrix (fun y ↦ u y t₁) y_D i j - hessianMatrix (fun y ↦ u y t₂) y_D i j|
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, H * (√|t₁ - t₂|) ^ β :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              simpa only [hp2] using hhess (y_D, t₁) ⟨hy_D, left_mem_uIcc⟩
                (y_D, t₂) ⟨hy_D, right_mem_uIcc⟩ i j
        _ = (n : ℝ) ^ 2 * (H * (√|t₁ - t₂|) ^ β) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hdiv : |t₁ - t₂| / √|t₁ - t₂| = √|t₁ - t₂| := by
      rw [div_eq_iff hh.ne', Real.mul_self_sqrt habs_pos.le]
    have hrpow : √|t₁ - t₂| * (√|t₁ - t₂|) ^ β = |t₁ - t₂| ^ ((1 + β) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Real.rpow_nonneg habs_pos.le _)
        (by linarith), ← Real.rpow_mul habs_pos.le]
      congr 1; ring
    rw [hdiv] at hcore
    calc ‖gradient (fun y ↦ u y t₁) x - gradient (fun y ↦ u y t₂) x‖
        ≤ √|t₁ - t₂| * (H * (√|t₁ - t₂|) ^ β) +
            √|t₁ - t₂| * ((n : ℝ) ^ 2 * (H * (√|t₁ - t₂|) ^ β)) :=
          hcore.trans (add_le_add (mul_le_mul_of_nonneg_left hdt_bd hh.le)
            (mul_le_mul_of_nonneg_left hhess_bd hh.le))
      _ = (1 + (n : ℝ) ^ 2) * H * (√|t₁ - t₂| * (√|t₁ - t₂|) ^ β) := by ring
      _ = (1 + (n : ℝ) ^ 2) * H * |t₁ - t₂| ^ ((1 + β) / 2) := by rw [hrpow]

/-- Spatial Lipschitz bound on the gradient from an `ℓ¹` Hessian bound along the segment. -/
theorem norm_gradient_sub_space_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x₁ + s • (x₂ - x₁)))
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1,
      (∑ i : Fin n, ∑ j : Fin n, |hessianMatrix f (x₁ + s • (x₂ - x₁)) i j|) ≤ M₂) :
    ‖gradient f x₂ - gradient f x₁‖ ≤ M₂ * ‖x₂ - x₁‖ := by
  let g : Euc n := gradient f x₂ - gradient f x₁
  by_cases hg0 : g = 0
  · change ‖g‖ ≤ _; rw [hg0, norm_zero]; exact mul_nonneg hM₂ (norm_nonneg _)
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let e : Euc n := ‖g‖⁻¹ • g
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hg_pos).le, inv_mul_cancel₀ hg_pos.ne']
    let φ : ℝ → ℝ := fun s ↦ ⟪gradient f (x₁ + s • (x₂ - x₁)), e⟫
    let φ' : ℝ → ℝ := fun s ↦
      ∑ i : Fin n, ∑ j : Fin n,
        hessianMatrix f (x₁ + s • (x₂ - x₁)) i j * (x₂ - x₁) i * e j
    have hφ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs ↦
      hasDerivAt_inner_gradient_line (hf s hs)
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
      (fun s hs ↦ (hφ_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hφ_d s ⟨hs.1.le, hs.2.le⟩)
    have hφ_sub : φ 1 - φ 0 = ‖g‖ := by
      simp only [φ, one_smul, zero_smul, add_zero, add_sub_cancel, ← inner_sub_left]
      change ⟪g, e⟫ = ‖g‖
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hg_pos.ne', one_mul]
    rw [sub_zero, div_one, hφ_sub] at hc_eq
    change ‖g‖ ≤ _
    rw [← hc_eq]
    calc φ' c ≤ |φ' c| := le_abs_self _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            |hessianMatrix f (x₁ + c • (x₂ - x₁)) i j * (x₂ - x₁) i * e j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            |hessianMatrix f (x₁ + c • (x₂ - x₁)) i j| * ‖x₂ - x₁‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hxi : |(x₂ - x₁) i| ≤ ‖x₂ - x₁‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x₂ - x₁) i
            have hej : |e j| ≤ 1 := by
              have h := PiLp.norm_apply_le e j; rwa [Real.norm_eq_abs, he_norm] at h
            rw [abs_mul, abs_mul]
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hxi (abs_nonneg _)) hej (abs_nonneg _)
              (by positivity)).trans_eq (mul_one _)
      _ = (∑ i : Fin n, ∑ j : Fin n, |hessianMatrix f (x₁ + c • (x₂ - x₁)) i j|) * ‖x₂ - x₁‖ := by
          simp_rw [← Finset.sum_mul]
      _ ≤ M₂ * ‖x₂ - x₁‖ := mul_le_mul_of_nonneg_right (hbd c ⟨hc.1.le, hc.2.le⟩) (norm_nonneg _)

/-- Spatial Lipschitz bound on values from a gradient bound along the segment. -/
theorem abs_val_sub_space_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {M₂ : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x₁ + s • (x₂ - x₁)))
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖gradient f (x₁ + s • (x₂ - x₁))‖ ≤ M₂) :
    |f x₂ - f x₁| ≤ M₂ * ‖x₂ - x₁‖ := by
  let φ : ℝ → ℝ := fun s ↦ f (x₁ + s • (x₂ - x₁))
  let φ' : ℝ → ℝ := fun s ↦ ⟪gradient f (x₁ + s • (x₂ - x₁)), x₂ - x₁⟫
  have hφ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs ↦
    hasDerivAt_slice_line (hf s hs)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun s hs ↦ (hφ_d s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hφ_d s ⟨hs.1.le, hs.2.le⟩)
  have hsub : φ 1 - φ 0 = f x₂ - f x₁ := by simp [φ]
  rw [sub_zero, div_one, hsub] at hc_eq
  rw [← hc_eq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hbd c ⟨hc.1.le, hc.2.le⟩) (norm_nonneg _))

/-- Time Lipschitz bound on values from a time-derivative bound along the interval. -/
theorem abs_val_sub_time_le {f : ℝ → ℝ} {t₁ t₂ M₂ : ℝ}
    (hf : ∀ t ∈ uIcc t₁ t₂, DifferentiableAt ℝ f t)
    (hbd : ∀ t ∈ uIcc t₁ t₂, |deriv f t| ≤ M₂) :
    |f t₁ - f t₂| ≤ M₂ * |t₁ - t₂| := by
  by_cases ht : t₁ = t₂
  · subst ht; simp
  · have hlt : min t₁ t₂ < max t₁ t₂ := min_lt_max.mpr ht
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      (fun t ht' ↦ (hf t ht').continuousAt.continuousWithinAt)
      (fun t ht' ↦ (hf t ⟨ht'.1.le, ht'.2.le⟩).hasDerivAt)
    have hmax_sub : max t₁ t₂ - min t₁ t₂ = |t₁ - t₂| := by
      rcases le_total t₁ t₂ with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hswap : |f (max t₁ t₂) - f (min t₁ t₂)| = |f t₁ - f t₂| := by
      rcases le_total t₁ t₂ with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm]
      · rw [max_eq_left hle, min_eq_right hle]
    have hpos : 0 < max t₁ t₂ - min t₁ t₂ := sub_pos.mpr hlt
    have heq : f (max t₁ t₂) - f (min t₁ t₂) = (max t₁ t₂ - min t₁ t₂) * deriv f c := by
      rw [hc_eq, mul_div_cancel₀ _ hpos.ne']
    rw [← hswap, heq, abs_mul, abs_of_pos hpos, hmax_sub, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd c ⟨hc.1.le, hc.2.le⟩) (abs_nonneg _)

/-! ### Differentiated PDEs for `∂_t u` and spatial second-difference quotients -/

private lemma hasDerivAt_gradient_time {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t)) :
    HasDerivAt (fun s : ℝ ↦ gradient (fun y ↦ u y s) x)
      (gradient (fun y ↦ deriv (u y) t) x) t := by
  have hgrad_coord : ∀ {v : Euc n → ℝ → ℝ} {y : Euc n} {s : ℝ},
      DifferentiableAt ℝ (uncurry v) (y, s) →
      gradient (fun w ↦ v w s) y =
        ∑ i : Fin n, (fderiv ℝ (uncurry v) (y, s) (EuclideanSpace.single i 1, 0)) •
          EuclideanSpace.single i 1 := by
    intro v y s hv
    ext j
    have h1 : (gradient (fun w ↦ v w s) y) j =
        fderiv ℝ (fun w ↦ v w s) y (EuclideanSpace.single j 1) := by
      have hi : ⟪gradient (fun w ↦ v w s) y, EuclideanSpace.single j (1 : ℝ)⟫ =
          fderiv ℝ (fun w ↦ v w s) y (EuclideanSpace.single j 1) := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
        using hi
    have h2 : fderiv ℝ (fun w ↦ v w s) y (EuclideanSpace.single j 1) =
        fderiv ℝ (uncurry v) (y, s) (EuclideanSpace.single j 1, 0) := by
      have hinj : HasFDerivAt (fun w : Euc n ↦ (w, s))
          (ContinuousLinearMap.inl ℝ (Euc n) ℝ) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
      rw [show (fun w ↦ v w s) = uncurry v ∘ fun w ↦ (w, s) from rfl,
        (hv.hasFDerivAt.comp y hinj).fderiv]
      rfl
    rw [h1, h2]
    simp [Finset.sum_apply, Pi.single_apply]
  have hcomp_deriv : ∀ i : Fin n,
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ (uncurry u) (x, s) (EuclideanSpace.single i 1, 0))
        (fderiv ℝ (fun y ↦ deriv (u y) t) x (EuclideanSpace.single i 1)) t := by
    intro i
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry u)) (x, t) :=
      (hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have happ : HasFDerivAt
        (fun w : Euc n × ℝ ↦ fderiv ℝ (uncurry u) w (EuclideanSpace.single i 1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1, (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (uncurry u)) (x, t))) (x, t) :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t) hfd_diff.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : Euc n), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h1 := happ.comp_hasDerivAt t hline
    have hsymm : fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) ((0 : Euc n), (1 : ℝ))
          (EuclideanSpace.single i 1, (0 : ℝ)) =
        fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) (EuclideanSpace.single i 1, (0 : ℝ))
          ((0 : Euc n), (1 : ℝ)) :=
      (hu.of_le (natCast_le_infty 2)).isSymmSndFDerivAt (by simp) _ _
    have hdt_eq : (fun y : Euc n ↦ deriv (u y) t) =ᶠ[𝓝 x]
        (fun y : Euc n ↦ fderiv ℝ (uncurry u) (y, t) ((0 : Euc n), (1 : ℝ))) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        ((hu.of_le (natCast_le_infty 1)).eventually (natCast_ne_infty 1))] with y hy
      exact deriv_slice_eq_fderiv_zero_one (hy.differentiableAt one_ne_zero)
    have h2 : fderiv ℝ (fun y ↦ deriv (u y) t) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) (EuclideanSpace.single i 1, (0 : ℝ))
          ((0 : Euc n), (1 : ℝ)) := by
      rw [hdt_eq.fderiv_eq]
      have happ2 : HasFDerivAt
          (fun w : Euc n × ℝ ↦ fderiv ℝ (uncurry u) w ((0 : Euc n), (1 : ℝ)))
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ (uncurry u)) (x, t))) (x, t) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), (1 : ℝ))).hasFDerivAt.comp
          (x, t) hfd_diff.hasFDerivAt
      have hinj : HasFDerivAt (fun y : Euc n ↦ (y, t)) (ContinuousLinearMap.inl ℝ (Euc n) ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      have hfd_comp := (happ2.comp x hinj).fderiv
      rw [show (fun y : Euc n ↦ fderiv ℝ (uncurry u) (y, t) ((0 : Euc n), (1 : ℝ))) =
          (fun w : Euc n × ℝ ↦ fderiv ℝ (uncurry u) w ((0 : Euc n), (1 : ℝ))) ∘
            fun y ↦ (y, t) from rfl, hfd_comp]; rfl
    exact h1.congr_deriv (by change fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) _ _ = _; rw [hsymm, h2])
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin n,
        (fderiv ℝ (uncurry u) (x, s) (EuclideanSpace.single i 1, 0)) •
          EuclideanSpace.single i (1 : ℝ))
      (∑ i : Fin n,
        (fderiv ℝ (fun y ↦ deriv (u y) t) x (EuclideanSpace.single i 1)) •
          EuclideanSpace.single i (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hcomp_deriv i).smul_const (EuclideanSpace.single i 1)
  have htarget : ∑ i : Fin n,
      (fderiv ℝ (fun y ↦ deriv (u y) t) x (EuclideanSpace.single i 1)) •
        EuclideanSpace.single i (1 : ℝ) = gradient (fun y ↦ deriv (u y) t) x := by
    ext j
    have hi : ⟪gradient (fun y ↦ deriv (u y) t) x, EuclideanSpace.single j (1 : ℝ)⟫ =
        fderiv ℝ (fun y ↦ deriv (u y) t) x (EuclideanSpace.single j 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hcoord : (gradient (fun y ↦ deriv (u y) t) x) j =
        fderiv ℝ (fun y ↦ deriv (u y) t) x (EuclideanSpace.single j 1) := by
      simpa only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
        using hi
    rw [hcoord]; simp [Finset.sum_apply, Pi.single_apply]
  rw [htarget] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    ((hu.of_le (natCast_le_infty 1)).eventually (natCast_ne_infty 1))] with s hs
  exact hgrad_coord (hs.differentiableAt one_ne_zero)

private lemma fderiv_eval_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E →L[ℝ] ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (v w : E) :
    fderiv ℝ (fun y ↦ g y v) x w = fderiv ℝ g x w v := by
  have happ : HasFDerivAt (fun y ↦ g y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ g x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hg.hasFDerivAt
  rw [happ.fderiv]; rfl

private lemma hasDerivAt_hessianMatrix_time {u : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t)) :
    HasDerivAt (fun s : ℝ ↦ hessianMatrix (fun y ↦ u y s) x)
      (hessianMatrix (fun y ↦ deriv (u y) t) x) t := by
  have hhess_coord : ∀ {v : Euc n → ℝ → ℝ} {y : Euc n} {s : ℝ} (i j : Fin n),
      ContDiffAt ℝ 2 (uncurry v) (y, s) →
      hessianMatrix (fun w ↦ v w s) y i j =
        fderiv ℝ (fun z : Euc n × ℝ ↦ fderiv ℝ (uncurry v) z (EuclideanSpace.single j 1, 0))
          (y, s) (EuclideanSpace.single i 1, 0) := by
    intro v y s i j hv
    rw [hessianMatrix_apply]
    have hev : (fun w : Euc n ↦ fderiv ℝ (fun z ↦ v z s) w (EuclideanSpace.single j 1)) =ᶠ[𝓝 y]
        (fun w : Euc n ↦ fderiv ℝ (uncurry v) (w, s) (EuclideanSpace.single j 1, 0)) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        (hv.eventually (natCast_ne_infty 2))] with w hw
      have hinj : HasFDerivAt (fun z : Euc n ↦ (z, s))
          (ContinuousLinearMap.inl ℝ (Euc n) ℝ) w :=
        (hasFDerivAt_id w).prodMk (hasFDerivAt_const s w)
      rw [show (fun z ↦ v z s) = uncurry v ∘ fun z ↦ (z, s) from rfl,
        ((hw.differentiableAt (by decide)).hasFDerivAt.comp w hinj).fderiv]; rfl
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ v z s)) y :=
      ((hv.comp y (contDiffAt_id.prodMk contDiffAt_const)).fderiv_right (m := 1)
        (by decide)).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fderiv ℝ (fun z ↦ v z s)) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fun w ↦ fderiv ℝ (fun z ↦ v z s) w (EuclideanSpace.single j 1)) y
          (EuclideanSpace.single i 1) :=
      (fderiv_eval_eq hfd_diff _ _).symm
    have hS_diff : DifferentiableAt ℝ
        (fun z : Euc n × ℝ ↦ fderiv ℝ (uncurry v) z (EuclideanSpace.single j 1, 0)) (y, s) :=
      ((hv.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero
    have hinj : HasFDerivAt (fun w : Euc n ↦ (w, s))
        (ContinuousLinearMap.inl ℝ (Euc n) ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
    rw [h1, hev.fderiv_eq]
    have hcomp := (hS_diff.hasFDerivAt.comp y hinj).fderiv
    change fderiv ℝ ((fun z : Euc n × ℝ ↦ fderiv ℝ (uncurry v) z (EuclideanSpace.single j 1, 0)) ∘
      fun w ↦ (w, s)) y _ = _
    rw [hcomp]; rfl
  have hentry : ∀ i j : Fin n,
      HasDerivAt (fun s : ℝ ↦ hessianMatrix (fun y ↦ u y s) x i j)
        (hessianMatrix (fun y ↦ deriv (u y) t) x i j) t := by
    intro i j
    let S_j : Euc n × ℝ → ℝ := fun z ↦ fderiv ℝ (uncurry u) z (EuclideanSpace.single j 1, 0)
    let T : Euc n × ℝ → ℝ := fun z ↦ fderiv ℝ (uncurry u) z (0, 1)
    have hS_cd : ContDiffAt ℝ ∞ S_j (x, t) :=
      (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hT_cd : ContDiffAt ℝ ∞ T (x, t) :=
      (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ S_j (x, s) (EuclideanSpace.single i 1, 0))
        (fderiv ℝ (fderiv ℝ S_j) (x, t) ((0 : Euc n), (1 : ℝ))
          (EuclideanSpace.single i 1, 0)) t := by
      have hfd_S : DifferentiableAt ℝ (fderiv ℝ S_j) (x, t) :=
        (hS_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have happ := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))
        |>.hasFDerivAt.comp (x, t) hfd_S.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : Euc n), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact happ.comp_hasDerivAt t hline
    have hsymm_S : fderiv ℝ (fderiv ℝ S_j) (x, t) ((0 : Euc n), (1 : ℝ))
          (EuclideanSpace.single i 1, (0 : ℝ)) =
        fderiv ℝ (fderiv ℝ S_j) (x, t) (EuclideanSpace.single i 1, (0 : ℝ))
          ((0 : Euc n), (1 : ℝ)) :=
      (hS_cd.of_le (natCast_le_infty 2)).isSymmSndFDerivAt (by simp) _ _
    have hST_ev : (fun w : Euc n × ℝ ↦ fderiv ℝ S_j w ((0 : Euc n), (1 : ℝ))) =ᶠ[𝓝 (x, t)]
        (fun w : Euc n × ℝ ↦ fderiv ℝ T w (EuclideanSpace.single j 1, (0 : ℝ))) := by
      filter_upwards [(hu.of_le (natCast_le_infty 2)).eventually (natCast_ne_infty 2)] with w hw
      have hfd_u : DifferentiableAt ℝ (fderiv ℝ (uncurry u)) w :=
        (hw.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
      rw [fderiv_eval_eq hfd_u (EuclideanSpace.single j 1, (0 : ℝ)) ((0 : Euc n), (1 : ℝ)),
        fderiv_eval_eq hfd_u ((0 : Euc n), (1 : ℝ)) (EuclideanSpace.single j 1, (0 : ℝ))]
      exact hw.isSymmSndFDerivAt (by simp) _ _
    have hval_eq : fderiv ℝ (fderiv ℝ S_j) (x, t) ((0 : Euc n), (1 : ℝ))
          (EuclideanSpace.single i 1, (0 : ℝ)) =
        hessianMatrix (fun y ↦ deriv (u y) t) x i j := by
      rw [hsymm_S]
      have hfd_S : DifferentiableAt ℝ (fderiv ℝ S_j) (x, t) :=
        (hS_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      rw [← fderiv_eval_eq hfd_S ((0 : Euc n), (1 : ℝ)) (EuclideanSpace.single i 1, (0 : ℝ)),
        hST_ev.fderiv_eq]
      have hdt_cd : ContDiffAt ℝ 2 (uncurry (fun y s ↦ deriv (u y) s)) (x, t) :=
        (contDiffAt_deriv_slice hu).of_le (natCast_le_infty 2)
      rw [hhess_coord (v := fun y s ↦ deriv (u y) s) i j hdt_cd]
      have hev_T : (fun z : Euc n × ℝ ↦ fderiv ℝ (uncurry (fun y s ↦ deriv (u y) s)) z
            (EuclideanSpace.single j 1, (0 : ℝ))) =ᶠ[𝓝 (x, t)]
          (fun z : Euc n × ℝ ↦ fderiv ℝ T z (EuclideanSpace.single j 1, (0 : ℝ))) := by
        have hfun_ev : uncurry (fun y s ↦ deriv (u y) s) =ᶠ[𝓝 (x, t)] T := by
          filter_upwards [(hu.of_le (natCast_le_infty 1)).eventually (natCast_ne_infty 1)] with z hz
          exact deriv_slice_eq_fderiv_zero_one (hz.differentiableAt one_ne_zero)
        filter_upwards [hfun_ev.eventuallyEq_nhds] with z hz
        rw [hz.fderiv_eq]
      rw [hev_T.fderiv_eq]
    rw [hval_eq] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      ((hu.of_le (natCast_le_infty 2)).eventually (natCast_ne_infty 2))] with s hs
    exact hhess_coord i j hs
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
        hessianMatrix (fun y ↦ u y s) x i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin n, ∑ j : Fin n,
        hessianMatrix (fun y ↦ deriv (u y) t) x i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hentry i j).smul_const (Matrix.single i j 1)
  rw [← mat_basis_decomp (hessianMatrix (fun y ↦ deriv (u y) t) x)] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ mat_basis_decomp _)

/-- Linearized parabolic supersolution inequality satisfied by `v(y, s) = M₀ + ∂_t u(y, s)`. -/
theorem time_deriv_supersol_pde
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t a b M₀ L_F M₂ : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hjet : (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet)
    (hpde : ∀ s ∈ Icc a b, deriv (u x) s =
      F x s (u x s) (gradient (fun y ↦ u y s) x) (hessianMatrix (fun y ↦ u y s) x))
    (hLt : |fderiv ℝ (fun p : _ × _ × _ × _ × _ ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x)
      (0, 1, 0, 0, 0)| ≤ L_F)
    (hLz : |fderiv ℝ (fun p : _ × _ × _ × _ × _ ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x)
      (0, 0, 1, 0, 0)| ≤ L_F)
    (hdt_bd : |deriv (u x) t| ≤ M₂) :
    let F_flat : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2;
    let q := (x, t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x);
    let b_vec : EuclideanSpace ℝ (Fin n) :=
      ∑ i : Fin n, (fderiv ℝ F_flat q (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
        EuclideanSpace.single i (1 : ℝ);
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ M₀ + deriv (u y) s;
    -(L_F * (1 + M₂)) ≤ deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪b_vec, gradient (fun y ↦ v y t) x⟫ := by
  intro F_flat q b_vec v
  let γ : ℝ → Jet5 n := fun s ↦
    (x, s, u x s, gradient (fun y ↦ u y s) x, hessianMatrix (fun y ↦ u y s) x)
  have hu_t : DifferentiableAt ℝ (u x) t :=
    (hu.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hγ_d : HasDerivAt γ
      (0, 1, deriv (u x) t, gradient (fun y ↦ deriv (u y) t) x,
        hessianMatrix (fun y ↦ deriv (u y) t) x) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).prodMk
      (hu_t.hasDerivAt.prodMk ((hasDerivAt_gradient_time hu).prodMk
        (hasDerivAt_hessianMatrix_time hu))))
  have hF_diff : DifferentiableAt ℝ F_flat q :=
    ((hF_sm q hjet).contDiffAt (hΩ.mem_nhds hjet)).differentiableAt (by simp)
  have hR_d : HasDerivAt (F_flat ∘ γ)
      (fderiv ℝ F_flat q (0, 1, deriv (u x) t, gradient (fun y ↦ deriv (u y) t) x,
        hessianMatrix (fun y ↦ deriv (u y) t) x)) t :=
    hF_diff.hasFDerivAt.comp_hasDerivAt t hγ_d
  have hL_d : HasDerivAt (fun s ↦ deriv (u x) s) (deriv (fun s ↦ deriv (u x) s) t) t :=
    (((contDiffAt_deriv_slice hu).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)).hasDerivAt
  have hEq : deriv (fun s ↦ deriv (u x) s) t =
      fderiv ℝ F_flat q (0, 1, deriv (u x) t, gradient (fun y ↦ deriv (u y) t) x,
        hessianMatrix (fun y ↦ deriv (u y) t) x) := by
    have hL_w : HasDerivWithinAt (fun s ↦ deriv (u x) s) (deriv (fun s ↦ deriv (u x) s) t)
        (Icc a b) t := hL_d.hasDerivWithinAt
    have hR_w : HasDerivWithinAt (fun s ↦ deriv (u x) s)
        (fderiv ℝ F_flat q (0, 1, deriv (u x) t, gradient (fun y ↦ deriv (u y) t) x,
          hessianMatrix (fun y ↦ deriv (u y) t) x)) (Icc a b) t :=
      hR_d.hasDerivWithinAt.congr (fun s hs ↦ hpde s hs) (hpde t ht)
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hL_w hR_w
  let dp : Euc n := gradient (fun y ↦ deriv (u y) t) x
  let dR : Mat n := hessianMatrix (fun y ↦ deriv (u y) t) x
  have hsplit : ((0, 1, deriv (u x) t, dp, dR) : Jet5 n) =
      (0, 1, 0, 0, 0) + (deriv (u x) t) • (0, 0, 1, 0, 0) + (0, 0, 0, dp, 0) +
        (0, 0, 0, 0, dR) := by
    ext <;> simp
  have hdp_decomp : ((0, 0, 0, dp, 0) : Jet5 n) =
      ∑ i : Fin n, dp i • ((0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0) : Jet5 n) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
      (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
        (Prod.ext ?_ (by simp [Prod.snd_sum]))))
    simpa [Prod.fst_sum, Prod.snd_sum] using euc_basis_decomp dp
  have hdR_decomp : ((0, 0, 0, 0, dR) : Jet5 n) =
      ∑ i : Fin n, ∑ j : Fin n, dR i j • ((0, 0, 0, 0, Matrix.single i j (1 : ℝ)) : Jet5 n) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
      (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
        (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) ?_)))
    simpa [Prod.snd_sum] using mat_basis_decomp dR
  have hmat_term : fderiv ℝ F_flat q (0, 0, 0, 0, dR) =
      ∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * dR i j := by
    rw [hdR_decomp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, fderiv_jet5_single_eq_matrixPartialDeriv hF_diff i j, mul_comm]
  have hp_term : fderiv ℝ F_flat q (0, 0, 0, dp, 0) = ⟪b_vec, dp⟫ := by
    rw [hdp_decomp, map_sum]
    dsimp only [b_vec]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, inner_smul_left, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  have hv_dt : deriv (v x) t = deriv (fun s ↦ deriv (u x) s) t := by
    dsimp only [v]; exact deriv_const_add M₀
  have hdt_x_cd : ContDiffAt ℝ ∞ (fun y : Euc n ↦ deriv (u y) t) x :=
    (contDiffAt_deriv_slice hu).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hv_grad : gradient (fun y ↦ v y t) x = dp := by
    dsimp only [v, dp]
    have hadd : (fun y ↦ M₀ + deriv (u y) t) = (fun _ ↦ M₀) + (fun y ↦ deriv (u y) t) := rfl
    rw [hadd, TauCeti.gradient_add (differentiableAt_const M₀)
      (hdt_x_cd.differentiableAt (by simp))]
    simp [gradient]
  have hv_hess : hessianMatrix (fun y ↦ v y t) x = dR := by
    dsimp only [v, dR]
    have hadd : (fun y ↦ M₀ + deriv (u y) t) = (fun _ ↦ M₀) + (fun y ↦ deriv (u y) t) := rfl
    rw [hadd, hessianMatrix_add contDiffAt_const (hdt_x_cd.of_le (natCast_le_infty 2)),
      hessianMatrix_const, zero_add]
  have hEq2 : deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x t (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪b_vec, gradient (fun y ↦ v y t) x⟫ =
      fderiv ℝ F_flat q (0, 1, 0, 0, 0) +
        deriv (u x) t * fderiv ℝ F_flat q (0, 0, 1, 0, 0) := by
    rw [hv_dt, hv_grad, hv_hess, hEq, hsplit, map_add, map_add, map_add, map_smul, smul_eq_mul,
      hp_term, hmat_term]
    ring
  rw [hEq2]
  have hprod : |deriv (u x) t * fderiv ℝ F_flat q (0, 0, 1, 0, 0)| ≤ L_F * M₂ := by
    rw [abs_mul, mul_comm L_F M₂]
    exact mul_le_mul hdt_bd hLz (abs_nonneg _) ((abs_nonneg _).trans hdt_bd)
  rcases abs_le.mp hLt with ⟨h1l, _⟩
  rcases abs_le.mp hprod with ⟨h2l, _⟩
  linarith

private lemma hessianMatrix_comp_add_right {f : Euc n → ℝ} {x a : Euc n} :
    hessianMatrix (fun y ↦ f (y + a)) x = hessianMatrix f (x + a) := by
  ext i j
  simp only [hessianMatrix_apply]
  have h1 : fderiv ℝ (fun y ↦ f (y + a)) = fun y ↦ fderiv ℝ f (y + a) := by
    funext y; exact fderiv_comp_add_right a
  rw [h1, fderiv_comp_add_right a]

/-- Linearized parabolic supersolution inequality satisfied by `M_k - Δ²_{h e} u`, deduced from
Hessian concavity of `F`. -/
theorem second_diff_supersol_pde
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x x_c e : EuclideanSpace ℝ (Fin n)} {t t_c h M_k C_err : ℝ}
    (hh : 0 < h) (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x' t' z' p' (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x', t', z', p', R₁) ∈ Ω_jet → (x', t', z', p', R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x', t', z', p', (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_conc : ∀ x' t' z' p' (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (∀ θ ∈ Icc (0 : ℝ) 1, (x', t', z', p', (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * F x' t' z' p' R₁ + θ * F x' t' z' p' R₂ ≤
          F x' t' z' p' ((1 - θ) • R₁ + θ • R₂))
    (hu0 : ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hu_p : ContDiffAt ℝ ∞ (uncurry u) (x + h • e, t))
    (hu_m : ContDiffAt ℝ ∞ (uncurry u) (x - h • e, t))
    (hΩ_0 : (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
      hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet)
    (hΩ_p : (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
      hessianMatrix (fun y ↦ u y t) (x + h • e)) ∈ Ω_jet)
    (hΩ_m : (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
      hessianMatrix (fun y ↦ u y t) (x - h • e)) ∈ Ω_jet)
    (herr_0 : |F x_c t_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c)
      (hessianMatrix (fun y ↦ u y t) x) - deriv (u x) t| ≤ C_err)
    (herr_p : |F x_c t_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c)
      (hessianMatrix (fun y ↦ u y t) (x + h • e)) - deriv (u (x + h • e)) t| ≤ C_err)
    (herr_m : |F x_c t_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c)
      (hessianMatrix (fun y ↦ u y t) (x - h • e)) - deriv (u (x - h • e)) t| ≤ C_err) :
    let F₀ : Matrix (Fin n) (Fin n) ℝ → ℝ :=
      F x_c t_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c);
    let A₀ : Matrix (Fin n) (Fin n) ℝ :=
      symPart (matrixPartialDeriv F₀ (hessianMatrix (fun y ↦ u y t) x));
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
      M_k - (u (y + h • e) s + u (y - h • e) s - 2 * u y s) / h ^ 2;
    -(4 * C_err / h ^ 2) ≤ deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n, A₀ i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪(0 : EuclideanSpace ℝ (Fin n)), gradient (fun y ↦ v y t) x⟫ := by
  intro F₀ A₀ v
  let R₀ : Mat n := hessianMatrix (fun y ↦ u y t) x
  let R_p : Mat n := hessianMatrix (fun y ↦ u y t) (x + h • e)
  let R_m : Mat n := hessianMatrix (fun y ↦ u y t) (x - h • e)
  let R_mid : Mat n := (1 - (2⁻¹ : ℝ)) • R_p + (2⁻¹ : ℝ) • R_m
  have hR0_s : R₀.IsSymm :=
    hessianMatrix_isSymm ((hu0.comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2))
  have hRp_s : R_p.IsSymm :=
    hessianMatrix_isSymm ((hu_p.comp (x + h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2))
  have hRm_s : R_m.IsSymm :=
    hessianMatrix_isSymm ((hu_m.comp (x - h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2))
  have hRmid_s : R_mid.IsSymm := (hRp_s.smul _).add (hRm_s.smul _)
  have hseg_pm : ∀ θ ∈ Icc (0 : ℝ) 1,
      (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, (1 - θ) • R_p + θ • R_m) ∈ Ω_jet :=
    hΩ_conv _ _ _ _ R_p R_m hRp_s hRm_s hΩ_p hΩ_m
  have hΩ_mid : (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, R_mid) ∈ Ω_jet :=
    hseg_pm (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩
  have hconc_mid : (1 - (2⁻¹ : ℝ)) * F₀ R_p + (2⁻¹ : ℝ) * F₀ R_m ≤ F₀ R_mid :=
    hF_conc _ _ _ _ R_p R_m hRp_s hRm_s hseg_pm (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩
  have hF0_diff : DifferentiableAt ℝ F₀ R₀ := by
    have hflat : DifferentiableAt ℝ
        (fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
        (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, R₀) :=
      ((hF_sm _ hΩ_0).contDiffAt (hΩ.mem_nhds hΩ_0)).differentiableAt (by simp)
    have hmap : DifferentiableAt ℝ
        (fun M : Mat n ↦ (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, M)) R₀ :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)))
    change DifferentiableAt ℝ ((fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘
      fun M : Mat n ↦ (x_c, t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, M)) R₀
    exact hflat.comp R₀ hmap
  have hfo := concave_first_order_le hF0_diff hR0_s hRmid_s
    (hF_conc _ _ _ _ R₀ R_mid hR0_s hRmid_s (hΩ_conv _ _ _ _ R₀ R_mid hR0_s hRmid_s hΩ_0 hΩ_mid))
  have hR_comb : ∀ i j : Fin n, 2 * (R_mid - R₀) i j = (R_p + R_m - (2 : ℝ) • R₀) i j := by
    intro i j
    simp only [R_mid, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hF_ineq : F₀ R_p + F₀ R_m - 2 * F₀ R₀ ≤
      ∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j := by
    have hmul2 : 2 * (F₀ R_mid - F₀ R₀) ≤
        ∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j := by
      have h1 := mul_le_mul_of_nonneg_left hfo (by norm_num : (0 : ℝ) ≤ 2)
      refine h1.trans_eq ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hR_comb i j]; ring
    linarith
  have hdt_ineq : deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t ≤
      (∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) + 4 * C_err := by
    rcases abs_le.mp herr_0 with ⟨_, h0u⟩
    rcases abs_le.mp herr_p with ⟨hpl, _⟩
    rcases abs_le.mp herr_m with ⟨hml, _⟩
    linarith
  have hd_u0 : DifferentiableAt ℝ (u x) t :=
    (hu0.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hd_up : DifferentiableAt ℝ (u (x + h • e)) t :=
    (hu_p.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hd_um : DifferentiableAt ℝ (u (x - h • e)) t :=
    (hu_m.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hv_dt : deriv (v x) t =
      -(deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t) / h ^ 2 := by
    have h1 : HasDerivAt (v x)
        (0 - (deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t) / h ^ 2) t :=
      (hasDerivAt_const t M_k).sub
        (((hd_up.hasDerivAt.add hd_um.hasDerivAt).sub (hd_u0.hasDerivAt.const_mul 2)).div_const _)
    rw [h1.deriv]; ring
  have hcd0 : ContDiffAt ℝ 2 (fun y ↦ u y t) x :=
    (hu0.comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty 2)
  have hcdp : ContDiffAt ℝ 2 (fun y ↦ u (y + h • e) t) x := by
    have h1 := (hu_p.comp (x + h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2)
    exact h1.comp x (contDiffAt_id.add contDiffAt_const)
  have hcdm : ContDiffAt ℝ 2 (fun y ↦ u (y - h • e) t) x := by
    have h1 := (hu_m.comp (x - h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2)
    exact h1.comp x (contDiffAt_id.sub contDiffAt_const)
  have hv_hess : hessianMatrix (fun y ↦ v y t) x = (-(h ^ 2)⁻¹) • (R_p + R_m - (2 : ℝ) • R₀) := by
    have hsub_eq : (fun y ↦ v y t) =
        (fun _ ↦ M_k) + (-(h ^ 2)⁻¹) •
          (((fun y ↦ u (y + h • e) t) + (fun y ↦ u (y - h • e) t)) +
            (-2 : ℝ) • (fun y ↦ u y t)) := by
      funext y; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcd_sum : ContDiffAt ℝ 2
        ((fun y ↦ u (y + h • e) t) + (fun y ↦ u (y - h • e) t)) x := hcdp.add hcdm
    have hcd_m2 : ContDiffAt ℝ 2 ((-2 : ℝ) • (fun y ↦ u y t)) x := hcd0.const_smul (-2 : ℝ)
    have hcd_comb : ContDiffAt ℝ 2
        ((-(h ^ 2)⁻¹) • (((fun y ↦ u (y + h • e) t) + (fun y ↦ u (y - h • e) t)) +
          (-2 : ℝ) • (fun y ↦ u y t))) x :=
      (hcd_sum.add hcd_m2).const_smul (-(h ^ 2)⁻¹)
    have hplus : hessianMatrix (fun y ↦ u (y + h • e) t) x = R_p :=
      hessianMatrix_comp_add_right (f := fun y ↦ u y t)
    have hminus : hessianMatrix (fun y ↦ u (y - h • e) t) x = R_m := by
      have hrew : (fun y ↦ u (y - h • e) t) = fun y ↦ u (y + -(h • e)) t := by
        funext y; simp [sub_eq_add_neg]
      rw [hrew, hessianMatrix_comp_add_right (f := fun y ↦ u y t), ← sub_eq_add_neg]
    rw [hsub_eq, hessianMatrix_add contDiffAt_const hcd_comb,
      hessianMatrix_const, zero_add, hessianMatrix_smul,
      hessianMatrix_add hcd_sum hcd_m2,
      hessianMatrix_add hcdp hcdm, hessianMatrix_smul, hplus, hminus]
    ext i j
    simp only [R₀, R_p, R_m, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [inner_zero_left, sub_zero, hv_dt, hv_hess]
  have htr : ∑ i : Fin n, ∑ j : Fin n,
      A₀ i j * ((-(h ^ 2)⁻¹) • (R_p + R_m - (2 : ℝ) • R₀)) i j =
      -(∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) / h ^ 2 := by
    rw [div_eq_mul_inv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [htr]
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  rw [show -(deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t) / h ^ 2 -
      -(∑ i, ∑ j, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) / h ^ 2 =
      ((∑ i, ∑ j, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) -
        (deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t)) / h ^ 2 by ring,
    show -(4 * C_err / h ^ 2) = (-4 * C_err) / h ^ 2 by ring]
  exact div_le_div_of_nonneg_right (by linarith) hh2.le

end TauCeti.PDE
end
