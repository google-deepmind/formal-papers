module

public import PaperLib.Dynamics.Flow.Fenichel.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fenichel Zero-Dimensional Base Case, Planar Models, and Sharpness Witnesses

Theorems (under standard Lean axioms) (strictly within `propext`, `Classical.choice`, `Quot.sound`)
complementing `PaperLib.Dynamics.Flow.Fenichel.Persistence`:

1. **Zero-dimensional base case (`Dynamics.fenichel_persistence_zeroDim_baseCase`)**: unconditional
   proof of Fenichel's persistence theorem at $d = 0$ ($M = \{p\}$) in arbitrary finite-dimensional
   real normed vector spaces and for all $r \ge 1$, constructed via `ContractingWith.fixedPoint`
   applied to the Newton-like contraction $T(x) = x - (\mathrm{d}F_p)^{-1} F'(x)$.
2. **Hypothesis-sharpness counterexamples**:
   - `Dynamics.not_fenichel_without_normalHyperbolicity`: dropping normal hyperbolicity for
     $F(x) = x^2$ at $\{0\}$ allows arbitrarily $C^1$-close perturbations $x^2 + \varepsilon$
     admitting no nonempty compact flow-invariant subset.
   - `Dynamics.not_fenichel_without_interior_nbhd`: weakening $M \subseteq \mathrm{int}(\Lambda)$
     to $M \subseteq \Lambda$ ($\Lambda = \{0\}$) for $F(x) = -x$ allows perturbations
     $\vartheta/2 - x + x^2/\vartheta$ that are $\vartheta$-close in $C^1(\{0\})$ yet admit no
     nonempty compact flow-invariant subset.
   - `Dynamics.not_unique_equilibrium_of_c0_close_only`: $C^0$-closeness alone without derivative
     control permits multiple nearby equilibria for $F(x) = -x$.
3. **Planar critical-manifold witnesses**: positive normal hyperbolicity of the vertical critical
   axis $\{s = 0\} \cap \{(s, p) : c + p > 0\}$ for $(s, p) \mapsto (-(c + p + s) s, 0)$,
   contrasted with failure of normal hyperbolicity for $(x, y) \mapsto (x^2, 0)$ along
   $\{0\} \times \mathbb{R}$.

## Main declarations

* `Dynamics.fenichel_persistence_zeroDim_baseCase`,
  `Dynamics.fenichel_localPersistence_zeroDim_baseCase`: unconditional $d = 0$ global and
  local persistence theorems.
* `Dynamics.not_fenichel_without_normalHyperbolicity`: sharpness of normal hyperbolicity.
* `Dynamics.not_fenichel_without_interior_nbhd`: sharpness of $M \subseteq \mathrm{int}(\Lambda)$.
* `Dynamics.not_unique_equilibrium_of_c0_close_only`: failure of uniqueness under $C^0$-closeness
  alone.
* `Dynamics.isNormallyHyperbolicEquilSet_verticalAxis_witness`,
  `Dynamics.not_isNormallyHyperbolicEquilSet_sq_zero`: planar critical-manifold witnesses.

## References

* Justin Eilertsen, Santiago Schnell, *The Quasi-Steady-State Approximations revisited:
  Timescales, small parameters, singularities, and normal forms in enzyme kinetic*,
  arXiv:1911.03445 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric
open scoped NNReal

/-! ### Unconditional $d = 0$ Fenichel Persistence Base Case -/

section ZeroDimBaseCase

/-- **Fenichel Persistence Base Case ($d = 0$)** under standard Lean axioms: for any $C^r$ vector
field ($1 \le r$) on an open set $\Omega$ of a finite-dimensional real normed vector space $E$ with
a hyperbolic equilibrium $p \in \mathrm{int}(\Lambda)$ ($\Lambda \subseteq \Omega$), every
sufficiently $C^1(\Lambda)$-close perturbation $F' \in C^r(\Omega)$ admits a persistent hyperbolic
equilibrium manifold $M' = \{p'\} \subseteq \mathrm{int}(\Lambda)$ flow-invariant under $F'$ and
$C^r$-diffeomorphic to $\{p\}$. -/
theorem fenichel_persistence_zeroDim_baseCase
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {p : E} {Ω Λ : Set E} {r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hp_int : p ∈ interior Λ)
    (hM_nh : IsNormallyHyperbolicEquilSet F ({p} : Set E) 0) :
    ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θ →
      ∃ M' : Set E,
        M' ⊆ interior Λ ∧
        IsCkSubmanifold r Set.univ M' 0 ∧
        IsCompact M' ∧
        IsConnected M' ∧
        IsFlowInvariantSet F' M' ∧
        Nonempty (SubspaceCkDiffeomorph r ({p} : Set E) M') := by
  have hhyp : IsHyperbolicSingularity F p :=
    (isNormallyHyperbolicEquilSet_singleton_iff F p).mp hM_nh
  obtain ⟨_, hp0, hspec⟩ := hhyp
  let L : E →ₗ[ℝ] E := (fderiv ℝ F p).toLinearMap
  have h0_not : (0 : ℂ) ∉ complexifiedSpectrum L := fun h0 ↦ hspec 0 h0 rfl
  have hker : LinearMap.ker L = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    by_contra hv0
    exact h0_not (zero_mem_complexifiedSpectrum_of_ker_ne_bot hv0 (LinearMap.mem_ker.mp hv))
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he_coe : (e : E →L[ℝ] E) = fderiv ℝ F p := by
    ext v
    rfl
  let Cinv : ℝ := max ‖(e.symm : E →L[ℝ] E)‖ 1
  have hCinv_pos : 0 < Cinv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have he_norm : ‖(e.symm : E →L[ℝ] E)‖ ≤ Cinv := le_max_left _ _
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  have hF1 : ContDiffOn ℝ 1 F Ω := hF_smooth.of_le hr1
  have hFd_cont : ContinuousOn (fderiv ℝ F) Ω := hF1.continuousOn_fderiv_of_isOpen hΩ_open le_rfl
  have hpΩ : p ∈ Ω := hΛ_sub (interior_subset hp_int)
  have hFd_at : ContinuousAt (fderiv ℝ F) p := hFd_cont.continuousAt (hΩ_open.mem_nhds hpΩ)
  have hball_fderiv : {x : E | ‖fderiv ℝ F x - fderiv ℝ F p‖ < 1 / (4 * Cinv)} ∈ 𝓝 p := by
    have hlt := (Metric.tendsto_nhds.mp hFd_at) (1 / (4 * Cinv))
      (one_div_pos.mpr (mul_pos (by norm_num) hCinv_pos))
    exact eventually_iff.mp (by simpa only [dist_eq_norm] using hlt)
  have hnhds : interior Λ ∩ {x : E | ‖fderiv ℝ F x - fderiv ℝ F p‖ < 1 / (4 * Cinv)} ∈ 𝓝 p :=
    inter_mem (isOpen_interior.mem_nhds hp_int) hball_fderiv
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  let θ : ℝ := min (δ / (2 * Cinv)) (1 / (4 * Cinv))
  have hθ_pos : 0 < θ :=
    lt_min (div_pos hδ_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hCinv_pos))
      (one_div_pos.mpr (mul_pos (by norm_num) hCinv_pos))
  refine ⟨θ, hθ_pos, fun F' hF'_smooth hclose ↦ ?_⟩
  let T : E → E := fun x ↦ x - e.symm (F' x)
  have hT_diff : ∀ x ∈ closedBall p δ, DifferentiableAt ℝ T x := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hΛ_sub (interior_subset (hδ_sub hx).1)
    have hF'x : DifferentiableAt ℝ F' x :=
      ((hF'_smooth.of_le hr1).contDiffAt (hΩ_open.mem_nhds hxΩ)).differentiableAt one_ne_zero
    exact differentiableAt_id.sub ((e.symm : E →L[ℝ] E).differentiableAt.comp x hF'x)
  have hT_fderiv_le : ∀ x ∈ closedBall p δ, ‖fderiv ℝ T x‖₊ ≤ (1 / 2 : ℝ≥0) := fun x hx ↦ by
    have hx_int : x ∈ interior Λ := (hδ_sub hx).1
    have hxΛ : x ∈ Λ := interior_subset hx_int
    have hxΩ : x ∈ Ω := hΛ_sub hxΛ
    have hF'x : DifferentiableAt ℝ F' x :=
      ((hF'_smooth.of_le hr1).contDiffAt (hΩ_open.mem_nhds hxΩ)).differentiableAt one_ne_zero
    have hfT : fderiv ℝ T x =
        ContinuousLinearMap.id ℝ E - (e.symm : E →L[ℝ] E).comp (fderiv ℝ F' x) := by
      have hsub : HasFDerivAt T
          (ContinuousLinearMap.id ℝ E - (e.symm : E →L[ℝ] E).comp (fderiv ℝ F' x)) x :=
        (hasFDerivAt_id x).sub ((e.symm : E →L[ℝ] E).hasFDerivAt.comp x hF'x.hasFDerivAt)
      exact hsub.fderiv
    have hcomp_eq :
        ContinuousLinearMap.id ℝ E - (e.symm : E →L[ℝ] E).comp (fderiv ℝ F' x) =
          (e.symm : E →L[ℝ] E).comp (fderiv ℝ F p - fderiv ℝ F' x) := by
      ext v
      simp [← he_coe]
    have hnorm_diff : ‖fderiv ℝ F p - fderiv ℝ F' x‖ ≤ 1 / (2 * Cinv) := by
      have h1 : ‖fderiv ℝ F p - fderiv ℝ F x‖ ≤ 1 / (4 * Cinv) := by
        rw [norm_sub_rev]
        exact ((hδ_sub hx).2 : ‖fderiv ℝ F x - fderiv ℝ F p‖ < _).le
      have h2 : ‖fderiv ℝ F x - fderiv ℝ F' x‖ ≤ 1 / (4 * Cinv) :=
        (hclose.norm_fderiv_sub_le hxΛ).trans (min_le_right _ _)
      calc ‖fderiv ℝ F p - fderiv ℝ F' x‖
          ≤ ‖fderiv ℝ F p - fderiv ℝ F x‖ + ‖fderiv ℝ F x - fderiv ℝ F' x‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 1 / (4 * Cinv) + 1 / (4 * Cinv) := add_le_add h1 h2
        _ = 1 / (2 * Cinv) := by ring
    have hle_real : ‖fderiv ℝ T x‖ ≤ 1 / 2 := by
      rw [hfT, hcomp_eq]
      calc ‖(e.symm : E →L[ℝ] E).comp (fderiv ℝ F p - fderiv ℝ F' x)‖
          ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖fderiv ℝ F p - fderiv ℝ F' x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Cinv * (1 / (2 * Cinv)) :=
              mul_le_mul he_norm hnorm_diff (norm_nonneg _) hCinv_pos.le
        _ = 1 / 2 := by field_simp [hCinv_pos.ne']
    exact_mod_cast hle_real
  have hT_lip : LipschitzOnWith (1 / 2 : ℝ≥0) T (closedBall p δ) :=
    (convex_closedBall p δ).lipschitzOnWith_of_nnNorm_fderiv_le hT_diff hT_fderiv_le
  have hTp_dist : dist (T p) p ≤ δ / 2 := by
    have hpΛ : p ∈ Λ := interior_subset hp_int
    rw [dist_eq_norm]
    have heq : T p - p = -(e.symm (F' p)) := by simp [T]
    have hF0p : F p - F' p = -(F' p) := by simp [hp0]
    rw [heq, norm_neg]
    calc ‖e.symm (F' p)‖
        = ‖e.symm (-(F p - F' p))‖ := by rw [hF0p, neg_neg]
      _ = ‖(e.symm : E →L[ℝ] E) (F p - F' p)‖ := by rw [map_neg, norm_neg]; rfl
      _ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖F p - F' p‖ :=
            ContinuousLinearMap.le_opNorm (e.symm : E →L[ℝ] E) (F p - F' p)
      _ ≤ Cinv * (δ / (2 * Cinv)) :=
            mul_le_mul he_norm ((hclose.norm_sub_le hpΛ).trans (min_le_left _ _))
              (norm_nonneg _) hCinv_pos.le
      _ = δ / 2 := by field_simp [hCinv_pos.ne']
  have hmaps : MapsTo T (closedBall p δ) (closedBall p δ) := fun x hx ↦ by
    rw [mem_closedBall] at hx ⊢
    calc dist (T x) p ≤ dist (T x) (T p) + dist (T p) p := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) * dist x p + δ / 2 := by
            gcongr
            exact hT_lip.dist_le_mul x hx p (mem_closedBall_self hδ_pos.le)
      _ ≤ (1 / 2 : ℝ) * δ + δ / 2 := by gcongr
      _ = δ := by ring
  let B : Set E := closedBall p δ
  have hB_complete : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  have hB_ne : Nonempty B := ⟨⟨p, mem_closedBall_self hδ_pos.le⟩⟩
  let TB : B → B := fun x ↦ ⟨T x.val, hmaps x.property⟩
  have hTB_con : ContractingWith (1 / 2 : ℝ≥0) TB := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    exact hT_lip.dist_le_mul x.val x.property y.val y.property
  let pB : B := hTB_con.fixedPoint TB
  have hpB_fix : TB pB = pB := hTB_con.fixedPoint_isFixedPt
  let p' : E := pB.val
  have hp'_mem : p' ∈ closedBall p δ := pB.property
  have hp'_int : p' ∈ interior Λ := (hδ_sub hp'_mem).1
  have hp'_fix : T p' = p' := congrArg Subtype.val hpB_fix
  have hp'_zero : F' p' = 0 := by
    have he0 : e.symm (F' p') = 0 := sub_eq_self.mp (show p' - e.symm (F' p') = p' from hp'_fix)
    exact e.symm.injective (he0.trans (map_zero e.symm).symm)
  let hhomeo : ({p} : Set E) ≃ₜ ({p'} : Set E) :=
    { toFun := fun _ ↦ ⟨p', rfl⟩
      invFun := fun _ ↦ ⟨p, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (mem_singleton_iff.mp hx).symm
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (mem_singleton_iff.mp hy).symm }
  let hdiffeo : SubspaceCkDiffeomorph r ({p} : Set E) ({p'} : Set E) :=
    SubspaceCkDiffeomorph.ofContDiffOn hhomeo isOpen_univ (subset_univ _) isOpen_univ
      (subset_univ _) (f := fun _ ↦ p') (g := fun _ ↦ p) contDiffOn_const contDiffOn_const
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  refine ⟨{p'}, singleton_subset_iff.mpr hp'_int,
    isCkSubmanifold_singleton (by exact_mod_cast hr) p', isCompact_singleton, isConnected_singleton,
    (isFlowInvariantSet_singleton_iff F' p').mpr hp'_zero, ⟨hdiffeo⟩⟩

/-- **Fenichel Local Persistence Base Case ($d = 0$)** under standard Lean axioms: any compact
subset $K \subseteq M_0 \cap \mathrm{int}(\Lambda)$ of a $0$-dimensional normally hyperbolic
equilibrium submanifold $M_0$ is finite, and persists under sufficiently $C^1(\Lambda)$-close
perturbations $F' \in C^r(\Omega)$ to a $0$-dimensional locally flow-invariant submanifold
$M' = K' \subseteq \mathrm{int}(\Lambda)$ subspace $C^r$-diffeomorphic to $K$. -/
theorem fenichel_localPersistence_zeroDim_baseCase
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {M₀ K Ω Λ : Set E} {r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hΛ_sub : Λ ⊆ Ω)
    (hF_smooth : ContDiffOn ℝ r F Ω)
    (hM₀_sub : IsCkSubmanifold r Set.univ M₀ 0)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F M₀ 0)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ) :
    ∃ θ > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θ →
      ∃ M' K' : Set E,
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkSubmanifold r Set.univ M' 0 ∧
        IsLocallyFlowInvariantSet F' M' ∧
        IsCompact K' ∧
        Nonempty (SubspaceCkDiffeomorph r K K') := by
  have hr1 : (1 : ℕ∞) ≤ r := by exact_mod_cast hr
  have hK_iso : ∀ x : K, ∃ W : Set E, IsOpen W ∧ (x : E) ∈ W ∧ K ∩ W = {(x : E)} := by
    intro x
    obtain ⟨c⟩ := hM₀_sub.2.2 x.val (hK_sub x.property)
    refine ⟨c.W, c.isOpen_W, c.center_mem_W, ?_⟩
    ext y
    constructor
    · rintro ⟨hyK, hyW⟩
      have hy_im : y ∈ c.φ '' c.U := c.image_φ.symm ▸ ⟨hK_sub hyK, hyW⟩
      rcases hy_im with ⟨u, -, rfl⟩
      have hu0 : u = 0 := Subsingleton.elim u 0
      rw [hu0, c.φ_zero]
      exact mem_singleton _
    · rintro rfl
      exact ⟨x.property, c.center_mem_W⟩
  choose W hW_open hxW hKW using hK_iso
  classical
  have hK_fin : K.Finite := by
    have hcov : K ⊆ ⋃ x : K, W x := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
    rcases hK_comp.elim_finite_subcover W hW_open hcov with ⟨t, htcov⟩
    have hsub : K ⊆ ((t.image Subtype.val : Finset E) : Set E) := by
      intro y hy
      have := htcov hy
      simp only [mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hxt, hyW⟩
      have hy_eq : y ∈ K ∩ W x := ⟨hy, hyW⟩
      rw [hKW x] at hy_eq
      rw [mem_singleton_iff.mp hy_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxt)
    exact (t.image Subtype.val).finite_toSet.subset hsub
  rcases eq_empty_or_nonempty K with rfl | hK_ne
  · refine ⟨1, zero_lt_one, fun _ _ _ ↦ ⟨∅, ∅, Subset.rfl, empty_subset _,
      ⟨hr1, subset_univ _, fun _ h ↦ h.elim⟩, fun _ h ↦ h.elim, isCompact_empty,
      ⟨SubspaceCkDiffeomorph.refl r ∅⟩⟩⟩
  let s : Finset E := hK_fin.toFinset
  have hs_ne : s.Nonempty := by
    rcases hK_ne with ⟨x, hx⟩
    exact ⟨x, hK_fin.mem_toFinset.mpr hx⟩
  have hs_mem : ∀ x, x ∈ s ↔ x ∈ K := fun x ↦ hK_fin.mem_toFinset
  let pairs : Finset (E × E) := (s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2)
  let δ₀ : ℝ := if hp : pairs.Nonempty then pairs.inf' hp (fun p ↦ dist p.1 p.2 / 3) else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    split_ifs with hp
    · rw [Finset.lt_inf'_iff]
      intro p hp_mem
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp_mem).2
      exact div_pos (dist_pos.mpr hne) (by norm_num)
    · exact zero_lt_one
  have hδ₀_le : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → δ₀ ≤ dist x y / 3 := by
    intro x hx y hy hxy
    have hmem : (x, y) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hs_mem x).mpr hx, (hs_mem y).mpr hy⟩, hxy⟩
    have hp : pairs.Nonempty := ⟨(x, y), hmem⟩
    dsimp [δ₀]
    split_ifs
    exact Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2 / 3) hmem
  have hrad : ∀ x ∈ K, ∃ rx > (0 : ℝ),
      rx ≤ δ₀ ∧ closedBall x rx ⊆ interior Λ := by
    intro x hx
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (isOpen_interior.mem_nhds (hK_int hx))
    refine ⟨min r₁ δ₀, lt_min hr₁ hδ₀_pos, min_le_right _ _, ?_⟩
    exact (closedBall_subset_closedBall (min_le_left _ _)).trans hr₁_sub
  choose rad hrad_pos hrad_le hrad_sub using hrad
  have hball_disj : ∀ (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K), x ≠ y →
      Disjoint (closedBall x (rad x hx)) (closedBall y (rad y hy)) := by
    intro x hx y hy hxy
    rw [disjoint_left]
    intro z hzx hzy
    have h1 := dist_triangle x z y
    rw [mem_closedBall, dist_comm z x] at hzx
    rw [mem_closedBall] at hzy
    have hle1 : rad x hx ≤ dist x y / 3 := (hrad_le x hx).trans (hδ₀_le x hx y hy hxy)
    have hle2 : rad y hy ≤ dist x y / 3 := (hrad_le y hy).trans (hδ₀_le x hx y hy hxy)
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    linarith
  have hsing_nh : ∀ x ∈ K, IsNormallyHyperbolicEquilSet F ({x} : Set E) 0 := by
    intro x hx
    have hxM : x ∈ M₀ := hK_sub hx
    obtain ⟨c⟩ := hM₀_sub.2.2 x hxM
    have hT0 : geomTangentSubspace (1 : WithTop ℕ∞) M₀ x = ⊥ := by
      have hfin := c.finrank_geomTangentSubspace (by exact_mod_cast hr)
      have : FiniteDimensional ℝ (geomTangentSubspace (1 : WithTop ℕ∞) M₀ x) :=
        c.finiteDimensional_geomTangentSubspace (by exact_mod_cast hr)
      exact Submodule.finrank_eq_zero.mp hfin
    obtain ⟨N, hc, hspec⟩ := hM₀_nh.2.2 x hxM
    rw [hT0] at hc
    have hN_top : N = ⊤ := eq_top_of_isCompl_bot hc.symm
    have ⟨hx0, hx_diff⟩ := hM₀_nh.2.1 x hxM
    refine (isNormallyHyperbolicEquilSet_singleton_iff F x).mpr ⟨hx_diff, hx0, ?_⟩
    obtain ⟨hN_inv, hN_spec⟩ := hspec
    let L := (fderiv ℝ F x).toLinearMap
    let e : ↥N ≃ₗ[ℝ] E := (LinearEquiv.ofEq N ⊤ hN_top).trans Submodule.topEquiv
    have hconj : e.conj (L.restrict hN_inv) = L := by ext w; rfl
    intro z hz
    change z ∈ complexifiedSpectrum L at hz
    rw [← hconj, complexifiedSpectrum_conj] at hz
    exact hN_spec z hz
  have hloc : ∀ (x : E) (hx : x ∈ s), ∃ θx > (0 : ℝ), ∀ F' : E → E,
      ContDiffOn ℝ r F' Ω → IsC1CloseOn F F' Λ θx →
      ∃ x' ∈ ball x (rad x ((hs_mem x).mp hx)), F' x' = 0 := by
    intro x hx
    have hxK : x ∈ K := (hs_mem x).mp hx
    let Λx : Set E := closedBall x (rad x hxK)
    have hΛx_sub : Λx ⊆ Ω := (hrad_sub x hxK).trans (interior_subset.trans hΛ_sub)
    have hx_int : x ∈ interior Λx :=
      mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x (hrad_pos x hxK))
    obtain ⟨θx, hθx, hpersx⟩ := fenichel_persistence_zeroDim_baseCase hr hΩ_open hΛx_sub
      hF_smooth hx_int (hsing_nh x hxK)
    refine ⟨θx, hθx, fun F' hF' hclose ↦ ?_⟩
    have hclosex : IsC1CloseOn F F' Λx θx :=
      hclose.mono_set ((hrad_sub x hxK).trans interior_subset)
    obtain ⟨M', hM'_int, -, hM'_comp, hM'_conn, hM'_flow, ⟨hdiff⟩⟩ := hpersx F' hF' hclosex
    obtain ⟨x', hx'M'⟩ := hM'_conn.nonempty
    have hsub : Subsingleton M' := hdiff.toHomeomorph.symm.injective.subsingleton
    have hM'_eq : M' = {x'} := by
      ext y
      constructor
      · intro hy
        exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : M') ⟨x', hx'M'⟩)
      · intro hy
        rw [mem_singleton_iff.mp hy]
        exact hx'M'
    rw [hM'_eq, isFlowInvariantSet_singleton_iff] at hM'_flow
    have hx'_ball : x' ∈ ball x (rad x hxK) := by
      have : x' ∈ interior (closedBall x (rad x hxK)) := hM'_int hx'M'
      exact interior_closedBall x (hrad_pos x hxK).ne' ▸ this
    exact ⟨x', hx'_ball, hM'_flow⟩
  choose θx hθx_pos hpersx using hloc
  let θ : ℝ := s.inf' hs_ne fun x ↦ if hx : x ∈ s then θx x hx else 1
  have hθ_pos : 0 < θ := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    split_ifs
    exact hθx_pos x hx
  refine ⟨θ, hθ_pos, fun F' hF' hclose ↦ ?_⟩
  have hpick : ∀ x : ↥s, ∃ x' ∈ ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)), F' x' =
      0 := by
    intro ⟨x, hx⟩
    have hθ_le : θ ≤ θx x hx := by
      have h1 := Finset.inf'_le (fun y ↦ if hy : y ∈ s then θx y hy else 1) hx
      split_ifs at h1
      exact h1
    exact hpersx x hx F' hF' (hclose.mono_radius hθ_le)
  choose pt hpt_ball hpt_zero using hpick
  let K' : Set E := Set.range pt
  have hK'_int : K' ⊆ interior Λ := by
    rintro _ ⟨x, rfl⟩
    exact hrad_sub x.val ((hs_mem x.val).mp x.property) (ball_subset_closedBall (hpt_ball x))
  have hK'_fin : K'.Finite := Set.finite_range pt
  have hK'_comp : IsCompact K' := hK'_fin.isCompact
  have hpt_inj : Function.Injective pt := by
    intro x y hxy
    by_contra hne
    have hne_val : (x : E) ≠ (y : E) := fun h ↦ hne (Subtype.ext h)
    have hdisj := hball_disj x.val ((hs_mem x.val).mp x.property) y.val
        ((hs_mem y.val).mp y.property) hne_val
    have hx_mem : pt x ∈ closedBall (x : E) (rad x.val ((hs_mem x.val).mp x.property)) :=
      ball_subset_closedBall (hpt_ball x)
    have hy_mem : pt x ∈ closedBall (y : E) (rad y.val ((hs_mem y.val).mp y.property)) := by
      rw [hxy]
      exact ball_subset_closedBall (hpt_ball y)
    exact (disjoint_left.mp hdisj) hx_mem hy_mem
  have hK'_sub : IsCkSubmanifold r Set.univ K' 0 := by
    refine ⟨hr1, subset_univ _, fun z hz ↦ ?_⟩
    rcases hz with ⟨x, rfl⟩
    let Wx : Set E := ball (x : E) (rad x.val ((hs_mem x.val).mp x.property))
    refine ⟨{
      U := Set.univ
      W := Wx
      φ := fun _ ↦ pt x
      ψ := fun _ ↦ 0
      isOpen_U := isOpen_univ
      zero_mem_U := mem_univ 0
      isOpen_W := isOpen_ball
      center_mem_W := hpt_ball x
      W_subset := subset_univ _
      contDiffOn_φ := contDiff_const.contDiffOn
      φ_zero := rfl
      contDiffOn_ψ := contDiff_const.contDiffOn
      ψ_center := rfl
      image_φ := by
        ext w
        constructor
        · rintro ⟨-, -, rfl⟩
          exact ⟨⟨x, rfl⟩, hpt_ball x⟩
        · rintro ⟨⟨y, rfl⟩, hwW⟩
          have hyx : y = x := by
            by_contra hne
            have hne_val : (y : E) ≠ (x : E) := fun h ↦ hne (Subtype.ext h)
            have hdisj := hball_disj y.val ((hs_mem y.val).mp y.property) x.val
                ((hs_mem x.val).mp x.property) hne_val
            exact (disjoint_left.mp hdisj) (ball_subset_closedBall (hpt_ball y))
              (ball_subset_closedBall hwW)
          subst hyx
          exact ⟨0, mem_univ 0, rfl⟩
      left_inv := fun u _ ↦ Subsingleton.elim 0 u
      right_inv := fun w hw ↦ by
        rcases hw with ⟨⟨y, rfl⟩, hwW⟩
        have hyx : y = x := by
          by_contra hne
          have hne_val : (y : E) ≠ (x : E) := fun h ↦ hne (Subtype.ext h)
          have hdisj := hball_disj y.val ((hs_mem y.val).mp y.property) x.val
              ((hs_mem x.val).mp x.property) hne_val
          exact (disjoint_left.mp hdisj) (ball_subset_closedBall (hpt_ball y))
            (ball_subset_closedBall hwW)
        rw [hyx] }⟩
  have hK'_loc : IsLocallyFlowInvariantSet F' K' := by
    rintro z ⟨x, rfl⟩
    exact ⟨1, zero_lt_one, fun _ ↦ pt x, rfl, fun t _ ↦
      ⟨by simpa [hpt_zero x] using hasDerivAt_const t (pt x), ⟨x, rfl⟩⟩⟩
  let fEquiv : K ≃ K' :=
    Equiv.ofBijective
      (fun x : K ↦ (⟨pt ⟨x.val, (hs_mem x.val).mpr x.property⟩, ⟨⟨x.val,
          (hs_mem x.val).mpr x.property⟩, rfl⟩⟩ : K'))
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥s → E) (hpt_inj (congrArg Subtype.val h))),
       fun ⟨_, x, rfl⟩ ↦ ⟨⟨x.val, (hs_mem x.val).mp x.property⟩, rfl⟩⟩
  have hK_disc : DiscreteTopology K := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, hx⟩
    have hopen : IsOpen ((Subtype.val : K → E) ⁻¹' W ⟨x, hx⟩) :=
      (hW_open ⟨x, hx⟩).preimage continuous_subtypeVal
    have heq : (Subtype.val : K → E) ⁻¹' W ⟨x, hx⟩ = ({⟨x, hx⟩} : Set K) := by
      ext ⟨y, hy⟩
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
      constructor
      · intro hyW
        have hy_mem : y ∈ K ∩ W ⟨x, hx⟩ := ⟨hy, hyW⟩
        rw [hKW ⟨x, hx⟩] at hy_mem
        exact mem_singleton_iff.mp hy_mem
      · intro h
        rw [h]
        exact hxW ⟨x, hx⟩
    exact heq ▸ hopen
  have hK'_disc : DiscreteTopology K' := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨z, ⟨x, rfl⟩⟩
    have hopen : IsOpen ((Subtype.val : K' → E) ⁻¹'
        ball (x : E) (rad x.val ((hs_mem x.val).mp x.property))) :=
      isOpen_ball.preimage continuous_subtypeVal
    have heq : (Subtype.val : K' → E) ⁻¹'
        ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)) =
            ({⟨pt x, ⟨x, rfl⟩⟩} : Set K') := by
      ext ⟨w, ⟨y, rfl⟩⟩
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
      constructor
      · intro hw
        by_contra hne
        have hne' : y ≠ x := fun h ↦ hne (by rw [h])
        have hne_val : (y : E) ≠ (x : E) := fun h ↦ hne' (Subtype.ext h)
        have hdisj := hball_disj y.val ((hs_mem y.val).mp y.property) x.val
            ((hs_mem x.val).mp x.property) hne_val
        exact (disjoint_left.mp hdisj) (ball_subset_closedBall (hpt_ball y))
          (ball_subset_closedBall hw)
      · intro h
        rw [h]
        exact hpt_ball x
    exact heq ▸ hopen
  let hhomeo : K ≃ₜ K' :=
    { toEquiv := fEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let hdiffeo : SubspaceCkDiffeomorph r K K' :=
    { toHomeomorph := hhomeo
      fwd_ext := fun x hx ↦ by
        let xs : ↥s := ⟨x, (hs_mem x).mpr hx⟩
        refine ⟨W ⟨x, hx⟩, hW_open ⟨x, hx⟩, hxW ⟨x, hx⟩, fun _ ↦ pt xs, contDiffOn_const, ?_⟩
        intro y hy hyW
        have hy_mem : y ∈ K ∩ W ⟨x, hx⟩ := ⟨hy, hyW⟩
        rw [hKW ⟨x, hx⟩] at hy_mem
        have hyx := mem_singleton_iff.mp hy_mem
        subst hyx
        rfl
      inv_ext := fun z hz ↦ by
        rcases hz with ⟨x, rfl⟩
        refine ⟨ball (x : E) (rad x.val ((hs_mem x.val).mp x.property)), isOpen_ball, hpt_ball x,
          fun _ ↦ (x : E), contDiffOn_const, ?_⟩
        intro w hw hw_ball
        rcases hw with ⟨y, rfl⟩
        have hyx : y = x := by
          by_contra hne
          have hne_val : (y : E) ≠ (x : E) := fun h ↦ hne (Subtype.ext h)
          have hdisj := hball_disj y.val ((hs_mem y.val).mp y.property) x.val
              ((hs_mem x.val).mp x.property) hne_val
          exact (disjoint_left.mp hdisj) (ball_subset_closedBall (hpt_ball y))
            (ball_subset_closedBall hw_ball)
        have heq_sub : hhomeo.symm ⟨pt y, ⟨y, rfl⟩⟩ = ⟨y.val, (hs_mem y.val).mp y.property⟩ :=
          hhomeo.symm_apply_apply ⟨y.val, (hs_mem y.val).mp y.property⟩
        have heq_val : (hhomeo.symm ⟨pt y, ⟨y, rfl⟩⟩ : E) = (y : E) :=
          congrArg Subtype.val heq_sub
        rw [heq_val, hyx] }
  exact ⟨K', K', Subset.rfl, hK'_int, hK'_sub, hK'_loc, hK'_comp, ⟨hdiffeo⟩⟩

end ZeroDimBaseCase

/-! ### Hypothesis-Sharpness Counterexamples (All under standard Lean axioms) -/

section SharpnessWitnesses

private lemma no_compact_flowInvariant_of_lower_bound {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF : ∀ x : ℝ, c ≤ F x) :
    ¬ ∃ M : Set ℝ, M.Nonempty ∧ IsCompact M ∧ IsFlowInvariantSet F M := by
  rintro ⟨M, ⟨x₀, hx₀⟩, hM_comp, hM_inv⟩
  obtain ⟨γ, hγ0, hγ_deriv, hγ_mem⟩ := hM_inv x₀ hx₀
  obtain ⟨R, hR⟩ := hM_comp.isBounded.subset_closedBall (0 : ℝ)
  let T : ℝ := (|x₀| + R + 1) / c
  have hR0 : 0 ≤ R := by
    have hm := hR hx₀
    rw [mem_closedBall, dist_zero_right] at hm
    exact (norm_nonneg x₀).trans hm
  have hT_nonneg : 0 ≤ T := div_nonneg (by positivity) hc.le
  have hcont : ContinuousOn (fun s ↦ γ s - c * s) (Icc 0 T) :=
    ((continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt).sub
      (continuous_const.mul continuous_id)).continuousOn
  have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) T),
      HasDerivWithinAt (fun s ↦ γ s - c * s) (F (γ t) - c) (interior (Icc 0 T)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact ((hγ_deriv t).fun_sub hlin).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hcont hderiv
    fun t _ ↦ sub_nonneg.mpr (hF (γ t))
  have hmean : γ T - γ 0 ≥ c * T := by
    have hle := hmono ⟨le_rfl, hT_nonneg⟩ ⟨hT_nonneg, le_rfl⟩ hT_nonneg
    linarith
  have hbd : |γ T| ≤ R := by
    simpa [Real.norm_eq_abs] using hR (hγ_mem T)
  have hcT : c * T = |x₀| + R + 1 := mul_div_cancel₀ _ hc.ne'
  have hlt : R + 1 ≤ γ T := by
    have h0' : -|x₀| ≤ γ 0 := by rw [hγ0]; exact neg_abs_le x₀
    linarith
  linarith [le_abs_self (γ T)]

/-- **Sharpness of normal hyperbolicity**: without `Dynamics.IsNormallyHyperbolicEquilSet`,
Fenichel's persistence fails even for $C^\infty$ $1$-dimensional systems ($F(x) = x^2$,
$M = \{0\} \subseteq \mathrm{int}([-1, 1])$): arbitrarily $C^1$-close perturbations
$x^2 + \varepsilon$ have no nonempty compact flow-invariant subset. -/
theorem not_fenichel_without_normalHyperbolicity :
    let F : ℝ → ℝ := fun x ↦ x ^ 2
    let M : Set ℝ := {0}
    let Λ : Set ℝ := Icc (-1) 1
    IsCkSubmanifold 1 Set.univ M 0 ∧
      IsCompact M ∧
      IsConnected M ∧
      M ⊆ interior Λ ∧
      (∀ x ∈ M, F x = 0) ∧
      ContDiff ℝ 1 F ∧
      ¬ IsNormallyHyperbolicEquilSet F M 0 ∧
      ∀ θ > (0 : ℝ), ∃ F' : ℝ → ℝ,
        ContDiff ℝ 1 F' ∧ IsC1CloseOn F F' Λ θ ∧
          ¬ ∃ M' : Set ℝ, M'.Nonempty ∧ IsCompact M' ∧ IsFlowInvariantSet F' M' := by
  intro F M Λ
  have hF_cd : ContDiff ℝ 1 F := contDiff_id.pow 2
  have hM_int : M ⊆ interior Λ := by
    intro x hx
    rw [mem_singleton_iff.mp hx, interior_Icc]
    norm_num
  have h_not_nh : ¬ IsNormallyHyperbolicEquilSet F M 0 := by
    intro hnh
    have hhyp := (isNormallyHyperbolicEquilSet_singleton_iff F 0).mp hnh
    have hf0 : fderiv ℝ F 0 = 0 := by
      ext
      simp [F, (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt.fderiv]
    have hmem0 : (0 : ℂ) ∈ complexifiedSpectrum (fderiv ℝ F 0).toLinearMap := by
      refine zero_mem_complexifiedSpectrum_of_ker_ne_bot (w := (1 : ℝ)) one_ne_zero ?_
      rw [hf0]
      simp
    exact hhyp.2.2 0 hmem0 rfl
  refine ⟨isCkSubmanifold_singleton le_rfl 0, isCompact_singleton, isConnected_singleton, hM_int,
    fun x hx ↦ by simp [F, mem_singleton_iff.mp hx], hF_cd, h_not_nh, fun θ hθ ↦ ?_⟩
  let ε : ℝ := min θ 1 / 2
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ θ := by
    calc min θ 1 / 2 ≤ θ / 2 := by gcongr; exact min_le_left _ _
      _ ≤ θ := half_le_self hθ.le
  let F' : ℝ → ℝ := fun x ↦ x ^ 2 + ε
  refine ⟨F', hF_cd.add contDiff_const, ⟨hθ.le, fun x _ ↦ ⟨?_, ?_⟩⟩,
    no_compact_flowInvariant_of_lower_bound hε_pos
      fun x ↦ by dsimp [F']; linarith [sq_nonneg x]⟩
  · have heq : F x - F' x = -ε := by dsimp [F, F']; ring
    rw [heq, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
    exact hε_le
  · have hdf : fderiv ℝ F' x = fderiv ℝ F x := by
      have h1 : HasFDerivAt F (fderiv ℝ F x) x := (hF_cd.differentiable one_ne_zero x).hasFDerivAt
      exact (h1.add_const ε).fderiv
    rw [hdf, sub_self, norm_zero]
    exact hθ.le

/-- **Sharpness of neighborhood condition $M \subseteq \mathrm{int}(\Lambda)$**: weakening
$M \subseteq \mathrm{int}(\Lambda)$ to $M \subseteq \Lambda$ ($\Lambda = M = \{0\}$) allows
arbitrarily $C^1(\{0\})$-close perturbations of $F(x) = -x$ having no nonempty compact
flow-invariant subset anywhere. -/
theorem not_fenichel_without_interior_nbhd :
    let F : ℝ → ℝ := fun x ↦ -x
    let M : Set ℝ := {0}
    let Λ : Set ℝ := {0}
    IsCkSubmanifold 1 Set.univ M 0 ∧
      IsCompact M ∧
      IsConnected M ∧
      M ⊆ Λ ∧
      ContDiff ℝ 1 F ∧
      IsNormallyHyperbolicEquilSet F M 0 ∧
      ∀ θ > (0 : ℝ), ∃ F' : ℝ → ℝ,
        ContDiff ℝ 1 F' ∧ IsC1CloseOn F F' Λ θ ∧
          ¬ ∃ M' : Set ℝ, M'.Nonempty ∧ IsCompact M' ∧ IsFlowInvariantSet F' M' := by
  intro F M Λ
  have hF_cd : ContDiff ℝ 1 F := contDiff_id.neg
  have h_nh : IsNormallyHyperbolicEquilSet F M 0 := by
    rw [isNormallyHyperbolicEquilSet_singleton_iff]
    refine ⟨hF_cd.differentiable one_ne_zero 0, by simp [F], fun z hz ↦ ?_⟩
    have hf : fderiv ℝ F 0 = -ContinuousLinearMap.id ℝ ℝ :=
      (hasFDerivAt_id (0 : ℝ)).neg.fderiv
    rw [hf, mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
    have hbase : (-ContinuousLinearMap.id ℝ ℝ).toLinearMap.baseChange ℂ = -1 := by
      change (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)).baseChange ℂ = -(LinearMap.id : _ →ₗ[ℂ] _)
      rw [LinearMap.baseChange_neg, LinearMap.baseChange_id]
    rw [hbase, sub_neg_eq_add] at hz
    intro hre
    have h0 : z + 1 = 0 := by
      by_contra hne
      have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ℝ)) (z + 1)) :=
        (Ne.isUnit hne).map _
      rw [map_add, map_one] at hu
      exact hz hu
    have hzeq : z = -1 := eq_neg_of_add_eq_zero_left h0
    rw [hzeq] at hre
    norm_num at hre
  refine ⟨isCkSubmanifold_singleton le_rfl 0, isCompact_singleton, isConnected_singleton,
    Subset.rfl, hF_cd, h_nh, fun θ hθ ↦ ?_⟩
  let F' : ℝ → ℝ := fun x ↦ θ / 2 - x + x ^ 2 / θ
  have hF'_cd : ContDiff ℝ 1 F' :=
    (contDiff_const.sub contDiff_id).add ((contDiff_id.pow 2).div_const θ)
  have hF'_close : IsC1CloseOn F F' Λ θ := by
    refine ⟨hθ.le, fun x hx ↦ ?_⟩
    rcases mem_singleton_iff.mp hx with rfl
    refine ⟨?_, ?_⟩
    · simp only [F, F', zero_pow two_ne_zero, zero_div, sub_zero, add_zero, zero_sub, neg_zero]
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hθ)]
      exact half_le_self hθ.le
    · have hd0 : HasDerivAt F' (-1) 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ θ / 2 - x) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (θ / 2)).fun_sub (hasDerivAt_id (0 : ℝ))
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / θ) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const θ
        simpa [F'] using h1.fun_add h2
      have hfd0 : fderiv ℝ F' 0 = -ContinuousLinearMap.id ℝ ℝ := by
        ext
        simp [hd0.hasFDerivAt.fderiv]
      have hfdF : fderiv ℝ F 0 = -ContinuousLinearMap.id ℝ ℝ :=
        (hasFDerivAt_id (0 : ℝ)).neg.fderiv
      rw [hfdF, hfd0, sub_self, norm_zero]
      exact hθ.le
  have hF'_lb : ∀ x : ℝ, θ / 4 ≤ F' x := fun x ↦ by
    have hsq : 0 ≤ (x - θ / 2) ^ 2 / θ := div_nonneg (sq_nonneg _) hθ.le
    have hid : F' x = θ / 4 + (x - θ / 2) ^ 2 / θ := by
      dsimp [F']
      field_simp [hθ.ne']
      ring
    linarith
  exact ⟨F', hF'_cd, hF'_close, no_compact_flowInvariant_of_lower_bound (by positivity) hF'_lb⟩

/-- **Failure of equilibrium uniqueness under $C^0$-closeness alone**: for $F(x) = -x$ on
$\Lambda = [-1, 1]$, every $\vartheta \in (0, 1)$ admits a $C^\infty$ perturbation $F'$ satisfying
$\sup_{x \in \Lambda} |F'(x) - F(x)| \le \vartheta$ with at least two distinct equilibrium points
$0 \neq p' \in (0, 1)$. -/
theorem not_unique_equilibrium_of_c0_close_only :
    let F : ℝ → ℝ := fun x ↦ -x
    let Λ : Set ℝ := Icc (-1) 1
    ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ F' : ℝ → ℝ,
      ContDiff ℝ 1 F' ∧ (∀ x ∈ Λ, ‖F' x - F x‖ ≤ θ) ∧
        ∃ p' ∈ Ioo (0 : ℝ) 1, p' ≠ 0 ∧ IsFlowInvariantSet F' {0} ∧ IsFlowInvariantSet F' {p'} := by
  intro F Λ θ hθ
  let F' : ℝ → ℝ := fun x ↦ -x + θ * Real.sin (8 * x / θ)
  have hF'_cd : ContDiff ℝ 1 F' := by fun_prop
  refine ⟨F', hF'_cd, fun x _ ↦ ?_, ?_⟩
  · have hdiff : F' x - F x = θ * Real.sin (8 * x / θ) := by dsimp [F, F']; ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hθ.1]
    exact mul_le_of_le_one_right hθ.1.le (Real.abs_sin_le_one _)
  · let a : ℝ := (Real.pi / 16) * θ
    let b : ℝ := (Real.pi / 4) * θ
    have ha_pos : 0 < a := by positivity [Real.pi_pos, hθ.1]
    have hab : a ≤ b := by
      dsimp [a, b]
      have hpi : Real.pi / 16 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right hpi hθ.1.le
    have hb_lt : b < 1 := by
      dsimp [b]
      have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
      have h1 : Real.pi / 4 * θ ≤ θ :=
        mul_le_of_le_one_left hθ.1.le hpi4.le
      linarith [hθ.2]
    have hFa : 0 < F' a := by
      have harg : 8 * a / θ = Real.pi / 2 := by
        dsimp [a]
        field_simp [hθ.1.ne']
        ring
      dsimp [F']
      rw [harg, Real.sin_pi_div_two, mul_one]
      have hpi_lt : Real.pi / 16 < 1 / 4 := by linarith [Real.pi_lt_four]
      have ha_lt : a ≤ (1 / 4) * θ := mul_le_mul_of_nonneg_right hpi_lt.le hθ.1.le
      linarith [hθ.1]
    have hFb : F' b < 0 := by
      have harg : 8 * b / θ = 2 * Real.pi := by
        dsimp [b]
        field_simp [hθ.1.ne']
        ring
      dsimp [F']
      rw [harg, Real.sin_two_pi, mul_zero, add_zero]
      linarith [hb_lt, ha_pos.trans_le hab]
    have hcont : ContinuousOn F' (Icc a b) := hF'_cd.continuous.continuousOn
    obtain ⟨p', hp'_mem, hp'_eq⟩ := intermediate_value_Icc' hab hcont ⟨hFb.le, hFa.le⟩
    have hp'_pos : 0 < p' := lt_of_lt_of_le ha_pos hp'_mem.1
    have hp'_lt : p' < 1 := lt_of_le_of_lt hp'_mem.2 hb_lt
    have hF'0 : F' 0 = 0 := by simp [F']
    exact ⟨p', ⟨hp'_pos, hp'_lt⟩, hp'_pos.ne',
      (isFlowInvariantSet_singleton_iff F' 0).mpr hF'0,
      (isFlowInvariantSet_singleton_iff F' p').mpr hp'_eq⟩

end SharpnessWitnesses

/-! ### Planar Critical-Manifold Positive and Negative Witnesses -/

section PlanarWitnesses

private lemma complexifiedSpectrum_horizontal_scale_subset {a : ℝ} :
    let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap.prod 0
    let W : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
    let hW : ∀ w ∈ W, L w ∈ W := by
      rintro _ ⟨x, rfl⟩
      exact ⟨a * x, by ext <;> simp [L]⟩
    complexifiedSpectrum (L.restrict hW) ⊆ {(a : ℂ)} := by
  intro L W hW
  let e : ↥W ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.val.1
      invFun := fun r ↦ ⟨(r, 0), ⟨r, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨r, hr⟩⟩ ↦ by
        rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
        rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconj : e.conj (L.restrict hW) = (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    ext
    simp [e, L]
  rw [← complexifiedSpectrum_conj e, hconj]
  intro z hz
  rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
  have hbc : (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).baseChange ℂ =
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ℝ)) (a : ℂ) := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      change c ⊗ₜ[ℝ] (a • x) = (a : ℂ) • (c ⊗ₜ[ℝ] x)
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ a (c ⊗ₜ[ℝ] x)]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
  rw [hbc, ← map_sub] at hz
  by_contra hne
  have hnz : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  exact hz (IsUnit.map _ hnz.isUnit)

/-- **Positive planar critical-manifold witness**: for any $c \in \mathbb{R}$, the fast-slow vector
field $F(s, p) = (-(c + p + s) s, 0)$ vanishes along the vertical critical ray
$M = \{0\} \times (-c, \infty)$ and satisfies `Dynamics.IsNormallyHyperbolicEquilSet` on $M$
(with transverse eigenvalue $-(c + p) < 0$). -/
theorem isNormallyHyperbolicEquilSet_verticalAxis_witness {c : ℝ} :
    let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-(c + q.2 + q.1) * q.1, 0)
    let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | -c < q.2}
    let M : Set (ℝ × ℝ) := ((fun y ↦ (0 : ℝ × ℝ) + y) ''
      (LinearMap.range (LinearMap.inr ℝ ℝ ℝ) : Set (ℝ × ℝ))) ∩ U
    IsNormallyHyperbolicEquilSet F M 1 := by
  intro F U M
  let S : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inr ℝ ℝ ℝ)
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hfin : Module.finrank ℝ S = 1 := by
    have heq : S = LinearMap.range (LinearMap.inr ℝ ℝ ℝ) := rfl
    rw [heq, LinearMap.finrank_range_of_inj (LinearMap.inr_injective), Module.finrank_self]
  rw [← hfin]
  refine isNormallyHyperbolicEquilSet_of_affineSubspace hU_open ?_ ?_
  · rintro ⟨s, p⟩ ⟨⟨⟨_, _⟩, ⟨y, hy⟩, hadd⟩, hp⟩
    have hs : s = 0 := by
      have h1 := congrArg Prod.fst hadd
      have hy1 := congrArg Prod.fst hy
      simp at h1 hy1
      linarith
    subst hs
    have hF_diff : DifferentiableAt ℝ F (0, p) := by
      have hcd : ContDiff ℝ 1 F :=
        (((contDiff_const.add contDiff_snd).add contDiff_fst).neg.mul contDiff_fst).prodMk
          contDiff_const
      exact hcd.differentiable one_ne_zero (0, p)
    exact ⟨by simp [F], hF_diff⟩
  · rintro ⟨s, p⟩ ⟨⟨⟨_, _⟩, ⟨y, hy⟩, hadd⟩, hp⟩
    have hs : s = 0 := by
      have h1 := congrArg Prod.fst hadd
      have hy1 := congrArg Prod.fst hy
      simp at h1 hy1
      linarith
    subst hs
    have hcp : -(c + p) ≠ 0 := by
      have hpos : 0 < c + p := by dsimp [U] at hp; linarith
      linarith
    have hfderiv : fderiv ℝ F (0, p) =
        ((-(c + p)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0 := by
      have hg1 : HasFDerivAt (fun q : ℝ × ℝ ↦ -(c + q.2 + q.1))
          (-(ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, p) :=
        (((hasFDerivAt_const c (0, p)).add (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).add
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).neg |>.congr_fderiv
          (ContinuousLinearMap.ext fun q ↦ by simp [add_comm])
      have hm := hg1.mul (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ -(c + q.2 + q.1) * q.1)
          ((-(c + p)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, p) :=
        hm.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp)
      exact (hfst.prodMk (hasFDerivAt_const (0 : ℝ) (0, p))).fderiv
    let N : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inl ℝ ℝ ℝ)
    have hN_inv : ∀ w ∈ N, (fderiv ℝ F (0, p)).toLinearMap w ∈ N := by
      rintro _ ⟨x, rfl⟩
      rw [hfderiv]
      exact ⟨-(c + p) * x, by ext <;> simp⟩
    refine ⟨N, ?_, hN_inv, ?_⟩
    · constructor
      · rw [Submodule.disjoint_def]
        rintro ⟨a, b⟩ ⟨y', hy'⟩ ⟨x', hx'⟩
        have h1 := congrArg Prod.fst hy'
        have h2 := congrArg Prod.snd hx'
        simp at h1 h2
        ext <;> simp [← h1, ← h2]
      · rw [codisjoint_iff, eq_top_iff]
        rintro ⟨a, b⟩ _
        have hsum : (a, b) = (0, b) + (a, 0) := by ext <;> simp
        rw [hsum]
        exact Submodule.add_mem_sup ⟨b, rfl⟩ ⟨a, rfl⟩
    · intro z hz
      let L₀ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
        ((-(c + p)) • ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap.prod 0
      have hL₀ : ∀ w ∈ N, L₀ w ∈ N := by
        rintro _ ⟨x, rfl⟩
        exact ⟨-(c + p) * x, by ext <;> simp [L₀]⟩
      have hrest : (fderiv ℝ F (0, p)).toLinearMap.restrict hN_inv = L₀.restrict hL₀ := by
        ext ⟨w, hw⟩ <;> simp [hfderiv, L₀]
      rw [hrest] at hz
      have hsub : complexifiedSpectrum (L₀.restrict hL₀) ⊆ {((-(c + p) : ℝ) : ℂ)} :=
        complexifiedSpectrum_horizontal_scale_subset (a := -(c + p))
      have hz' := mem_singleton_iff.mp (hsub hz)
      change z.re ≠ 0
      rw [hz', Complex.ofReal_re]
      exact hcp

/-- **Negative planar critical-manifold witness**: for $F(x, y) = (x^2, 0)$ along the vertical
axis $M = \{0\} \times \mathbb{R}$, every point of $M$ has zero Jacobian $\mathrm{d}F_{(0,y)} = 0$
and therefore fails normal hyperbolicity. -/
theorem not_isNormallyHyperbolicEquilSet_sq_zero :
    ¬ IsNormallyHyperbolicEquilSet (fun q : ℝ × ℝ ↦ (q.1 ^ 2, (0 : ℝ)))
      (LinearMap.range (LinearMap.inr ℝ ℝ ℝ) : Set (ℝ × ℝ)) 1 := by
  intro hnh
  obtain ⟨N, hc, hN_inv, hspec⟩ := hnh.2.2 (0, 0) ⟨0, rfl⟩
  have hT_tan : geomTangentSubspace (1 : WithTop ℕ∞)
      (LinearMap.range (LinearMap.inr ℝ ℝ ℝ) : Set (ℝ × ℝ)) (0, 0) =
      LinearMap.range (LinearMap.inr ℝ ℝ ℝ) :=
    geomTangentSubspace_submodule _ ⟨0, rfl⟩
  rw [hT_tan] at hc
  have hN_nontriv : Nontrivial ↥N := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have hN_bot : N = ⊥ := N.eq_bot_of_subsingleton
    rw [hN_bot] at hc
    have htop : LinearMap.range (LinearMap.inr ℝ ℝ ℝ) = ⊤ := eq_top_of_isCompl_bot hc
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ LinearMap.range (LinearMap.inr ℝ ℝ ℝ) := by
      rw [htop]; trivial
    rcases h10 with ⟨y, hy⟩
    have hfst := congrArg Prod.fst hy
    simp at hfst
  obtain ⟨⟨v, hvN⟩, hv0⟩ := exists_ne (0 : ↥N)
  have hfd : fderiv ℝ (fun q : ℝ × ℝ ↦ (q.1 ^ 2, (0 : ℝ))) (0, 0) = 0 := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
      ((hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (0, 0)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
    exact (h1.prodMk (hasFDerivAt_const (0 : ℝ) (0, 0))).fderiv
  have hmem0 : (0 : ℂ) ∈
      complexifiedSpectrum
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ (q.1 ^ 2, (0 : ℝ))) (0, 0)).toLinearMap.restrict hN_inv) :=
    zero_mem_complexifiedSpectrum_of_ker_ne_bot hv0 (Subtype.ext (by simp [hfd]))
  exact hspec 0 hmem0 rfl

end PlanarWitnesses

end Dynamics
