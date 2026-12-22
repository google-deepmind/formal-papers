/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.EllipticOperator

import PaperLib.Analysis.HigherOrderElliptic.BallParametrix
import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceResolvent
import PaperLib.Analysis.HigherOrderElliptic.InteriorRegularity
import PaperLib.Analysis.HigherOrderElliptic.SobolevEmbeddings
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Higher-Order Elliptic `L^p` Resolvent, Interior Regularity, and Sharpness

This module establishes the classical `L^p` Dirichlet resolvent and interior `W^{2m, p}_loc`
regularity theorems for uniformly strongly elliptic operators of even order `2m` on open subsets of
`EuclideanSpace ℝ (Fin N)`, together with `L^2` Dirichlet Laplacian shift coercivity and a
degenerate-elliptic counterexample proving sharpness of strong ellipticity. Everything in this
module is proved unconditionally under standard Lean axioms.

## Main declarations

* `HigherOrderElliptic.browder_dirichlet_ball_resolvent`,
  `HigherOrderElliptic.browder_dirichlet_shifted_coercive`,
  `HigherOrderElliptic.browder_dirichlet_apriori_estimate`:
  invertibility of the shifted Dirichlet realization `L_B + ζ I : W^{2m, p}(B) ∩ W^{m, p}_0(B) →
  L^p(B)` on open balls `B = B_r(x₀)` for real shifts `ζ ≥ ζ₀ > 0`, and the resulting shifted
  coercivity and Agmon–Douglis–Nirenberg `W^{2m, p}` a priori bounds.
* `HigherOrderElliptic.agmon_interior_lp_regularity`:
  Agmon's interior `L^p` elliptic regularity theorem upgrading distributional solutions
  `u ∈ L^q_loc(G)` of `L u = f ∈ L^p_loc(G)` (`1 < p, q < ∞`) to `W^{2m, p}_loc(G)`.
* `HigherOrderElliptic.laplacianCoeffs`, `HigherOrderElliptic.principalSymbol_laplacianCoeffs`,
  `HigherOrderElliptic.isStronglyEllipticOn_laplacianCoeffs`,
  `HigherOrderElliptic.dirichlet_laplacian_shift_coercive_l2`,
  `HigherOrderElliptic.dirichlet_laplacian_shift_injective_l2`:
  unconditional `L^2(U)` shift coercivity `ζ ‖u‖_{L^2(U)} ≤ ‖(-Δ + ζ) u‖_{L^2(U)}` and injectivity
  for the Dirichlet Laplacian on arbitrary open sets `U ⊆ ℝ^N`, proved under standard Lean axioms.
* `HigherOrderElliptic.not_agmon_interior_regularity_without_ellipticity`:
  unconditional sharpness counterexample under standard Lean axioms showing that the smooth
  constant-coefficient nonnegative-symbol operator `L = -∂_{x_0}^2` on `B_1(0) ⊆ ℝ^2` admits a
  bounded step-function distributional solution `u ∈ L^2_loc(B_1(0))` of `L u = 0` that fails to
  lie in `W^{2, 3}_loc(B_1(0))`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Browder–Agmon–Douglis–Nirenberg Dirichlet Ball Resolvent and A Priori Estimates -/

section BrowderResolvent

/-- **Browder–Agmon–Douglis–Nirenberg `L^p` Dirichlet Resolvent on Euclidean Balls.**
Let `N ≥ 1`, `m ≥ 1`, `1 < p < ∞`, and `B = Metric.ball x₀ r ⊆ ℝ^N` (`r > 0`). Suppose the
coefficients `a_α` (`|α| ≤ 2m`) belong to `L^∞(B; ℂ)`, the top-order coefficients `a_α`
(`|α| = 2m`) are continuous on the closed ball `Metric.closedBall x₀ r`, and `a` is uniformly
strongly elliptic of order `2m` on `B`. Then there exists a threshold `ζ₀ > 0` such that for every
real shift `ζ ≥ ζ₀`, the shifted operator `L_B + ζ I` restricts to a topological isomorphism
between the Dirichlet domain `dirichletDomainSubmodule volume ⟨B, isOpen_ball⟩ p m` and
`L^p(B; ℂ)`, admitting a continuous two-sided `ℂ`-linear resolvent inverse `R`.

*References*: F. E. Browder, *On the spectral theory of strongly elliptic differential operators*,
Proc. Nat. Acad. Sci. U.S.A. **45** (1959), 1423–1431, formula (1) and Theorem 2; S. Agmon,
A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic partial
differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math. **12**
(1959), 623–727, Theorem 15.2. -/
theorem browder_dirichlet_ball_resolvent {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball x₀ r)))
    (ha_cont : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall x₀ r))
    (hell : IsStronglyEllipticOn (Metric.ball x₀ r) m a) :
    ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ →
      ∃ R : Lp ℂ p (volume.restrict (Metric.ball x₀ r)) →L[ℂ]
          dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m,
        (∀ f : Lp ℂ p (volume.restrict (Metric.ball x₀ r)),
          ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd (R f).val +
            (ζ : ℂ) • ComplexWkp.toLp (R f).val = f) ∧
        (∀ u : dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m,
          R (ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd u.val +
            (ζ : ℂ) • ComplexWkp.toLp u.val) = u) := by
  cases N with
  | zero => omega
  | succ d =>
    refine ball_dirichlet_resolvent_of_halfSpace hm hp1 hp_top (fun c hc ↦ ?_)
      x₀ hr a ha_bdd ha_cont hell
    obtain ⟨C, hC, hbd⟩ :=
      exists_const_norm_weakMultiDeriv_halfSpaceConstResolvent_le hm hp1 hp_top c hc
    refine ⟨C, hC, fun {μ} hμ ↦ ⟨halfSpaceConstResolvent hm hp1 hp_top c hc hμ, ?_, ?_, ?_⟩⟩
    · intro f
      exact ellipticOpLpL_halfSpaceConstResolvent_add_smul hm hp1 hp_top c hc hμ _
        (fun _ ↦ rfl) _ f
    · intro u
      exact halfSpaceConstResolvent_ellipticOpLpL_add_smul hm hp1 hp_top c hc hμ _
        (fun _ ↦ rfl) _ u
    · intro α hα f
      exact hbd hμ α hα f

/-- **Shifted `W^{2m, p}` Dirichlet Coercivity on Balls.** Under the hypotheses of
`browder_dirichlet_ball_resolvent`, there exists `ζ₀ > 0` such that for every `ζ ≥ ζ₀`, one has a
uniform `W^{2m, p}`-norm bound `‖u‖_{W^{2m, p}(B)} ≤ k_s ‖(L_B + ζ) u‖_{L^p(B)}` on the Dirichlet
realization domain. -/
theorem browder_dirichlet_shifted_coercive {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball x₀ r)))
    (ha_cont : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall x₀ r))
    (hell : IsStronglyEllipticOn (Metric.ball x₀ r) m a) :
    ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ →
      ∃ k_s : ℝ, 0 < k_s ∧
        ∀ u : dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m,
          ‖u.val‖ ≤ k_s *
            ‖ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd u.val +
              (ζ : ℂ) • ComplexWkp.toLp u.val‖ := by
  obtain ⟨ζ₀, hζ₀, hres⟩ :=
    browder_dirichlet_ball_resolvent hN hm hp1 hp_top x₀ hr a ha_bdd ha_cont hell
  refine ⟨ζ₀, hζ₀, fun ζ hζ ↦ ?_⟩
  obtain ⟨R, _, hleft⟩ := hres ζ hζ
  refine ⟨‖R‖ + 1, by positivity, fun u ↦ ?_⟩
  let rhs := ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd u.val +
    (ζ : ℂ) • ComplexWkp.toLp u.val
  calc ‖u.val‖ = ‖u‖ := rfl
    _ = ‖R rhs‖ := by rw [hleft u]
    _ ≤ ‖R‖ * ‖rhs‖ := R.le_opNorm rhs
    _ ≤ (‖R‖ + 1) * ‖rhs‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg rhs)

/-- **Agmon–Douglis–Nirenberg `W^{2m, p}` Dirichlet A Priori Estimate on Balls.** Under the
hypotheses of `browder_dirichlet_ball_resolvent`, there exists `C > 0` such that
`‖u‖_{W^{2m, p}(B)} ≤ C (‖L_B u‖_{L^p(B)} + ‖u‖_{L^p(B)})` for every `u` in the Dirichlet
realization domain on `B = Metric.ball x₀ r`. -/
theorem browder_dirichlet_apriori_estimate {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball x₀ r)))
    (ha_cont : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall x₀ r))
    (hell : IsStronglyEllipticOn (Metric.ball x₀ r) m a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m,
        ‖u.val‖ ≤ C *
          (‖ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd u.val‖ +
            ‖ComplexWkp.toLp u.val‖) := by
  obtain ⟨ζ₀, hζ₀, hcoerc⟩ :=
    browder_dirichlet_shifted_coercive hN hm hp1 hp_top x₀ hr a ha_bdd ha_cont hell
  obtain ⟨k_s, hk_s, hbound⟩ := hcoerc ζ₀ le_rfl
  refine ⟨k_s * max 1 ζ₀, by positivity, fun u ↦ ?_⟩
  let Lu := ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd u.val
  let u0 := ComplexWkp.toLp u.val
  have htri : ‖Lu + (ζ₀ : ℂ) • u0‖ ≤ max 1 ζ₀ * (‖Lu‖ + ‖u0‖) := by
    calc ‖Lu + (ζ₀ : ℂ) • u0‖
        ≤ ‖Lu‖ + ‖(ζ₀ : ℂ) • u0‖ := norm_add_le _ _
      _ = 1 * ‖Lu‖ + ζ₀ * ‖u0‖ := by
          rw [one_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hζ₀.le]
      _ ≤ max 1 ζ₀ * ‖Lu‖ + max 1 ζ₀ * ‖u0‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left 1 ζ₀) (norm_nonneg Lu))
            (mul_le_mul_of_nonneg_right (le_max_right 1 ζ₀) (norm_nonneg u0))
      _ = max 1 ζ₀ * (‖Lu‖ + ‖u0‖) := (mul_add _ _ _).symm
  exact (hbound u).trans
    ((mul_le_mul_of_nonneg_left htri hk_s.le).trans_eq (mul_assoc _ _ _).symm)

end BrowderResolvent

/-! ### 2. Agmon Interior `L^p` Elliptic Regularity -/

section AgmonInteriorRegularity

/-- **Agmon's Interior `L^p` Elliptic Regularity Theorem.**
Let `N ≥ 1`, `m ≥ 1`, `G ⊆ ℝ^N` be a bounded open set, and `1 < p, q < ∞`. Suppose the formal
adjoint coefficients `b_β` (`|β| ≤ 2m`) belong to `L^∞(G; ℂ)`, top-order coefficients `b_β`
(`|β| = 2m`) are continuous on `G`, coefficients satisfy `b_β ∈ C^{|β|}(G; ℂ)` for
`0 < |β| ≤ 2m`, and `b` is uniformly strongly elliptic of order `2m` on `G`. If `u ∈ L^q_loc(G; ℂ)`
and `f ∈ L^p_loc(G; ℂ)` satisfy the distributional equation `∫ u (L' φ) = ∫ f φ` for all complex
test functions `φ ∈ 𝓓(G, ℂ)`, then `u ∈ W^{2m, p}_loc(G; ℂ)`.

*Reference*: S. Agmon, *The `L_p` approach to the Dirichlet problem. I. Regularity theorems*, Ann.
Scuola Norm. Sup. Pisa Cl. Sci. (3) **13** (1959), 405–448, Theorem 7.1. -/
theorem agmon_interior_lp_regularity {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (G : Opens (EuclideanSpace ℝ (Fin N)))
    (hG_bdd : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_bdd : ∀ β : MultiIndex N, MultiIndex.degree β ≤ 2 * m →
      MemLp (b β) ⊤ (volume.restrict (G : Set (EuclideanSpace ℝ (Fin N)))))
    (hb_cont : ∀ β : MultiIndex N, MultiIndex.degree β = 2 * m →
      ContinuousOn (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hb_cd : ∀ β : MultiIndex N, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ContDiffOn ℝ (MultiIndex.degree β) (b β) (G : Set (EuclideanSpace ℝ (Fin N))))
    (hell : IsStronglyEllipticOn (G : Set (EuclideanSpace ℝ (Fin N))) m b)
    {u f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexLpLoc G q u) (hf : MemComplexLpLoc G p f)
    (hsol : ∀ φ : 𝓓(G, ℂ),
      (∫ x, u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
        b β x * coordMultiDeriv β (φ : _ → ℂ) x)) = ∫ x, f x * φ x) :
    MemComplexWkpLoc G p (2 * m) u :=
  agmon_interior_lp_regularity_proof hN hm G hG_bdd hp1 hp_top hq1 hq_top b
    hb_bdd hb_cont hb_cd hell hu hf hsol

end AgmonInteriorRegularity

/-! ### 3. Unconditional `L^2` Dirichlet Laplacian Shift Coercivity and Injectivity -/

section DirichletLaplacianL2

/-- Constant coefficient family of the second-order Laplacian `-Δ = (-1)^1 ∑_{i=1}^N ∂_{x_i}^2` on
`EuclideanSpace ℝ (Fin N)`. -/
def laplacianCoeffs (N : ℕ) : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ :=
  fun α _ ↦ if α ∈ Finset.univ.image (fun i : Fin N ↦ Pi.single i 2) then 1 else 0

theorem laplacianCoeffs_def (N : ℕ) :
    laplacianCoeffs N =
      fun α _ ↦ if α ∈ Finset.univ.image (fun i : Fin N ↦ Pi.single i 2) then 1 else 0 := by rfl

@[simp, grind =]
theorem laplacianCoeffs_apply (N : ℕ) (α : MultiIndex N) (x : EuclideanSpace ℝ (Fin N)) :
    laplacianCoeffs N α x =
      if α ∈ Finset.univ.image (fun i : Fin N ↦ Pi.single i 2) then 1 else 0 := by rfl

theorem memLp_top_laplacianCoeffs {N : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (α : MultiIndex N) : MemLp (laplacianCoeffs N α) ⊤ μ := by
  rw [laplacianCoeffs_def]; exact memLp_top_const _

theorem continuousOn_laplacianCoeffs {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N)))
    (α : MultiIndex N) : ContinuousOn (laplacianCoeffs N α) S := by
  rw [laplacianCoeffs_def]; exact continuousOn_const

private lemma single_two_injective (N : ℕ) :
    Function.Injective (fun i : Fin N ↦ (Pi.single i 2 : MultiIndex N)) := by
  intro i j hij; by_contra hne
  have hval := congrFun hij i; dsimp only at hval
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval; omega

private lemma monomialSymbol_single_two {N : ℕ} (i : Fin N) (ξ : EuclideanSpace ℝ (Fin N)) :
    monomialSymbol (Pi.single i 2) ξ = (ξ i) ^ 2 := by
  rw [monomialSymbol_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The principal symbol of `laplacianCoeffs N` of order `2` equals `‖ξ‖^2`. -/
theorem principalSymbol_laplacianCoeffs {N : ℕ} (x ξ : EuclideanSpace ℝ (Fin N)) :
    principalSymbol 1 (laplacianCoeffs N) x ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [principalSymbol_def]
  let img := Finset.univ.image (fun i : Fin N ↦ (Pi.single i 2 : MultiIndex N))
  have hsub : img ⊆ multiIndicesEq N (2 * 1) := by
    intro α hα
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hα
    rw [mem_multiIndicesEq, MultiIndex.degree_single]
  have hsum : ∑ α ∈ multiIndicesEq N (2 * 1),
        laplacianCoeffs N α x * (monomialSymbol α ξ : ℂ) =
      ∑ α ∈ img, (monomialSymbol α ξ : ℂ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun α hα ↦ ?_
      simp [laplacianCoeffs_apply, img, hα]
    · intro α _ hα
      simp [laplacianCoeffs_apply, img, hα]
  rw [hsum, Finset.sum_image (fun i _ j _ hij ↦ single_two_injective N hij)]
  have hnorm_sq : ∑ i : Fin N, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [← hnorm_sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [monomialSymbol_single_two]

/-- `laplacianCoeffs N` is uniformly strongly elliptic of order `2` (`m = 1`) on every subset
`S ⊆ ℝ^N` with ellipticity constant `λ = 1`. -/
theorem isStronglyEllipticOn_laplacianCoeffs {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N))) :
    IsStronglyEllipticOn S 1 (laplacianCoeffs N) := by
  rw [isStronglyEllipticOn_def]
  refine ⟨1, one_pos, fun x _ ξ ↦ ?_⟩
  rw [principalSymbol_laplacianCoeffs, Complex.ofReal_re, one_mul, mul_one]

private lemma coeFn_sum_lp_local {N : ℕ} {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → Lp ℂ p μ) :
    (∑ i ∈ s, F i : Lp ℂ p μ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, (F i : EuclideanSpace ℝ (Fin N) → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℂ p μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma ellipticOpLpL_laplacianCoeffs_eq {N : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * 1 →
      MemLp (laplacianCoeffs N α) ⊤
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (w : ComplexWkp volume U p (2 * 1)) :
    ellipticOpLpL U p 1 (laplacianCoeffs N) ha_bdd w =
      -∑ i : Fin N, weakMultiDeriv (Pi.single i 2)
        (by simp [MultiIndex.degree_single]) w := by
  let ν := volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))
  apply Lp.ext
  have hlhs := coeFn_ellipticOpLpL_ae U p 1 (laplacianCoeffs N) ha_bdd w
  have hrhs_sum := coeFn_sum_lp_local (μ := ν) (p := p) (Finset.univ : Finset (Fin N))
    (fun i ↦ weakMultiDeriv (Pi.single i 2) (by simp [MultiIndex.degree_single]) w)
  have hrhs_neg := Lp.coeFn_neg
    (∑ i : Fin N, weakMultiDeriv (Pi.single i 2) (by simp [MultiIndex.degree_single]) w)
  let emb : Fin N → {α // α ∈ multiIndicesLe N (2 * 1)} :=
    fun i ↦ ⟨Pi.single i 2, by rw [mem_multiIndicesLe, MultiIndex.degree_single]⟩
  have hemb_inj : Function.Injective emb := fun i j hij ↦
    single_two_injective N (congrArg Subtype.val hij)
  filter_upwards [hlhs, hrhs_sum, hrhs_neg] with x hx1 hx2 hx3
  rw [hx1, hx3, Pi.neg_apply, hx2, pow_one, neg_one_mul]
  congr 1
  have hsub : Finset.univ.image emb ⊆ (multiIndicesLe N (2 * 1)).attach := fun α _ ↦
    Finset.mem_attach _ α
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun i _ j _ hij ↦ hemb_inj hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have himg : (Pi.single i 2 : MultiIndex N) ∈
        Finset.univ.image (fun j : Fin N ↦ (Pi.single j 2 : MultiIndex N)) :=
      Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    simp [emb, laplacianCoeffs_apply, himg]
  · intro α _ hα
    have hnot : α.val ∉ Finset.univ.image (fun j : Fin N ↦ (Pi.single j 2 : MultiIndex N)) := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
      exact hα (Finset.mem_image.2 ⟨j, Finset.mem_univ j, Subtype.ext hj⟩)
    simp [laplacianCoeffs_apply, hnot]

private lemma inner_testFunction_weakMultiDeriv_single_two {N : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N))) (i : Fin N)
    (u : ComplexWkp volume U 2 (2 * 1)) (φ : 𝓓(U, ℂ)) :
    -inner ℂ
        (ComplexWkp.toLp
          (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := 2) 1 φ))
        (weakMultiDeriv (Pi.single i 2) (by simp [MultiIndex.degree_single]) u) =
      inner ℂ
        (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single])
          (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := 2) 1 φ))
        (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u) := by
  let ν := volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))
  have h11 : (Pi.single i 2 : MultiIndex N) = Pi.single i 1 + Pi.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  let ψ : 𝓓(U, ℂ) := TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ
  let dψ : 𝓓(U, ℂ) := coordMultiDerivTest (Pi.single i 1) ψ
  have hψ_apply : ∀ x, (ψ : EuclideanSpace ℝ (Fin N) → ℂ) x = starRingEnd ℂ (φ x) := fun _ ↦ rfl
  have hdψ : ∀ x, coordMultiDeriv (Pi.single i 1) (ψ : EuclideanSpace ℝ (Fin N) → ℂ) x =
      starRingEnd ℂ (coordMultiDeriv (Pi.single i 1) (φ : EuclideanSpace ℝ (Fin N) → ℂ) x) :=
    fun x ↦ coordMultiDeriv_clm_comp Complex.conjCLE.toContinuousLinearMap (Pi.single i 1)
      (φ.contDiff.contDiffAt.of_le (by simp))
  have hibp2 := weakMultiDeriv_ibp (μ := volume) (Pi.single i 2)
    (by simp [MultiIndex.degree_single]) u ψ
  have hpow2 : (-1 : ℂ) ^ MultiIndex.degree (Pi.single i 2 : MultiIndex N) = 1 := by
    rw [MultiIndex.degree_single]; norm_num
  rw [hpow2, one_mul] at hibp2
  have hibp1 := weakMultiDeriv_ibp (μ := volume) (Pi.single i 1)
    (by simp [MultiIndex.degree_single]) u dψ
  have hpow1 : (-1 : ℂ) ^ MultiIndex.degree (Pi.single i 1 : MultiIndex N) = -1 := by
    rw [MultiIndex.degree_single]; norm_num
  rw [hpow1, neg_one_mul] at hibp1
  have hd2_eq : ∀ x, coordMultiDeriv (Pi.single i 1) (dψ : _ → ℂ) x =
      coordMultiDeriv (Pi.single i 2) (ψ : _ → ℂ) x := fun x ↦ by
    rw [h11, coordMultiDeriv_add_index (Pi.single i 1) (Pi.single i 1)
      (ψ.contDiff.contDiffAt.of_le (by simp))]
    rfl
  have hibp_rel : -∫ x, (weakMultiDeriv (Pi.single i 2)
        (by simp [MultiIndex.degree_single]) u : _ → ℂ) x * (ψ : _ → ℂ) x ∂volume =
      ∫ x, (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x *
        coordMultiDeriv (Pi.single i 1) (ψ : _ → ℂ) x ∂volume := by
    have hcongr : ∫ x, (ComplexWkp.toLp u : _ → ℂ) x *
          coordMultiDeriv (Pi.single i 1) (dψ : _ → ℂ) x ∂volume =
        ∫ x, (ComplexWkp.toLp u : _ → ℂ) x *
          coordMultiDeriv (Pi.single i 2) (ψ : _ → ℂ) x ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hd2_eq x]
    have heq := hibp1.symm.trans (hcongr.trans hibp2)
    simpa only [dψ, coe_coordMultiDerivTest] using (neg_eq_iff_eq_neg.1 heq).symm
  have hφ_ae := ComplexWkp.toLp_ofComplexTestFunction_ae (μ := volume) (Ω := U) (p := (2 : ℝ≥0∞))
    1 φ
  have hdφ_ae := weakMultiDeriv_contDiff_compat (Pi.single i 1)
    (by simp [MultiIndex.degree_single])
    (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := (2 : ℝ≥0∞)) 1 φ)
    ((φ.contDiff.of_le (by simp)).contDiffOn) hφ_ae
  rw [L2.inner_def, L2.inner_def]
  have hlhs_int : ∫ x, inner ℂ
        ((ComplexWkp.toLp
          (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := 2) 1 φ) : _ → ℂ) x)
        ((weakMultiDeriv (Pi.single i 2) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x) ∂ν =
      ∫ x, (weakMultiDeriv (Pi.single i 2) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x *
        (ψ : _ → ℂ) x ∂volume := by
    have hcongr : ∫ x, inner ℂ
          ((ComplexWkp.toLp
            (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := 2) 1 φ) : _ → ℂ) x)
          ((weakMultiDeriv (Pi.single i 2) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x)
          ∂ν =
        ∫ x in (U : Set _),
          (weakMultiDeriv (Pi.single i 2) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x *
            (ψ : _ → ℂ) x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae] with x hx
      rw [RCLike.inner_apply, hx, hψ_apply]
    rw [hcongr]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ ?_
    have hzero : (ψ : _ → ℂ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx ↦ hxU (ψ.tsupport_subset hx))
    rw [hzero, mul_zero]
  have hrhs_int : ∫ x, inner ℂ
        ((weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single])
          (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := 2) 1 φ) : _ → ℂ) x)
        ((weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x) ∂ν =
      ∫ x, (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x *
        coordMultiDeriv (Pi.single i 1) (ψ : _ → ℂ) x ∂volume := by
    have hcongr : ∫ x, inner ℂ
          ((weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single])
            (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := 2) 1 φ) : _ → ℂ) x)
          ((weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x) ∂ν =
        ∫ x in (U : Set _),
          (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u : _ → ℂ) x *
            coordMultiDeriv (Pi.single i 1) (ψ : _ → ℂ) x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hdφ_ae] with x hx
      rw [RCLike.inner_apply, hx, hdψ x]
    rw [hcongr]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ ?_
    have hzero : coordMultiDeriv (Pi.single i 1) (ψ : _ → ℂ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (f := (dψ : _ → ℂ))
        (fun hx ↦ hxU (dψ.tsupport_subset hx))
    rw [hzero, mul_zero]
  rw [hlhs_int, hrhs_int, hibp_rel]

private lemma continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {F : ι → X → ℂ} (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, F i x) =
        fun x ↦ F a x + ∑ i ∈ s, F i x := funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma inner_dirichlet_laplacian_eq_sum_norm_sq {N : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N)))
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * 1 →
      MemLp (laplacianCoeffs N α) ⊤
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (u : dirichletDomainSubmodule volume U 2 1) :
    inner ℂ (ComplexWkp.toLp u.val)
        (ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u.val) =
      ∑ i : Fin N,
        ((‖weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u.val‖ ^ 2 : ℝ) :
          ℂ) := by
  let Lu := ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u.val
  let Φ : ComplexWkp volume U 2 1 → ℂ := fun w ↦
    inner ℂ (ComplexWkp.toLp w) Lu -
      ∑ i : Fin N,
        inner ℂ (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) w)
          (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u.val)
  have hΦ_cont : Continuous Φ := by
    refine Continuous.sub
      (Continuous.inner ComplexWkp.toLp.continuous continuous_const) ?_
    exact continuous_sum_finset Finset.univ fun i _ ↦
      Continuous.inner (weakMultiDeriv (Pi.single i 1) _).continuous continuous_const
  have hΦ_closed : IsClosed {w : ComplexWkp volume U 2 1 | Φ w = 0} :=
    isClosed_eq hΦ_cont continuous_const
  have hΦ_range : Set.range
      (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := 2) 1) ⊆
      {w : ComplexWkp volume U 2 1 | Φ w = 0} := by
    rintro _ ⟨φ, rfl⟩
    change Φ (ComplexWkp.ofComplexTestFunction (μ := volume) (Ω := U) (p := 2) 1 φ) = 0
    simp only [Φ, sub_eq_zero]
    rw [show Lu = -∑ i : Fin N, weakMultiDeriv (Pi.single i 2)
        (by simp [MultiIndex.degree_single]) u.val from
      ellipticOpLpL_laplacianCoeffs_eq U 2 ha_bdd u.val]
    rw [inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact inner_testFunction_weakMultiDeriv_single_two U i u.val φ
  have hv1_mem : ComplexWkp.lowerOrderLe (Nat.le_mul_of_pos_left 1 two_pos) u.val ∈
      (complexWkp0Submodule volume U 2 1 : Set (ComplexWkp volume U 2 1)) :=
    (hasZeroDirichletTraceM_def 1 (Nat.le_mul_of_pos_left 1 two_pos) u.val).1
      (mem_dirichletDomainSubmodule_iff.1 u.property)
  rw [complexWkp0Submodule_eq_closure_range 1] at hv1_mem
  have hΦ_v1 : Φ (ComplexWkp.lowerOrderLe (Nat.le_mul_of_pos_left 1 two_pos) u.val) = 0 :=
    closure_minimal hΦ_range hΦ_closed hv1_mem
  have heq : inner ℂ
        (ComplexWkp.toLp (ComplexWkp.lowerOrderLe (Nat.le_mul_of_pos_left 1 two_pos) u.val)) Lu =
      ∑ i : Fin N,
        inner ℂ
          (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single])
            (ComplexWkp.lowerOrderLe (Nat.le_mul_of_pos_left 1 two_pos) u.val))
          (weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u.val) :=
    sub_eq_zero.1 hΦ_v1
  rw [ComplexWkp.toLp_lowerOrderLe] at heq
  rw [heq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weakMultiDeriv_lowerOrder, inner_self_eq_norm_sq_to_K]
  simp

/-- **Unconditional `L^2` Dirichlet Laplacian Shift Coercivity.**
On any open set `U ⊆ ℝ^N` and for any real shift `ζ : ℝ`, every `u` in the Dirichlet realization
domain `W^{2, 2}(U) ∩ W^{1, 2}_0(U)` satisfies
`ζ ‖u‖_{L^2(U)} ≤ ‖(-Δ + ζ) u‖_{L^2(U)}` under standard Lean axioms. -/
theorem dirichlet_laplacian_shift_coercive_l2 {N : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N)))
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * 1 →
      MemLp (laplacianCoeffs N α) ⊤
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (ζ : ℝ)
    (u : dirichletDomainSubmodule volume U 2 1) :
    ζ * ‖ComplexWkp.toLp u.val‖ ≤
      ‖ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u.val +
        (ζ : ℂ) • ComplexWkp.toLp u.val‖ := by
  let g := ComplexWkp.toLp u.val
  let h := ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u.val + (ζ : ℂ) • g
  by_cases hg0 : ‖g‖ = 0
  · rw [hg0, mul_zero]
    exact norm_nonneg h
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    have hinner : inner ℂ g h =
        ((∑ i : Fin N,
          ‖weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u.val‖ ^ 2 : ℝ) :
            ℂ) +
          ((ζ * ‖g‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [g, h]
      rw [inner_add_right, inner_smul_right,
        inner_dirichlet_laplacian_eq_sum_norm_sq U ha_bdd u,
        inner_self_eq_norm_sq_to_K, Complex.ofReal_sum, Complex.ofReal_mul]
      congr 2
      simp
    have hre : ζ * ‖g‖ ^ 2 ≤ (inner ℂ g h).re := by
      rw [hinner, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
      have hgrad_nonneg : 0 ≤ ∑ i : Fin N,
          ‖weakMultiDeriv (Pi.single i 1) (by simp [MultiIndex.degree_single]) u.val‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hcs : (inner ℂ g h).re ≤ ‖g‖ * ‖h‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm g h)
    have hsq : ‖g‖ * (ζ * ‖g‖) ≤ ‖g‖ * ‖h‖ := by linarith [hre, hcs]
    exact le_of_mul_le_mul_left hsq hg_pos

/-- **Unconditional `L^2` Dirichlet Laplacian Shift Injectivity.**
On any open set `U ⊆ ℝ^N` and for any real shift `ζ > 0`, the shifted Dirichlet Laplacian
`u ↦ (-Δ + ζ) u` is injective on `dirichletDomainSubmodule volume U 2 1` under standard Lean
axioms. -/
theorem dirichlet_laplacian_shift_injective_l2 {N : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N)))
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * 1 →
      MemLp (laplacianCoeffs N α) ⊤
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    {ζ : ℝ} (hζ : 0 < ζ) :
    Function.Injective
      (fun u : dirichletDomainSubmodule volume U 2 1 ↦
        ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u.val +
          (ζ : ℂ) • ComplexWkp.toLp u.val) := by
  intro u₁ u₂ heq
  let w : dirichletDomainSubmodule volume U 2 1 := u₁ - u₂
  have hw_eq : ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd w.val +
      (ζ : ℂ) • ComplexWkp.toLp w.val = 0 := by
    have hsub : w.val = u₁.val - u₂.val := rfl
    rw [hsub, map_sub, map_sub, smul_sub]
    calc ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u₁.val -
          ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u₂.val +
          ((ζ : ℂ) • ComplexWkp.toLp u₁.val - (ζ : ℂ) • ComplexWkp.toLp u₂.val)
        = (ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u₁.val +
            (ζ : ℂ) • ComplexWkp.toLp u₁.val) -
          (ellipticOpLpL U 2 1 (laplacianCoeffs N) ha_bdd u₂.val +
            (ζ : ℂ) • ComplexWkp.toLp u₂.val) := by abel
      _ = 0 := sub_eq_zero.2 heq
  have hcoerc := dirichlet_laplacian_shift_coercive_l2 U ha_bdd ζ w
  rw [hw_eq, norm_zero] at hcoerc
  have hnorm_zero : ‖ComplexWkp.toLp w.val‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hcoerc hζ) (norm_nonneg _)
  have hw0 : w.val = 0 :=
    ComplexWkp.toLp_injective (by rw [norm_eq_zero.1 hnorm_zero, map_zero])
  exact sub_eq_zero.1 (Subtype.ext hw0)

end DirichletLaplacianL2

/-! ### 4. Sharpness of Strong Ellipticity in `agmon_interior_lp_regularity` -/

section SharpnessCounterexample

private def degenerateX0Coeffs : MultiIndex 2 → EuclideanSpace ℝ (Fin 2) → ℂ :=
  fun β _ ↦ if β = Pi.single 0 2 then 1 else 0

private def upperHalfStep : EuclideanSpace ℝ (Fin 2) → ℂ :=
  fun x ↦ if 0 < x 1 then 1 else 0

private lemma integral_upperHalfStep_mul_coordMultiDeriv_single_zero_two
    {G : Opens (EuclideanSpace ℝ (Fin 2))} (φ : 𝓓(G, ℂ)) :
    ∫ x, upperHalfStep x * coordMultiDeriv (Pi.single 0 2) (φ : _ → ℂ) x = 0 := by
  let ψ : 𝓓(G, ℂ) := coordMultiDerivTest (Pi.single 0 1) φ
  have h11 : (Pi.single 0 2 : MultiIndex 2) = Pi.single 0 1 + Pi.single 0 1 := by
    ext j; fin_cases j <;> simp
  have hd2 : ∀ x, coordMultiDeriv (Pi.single 0 2) (φ : _ → ℂ) x =
      fderiv ℝ (ψ : _ → ℂ) x (EuclideanSpace.single 0 1) := fun x ↦ by
    rw [h11, coordMultiDeriv_add_index (Pi.single 0 1) (Pi.single 0 1)
      (φ.contDiff.contDiffAt.of_le (by simp)), coordMultiDeriv_single_one]
    rfl
  let g_tr : ℝ → ℂ := fun t ↦ (Real.smoothTransition t : ℂ)
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g_tr :=
    Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
  have hg_diff : Differentiable ℝ g_tr := hg_cd.differentiable (by simp)
  let fn : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun n x ↦ g_tr (((n : ℝ) + 1) * x 1)
  have hfn_int_zero : ∀ n : ℕ,
      ∫ x, fn n x * coordMultiDeriv (Pi.single 0 2) (φ : _ → ℂ) x = 0 := fun n ↦ by
    let lin_n : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ((n : ℝ) + 1) • EuclideanSpace.proj (1 : Fin 2)
    have hfn_comp : fn n = g_tr ∘ lin_n := rfl
    have hfn_cd : ContDiff ℝ (∞ : ℕ∞ω) (fn n) := by
      rw [hfn_comp]
      exact hg_cd.comp lin_n.contDiff
    have hfd_zero : ∀ x, fderiv ℝ (fn n) x (EuclideanSpace.single 0 1) = 0 := fun x ↦ by
      rw [hfn_comp, fderiv_comp x (hg_diff (lin_n x)) lin_n.differentiableAt, lin_n.fderiv,
        ContinuousLinearMap.comp_apply]
      have hlin0 : lin_n (EuclideanSpace.single 0 1) = 0 := by
        simp [lin_n, EuclideanSpace.proj]
      rw [hlin0, map_zero]
    have hcongr : (fun x ↦ fn n x * coordMultiDeriv (Pi.single 0 2) (φ : _ → ℂ) x) =
        fun x ↦ fn n x * fderiv ℝ (ψ : _ → ℂ) x (EuclideanSpace.single 0 1) := by
      funext x; rw [hd2 x]
    rw [hcongr,
      integral_mul_lineDeriv_eq_neg_of_contDiffOn (Ω := G)
        ((hfn_cd.of_le (by simp)).contDiffOn) (EuclideanSpace.single 0 1) ψ]
    simp [hfd_zero]
  let d2φ : 𝓓(G, ℂ) := coordMultiDerivTest (Pi.single 0 2) φ
  have hbound_int : Integrable (fun x ↦ ‖(d2φ : _ → ℂ) x‖) volume :=
    (d2φ.continuous.integrable_of_hasCompactSupport d2φ.hasCompactSupport).norm
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun x ↦ fn n x * (d2φ : _ → ℂ) x) volume := fun n ↦ by
    let lin_n : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ((n : ℝ) + 1) • EuclideanSpace.proj (1 : Fin 2)
    have hcont : Continuous (fn n) := hg_diff.continuous.comp lin_n.continuous
    exact (hcont.mul d2φ.continuous).aestronglyMeasurable
  have hdom : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖fn n x * (d2φ : _ → ℂ) x‖ ≤ ‖(d2φ : _ → ℂ) x‖ :=
    fun n ↦ Filter.Eventually.of_forall fun x ↦ by
      dsimp only [fn, g_tr]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have htend : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ fn n x * (d2φ : _ → ℂ) x) atTop
        (𝓝 (upperHalfStep x * (d2φ : _ → ℂ) x)) :=
    Filter.Eventually.of_forall fun x ↦ by
      refine Tendsto.mul_const _ ?_
      by_cases hx : 0 < x 1
      · simp only [upperHalfStep, hx, ↓reduceIte]
        refine tendsto_nhds_of_eventually_eq ?_
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / x 1)
        refine eventually_atTop.2 ⟨N₀, fun n hn ↦ ?_⟩
        have h1 : 1 ≤ ((n : ℝ) + 1) * x 1 := by
          have hn' : 1 / x 1 < (n : ℝ) := hN₀.trans_le (Nat.cast_le.2 hn)
          have hdiv := (div_lt_iff₀ hx).1 hn'
          linarith
        dsimp only [fn, g_tr]
        rw [Real.smoothTransition.one_of_one_le h1, Complex.ofReal_one]
      · simp only [upperHalfStep, hx, ↓reduceIte]
        have hx_le : x 1 ≤ 0 := not_lt.1 hx
        refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun n ↦ ?_)
        have hle : ((n : ℝ) + 1) * x 1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hx_le
        dsimp only [fn, g_tr]
        rw [Real.smoothTransition.zero_of_nonpos hle, Complex.ofReal_zero]
  have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ ‖(d2φ : _ → ℂ) x‖)
    hmeas hbound_int hdom htend
  have hconst : Tendsto (fun n ↦ ∫ x, fn n x * (d2φ : _ → ℂ) x) atTop (𝓝 0) := by
    dsimp only [d2φ]
    simp_rw [coe_coordMultiDerivTest, hfn_int_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hconst

private lemma uTilde_zero_eq_of_ae_unitDisk
    {uTilde : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hcont : ContinuousOn uTilde (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hae : upperHalfStep =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      uTilde) :
    uTilde 0 = 1 ∧ uTilde 0 = 0 := by
  let B0 := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hcont0 : ContinuousAt uTilde 0 :=
    hcont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hside : ∀ (sgn : ℝ) (val : ℂ), (sgn = 1 ∧ val = 1 ∨ sgn = -1 ∧ val = 0) →
      uTilde 0 = val := fun sgn val hsv ↦ by
    have hsgn_abs : |sgn| = 1 := by
      rcases hsv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    let y : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ PiLp.single 2 (1 : Fin 2) (sgn / ((n : ℝ) + 2))
    let r : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 2))
    have hex : ∀ n : ℕ, ∃ x ∈ Metric.ball (y n) (r n), uTilde x = val := fun n ↦ by
      have hr_pos : 0 < r n := by positivity
      have hsub : Metric.ball (y n) (r n) ⊆ B0 := fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have hxy : ‖x - y n‖ < r n := by simpa [dist_eq_norm] using Metric.mem_ball.1 hx
        have hyn : ‖y n‖ = 1 / ((n : ℝ) + 2) := by
          dsimp only [y]
          rw [PiLp.norm_single, Real.norm_eq_abs, abs_div, hsgn_abs,
            abs_of_pos (by positivity)]
        have htri : ‖x‖ ≤ ‖y n‖ + ‖x - y n‖ := norm_le_insert' x (y n)
        have h34 : r n + 1 / ((n : ℝ) + 2) ≤ 3 / 4 := by
          dsimp only [r]
          rw [div_add_div _ _ (by positivity) (by positivity)]
          rw [div_le_iff₀ (by positivity)]
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        linarith
      have hpos_meas : 0 < (volume.restrict (Metric.ball (y n) (r n))) Set.univ := by
        rw [Measure.restrict_apply_univ]
        exact Metric.measure_ball_pos volume (y n) hr_pos
      have hne : NeBot (ae (volume.restrict (Metric.ball (y n) (r n)))) :=
        ae_neBot.2 fun h0 ↦ by simp [h0] at hpos_meas
      have hae_n : upperHalfStep =ᵐ[volume.restrict (Metric.ball (y n) (r n))] uTilde :=
        ae_restrict_of_ae_restrict_of_subset hsub hae
      have hmem_n : ∀ᵐ x ∂volume.restrict (Metric.ball (y n) (r n)),
          x ∈ Metric.ball (y n) (r n) :=
        self_mem_ae_restrict Metric.isOpen_ball.measurableSet
      obtain ⟨x, hx_eq, hx_ball⟩ := (hae_n.and hmem_n).exists
      refine ⟨x, hx_ball, ?_⟩
      rw [← hx_eq]
      have hcoord : |x 1 - sgn / ((n : ℝ) + 2)| < 1 / (2 * ((n : ℝ) + 2)) := by
        have h1 : |x 1 - (y n) 1| ≤ ‖x - y n‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y n) (1 : Fin 2)
        have h2 : ‖x - y n‖ < 1 / (2 * ((n : ℝ) + 2)) := by
          simpa [dist_eq_norm, r] using Metric.mem_ball.1 hx_ball
        have hy1 : (y n) 1 = sgn / ((n : ℝ) + 2) := by simp [y]
        rw [← hy1]
        exact h1.trans_lt h2
      rcases hsv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hx1_pos : 0 < x 1 := by
          have hlow := (abs_lt.1 hcoord).1
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) - 1 / (2 * ((n : ℝ) + 2)) := by
            rw [sub_pos]
            exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
          linarith
        simp [upperHalfStep, hx1_pos]
      · have hx1_neg : ¬ 0 < x 1 := by
          have hhigh := (abs_lt.1 hcoord).2
          rw [neg_div] at hhigh
          have hlt : 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          linarith
        simp [upperHalfStep, hx1_neg]
    choose xpt hx_ball hx_val using hex
    have htend_x : Tendsto xpt atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
      refine eventually_atTop.2 ⟨N₀, fun n hn ↦ ?_⟩
      rw [dist_zero_right]
      have hxy : ‖xpt n - y n‖ < 1 / (2 * ((n : ℝ) + 2)) := by
        simpa [dist_eq_norm, r] using Metric.mem_ball.1 (hx_ball n)
      have hyn : ‖y n‖ = 1 / ((n : ℝ) + 2) := by
        dsimp only [y]
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_div, hsgn_abs,
          abs_of_pos (by positivity)]
      have htri : ‖xpt n‖ ≤ ‖y n‖ + ‖xpt n - y n‖ := norm_le_insert' (xpt n) (y n)
      have hr_le : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hn_lt : 2 / ε < (n : ℝ) + 2 :=
        hN₀.trans_le ((Nat.cast_le.2 hn).trans (by linarith))
      have h2n_lt : 2 / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h' := (div_lt_iff₀ hε).1 hn_lt
        linarith
      have hsum_eq : 1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) = 2 / ((n : ℝ) + 2) := by ring
      linarith
    have htend_u : Tendsto (fun n ↦ uTilde (xpt n)) atTop (𝓝 (uTilde 0)) :=
      hcont0.tendsto.comp htend_x
    have htend_c : Tendsto (fun n ↦ uTilde (xpt n)) atTop (𝓝 val) := by
      simp_rw [hx_val]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend_u htend_c
  exact ⟨hside 1 1 (Or.inl ⟨rfl, rfl⟩), hside (-1) 0 (Or.inr ⟨rfl, rfl⟩)⟩

/-- **Sharpness of Strong Ellipticity in `agmon_interior_lp_regularity`.**
On the bounded open unit disk `G = B_1(0) ⊆ ℝ^2` with `m = 1`, `p = 3`, `q = 2`, the constant
coefficient family `b_β = δ_{β, 2 e_0}` (`L = -∂_{x_0}^2`) has `L^∞(G)` continuous coefficients
and nonnegative principal symbol `Re P_2(x, ξ) = ξ_0^2 ≥ 0`, failing only strong ellipticity along
`ξ_0 = 0`, yet the step function `u(x) = 1_{x_1 > 0}` lies in `L^2_loc(G)` and satisfies `L u = 0`
in `𝓓'(G)` while failing to belong to `W^{2, 3}_loc(G)`. Proved unconditionally under standard
Lean axioms. -/
theorem not_agmon_interior_regularity_without_ellipticity :
    let G : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    let b : MultiIndex 2 → EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun β _ ↦ if β = Pi.single 0 2 then 1 else 0
    let u : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun x ↦ if 0 < x 1 then 1 else 0
    ((∀ β : MultiIndex 2, MultiIndex.degree β ≤ 2 →
        MemLp (b β) ⊤ (volume.restrict (G : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ β : MultiIndex 2, MultiIndex.degree β = 2 →
        ContinuousOn (b β) (G : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ x ∈ G, ∀ ξ : EuclideanSpace ℝ (Fin 2), 0 ≤ (principalSymbol 1 b x ξ).re) ∧
      ¬ IsStronglyEllipticOn (G : Set (EuclideanSpace ℝ (Fin 2))) 1 b) ∧
    (MemComplexLpLoc G 2 u ∧ MemComplexLpLoc G 3 (fun _ ↦ (0 : ℂ))) ∧
    (∀ φ : 𝓓(G, ℂ),
      (∫ x, u x * ((-1 : ℂ) ^ 1 * ∑ β ∈ multiIndicesLe 2 2,
        b β x * coordMultiDeriv β (φ : _ → ℂ) x)) = ∫ x, (0 : ℂ) * φ x) ∧
    ¬ @MemComplexWkpLoc 2 G 3 ⟨by norm_num⟩ 2 u := by
  intro G b u
  have hb : b = degenerateX0Coeffs := rfl
  have hu : u = upperHalfStep := rfl
  rw [hb, hu]
  have hsym : ∀ x ξ : EuclideanSpace ℝ (Fin 2),
      principalSymbol 1 degenerateX0Coeffs x ξ = (((ξ 0) ^ 2 : ℝ) : ℂ) := fun x ξ ↦ by
    rw [principalSymbol_def]
    have hmem : (Pi.single 0 2 : MultiIndex 2) ∈ multiIndicesEq 2 (2 * 1) := by
      rw [mem_multiIndicesEq, MultiIndex.degree_single]
    rw [Finset.sum_eq_single (Pi.single 0 2)]
    · simp [degenerateX0Coeffs, monomialSymbol_single_two]
    · intro β _ hβ
      simp [degenerateX0Coeffs, hβ]
    · intro hnot
      exact absurd hmem hnot
  refine ⟨⟨fun β _ ↦ memLp_top_const _, fun β _ ↦ continuousOn_const, fun x _ ξ ↦ ?_, ?_⟩,
    ⟨?_, memComplexLpLoc_zero⟩, ?_, ?_⟩
  · rw [hsym x ξ, Complex.ofReal_re]
    exact sq_nonneg (ξ 0)
  · rw [isStronglyEllipticOn_def]
    rintro ⟨lam, hlam, hbound⟩
    have h0G : (0 : EuclideanSpace ℝ (Fin 2)) ∈ G := Metric.mem_ball_self zero_lt_one
    let e1 : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) 1
    have h1 := hbound 0 h0G e1
    have he1_norm : ‖e1‖ = 1 := by simp [e1]
    have he1_0 : e1 0 = 0 := by simp [e1]
    rw [hsym 0 e1, he1_0, he1_norm] at h1
    norm_num at h1
    linarith
  · intro U hU
    have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous |>.measurableSet
    have haesm : AEStronglyMeasurable upperHalfStep
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have h_ind : upperHalfStep =
          Set.indicator {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} (fun _ ↦ (1 : ℂ)) := by
        funext x; simp [upperHalfStep, Set.indicator_apply]
      rw [h_ind]
      exact aestronglyMeasurable_const.indicator hmeas
    exact (memLp_top_of_bound haesm 1 (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : 0 < x 1 <;> simp [upperHalfStep, hx])).mono_exponent le_top
  · intro φ
    have hsum : ∀ x, ∑ β ∈ multiIndicesLe 2 2,
          degenerateX0Coeffs β x * coordMultiDeriv β (φ : _ → ℂ) x =
        coordMultiDeriv (Pi.single 0 2) (φ : _ → ℂ) x := fun x ↦ by
      have hmem : (Pi.single 0 2 : MultiIndex 2) ∈ multiIndicesLe 2 2 := by
        rw [mem_multiIndicesLe, MultiIndex.degree_single]
      rw [Finset.sum_eq_single (Pi.single 0 2)]
      · simp [degenerateX0Coeffs]
      · intro β _ hβ
        simp [degenerateX0Coeffs, hβ]
      · intro hnot
        exact absurd hmem hnot
    have hint_rhs : ∫ x, (0 : ℂ) * φ x = 0 := by simp
    rw [hint_rhs]
    have hlhs_eq : (fun x ↦ upperHalfStep x * ((-1 : ℂ) ^ 1 * ∑ β ∈ multiIndicesLe 2 2,
          degenerateX0Coeffs β x * coordMultiDeriv β (φ : _ → ℂ) x)) =
        fun x ↦ -(upperHalfStep x * coordMultiDeriv (Pi.single 0 2) (φ : _ → ℂ) x) := by
      funext x
      rw [hsum x, pow_one, neg_one_mul, mul_neg]
    rw [hlhs_eq, integral_neg,
      integral_upperHalfStep_mul_coordMultiDeriv_single_zero_two φ, neg_zero]
  · intro hu_wkp
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    have hmorrey : MemComplexCkHolderLoc G 1 (1 / 4 : ℝ≥0) upperHalfStep :=
      MemComplexWkpLoc.memComplexCkHolderLoc_of_morrey (N := 2) (k := 1) (p := 3)
        (by decide : 1 ≤ 2) (by simp : (3 : ℝ≥0∞) ≠ ⊤)
        (by norm_num : (0 : ℝ≥0) < 1 / 4)
        (by norm_num : ((1 / 4 : ℝ≥0) : ℝ) < 1)
        (by norm_num : (2 : ℝ) / (1 - ((1 / 4 : ℝ≥0) : ℝ)) < (3 : ℝ≥0∞).toReal)
        hu_wkp
    obtain ⟨_, _, uTilde, hae, hcd, _⟩ := hmorrey
    obtain ⟨h1, h0⟩ := uTilde_zero_eq_of_ae_unitDisk hcd.continuousOn hae
    exact one_ne_zero (h1.symm.trans h0)

end SharpnessCounterexample

end HigherOrderElliptic
end
