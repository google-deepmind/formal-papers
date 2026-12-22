module

public import PaperLib.Analysis.PDE.PiecewiseHolder
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Li–Nirenberg Piecewise $C^{1,\gamma'}$ Regularity and Ellipticity Sharpness

This module states the Li–Nirenberg piecewise $C^{1,\gamma'}$ Schauder and uniform interior
gradient theorem (Y. Y. Li and L. Nirenberg, *Comm. Pure Appl. Math.* **56** (2003), 892–925,
Theorem 1.1) for strongly Legendre elliptic divergence-form systems with piecewise Hölder
coefficients across locally stratified $C^{1,\gamma}$ interfaces, derives fixed-medium and scalar
(`N = 1`) corollaries, and proves unconditional base cases together with an explicit `n = 2, N = 2`
composite surface-wave counterexample under standard Lean axioms showing that strong Legendre
ellipticity cannot be weakened to rank-one Legendre–Hadamard ellipticity.

## Main declarations

* `PaperLib.EllipticPDE.liNirenbergSourceNorm`: combined `L²(U) + L^∞(U) + ∑ C^{γ'}(int W_k)`
  source norm.
* `PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder` (`megatheorem`):
  Li–Nirenberg (2003), Theorem 1.1.
* `PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder_of_fixed_coeff` (`@[megatheorem_corollary]`):
  fixed-medium version absorbing `M_A` into `(U, W, A)`.
* `PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder_scalar` (`@[megatheorem_corollary]`):
  scalar (`N = 1`) specialization under `IsRankOneLegendreHadamard`.
* `PaperLib.EllipticPDE.affineProfile`, `PaperLib.EllipticPDE.exists_affineProfile_w1p_solution`,
  `PaperLib.EllipticPDE.constantWeakSolution_piecewise_c1Holder_bound`: unmarked base cases proved
  under standard Lean axioms.
* `PaperLib.EllipticPDE.planarSign`, `PaperLib.EllipticPDE.skewSymm2`,
  `PaperLib.EllipticPDE.legendreHadamardJumpTensor`,
  `PaperLib.EllipticPDE.surfaceWaveMode`, `PaperLib.EllipticPDE.surfaceWaveGrad`,
  `PaperLib.EllipticPDE.isRankOneLegendreHadamard_legendreHadamardJumpTensor`,
  `PaperLib.EllipticPDE.not_isStronglyLegendreElliptic_legendreHadamardJumpTensor`,
  `PaperLib.EllipticPDE.exists_surfaceWaveMode_w1p_zero_flux`,
  `PaperLib.EllipticPDE.not_uniform_grad_bound_of_rankOneLegendreHadamard`,
  `PaperLib.EllipticPDE.not_liNirenberg_of_rankOneLegendreHadamard`: unmarked hypothesis-sharpness
  counterexample proved under standard Lean axioms.

## References

* Youchan Kim, Pilsoo Shin, *A geometric result for composite materials with
  $C^{1,\gamma}$-boundaries*, arXiv:2206.08291 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open EllipticPDE Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Distributions InnerProductSpace Topology

namespace PaperLib.EllipticPDE

/-! ### 1. Combined Source Norm, Li–Nirenberg Megatheorem, and Corollaries -/

section LiNirenberg

/-- Combined right-hand side norm
`∑ᵢ ‖uⁱ‖_{L²(U)} + ∑ᵢ ‖hᵢ‖_{L^∞(U)} + ∑ₖ ∑ᵢ ∑_β ‖gᵢ^β‖_{C^{γ'}(int Wₖ)}`
appearing in the Li–Nirenberg piecewise $C^{1,\gamma'}$ estimate. -/
def liNirenbergSourceNorm {n N K : ℕ} (γ' : ℝ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin N → TauCeti.W1p volume U 2)
    (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∑ i, ‖TauCeti.W1p.value (u i)‖) +
    (∑ i, (eLpNorm (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).toReal) +
    (∑ k, ∑ i, ∑ β, cHolderNormOn γ' (g i β) (interior (W k)))

/-- Unfolding identity for `liNirenbergSourceNorm`. -/
theorem liNirenbergSourceNorm_def {n N K : ℕ} (γ' : ℝ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin N → TauCeti.W1p volume U 2)
    (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    liNirenbergSourceNorm γ' U W u h g =
      (∑ i, ‖TauCeti.W1p.value (u i)‖) +
        (∑ i, (eLpNorm (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).toReal) +
        (∑ k, ∑ i, ∑ β, cHolderNormOn γ' (g i β) (interior (W k))) := by
  rfl

/-- Nonnegativity `0 ≤ liNirenbergSourceNorm γ' U W u h g`. -/
theorem liNirenbergSourceNorm_nonneg {n N K : ℕ} (γ' : ℝ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin N → TauCeti.W1p volume U 2)
    (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ liNirenbergSourceNorm γ' U W u h g := by
  rw [liNirenbergSourceNorm_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  · exact Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg
  · exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun β _ ↦ cHolderNormOn_nonneg γ' (g i β) (interior (W k))

@[simp]
theorem liNirenbergSourceNorm_zero {n N K : ℕ} (γ' : ℝ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))) :
    liNirenbergSourceNorm γ' U W (0 : Fin N → TauCeti.W1p volume U 2) 0 0 = 0 := by
  have hu0 : (∑ i : Fin N,
      ‖TauCeti.W1p.value ((0 : Fin N → TauCeti.W1p volume U 2) i)‖) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ‖TauCeti.W1p.value (0 : TauCeti.W1p volume U 2)‖ = 0
    rw [map_zero, norm_zero]
  rw [liNirenbergSourceNorm_def, hu0]
  simp

/-- **Li–Nirenberg Piecewise $C^{1,\gamma'}$ Regularity for Composite Elliptic Systems**
(Y. Y. Li and L. Nirenberg, *Comm. Pure Appl. Math.* **56** (2003), 892–925, Theorem 1.1).

For strongly Legendre elliptic divergence-form systems `∂_α(A_{ij}^{αβ} ∂_β u^j) = h_i + ∂_β g_i^β`
whose coefficients and divergence sources are piecewise Hölder continuous on a locally stratified
$C^{1,\gamma}$ domain partition `(U, W)` with possibly touching interfaces, every weak solution in
`W^{1,2}(U)` admits an a.e.-equivalent representative that is piecewise $C^{1,\gamma'}$ on
`interior (W k) ∩ interiorSubdomain U ε` (`0 < γ' ≤ min μ (γ / (2 * (γ + 1)))`) with uniform
piecewise $C^{1,\gamma'}$ and interior $L^\infty$ gradient bounds independent of interface gaps. -/
megatheorem liNirenberg_piecewise_c1Holder {n N K : ℕ} (hn : 2 ≤ n)
    {γ R₀ M lam Lam μ γ' ε M_A : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hμ : 0 < μ) (hγ'_pos : 0 < γ') (hγ'_le : γ' ≤ min μ (γ / (2 * (γ + 1))))
    (hε : 0 < ε) (hMA : 0 ≤ M_A) :
    ∃ c > 0,
      ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
        (A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
        (u : Fin N → TauCeti.W1p volume U 2)
        (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
        (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        IsLocallyStratifiedC1Gamma γ R₀ M (U : Set (EuclideanSpace ℝ (Fin n))) W →
        IsStronglyLegendreElliptic (U : Set (EuclideanSpace ℝ (Fin n))) lam Lam A →
        (∀ i j α β,
          AEStronglyMeasurable (A i j α β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i j α β k,
          IsHolderBoundedOn μ (A i j α β) (interior (W k)) ∧
            cHolderNormOn γ' (A i j α β) (interior (W k)) ≤ M_A) →
        (∀ i, MemLp (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β,
          AEStronglyMeasurable (g i β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β k, IsHolderBoundedOn μ (g i β) (interior (W k))) →
        IsWeakDivergenceSystemSolution U A h g u →
        ∃ u_rep : Fin N → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ i,
            u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
              TauCeti.W1p.value (u i)) ∧
          (∀ i k,
            IsC1HolderOn γ' (u_rep i)
              (interior (W k) ∩
                interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε)) ∧
          (∑ k, ∑ i,
              c1HolderNormOn γ' (u_rep i)
                (interior (W k) ∩
                  interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * liNirenbergSourceNorm γ' U W u h g) ∧
          (∀ i,
            ∀ᵐ x ∂volume.restrict
                (interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
              ‖TauCeti.W1p.gradient (u i) x‖ ≤
                c * liNirenbergSourceNorm γ' U W u h g)

private theorem exists_upper_bound_fin5 {K N n : ℕ}
    (F : Fin (K + 1) → Fin N → Fin N → Fin n → Fin n → ℝ)
    (hF : ∀ k i j α β, 0 ≤ F k i j α β) :
    ∃ M_A ≥ 0, ∀ i j α β k, F k i j α β ≤ M_A := by
  refine ⟨∑ k, ∑ i, ∑ j, ∑ α, ∑ β, F k i j α β,
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦
        Finset.sum_nonneg fun β _ ↦ hF k i j α β,
    fun i j α β k ↦ ?_⟩
  have h1 : F k i j α β ≤ ∑ β', F k i j α β' :=
    Finset.single_le_sum (fun β' _ ↦ hF k i j α β') (Finset.mem_univ β)
  have h2 : (∑ β', F k i j α β') ≤ ∑ α', ∑ β', F k i j α' β' :=
    Finset.single_le_sum
      (fun α' _ ↦ Finset.sum_nonneg fun β' _ ↦ hF k i j α' β')
      (Finset.mem_univ α)
  have h3 : (∑ α', ∑ β', F k i j α' β') ≤ ∑ j', ∑ α', ∑ β', F k i j' α' β' :=
    Finset.single_le_sum
      (fun j' _ ↦ Finset.sum_nonneg fun α' _ ↦ Finset.sum_nonneg fun β' _ ↦ hF k i j' α' β')
      (Finset.mem_univ j)
  have h4 : (∑ j', ∑ α', ∑ β', F k i j' α' β') ≤
      ∑ i', ∑ j', ∑ α', ∑ β', F k i' j' α' β' :=
    Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        Finset.sum_nonneg fun α' _ ↦ Finset.sum_nonneg fun β' _ ↦ hF k i' j' α' β')
      (Finset.mem_univ i)
  have h5 : (∑ i', ∑ j', ∑ α', ∑ β', F k i' j' α' β') ≤
      ∑ k', ∑ i', ∑ j', ∑ α', ∑ β', F k' i' j' α' β' :=
    Finset.single_le_sum
      (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        Finset.sum_nonneg fun α' _ ↦ Finset.sum_nonneg fun β' _ ↦ hF k' i' j' α' β')
      (Finset.mem_univ k)
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Fixed-medium corollary of `liNirenberg_piecewise_c1Holder`: for fixed stratified domain
`(U, W)` and fixed strongly Legendre elliptic piecewise-$C^\mu$ tensor `A`, the upper bound `M_A`
on `cHolderNormOn γ' (A i j α β) (interior (W k))` is absorbed automatically into `c`. -/
@[megatheorem_corollary]
theorem liNirenberg_piecewise_c1Holder_of_fixed_coeff {n N K : ℕ}
    {γ R₀ M lam Lam μ γ' ε : ℝ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hstrat : IsLocallyStratifiedC1Gamma γ R₀ M (U : Set (EuclideanSpace ℝ (Fin n))) W)
    (hell : IsStronglyLegendreElliptic (U : Set (EuclideanSpace ℝ (Fin n))) lam Lam A)
    (hA_meas : ∀ i j α β,
      AEStronglyMeasurable (A i j α β)
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hμ : 0 < μ)
    (hA_hol : ∀ i j α β k, IsHolderBoundedOn μ (A i j α β) (interior (W k)))
    (hγ'_pos : 0 < γ') (hγ'_le : γ' ≤ min μ (γ / (2 * (γ + 1))))
    (hε : 0 < ε) :
    ∃ c > 0,
      ∀ (u : Fin N → TauCeti.W1p volume U 2)
        (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
        (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i, MemLp (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β,
          AEStronglyMeasurable (g i β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β k, IsHolderBoundedOn μ (g i β) (interior (W k))) →
        IsWeakDivergenceSystemSolution U A h g u →
        ∃ u_rep : Fin N → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ i,
            u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
              TauCeti.W1p.value (u i)) ∧
          (∀ i k,
            IsC1HolderOn γ' (u_rep i)
              (interior (W k) ∩
                interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε)) ∧
          (∑ k, ∑ i,
              c1HolderNormOn γ' (u_rep i)
                (interior (W k) ∩
                  interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * liNirenbergSourceNorm γ' U W u h g) ∧
          (∀ i,
            ∀ᵐ x ∂volume.restrict
                (interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
              ‖TauCeti.W1p.gradient (u i) x‖ ≤
                c * liNirenbergSourceNorm γ' U W u h g) := by
  obtain ⟨M_A, hMA, hMA_ub⟩ := exists_upper_bound_fin5
    (fun k i j α β ↦ cHolderNormOn γ' (A i j α β) (interior (W k)))
    (fun k i j α β ↦ cHolderNormOn_nonneg γ' (A i j α β) (interior (W k)))
  rcases isStronglyLegendreElliptic_iff.mp hell with ⟨hlam, hLam, _, _⟩
  obtain ⟨c, hc, hmain⟩ := liNirenberg_piecewise_c1Holder (N := N) (K := K)
    hstrat.dim_ge_two ⟨hstrat.gamma_pos, hstrat.gamma_le_one⟩ hstrat.radius_pos
    hstrat.holder_nonneg hlam hLam hμ hγ'_pos hγ'_le hε hMA
  exact ⟨c, hc, fun u h g hh hg_meas hg_hol hsol ↦
    hmain U W A u h g hstrat hell hA_meas (fun i j α β k ↦ ⟨hA_hol i j α β k, hMA_ub i j α β k⟩)
      hh hg_meas hg_hol hsol⟩

/-- Scalar (`N = 1`) specialization of `liNirenberg_piecewise_c1Holder` under rank-one
Legendre–Hadamard ellipticity, which coincides with strong Legendre ellipticity when `N = 1`. -/
@[megatheorem_corollary]
theorem liNirenberg_piecewise_c1Holder_scalar {n K : ℕ} (hn : 2 ≤ n)
    {γ R₀ M lam Lam μ γ' ε M_A : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hμ : 0 < μ) (hγ'_pos : 0 < γ') (hγ'_le : γ' ≤ min μ (γ / (2 * (γ + 1))))
    (hε : 0 < ε) (hMA : 0 ≤ M_A) :
    ∃ c > 0,
      ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
        (A : Fin 1 → Fin 1 → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
        (u : Fin 1 → TauCeti.W1p volume U 2)
        (h : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ)
        (g : Fin 1 → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        IsLocallyStratifiedC1Gamma γ R₀ M (U : Set (EuclideanSpace ℝ (Fin n))) W →
        IsRankOneLegendreHadamard (U : Set (EuclideanSpace ℝ (Fin n))) lam Lam A →
        (∀ i j α β,
          AEStronglyMeasurable (A i j α β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i j α β k,
          IsHolderBoundedOn μ (A i j α β) (interior (W k)) ∧
            cHolderNormOn γ' (A i j α β) (interior (W k)) ≤ M_A) →
        (∀ i, MemLp (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β,
          AEStronglyMeasurable (g i β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) →
        (∀ i β k, IsHolderBoundedOn μ (g i β) (interior (W k))) →
        IsWeakDivergenceSystemSolution U A h g u →
        ∃ u_rep : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ i,
            u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
              TauCeti.W1p.value (u i)) ∧
          (∀ i k,
            IsC1HolderOn γ' (u_rep i)
              (interior (W k) ∩
                interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε)) ∧
          (∑ k, ∑ i,
              c1HolderNormOn γ' (u_rep i)
                (interior (W k) ∩
                  interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * liNirenbergSourceNorm γ' U W u h g) ∧
          (∀ i,
            ∀ᵐ x ∂volume.restrict
                (interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
              ‖TauCeti.W1p.gradient (u i) x‖ ≤
                c * liNirenbergSourceNorm γ' U W u h g) := by
  obtain ⟨c, hc, hmain⟩ := liNirenberg_piecewise_c1Holder (N := 1) (K := K)
    hn hγ hR₀ hM hlam hLam hμ hγ'_pos hγ'_le hε hMA
  exact ⟨c, hc, fun U W A u h g hstrat hro hA_meas hA_hol hh hg_meas hg_hol hsol ↦
    hmain U W A u h g hstrat (isStronglyLegendreElliptic_iff_rankOne_of_scalar.mpr hro)
      hA_meas hA_hol hh hg_meas hg_hol hsol⟩

end LiNirenberg

/-! ### 2. Unconditional Base Cases Under Standard Lean Axioms -/

section BaseCases

/-- Affine scalar profile `x ↦ ⟪c, x⟫_ℝ + b` on `ℝⁿ`. -/
def affineProfile {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪c, x⟫_ℝ + b

@[simp]
theorem affineProfile_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    affineProfile c b x = ⟪c, x⟫_ℝ + b := by
  rfl

private theorem fderiv_affineProfile {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    fderiv ℝ (affineProfile c b) = fun _ ↦ innerSL ℝ c := by
  ext x v
  have hd : HasFDerivAt (affineProfile c b) (innerSL ℝ c) x := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪c, y⟫_ℝ) (innerSL ℝ c) x :=
      (innerSL ℝ c).hasFDerivAt
    exact hlin.add_const b
  rw [hd.fderiv]

/-- On every bounded subset `s ⊆ ℝⁿ`, `affineProfile c b` belongs to `C^{1,γ'}(s)`. -/
theorem isC1HolderOn_affineProfile {n : ℕ} (γ' : ℝ) (c : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Bornology.IsBounded s) :
    IsC1HolderOn γ' (affineProfile c b) s := by
  rw [isC1HolderOn_iff, fderiv_affineProfile]
  obtain ⟨R, hR⟩ := hs.exists_pos_norm_le
  refine ⟨?_, ⟨‖c‖ * R + |b|, by positivity [hR.1], fun x hx ↦ ?_⟩,
    isHolderBoundedOn_const γ' (innerSL ℝ c) s⟩
  · have hsm : ContDiff ℝ 1 (affineProfile c b) := by
      have h1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪c, y⟫_ℝ) :=
        (innerSL ℝ c).contDiff
      exact h1.add contDiff_const
    exact hsm.contDiffOn
  · rw [affineProfile_apply, Real.norm_eq_abs]
    calc
      |⟪c, x⟫_ℝ + b| ≤ |⟪c, x⟫_ℝ| + |b| := abs_add_le _ _
      _ ≤ ‖c‖ * ‖x‖ + |b| := by gcongr; exact abs_real_inner_le_norm c x
      _ ≤ ‖c‖ * R + |b| := by gcongr; exact hR.2 x hx

/-- Explicit `C^{1,γ'}`-norm bound for `affineProfile c b` on `s ⊆ closedBall 0 R` (`0 ≤ R`). -/
theorem c1HolderNormOn_affineProfile_le {n : ℕ} (γ' : ℝ) (c : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R) :
    c1HolderNormOn γ' (affineProfile c b) s ≤ ‖c‖ * R + |b| + ‖c‖ := by
  rw [c1HolderNormOn_def, fderiv_affineProfile, cHolderNormOn_def, holderSeminormOn_const,
    add_zero]
  have hsup_u : supNormOn (affineProfile c b) s ≤ ‖c‖ * R + |b| := by
    refine supNormOn_le_of_forall_le (by positivity) fun x hx ↦ ?_
    rw [affineProfile_apply, Real.norm_eq_abs]
    calc
      |⟪c, x⟫_ℝ + b| ≤ |⟪c, x⟫_ℝ| + |b| := abs_add_le _ _
      _ ≤ ‖c‖ * ‖x‖ + |b| := by gcongr; exact abs_real_inner_le_norm c x
      _ ≤ ‖c‖ * R + |b| := by gcongr; exact hs x hx
  have hsup_du : supNormOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ c) s ≤ ‖c‖ := by
    refine supNormOn_le_of_forall_le (norm_nonneg c) fun _ _ ↦ ?_
    change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) c‖ ≤ ‖c‖
    rw [LinearIsometryEquiv.norm_map]
  linarith

private theorem euclidean_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ α : Fin n, v α • EuclideanSpace.single α (1 : ℝ)) = v := by
  ext β
  simp [Pi.single_apply]

/-- **Unmarked Base Case 1 (Standard Lean Axioms)**: On any bounded open set `U ⊆ ℝⁿ`, every
affine tuple `x ↦ ⟪c i, x⟫_ℝ + b i` lifts to `u : Fin N → TauCeti.W1p volume U 2` solving the
weak divergence system `∂_α(δ_{ij} δ_{αβ} ∂_β u^j) = 0` (`h = 0, g = 0`) with weak gradient `c i`
almost everywhere. -/
theorem exists_affineProfile_w1p_solution {n N : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hU : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (c : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) :
    ∃ u : Fin N → TauCeti.W1p volume U 2,
      (∀ i,
        TauCeti.W1p.value (u i) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
          affineProfile (c i) (b i)) ∧
      (∀ i,
        TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
          fun _ ↦ c i) ∧
      IsWeakDivergenceSystemSolution U (identityEllipticTensor n N) 0 0 u := by
  have hfin : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  have hex : ∀ i : Fin N, ∃ v : TauCeti.W1p volume U 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
        affineProfile (c i) (b i) ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
        fun _ ↦ c i := by
    intro i
    obtain ⟨v₀, hv₀, hg₀⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
      (mu := volume) (Omega := U) (p := 2) hU (innerSL ℝ (c i))
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (innerSL ℝ (c i)) = c i :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply (c i)
    refine ⟨v₀ + TauCeti.W1p.const (b i), ?_, ?_⟩
    · filter_upwards [TauCeti.W1p.value_add_const_ae v₀ (b i), hv₀] with x hx1 hx2
      rw [hx1, hx2, affineProfile_apply, innerSL_apply_apply]
    · rw [TauCeti.W1p.gradient_add_const]
      filter_upwards [hg₀] with x hx
      rw [hx, hdual]
  choose u hu_val hu_grad using hex
  refine ⟨u, hu_val, hu_grad, ?_⟩
  rw [isWeakDivergenceSystemSolution_def]
  intro i φ
  have hφ_diff : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    φ.contDiff.differentiable (by simp)
  have hall_grad :
      ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
        ∀ j : Fin N, TauCeti.W1p.gradient (u j) x = c j :=
    eventually_all.mpr hu_grad
  have hlhs_ae :
      (fun x ↦ ∑ α : Fin n,
        (∑ j : Fin N, ∑ β : Fin n,
          identityEllipticTensor n N i j α β x * TauCeti.W1p.gradient (u j) x β) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single α 1)) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
      (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (c i)) := by
    filter_upwards [hall_grad] with x hx
    have hinner : ∀ α : Fin n,
        (∑ j : Fin N, ∑ β : Fin n,
          identityEllipticTensor n N i j α β x * TauCeti.W1p.gradient (u j) x β) = c i α := by
      intro α
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single α]
        · simp [hx i]
        · intro β _ hβα
          simp [Ne.symm hβα]
        · intro hα
          exact False.elim (hα (Finset.mem_univ α))
      · intro j _ hji
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        simp [Ne.symm hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    calc
      (∑ α : Fin n,
          (∑ j : Fin N, ∑ β : Fin n,
            identityEllipticTensor n N i j α β x * TauCeti.W1p.gradient (u j) x β) *
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single α 1))
          = ∑ α : Fin n,
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                (c i α • EuclideanSpace.single α 1) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hinner α, map_smul, smul_eq_mul]
      _ = fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (c i) := by
        rw [← map_sum, euclidean_sum_single]
      _ = lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (c i) :=
        ((hφ_diff x).lineDeriv_eq_fderiv).symm
  have hint_glob :
      Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (c i) • (1 : ℝ))
        volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (locallyIntegrableOn_const (1 : ℝ)) φ (c i)
  have hint_line :
      Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (c i))
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa using hint_glob.mono_measure Measure.restrict_le_self
  refine ⟨hint_line.congr hlhs_ae.symm, by simp, ?_⟩
  rw [integral_congr_ae hlhs_ae]
  have hzero_int :
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (c i) = 0 := by
    have hset := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (w := fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) φ (c i)
    have hibp := (TauCeti.hasWeakLineDerivOn_const
      (μ := volume) (Ω := U) (v := c i) (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp only [smul_eq_mul, mul_one, mul_zero, integral_zero, neg_zero] at hset hibp
    exact hset.trans hibp
  simpa using hzero_int

/-- **Unmarked Base Case 2 (Standard Lean Axioms)**: On any finite-measure open set `U ⊆ ℝⁿ` of
positive Lebesgue measure, constant Sobolev tuples `u i = W1p.const (b i)` satisfy the weak
divergence system for every coefficient tensor `A` (`h = 0, g = 0`) and fulfill all four conjuncts
of the Li–Nirenberg piecewise $C^{1,\gamma'}$ estimate unconditionally with explicit constant
`c = ((K : ℝ) + 2) / √(|U|)`. -/
theorem constantWeakSolution_piecewise_c1Holder_bound {n N K : ℕ} (γ' ε : ℝ)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))]
    (hU_pos : 0 < (volume (U : Set (EuclideanSpace ℝ (Fin n)))).toReal)
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n)))
    (A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ c > 0,
      ∀ b : Fin N → ℝ,
        let u : Fin N → TauCeti.W1p volume U 2 := fun i ↦ TauCeti.W1p.const (b i)
        IsWeakDivergenceSystemSolution U A 0 0 u ∧
        ∃ u_rep : Fin N → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ i,
            u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
              TauCeti.W1p.value (u i)) ∧
          (∀ i k,
            IsC1HolderOn γ' (u_rep i)
              (interior (W k) ∩
                interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε)) ∧
          (∑ k, ∑ i,
              c1HolderNormOn γ' (u_rep i)
                (interior (W k) ∩
                  interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
            c * liNirenbergSourceNorm γ' U W u 0 0) ∧
          (∀ i,
            ∀ᵐ x ∂volume.restrict
                (interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε),
              ‖TauCeti.W1p.gradient (u i) x‖ ≤
                c * liNirenbergSourceNorm γ' U W u 0 0) := by
  let volU := (volume (U : Set (EuclideanSpace ℝ (Fin n)))).toReal
  have hsqrt_pos : 0 < Real.sqrt volU := Real.sqrt_pos.mpr hU_pos
  refine ⟨((K : ℝ) + 2) / Real.sqrt volU, by positivity, fun b ↦ ?_⟩
  let u : Fin N → TauCeti.W1p volume U 2 := fun i ↦ TauCeti.W1p.const (b i)
  have hgrad0_U : ∀ j : Fin N,
      ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
        TauCeti.W1p.gradient (u j) x = 0 := by
    intro j
    have hg : TauCeti.W1p.gradient (u j) = 0 := TauCeti.W1p.gradient_const (b j)
    rw [hg]
    exact Lp.coeFn_zero _ _ _
  have hweak : IsWeakDivergenceSystemSolution U A 0 0 u := by
    rw [isWeakDivergenceSystemSolution_def]
    intro i φ
    have hall := eventually_all.mpr hgrad0_U
    have hlhs_ae :
        (fun x ↦ ∑ α : Fin n,
          (∑ j : Fin N, ∑ β : Fin n, A i j α β x * TauCeti.W1p.gradient (u j) x β) *
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single α 1)) =ᵐ[
          volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
      filter_upwards [hall] with x hx
      simp [hx]
    refine ⟨(integrable_zero _ _ _).congr hlhs_ae.symm, by simp, ?_⟩
    rw [integral_congr_ae hlhs_ae]
    simp
  refine ⟨hweak, fun i _ ↦ b i, ?_, ?_, ?_, ?_⟩
  · intro i
    have hvc : TauCeti.W1p.value (u i) =
        Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) (b i) :=
      TauCeti.W1p.value_const (b i)
    rw [hvc]
    exact (Lp.coeFn_const 2 _ (b i)).symm
  · intro i k
    have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ b i) = 0 := by
      ext x v
      simp
    rw [isC1HolderOn_iff, hfd]
    exact ⟨contDiffOn_const, ⟨|b i|, abs_nonneg _, fun _ _ ↦ by simp⟩,
      isHolderBoundedOn_const γ' 0 _⟩
  · have hnorm_u : ∀ i : Fin N, ‖TauCeti.W1p.value (u i)‖ = Real.sqrt volU * |b i| := by
      intro i
      have hsq := TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u i)
      have hae_sq :
          (fun x ↦ (TauCeti.W1p.value (u i) x) ^ 2) =ᵐ[
            volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
          (fun _ ↦ (b i) ^ 2) := by
        have hvc : TauCeti.W1p.value (u i) =
            Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) (b i) :=
          TauCeti.W1p.value_const (b i)
        rw [hvc]
        filter_upwards [Lp.coeFn_const 2
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) (b i)] with x hx
        rw [hx, Function.const_apply]
      have hint_eq : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          (TauCeti.W1p.value (u i) x) ^ 2 = volU * (b i) ^ 2 := by
        rw [integral_congr_ae hae_sq, setIntegral_const, smul_eq_mul, Measure.real]
      have hrhs_sq : (Real.sqrt volU * |b i|) ^ 2 = volU * (b i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hU_pos.le, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
        (hsq.symm.trans (hint_eq.trans hrhs_sq.symm))
    have hsrc : liNirenbergSourceNorm γ' U W u 0 0 = Real.sqrt volU * ∑ i, |b i| := by
      rw [liNirenbergSourceNorm_def, Finset.mul_sum]
      simp [hnorm_u]
    have hpiece : ∀ i : Fin N, ∀ k : Fin (K + 1),
        c1HolderNormOn γ' (fun _ : EuclideanSpace ℝ (Fin n) ↦ b i)
          (interior (W k) ∩ interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε) ≤
        |b i| := by
      intro i k
      have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ b i) = 0 := by
        ext x v
        simp
      rw [c1HolderNormOn_def, hfd, cHolderNormOn_zero, add_zero]
      exact supNormOn_le_of_forall_le (abs_nonneg _) fun _ _ ↦ by simp
    calc
      (∑ k : Fin (K + 1), ∑ i : Fin N,
          c1HolderNormOn γ' (fun _ : EuclideanSpace ℝ (Fin n) ↦ b i)
            (interior (W k) ∩ interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin n))) ε))
          ≤ ∑ _k : Fin (K + 1), ∑ i : Fin N, |b i| :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hpiece i k
      _ = ((K : ℝ) + 1) * ∑ i : Fin N, |b i| := by
        simp [Nat.cast_add, Nat.cast_one]
      _ ≤ ((K : ℝ) + 2) * ∑ i : Fin N, |b i| := by
        have hsum_nonneg : 0 ≤ ∑ i : Fin N, |b i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      _ = (((K : ℝ) + 2) / Real.sqrt volU) * (Real.sqrt volU * ∑ i : Fin N, |b i|) := by
        field_simp [hsqrt_pos.ne']
      _ = (((K : ℝ) + 2) / Real.sqrt volU) * liNirenbergSourceNorm γ' U W u 0 0 := by
        rw [hsrc]
  · intro i
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (interiorSubdomain_subset (U : Set (EuclideanSpace ℝ (Fin n))) ε) (hgrad0_U i)
    filter_upwards [hsub] with x hx
    rw [hx, norm_zero]
    exact mul_nonneg (by positivity) (liNirenbergSourceNorm_nonneg γ' U W u 0 0)

end BaseCases

/-! ### 3. Sharpness Counterexample: Rank-One Legendre–Hadamard vs. Strong Legendre (`n = N = 2`) -/

section Counterexample

/-- Two-phase sign `+1` on `{x ∈ ℝ² | 0 < x 0}` and `-1` on `{x ∈ ℝ² | x 0 ≤ 0}`. -/
def planarSign (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < x 0 then 1 else -1

/-- Unfolding identity for `planarSign`. -/
theorem planarSign_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarSign x = if 0 < x 0 then 1 else -1 := by
  rfl

@[simp]
theorem planarSign_sq (x : EuclideanSpace ℝ (Fin 2)) : planarSign x ^ 2 = 1 := by
  rw [planarSign_def]
  split_ifs <;> norm_num

@[simp]
theorem abs_planarSign (x : EuclideanSpace ℝ (Fin 2)) : |planarSign x| = 1 := by
  rw [planarSign_def]
  split_ifs <;> norm_num

/-- Standard `2 × 2` alternating symbol `ε_{01} = 1`, `ε_{10} = -1`, `ε_{00} = ε_{11} = 0`. -/
def skewSymm2 (α β : Fin 2) : ℝ :=
  if α = 0 ∧ β = 1 then 1 else if α = 1 ∧ β = 0 then -1 else 0

/-- Unfolding identity for `skewSymm2`. -/
theorem skewSymm2_def (α β : Fin 2) :
    skewSymm2 α β = if α = 0 ∧ β = 1 then 1 else if α = 1 ∧ β = 0 then -1 else 0 := by
  rfl

/-- Piecewise-constant `n = 2, N = 2` composite tensor
`A_{ij}^{αβ}(x) = δ_{ij} δ_{αβ} + planarSign(x) ε_{αβ} ε_{ij}` jumping across `{x 0 = 0}`. -/
def legendreHadamardJumpTensor (i j α β : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if i = j ∧ α = β then 1 else 0) + planarSign x * skewSymm2 α β * skewSymm2 i j

/-- Unfolding identity for `legendreHadamardJumpTensor`. -/
theorem legendreHadamardJumpTensor_def (i j α β : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    legendreHadamardJumpTensor i j α β x =
      (if i = j ∧ α = β then 1 else 0) + planarSign x * skewSymm2 α β * skewSymm2 i j := by
  rfl

/-- `legendreHadamardJumpTensor` satisfies rank-one Legendre–Hadamard ellipticity on every
`U ⊆ ℝ²` with constants `lam = 1` and `Lam = 1`, because `∑_{α,β} ε_{αβ} ξ_α ξ_β = 0`. -/
theorem isRankOneLegendreHadamard_legendreHadamardJumpTensor
    (U : Set (EuclideanSpace ℝ (Fin 2))) :
    IsRankOneLegendreHadamard U 1 1 legendreHadamardJumpTensor := by
  rw [isRankOneLegendreHadamard_iff]
  refine ⟨zero_lt_one, le_rfl, fun x _ ξ η ↦ ?_, fun i j α β x _ ↦ ?_⟩
  · apply le_of_eq
    simp only [Fin.sum_univ_two, legendreHadamardJumpTensor_def, skewSymm2_def]
    norm_num
    ring
  · fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
      dsimp <;> by_cases hx : 0 < x 0 <;>
      simp [legendreHadamardJumpTensor_def, planarSign_def, skewSymm2_def, hx]

/-- `legendreHadamardJumpTensor` fails strong Legendre ellipticity on every nonempty `U ⊆ ℝ²` for
all `(lam, Lam)`, because `∑ A ξ ξ = ‖ξ‖_F^2 + 2 planarSign(x) det(ξ)` vanishes on orthogonal
reflection/rotation matrices of Frobenius norm `√2`. -/
theorem not_isStronglyLegendreElliptic_legendreHadamardJumpTensor
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U.Nonempty) (lam Lam : ℝ) :
    ¬ IsStronglyLegendreElliptic U lam Lam legendreHadamardJumpTensor := by
  rw [isStronglyLegendreElliptic_iff]
  rintro ⟨hlam, _, hcoerc, _⟩
  rcases hU with ⟨x₀, hx₀⟩
  by_cases hx : 0 < x₀ 0
  · let ξ : Fin 2 → Fin 2 → ℝ := fun i α ↦
      if i = 0 ∧ α = 0 then 1 else if i = 1 ∧ α = 1 then -1 else 0
    have h := hcoerc x₀ hx₀ ξ
    simp only [Fin.sum_univ_two, legendreHadamardJumpTensor_def, planarSign_def, hx, ↓reduceIte,
      skewSymm2_def, ξ] at h
    norm_num at h
    linarith
  · let ξ : Fin 2 → Fin 2 → ℝ := fun i α ↦
      if i = 0 ∧ α = 0 then 1 else if i = 1 ∧ α = 1 then 1 else 0
    have h := hcoerc x₀ hx₀ ξ
    simp only [Fin.sum_univ_two, legendreHadamardJumpTensor_def, planarSign_def, hx, ↓reduceIte,
      skewSymm2_def, ξ] at h
    norm_num at h
    linarith

/-- On the two-phase hyperplane partition `hyperplaneSplitPiece U 0`, each component of
`legendreHadamardJumpTensor` is constant on `interior (W k)` and hence `μ`-Hölder bounded with
`cHolderNormOn γ' ... ≤ 1`, and is Borel measurable on `ℝ²`. -/
theorem isHolderBoundedOn_legendreHadamardJumpTensor_hyperplaneSplit
    (U : Set (EuclideanSpace ℝ (Fin 2))) (μ γ' : ℝ) (i j α β k : Fin 2) :
    Measurable (legendreHadamardJumpTensor i j α β) ∧
      IsHolderBoundedOn μ (legendreHadamardJumpTensor i j α β)
        (interior (hyperplaneSplitPiece U 0 k)) ∧
      cHolderNormOn γ' (legendreHadamardJumpTensor i j α β)
        (interior (hyperplaneSplitPiece U 0 k)) ≤ 1 := by
  have hmeas_sign : Measurable planarSign := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
    exact Measurable.ite hset measurable_const measurable_const
  have hmeas : Measurable (legendreHadamardJumpTensor i j α β) := by
    unfold legendreHadamardJumpTensor
    exact measurable_const.add ((hmeas_sign.mul measurable_const).mul measurable_const)
  let s := interior (hyperplaneSplitPiece U 0 k)
  have hconst : ∃ c₀ : ℝ, |c₀| ≤ 1 ∧ ∀ x ∈ s, legendreHadamardJumpTensor i j α β x = c₀ := by
    fin_cases k
    · let c₀ : ℝ := (if i = j ∧ α = β then 1 else 0) + (-1) * skewSymm2 α β * skewSymm2 i j
      refine ⟨c₀, ?_, fun x hx ↦ ?_⟩
      · dsimp [c₀]
        fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
          dsimp <;> simp [skewSymm2_def]
      · have hxW : x ∈ hyperplaneSplitPiece U 0 0 := interior_subset hx
        rw [hyperplaneSplitPiece_zero] at hxW
        have hx0 : ¬ (0 < x 0) := by
          have hle := hxW.2
          rw [EuclideanGeometry.headCoord_apply_of_pos (by decide)] at hle
          exact not_lt_of_ge hle
        simp [legendreHadamardJumpTensor_def, planarSign_def, hx0, c₀]
    · let c₀ : ℝ := (if i = j ∧ α = β then 1 else 0) + 1 * skewSymm2 α β * skewSymm2 i j
      refine ⟨c₀, ?_, fun x hx ↦ ?_⟩
      · dsimp [c₀]
        fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
          dsimp <;> simp [skewSymm2_def]
      · have hxW : x ∈ hyperplaneSplitPiece U 0 1 := interior_subset hx
        rw [hyperplaneSplitPiece_one] at hxW
        have hx0 : 0 < x 0 := by
          have hgt := hxW.2
          rwa [EuclideanGeometry.headCoord_apply_of_pos (by decide)] at hgt
        simp [legendreHadamardJumpTensor_def, planarSign_def, hx0, c₀]
  rcases hconst with ⟨c₀, hc₀_le, hxc₀⟩
  refine ⟨hmeas, isHolderBoundedOn_iff.mpr
    ⟨⟨1, zero_le_one, fun x hx ↦ ?_⟩, ⟨0, le_rfl, fun x hx y hy _ ↦ ?_⟩⟩, ?_⟩
  · rw [hxc₀ x hx, Real.norm_eq_abs]
    exact hc₀_le
  · rw [hxc₀ x hx, hxc₀ y hy, sub_self, norm_zero, zero_mul]
  · rw [cHolderNormOn_def]
    have hsup : supNormOn (legendreHadamardJumpTensor i j α β) s ≤ 1 := by
      refine supNormOn_le_of_forall_le zero_le_one fun x hx ↦ ?_
      rw [hxc₀ x hx, Real.norm_eq_abs]
      exact hc₀_le
    have hsem : holderSeminormOn γ' (legendreHadamardJumpTensor i j α β) s ≤ 0 := by
      refine holderSeminormOn_le_of_forall_le le_rfl fun x hx y hy _ ↦ ?_
      rw [hxc₀ x hx, hxc₀ y hy, sub_self, norm_zero, zero_mul]
    linarith

/-- Exponentially localized high-frequency composite surface-wave mode (`n = 2, N = 2`):
`u_k^0(x) = -exp(-k |x 0|) sin(k x 1)`, `u_k^1(x) = exp(-k |x 0|) cos(k x 1)`. -/
def surfaceWaveMode (k : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ -Real.exp (-k * |x 0|) * Real.sin (k * x 1)
  | 1 => fun x ↦ Real.exp (-k * |x 0|) * Real.cos (k * x 1)

@[simp]
theorem surfaceWaveMode_zero (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    surfaceWaveMode k 0 x = -Real.exp (-k * |x 0|) * Real.sin (k * x 1) := by
  rfl

@[simp]
theorem surfaceWaveMode_one (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    surfaceWaveMode k 1 x = Real.exp (-k * |x 0|) * Real.cos (k * x 1) := by
  rfl

/-- Candidate weak gradient vector field of `surfaceWaveMode k` across `{x 0 = 0}`. -/
def surfaceWaveGrad (k : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun x ↦ WithLp.toLp 2
      ![k * planarSign x * Real.exp (-k * |x 0|) * Real.sin (k * x 1),
        -k * Real.exp (-k * |x 0|) * Real.cos (k * x 1)]
  | 1 => fun x ↦ WithLp.toLp 2
      ![-k * planarSign x * Real.exp (-k * |x 0|) * Real.cos (k * x 1),
        -k * Real.exp (-k * |x 0|) * Real.sin (k * x 1)]

@[simp]
theorem surfaceWaveGrad_zero_apply (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    surfaceWaveGrad k 0 x = WithLp.toLp 2
      ![k * planarSign x * Real.exp (-k * |x 0|) * Real.sin (k * x 1),
        -k * Real.exp (-k * |x 0|) * Real.cos (k * x 1)] := by
  rfl

@[simp]
theorem surfaceWaveGrad_one_apply (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    surfaceWaveGrad k 1 x = WithLp.toLp 2
      ![-k * planarSign x * Real.exp (-k * |x 0|) * Real.cos (k * x 1),
        -k * Real.exp (-k * |x 0|) * Real.sin (k * x 1)] := by
  rfl

private theorem norm_surfaceWaveGrad {k : ℝ} (hk : 0 ≤ k) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖surfaceWaveGrad k i x‖ = k * Real.exp (-k * |x 0|) := by
  have hsq : ‖surfaceWaveGrad k i x‖ ^ 2 = (k * Real.exp (-k * |x 0|)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i
    · dsimp
      simp only [Fin.sum_univ_two, surfaceWaveGrad_zero_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sq_abs]
      calc
        (k * planarSign x * Real.exp (-k * |x 0|) * Real.sin (k * x 1)) ^ 2 +
            (-k * Real.exp (-k * |x 0|) * Real.cos (k * x 1)) ^ 2
            = k ^ 2 * Real.exp (-k * |x 0|) ^ 2 *
                (planarSign x ^ 2 * Real.sin (k * x 1) ^ 2 + Real.cos (k * x 1) ^ 2) := by ring
        _ = (k * Real.exp (-k * |x 0|)) ^ 2 := by
          rw [planarSign_sq, one_mul, Real.sin_sq_add_cos_sq]
          ring
    · dsimp
      simp only [Fin.sum_univ_two, surfaceWaveGrad_one_apply, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sq_abs]
      calc
        (-k * planarSign x * Real.exp (-k * |x 0|) * Real.cos (k * x 1)) ^ 2 +
            (-k * Real.exp (-k * |x 0|) * Real.sin (k * x 1)) ^ 2
            = k ^ 2 * Real.exp (-k * |x 0|) ^ 2 *
                (planarSign x ^ 2 * Real.cos (k * x 1) ^ 2 + Real.sin (k * x 1) ^ 2) := by ring
        _ = (k * Real.exp (-k * |x 0|)) ^ 2 := by
          rw [planarSign_sq, one_mul, Real.cos_sq_add_sin_sq]
          ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem flux_surfaceWaveGrad_eq_zero (k : ℝ) (i α : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ j : Fin 2, ∑ β : Fin 2,
      legendreHadamardJumpTensor i j α β x * surfaceWaveGrad k j x β) = 0 := by
  fin_cases i <;> fin_cases α <;> dsimp <;> by_cases hx : 0 < x 0 <;>
    simp [Fin.sum_univ_two, legendreHadamardJumpTensor_def, skewSymm2_def, planarSign_def, hx]

private theorem abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have hconv : Convex ℝ (Iic (0 : ℝ)) := convex_Iic 0
  have hderiv : ∀ t ∈ Iic (0 : ℝ),
      HasDerivWithinAt Real.exp (Real.exp t) (Iic 0) t :=
    fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt
  have hbound : ∀ t ∈ Iic (0 : ℝ), ‖Real.exp t‖ ≤ 1 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact Real.exp_le_one_iff.mpr ht
  simpa [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hb ha

private theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have hbound : ∀ t ∈ (univ : Set ℝ), ‖Real.cos t‖ ≤ 1 :=
    fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt) hbound (mem_univ b) (mem_univ a)

private theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have hbound : ∀ t ∈ (univ : Set ℝ), ‖-Real.sin t‖ ≤ 1 :=
    fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one t
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt) hbound (mem_univ b) (mem_univ a)

private theorem lipschitzWith_surfaceWaveMode {k : ℝ} (hk : 0 ≤ k) (i : Fin 2) :
    LipschitzWith (Real.toNNReal (2 * k)) (surfaceWaveMode k i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hcoord : ∀ α : Fin 2, |x α - y α| ≤ ‖x - y‖ := fun α ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) α
  have hexp_lip : |Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)| ≤ k * ‖x - y‖ := by
    calc
      |Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)|
          ≤ |-k * |x 0| - (-k * |y 0|)| :=
        abs_exp_sub_exp_le_of_nonpos
          (by nlinarith [abs_nonneg (x 0)]) (by nlinarith [abs_nonneg (y 0)])
      _ = k * |(|x 0| - |y 0|)| := by
        have : -k * |x 0| - (-k * |y 0|) = -(k * (|x 0| - |y 0|)) := by ring
        rw [this, abs_neg, abs_mul, abs_of_nonneg hk]
      _ ≤ k * |x 0 - y 0| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)) hk
      _ ≤ k * ‖x - y‖ := mul_le_mul_of_nonneg_left (hcoord 0) hk
  have hexp_le : ∀ z : EuclideanSpace ℝ (Fin 2), |Real.exp (-k * |z 0|)| ≤ 1 := fun z ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (z 0)])
  fin_cases i <;> dsimp
  · simp only [surfaceWaveMode_zero]
    have hsin_lip : |Real.sin (k * x 1) - Real.sin (k * y 1)| ≤ k * ‖x - y‖ := by
      calc
        |Real.sin (k * x 1) - Real.sin (k * y 1)|
            ≤ |k * x 1 - k * y 1| := abs_sin_sub_sin_le _ _
        _ = k * |x 1 - y 1| := by
          have : k * x 1 - k * y 1 = k * (x 1 - y 1) := by ring
          rw [this, abs_mul, abs_of_nonneg hk]
        _ ≤ k * ‖x - y‖ := mul_le_mul_of_nonneg_left (hcoord 1) hk
    have hdecomp :
        -Real.exp (-k * |x 0|) * Real.sin (k * x 1) -
            (-Real.exp (-k * |y 0|) * Real.sin (k * y 1)) =
          -(Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)) * Real.sin (k * x 1) -
            Real.exp (-k * |y 0|) * (Real.sin (k * x 1) - Real.sin (k * y 1)) := by ring
    rw [hdecomp]
    calc
      |-(Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)) * Real.sin (k * x 1) -
          Real.exp (-k * |y 0|) * (Real.sin (k * x 1) - Real.sin (k * y 1))|
          ≤ |-(Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)) * Real.sin (k * x 1)| +
              |Real.exp (-k * |y 0|) * (Real.sin (k * x 1) - Real.sin (k * y 1))| :=
        abs_sub _ _
      _ = |Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)| * |Real.sin (k * x 1)| +
            |Real.exp (-k * |y 0|)| * |Real.sin (k * x 1) - Real.sin (k * y 1)| := by
        rw [abs_mul, abs_neg, abs_mul]
      _ ≤ (k * ‖x - y‖) * 1 + 1 * (k * ‖x - y‖) := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact hexp_le y
      _ = 2 * k * ‖x - y‖ := by ring
      _ = (Real.toNNReal (2 * k) : ℝ) * ‖x - y‖ := by
        rw [Real.coe_toNNReal _ (by positivity)]
  · simp only [surfaceWaveMode_one]
    have hcos_lip : |Real.cos (k * x 1) - Real.cos (k * y 1)| ≤ k * ‖x - y‖ := by
      calc
        |Real.cos (k * x 1) - Real.cos (k * y 1)|
            ≤ |k * x 1 - k * y 1| := abs_cos_sub_cos_le _ _
        _ = k * |x 1 - y 1| := by
          have : k * x 1 - k * y 1 = k * (x 1 - y 1) := by ring
          rw [this, abs_mul, abs_of_nonneg hk]
        _ ≤ k * ‖x - y‖ := mul_le_mul_of_nonneg_left (hcoord 1) hk
    have hdecomp :
        Real.exp (-k * |x 0|) * Real.cos (k * x 1) -
            Real.exp (-k * |y 0|) * Real.cos (k * y 1) =
          (Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)) * Real.cos (k * x 1) +
            Real.exp (-k * |y 0|) * (Real.cos (k * x 1) - Real.cos (k * y 1)) := by ring
    rw [hdecomp]
    calc
      |(Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)) * Real.cos (k * x 1) +
          Real.exp (-k * |y 0|) * (Real.cos (k * x 1) - Real.cos (k * y 1))|
          ≤ |(Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)) * Real.cos (k * x 1)| +
              |Real.exp (-k * |y 0|) * (Real.cos (k * x 1) - Real.cos (k * y 1))| :=
        abs_add_le _ _
      _ = |Real.exp (-k * |x 0|) - Real.exp (-k * |y 0|)| * |Real.cos (k * x 1)| +
            |Real.exp (-k * |y 0|)| * |Real.cos (k * x 1) - Real.cos (k * y 1)| := by
        rw [abs_mul, abs_mul]
      _ ≤ (k * ‖x - y‖) * 1 + 1 * (k * ‖x - y‖) := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact hexp_le y
      _ = 2 * k * ‖x - y‖ := by ring
      _ = (Real.toNNReal (2 * k) : ℝ) * ‖x - y‖ := by
        rw [Real.coe_toNNReal _ (by positivity)]

private theorem hasFDerivAt_surfaceWaveMode_of_ne_zero (k : ℝ) (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ≠ 0) :
    HasFDerivAt (surfaceWaveMode k i) (innerSL ℝ (surfaceWaveGrad k i x)) x := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hπ₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) π₀ x := π₀.hasFDerivAt
  have hπ₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) π₁ x := π₁.hasFDerivAt
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k * y 1))
      (Real.cos (k * x 1) • k • π₁) x :=
    (hπ₁.const_mul k).sin
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (k * y 1))
      ((-Real.sin (k * x 1)) • k • π₁) x :=
    (hπ₁.const_mul k).cos
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · have hnhds : {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} ∈ 𝓝 x :=
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds hlt
    have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (k * y 0))
        (Real.exp (k * x 0) • k • π₀) x :=
      (hπ₀.const_mul k).exp
    have hps : planarSign x = -1 := by simp [planarSign_def, not_lt_of_gt hlt]
    have habs : -k * |x 0| = k * x 0 := by rw [abs_of_neg hlt]; ring
    fin_cases i <;> dsimp
    · have hsm : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.exp (k * y 0) * Real.sin (k * y 1))
          ((-Real.exp (k * x 0)) • (Real.cos (k * x 1) • k • π₁) +
            Real.sin (k * x 1) • -(Real.exp (k * x 0) • k • π₀)) x :=
        hexp.neg.mul hsin
      have hev : surfaceWaveMode k 0 =ᶠ[𝓝 x]
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.exp (k * y 0) * Real.sin (k * y 1)) := by
        filter_upwards [hnhds] with y (hy : y 0 < 0)
        rw [surfaceWaveMode_zero, abs_of_neg hy]
        ring_nf
      refine (hsm.congr_of_eventuallyEq hev).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply,
        PiLp.inner_apply, Fin.sum_univ_two, surfaceWaveGrad_zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hps, habs,
        RCLike.inner_apply, conj_trivial]
      change -Real.exp (k * x 0) * (Real.cos (k * x 1) * (k * v 1)) +
          Real.sin (k * x 1) * -(Real.exp (k * x 0) * (k * v 0)) = _
      ring
    · have hsm : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (k * y 0) * Real.cos (k * y 1))
          (Real.exp (k * x 0) • ((-Real.sin (k * x 1)) • k • π₁) +
            Real.cos (k * x 1) • (Real.exp (k * x 0) • k • π₀)) x :=
        hexp.mul hcos
      have hev : surfaceWaveMode k 1 =ᶠ[𝓝 x]
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (k * y 0) * Real.cos (k * y 1)) := by
        filter_upwards [hnhds] with y (hy : y 0 < 0)
        rw [surfaceWaveMode_one, abs_of_neg hy]
        ring_nf
      refine (hsm.congr_of_eventuallyEq hev).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
        Fin.sum_univ_two, surfaceWaveGrad_one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hps, habs, RCLike.inner_apply,
        conj_trivial]
      change Real.exp (k * x 0) * (-Real.sin (k * x 1) * (k * v 1)) +
          Real.cos (k * x 1) * (Real.exp (k * x 0) * (k * v 0)) = _
      ring
  · have hnhds : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hgt
    have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-k * y 0))
        (Real.exp (-k * x 0) • (-k) • π₀) x :=
      (hπ₀.const_mul (-k)).exp
    have hps : planarSign x = 1 := by simp [planarSign_def, hgt]
    have habs : -k * |x 0| = -k * x 0 := by rw [abs_of_pos hgt]
    fin_cases i <;> dsimp
    · have hsm : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.exp (-k * y 0) * Real.sin (k * y 1))
          ((-Real.exp (-k * x 0)) • (Real.cos (k * x 1) • k • π₁) +
            Real.sin (k * x 1) • -(Real.exp (-k * x 0) • (-k) • π₀)) x :=
        hexp.neg.mul hsin
      have hev : surfaceWaveMode k 0 =ᶠ[𝓝 x]
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.exp (-k * y 0) * Real.sin (k * y 1)) := by
        filter_upwards [hnhds] with y (hy : 0 < y 0)
        simp [abs_of_pos hy]
      refine (hsm.congr_of_eventuallyEq hev).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply,
        PiLp.inner_apply, Fin.sum_univ_two, surfaceWaveGrad_zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hps, habs,
        RCLike.inner_apply, conj_trivial]
      change -Real.exp (-k * x 0) * (Real.cos (k * x 1) * (k * v 1)) +
          Real.sin (k * x 1) * -(Real.exp (-k * x 0) * (-k * v 0)) = _
      ring
    · have hsm : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-k * y 0) * Real.cos (k * y 1))
          (Real.exp (-k * x 0) • ((-Real.sin (k * x 1)) • k • π₁) +
            Real.cos (k * x 1) • (Real.exp (-k * x 0) • (-k) • π₀)) x :=
        hexp.mul hcos
      have hev : surfaceWaveMode k 1 =ᶠ[𝓝 x]
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-k * y 0) * Real.cos (k * y 1)) := by
        filter_upwards [hnhds] with y (hy : 0 < y 0)
        simp [abs_of_pos hy]
      refine (hsm.congr_of_eventuallyEq hev).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
        Fin.sum_univ_two, surfaceWaveGrad_one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hps, habs, RCLike.inner_apply,
        conj_trivial]
      change Real.exp (-k * x 0) * (-Real.sin (k * x 1) * (k * v 1)) +
          Real.cos (k * x 1) * (Real.exp (-k * x 0) * (-k * v 0)) = _
      ring

private theorem ae_coord_zero_ne_zero :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x 0 ≠ 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ K := by
      rw [htop]
      exact Submodule.mem_top
    have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := hmem
    simp at h0
  have hvol : volume (K : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    Measure.addHaar_submodule volume K hK_ne_top
  rw [ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ¬ x 0 ≠ 0} = (K : Set _) := by
    ext x
    simp [K]
  rw [hset]
  exact hvol

/-- For every frequency `0 < k`, `surfaceWaveMode k` lifts to a `W^{1,2}(ball 0 1)` solution of
the homogeneous divergence-form system `∂_α(legendreHadamardJumpTensor ∂_β u^j) = 0` whose flux
vanishes identically a.e., whose `L²(ball 0 1)` norm is uniformly bounded by `2 √(|ball 0 1|)`,
and whose weak gradient agrees a.e. with `surfaceWaveGrad k`. -/
theorem exists_surfaceWaveMode_w1p_zero_flux {k : ℝ} (hk : 0 < k) :
    ∃ u : Fin 2 → TauCeti.W1p volume ⟨ball 0 1, isOpen_ball⟩ 2,
      (∀ i,
        TauCeti.W1p.value (u i) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
          surfaceWaveMode k i) ∧
      (∀ i,
        TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
          surfaceWaveGrad k i) ∧
      IsWeakDivergenceSystemSolution ⟨ball 0 1, isOpen_ball⟩ legendreHadamardJumpTensor 0 0 u ∧
      (∑ i : Fin 2, ‖TauCeti.W1p.value (u i)‖) ≤
        2 * Real.sqrt ((volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal) := by
  let U_ball : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  have hfin : IsFiniteMeasure (volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  have hmeas_sign : Measurable planarSign := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
    exact Measurable.ite hset measurable_const measurable_const
  have hmeas_grad : ∀ i : Fin 2, Measurable (surfaceWaveGrad k i) := by
    intro i
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      PiLp.continuous_apply 2 _ 1
    have hm_exp : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-k * |x 0|)) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp hc0))).measurable
    have hm_sin : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k * x 1)) :=
      (Real.continuous_sin.comp (continuous_const.mul hc1)).measurable
    have hm_cos : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (k * x 1)) :=
      (Real.continuous_cos.comp (continuous_const.mul hc1)).measurable
    have hm_toLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      fun _ ht ↦ WithLp.measurable_toLp 2 _ ht
    fin_cases i <;> dsimp [surfaceWaveGrad]
    · refine hm_toLp.comp (measurable_pi_iff.mpr fun α ↦ ?_)
      fin_cases α <;> dsimp
      · exact ((measurable_const.mul hmeas_sign).mul hm_exp).mul hm_sin
      · exact (measurable_const.mul hm_exp).mul hm_cos
    · refine hm_toLp.comp (measurable_pi_iff.mpr fun α ↦ ?_)
      fin_cases α <;> dsimp
      · exact ((measurable_const.mul hmeas_sign).mul hm_exp).mul hm_cos
      · exact (measurable_const.mul hm_exp).mul hm_sin
  have hex : ∀ i : Fin 2, ∃ v : TauCeti.W1p volume U_ball 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2)))]
        surfaceWaveMode k i ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2)))]
        surfaceWaveGrad k i := by
    intro i
    have hlip_glob := lipschitzWith_surfaceWaveMode hk.le i
    have hloc : LocallyLipschitzOn (U_ball : Set (EuclideanSpace ℝ (Fin 2)))
        (surfaceWaveMode k i) :=
      fun _ _ ↦ ⟨Real.toNNReal (2 * k), univ, Filter.univ_mem, hlip_glob.lipschitzOnWith⟩
    have hwfd : TauCeti.HasWeakFDerivOn volume U_ball (surfaceWaveMode k i)
        (fun x ↦ innerSL ℝ (surfaceWaveGrad k i x)) :=
      hloc.hasWeakFDerivOn (ae_coord_zero_ne_zero.mono fun x hx _ ↦
        hasFDerivAt_surfaceWaveMode_of_ne_zero k i hx)
    have hmem_u : MemLp (surfaceWaveMode k i) 2
        (volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2)))) := by
      refine MemLp.of_bound hlip_glob.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have hexp_le : |Real.exp (-k * |x 0|)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x 0)])
      fin_cases i <;> dsimp
      · rw [surfaceWaveMode_zero, abs_mul, abs_neg]
        nlinarith [abs_nonneg (Real.sin (k * x 1)), Real.abs_sin_le_one (k * x 1)]
      · rw [surfaceWaveMode_one, abs_mul]
        nlinarith [abs_nonneg (Real.cos (k * x 1)), Real.abs_cos_le_one (k * x 1)]
    have hmem_D : MemLp (fun x ↦ innerSL ℝ (surfaceWaveGrad k i x)) 2
        (volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have haesm : AEStronglyMeasurable (fun x ↦ innerSL ℝ (surfaceWaveGrad k i x))
          (volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2)))) :=
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous.measurable.comp
          (hmeas_grad i)).aestronglyMeasurable
      refine MemLp.of_bound haesm k (ae_of_all _ fun x ↦ ?_)
      change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (surfaceWaveGrad k i x)‖ ≤ k
      rw [LinearIsometryEquiv.norm_map, norm_surfaceWaveGrad hk.le]
      have hexp_le : Real.exp (-k * |x 0|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x 0)])
      nlinarith
    obtain ⟨v, hv, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hmem_u hmem_D hwfd
    refine ⟨v, hv, ?_⟩
    filter_upwards [hg] with x hx
    rw [hx]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply _
  choose u hu_val hu_grad using hex
  refine ⟨u, hu_val, hu_grad, ?_, ?_⟩
  · rw [isWeakDivergenceSystemSolution_def]
    intro i φ
    have hall := eventually_all.mpr hu_grad
    have hlhs_ae :
        (fun x ↦ ∑ α : Fin 2,
          (∑ j : Fin 2, ∑ β : Fin 2,
            legendreHadamardJumpTensor i j α β x * TauCeti.W1p.gradient (u j) x β) *
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single α 1)) =ᵐ[
          volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      filter_upwards [hall] with x hx
      have hflux : ∀ α : Fin 2,
          (∑ j : Fin 2, ∑ β : Fin 2,
            legendreHadamardJumpTensor i j α β x * TauCeti.W1p.gradient (u j) x β) = 0 := by
        intro α
        have hcongr :
            (∑ j : Fin 2, ∑ β : Fin 2,
              legendreHadamardJumpTensor i j α β x * TauCeti.W1p.gradient (u j) x β) =
            (∑ j : Fin 2, ∑ β : Fin 2,
              legendreHadamardJumpTensor i j α β x * surfaceWaveGrad k j x β) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [hx j]
        rw [hcongr, flux_surfaceWaveGrad_eq_zero]
      exact Finset.sum_eq_zero fun α _ ↦ by rw [hflux α, zero_mul]
    refine ⟨(integrable_zero _ _ _).congr hlhs_ae.symm, by simp, ?_⟩
    rw [integral_congr_ae hlhs_ae]
    simp
  · let volB := (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
    have hvol_nonneg : 0 ≤ volB := ENNReal.toReal_nonneg
    have hbound_each : ∀ i : Fin 2, ‖TauCeti.W1p.value (u i)‖ ≤ Real.sqrt volB := by
      intro i
      have hsq := TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u i)
      have hae_le :
          ∀ᵐ x ∂volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2))),
            (TauCeti.W1p.value (u i) x) ^ 2 ≤ 1 := by
        filter_upwards [hu_val i] with x hx
        rw [hx]
        have hexp_le : |Real.exp (-k * |x 0|)| ≤ 1 := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (x 0)])
        have habs_le : |surfaceWaveMode k i x| ≤ 1 := by
          fin_cases i <;> dsimp
          · rw [surfaceWaveMode_zero, abs_mul, abs_neg]
            nlinarith [abs_nonneg (Real.sin (k * x 1)), Real.abs_sin_le_one (k * x 1)]
          · rw [surfaceWaveMode_one, abs_mul]
            nlinarith [abs_nonneg (Real.cos (k * x 1)), Real.abs_cos_le_one (k * x 1)]
        nlinarith [sq_abs (surfaceWaveMode k i x), abs_nonneg (surfaceWaveMode k i x)]
      have hint_u : Integrable (fun x ↦ (TauCeti.W1p.value (u i) x) ^ 2)
          (volume.restrict (U_ball : Set (EuclideanSpace ℝ (Fin 2)))) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (TauCeti.W1p.value (u i))).norm.integrable_sq
      have hint_le : ∫ x in (U_ball : Set (EuclideanSpace ℝ (Fin 2))),
          (TauCeti.W1p.value (u i) x) ^ 2 ≤ volB := by
        calc
          ∫ x in (U_ball : Set (EuclideanSpace ℝ (Fin 2))), (TauCeti.W1p.value (u i) x) ^ 2
              ≤ ∫ _x in (U_ball : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) :=
            integral_mono_ae hint_u (integrable_const 1) hae_le
          _ = volB := by
            change ∫ _x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 : ℝ) = volB
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hsq_le : ‖TauCeti.W1p.value (u i)‖ ^ 2 ≤ (Real.sqrt volB) ^ 2 := by
        rw [← hsq, Real.sq_sqrt hvol_nonneg]
        exact hint_le
      exact le_of_sq_le_sq hsq_le (Real.sqrt_nonneg volB)
    rw [Fin.sum_univ_two]
    linarith [hbound_each 0, hbound_each 1]

/-- **Sharpness Theorem 1 (Standard Lean Axioms)**: On `U = ball 0 1 ⊆ ℝ²` with `ε = 1 / 2` and
the flat hyperplane split `hyperplaneSplitPiece (ball 0 1) 0`, no constant `c > 0` can bound
`‖∇u‖_{L^∞(U_{1/2})} ≤ c ∑_i ‖u^i‖_{L²(U)}` for weak solutions of the rank-one Legendre–Hadamard
system `legendreHadamardJumpTensor`. -/
theorem not_uniform_grad_bound_of_rankOneLegendreHadamard :
    ¬ ∃ c > 0,
      ∀ u : Fin 2 → TauCeti.W1p volume ⟨ball 0 1, isOpen_ball⟩ 2,
        IsWeakDivergenceSystemSolution ⟨ball 0 1, isOpen_ball⟩ legendreHadamardJumpTensor 0 0 u →
        ∀ i : Fin 2,
          ∀ᵐ x ∂volume.restrict
              (interiorSubdomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2)),
            ‖TauCeti.W1p.gradient (u i) x‖ ≤ c * ∑ j : Fin 2, ‖TauCeti.W1p.value (u j)‖ := by
  rintro ⟨c, hc, hbound⟩
  let V₀ : ℝ := 2 * Real.sqrt ((volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal)
  have hV₀_nonneg : 0 ≤ V₀ := by positivity
  let k : ℝ := max 2 ((c * V₀ + 1) * Real.exp 1)
  have hk_ge_two : (2 : ℝ) ≤ k := le_max_left _ _
  have hk_pos : 0 < k := by linarith
  obtain ⟨u, _, hu_grad, hsol, hu_l2⟩ := exists_surfaceWaveMode_w1p_zero_flux hk_pos
  have hae_est := hbound u hsol 0
  let p_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / (4 * k), 0]
  let r_k : ℝ := 1 / (8 * k)
  have hr_k_pos : 0 < r_k := by positivity
  have hnorm_pk : ‖p_k‖ = 1 / (4 * k) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    simp [p_k, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hsub_int : ball p_k r_k ⊆
      interiorSubdomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hx_norm : ‖x‖ < 1 / 4 := by
      have h1 : ‖x‖ ≤ ‖p_k‖ + ‖x - p_k‖ := norm_le_insert' x p_k
      have h38 : 1 / (4 * k) + 1 / (8 * k) = 3 / (8 * k) := by ring
      have hle : 3 / (8 * k) ≤ 3 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [hnorm_pk]
    rw [mem_interiorSubdomain]
    refine ⟨?_, 3 / 4, by norm_num, fun z hz ↦ ?_⟩
    · rw [mem_ball, dist_zero_right]
      linarith
    · rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball, dist_zero_right]
      have hz_le : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := norm_le_insert' z x
      linarith
  have hsub_U : ball p_k r_k ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hsub_int.trans (interiorSubdomain_subset _ _)
  have hae1 : ∀ᵐ x ∂volume.restrict (ball p_k r_k),
      TauCeti.W1p.gradient (u 0) x = surfaceWaveGrad k 0 x :=
    ae_restrict_of_ae_restrict_of_subset hsub_U (hu_grad 0)
  have hae2 : ∀ᵐ x ∂volume.restrict (ball p_k r_k),
      ‖TauCeti.W1p.gradient (u 0) x‖ ≤ c * ∑ j : Fin 2, ‖TauCeti.W1p.value (u j)‖ :=
    ae_restrict_of_ae_restrict_of_subset hsub_int hae_est
  have hpos_ball : volume (ball p_k r_k) ≠ 0 := (Metric.measure_ball_pos volume p_k hr_k_pos).ne'
  have hneZero : NeZero (volume.restrict (ball p_k r_k)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hpos_ball⟩
  obtain ⟨x, hx_mem, hx_eq, hx_le⟩ :=
    ((ae_restrict_mem measurableSet_ball).and (hae1.and hae2)).exists
  have hx0_coord : |x 0 - 1 / (4 * k)| < 1 / (8 * k) := by
    have h1 : |x 0 - p_k 0| ≤ ‖x - p_k‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p_k) 0
    have h2 : ‖x - p_k‖ < r_k := by rwa [mem_ball, dist_eq_norm] at hx_mem
    simpa [p_k, r_k] using h1.trans_lt h2
  have hx0_pos : 0 < x 0 := by
    have h := (abs_lt.mp hx0_coord).1
    have hpos : 0 < 1 / (4 * k) - 1 / (8 * k) := by
      have : 1 / (4 * k) - 1 / (8 * k) = 1 / (8 * k) := by ring
      rw [this]
      positivity
    linarith
  have hx0_lt : x 0 < 1 / k := by
    have h := (abs_lt.mp hx0_coord).2
    have hsum : 1 / (4 * k) + 1 / (8 * k) = 3 / (8 * k) := by ring
    have hlt : 3 / (8 * k) < 1 / k := by
      rw [div_lt_div_iff₀ (by positivity) hk_pos]
      linarith
    linarith
  have hexp_gt : Real.exp (-1) ≤ Real.exp (-k * |x 0|) := by
    apply Real.exp_le_exp.mpr
    rw [abs_of_pos hx0_pos]
    have hkx : k * x 0 < 1 := (lt_div_iff₀' hk_pos).mp hx0_lt
    linarith
  have hgrad_lb : k * Real.exp (-1) ≤ ‖TauCeti.W1p.gradient (u 0) x‖ := by
    rw [hx_eq, norm_surfaceWaveGrad hk_pos.le]
    exact mul_le_mul_of_nonneg_left hexp_gt hk_pos.le
  have hgrad_ub : ‖TauCeti.W1p.gradient (u 0) x‖ ≤ c * V₀ :=
    hx_le.trans (mul_le_mul_of_nonneg_left hu_l2 hc.le)
  have hk_lb : (c * V₀ + 1) * Real.exp 1 ≤ k := le_max_right _ _
  have hprod : c * V₀ + 1 ≤ k * Real.exp (-1) := by
    calc
      c * V₀ + 1 = ((c * V₀ + 1) * Real.exp 1) * Real.exp (-1) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ k * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right hk_lb (Real.exp_pos (-1)).le
  linarith

/-- **Sharpness Theorem 2 (Standard Lean Axioms)**: Replacing `IsStronglyLegendreElliptic` by
`IsRankOneLegendreHadamard` in `liNirenberg_piecewise_c1Holder` makes the theorem false for
`n = 2, N = 2, K = 1` across every valid parameter tuple `(γ, R₀, M, μ, γ')`. -/
theorem not_liNirenberg_of_rankOneLegendreHadamard
    {γ R₀ M μ γ' : ℝ} (hγ : γ ∈ Ioc 0 1) (hR₀ : 0 < R₀) (hM : 0 ≤ M) :
    ¬ ∃ c > 0,
      ∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
        (W : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
        (A : Fin 2 → Fin 2 → Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (u : Fin 2 → TauCeti.W1p volume U 2)
        (h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
        (g : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
        IsLocallyStratifiedC1Gamma γ R₀ M (U : Set (EuclideanSpace ℝ (Fin 2))) W →
        IsRankOneLegendreHadamard (U : Set (EuclideanSpace ℝ (Fin 2))) 1 1 A →
        (∀ i j α β,
          AEStronglyMeasurable (A i j α β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) →
        (∀ i j α β k,
          IsHolderBoundedOn μ (A i j α β) (interior (W k)) ∧
            cHolderNormOn γ' (A i j α β) (interior (W k)) ≤ 1) →
        (∀ i, MemLp (h i) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) →
        (∀ i β,
          AEStronglyMeasurable (g i β)
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) →
        (∀ i β k, IsHolderBoundedOn μ (g i β) (interior (W k))) →
        IsWeakDivergenceSystemSolution U A h g u →
        ∃ u_rep : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ i,
            u_rep i =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))]
              TauCeti.W1p.value (u i)) ∧
          (∀ i k,
            IsC1HolderOn γ' (u_rep i)
              (interior (W k) ∩
                interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) (1 / 2))) ∧
          (∑ k, ∑ i,
              c1HolderNormOn γ' (u_rep i)
                (interior (W k) ∩
                  interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) (1 / 2)) ≤
            c * liNirenbergSourceNorm γ' U W u h g) ∧
          (∀ i,
            ∀ᵐ x ∂volume.restrict
                (interiorSubdomain (U : Set (EuclideanSpace ℝ (Fin 2))) (1 / 2)),
              ‖TauCeti.W1p.gradient (u i) x‖ ≤
                c * liNirenbergSourceNorm γ' U W u h g) := by
  rintro ⟨c, hc, hfalse⟩
  apply not_uniform_grad_bound_of_rankOneLegendreHadamard
  refine ⟨c, hc, fun u hsol i ↦ ?_⟩
  let U_ball : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  let W_split := hyperplaneSplitPiece (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0
  have hstrat : IsLocallyStratifiedC1Gamma γ R₀ M
      (U_ball : Set (EuclideanSpace ℝ (Fin 2))) W_split :=
    isLocallyStratifiedC1Gamma_hyperplaneSplitPiece (by decide) hγ hR₀ hM isOpen_ball 0
  have hro : IsRankOneLegendreHadamard (U_ball : Set (EuclideanSpace ℝ (Fin 2))) 1 1
      legendreHadamardJumpTensor :=
    isRankOneLegendreHadamard_legendreHadamardJumpTensor _
  have hA_props := fun i' j' α' β' k' ↦
    isHolderBoundedOn_legendreHadamardJumpTensor_hyperplaneSplit
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) μ γ' i' j' α' β' k'
  obtain ⟨_, _, _, _, hgrad_est⟩ := hfalse U_ball W_split legendreHadamardJumpTensor u 0 0
    hstrat hro
    (fun i' j' α' β' ↦ (hA_props i' j' α' β' 0).1.aestronglyMeasurable)
    (fun i' j' α' β' k' ↦ ⟨(hA_props i' j' α' β' k').2.1, (hA_props i' j' α' β' k').2.2⟩)
    (fun _ ↦ MemLp.zero)
    (fun _ _ ↦ aestronglyMeasurable_zero)
    (fun _ _ _ ↦ isHolderBoundedOn_const μ 0 _)
    hsol
  have hsrc : liNirenbergSourceNorm γ' U_ball W_split u 0 0 =
      ∑ j : Fin 2, ‖TauCeti.W1p.value (u j)‖ := by
    simp [liNirenbergSourceNorm_def]
  have hmeas :
      volume.restrict (interiorSubdomain (U_ball : Set (EuclideanSpace ℝ (Fin 2))) (1 / 2)) =
        volume.restrict (interiorSubdomain (ball 0 1) (1 / 2)) := by
    rw [TopologicalSpace.Opens.coe_mk]
  have hi := hgrad_est i
  rw [hsrc, hmeas] at hi
  exact hi

end Counterexample

end PaperLib.EllipticPDE

end
