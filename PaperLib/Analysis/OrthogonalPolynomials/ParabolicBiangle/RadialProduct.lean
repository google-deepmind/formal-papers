module

public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.ProductTranslate
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.SphericalAverage

import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.RadialMoments
import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.RotationAverage

/-!
# Koornwinder–Schwartz Radial–Polar Product Formula on the Parabolic Biangle

This module establishes the two-dimensional Koornwinder–Schwartz radial–polar product identity for
the Koornwinder orthogonal polynomial basis on the parabolic biangle for all real parameters
$0 \le b \le a$, all degrees $k, m \in \mathbb{N}$, and all $x_2, y_2 \in [0, 1]$, formalized
under standard Lean axioms.

## Main results

* `PaperLib.ParabolicBiangle.integral_parabolicRadial_polar1_basis`: the radial–polar product
  formula integrating $P_m^{(b + k, a)}(1 - 2 z_2) H_k^{(b)}(u, v)$ against
  `parabolicPolarMeasure1 b` and `parabolicRadialMeasure a b`.

## References

* T. H. Koornwinder and A. L. Schwartz, *Product formulas and associated hypergroups for orthogonal
  polynomials on the simplex and on a parabolic biangle*, Constructive Approximation 13 (1997),
  537–567.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ParabolicBiangle
open scoped Topology ENNReal Polynomial RealInnerProductSpace

namespace PaperLib.ParabolicBiangle

/-- **Koornwinder–Schwartz product formula on the parabolic biangle** (radial + 1D polar
coordinates): for `0 ≤ b ≤ a`, integers `k, m : ℕ`, and `x₂, y₂ ∈ [0, 1]`,
integrating the 2D Jacobi–Gegenbauer parabolic basis function against the radial-polar product
measure `parabolicRadialMeasure a b ⊗ parabolicPolarMeasure1 b` factorizes into the product of
the two 1D basis values at `x₂` and `y₂` normalized by
`P_k^{(b - 1 / 2, b - 1 / 2)}(1) / P_m^{(b + k, a)}(-1)`. -/
theorem integral_parabolicRadial_polar1_basis
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (k m : ℕ)
    {x₂ y₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u, ∫ φ,
        (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval
          (1 - 2 * (x₂ * y₂ + u ^ 2 * (1 - x₂) * (1 - y₂) +
            2 * u * Real.sqrt (x₂ * y₂) * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)) *
        parabolicHarmonicPoly b k
          (Real.sqrt (x₂ * y₂) + u * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)
          (u * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.sin φ)
      ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b) =
      (x₂ * y₂) ^ ((k : ℝ) / 2) *
        (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * x₂) *
        (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * y₂) *
        ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 /
          (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (-1)) := by
  let LHS : ℝ × ℝ → ℝ := fun p ↦
    ∫ u, ∫ φ,
        (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval
          (1 - 2 * (p.1 * p.2 + u ^ 2 * (1 - p.1) * (1 - p.2) +
            2 * u * Real.sqrt (p.1 * p.2) * Real.sqrt ((1 - p.1) * (1 - p.2)) * Real.cos φ)) *
        parabolicHarmonicPoly b k
          (Real.sqrt (p.1 * p.2) + u * Real.sqrt ((1 - p.1) * (1 - p.2)) * Real.cos φ)
          (u * Real.sqrt ((1 - p.1) * (1 - p.2)) * Real.sin φ)
      ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b)
  let RHS : ℝ × ℝ → ℝ := fun p ↦
    (p.1 * p.2) ^ ((k : ℝ) / 2) *
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * p.1) *
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * p.2) *
      ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 /
        (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (-1))
  change LHS (x₂, y₂) = RHS (x₂, y₂)
  have hEq_Ioo : Set.EqOn LHS RHS (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := fun p hp ↦
    reduction_to_half_int k m (fun p' r' hp' hpr' _ _ hx hy ↦
      integral_parabolicRadial_polar1_basis_half_int hp' hpr' k m hx hy) hb hba hp.1 hp.2
  have hLHS_cont : ContinuousOn LHS (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have := isProbabilityMeasure_parabolicPolarMeasure1 (by linarith : -1 / 2 < b)
    have := isProbabilityMeasure_parabolicRadialMeasure (by linarith : -1 < b) hba
    let K : Set ((ℝ × ℝ) × ℝ × ℝ) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Real.pi)
    let F : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p u φ ↦
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval
        (1 - 2 * (p.1 * p.2 + u ^ 2 * (1 - p.1) * (1 - p.2) +
          2 * u * Real.sqrt (p.1 * p.2) * Real.sqrt ((1 - p.1) * (1 - p.2)) * Real.cos φ)) *
      parabolicHarmonicPoly b k
        (Real.sqrt (p.1 * p.2) + u * Real.sqrt ((1 - p.1) * (1 - p.2)) * Real.cos φ)
        (u * Real.sqrt ((1 - p.1) * (1 - p.2)) * Real.sin φ)
    have hF_cont : Continuous (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) := by
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ × ℝ ↦
          1 - 2 * (q.1.1 * q.1.2 + q.2.1 ^ 2 * (1 - q.1.1) * (1 - q.1.2) +
            2 * q.2.1 * Real.sqrt (q.1.1 * q.1.2) *
              Real.sqrt ((1 - q.1.1) * (1 - q.1.2)) * Real.cos q.2.2)) := by fun_prop
      have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ × ℝ ↦
          (Real.sqrt (q.1.1 * q.1.2) +
            q.2.1 * Real.sqrt ((1 - q.1.1) * (1 - q.1.2)) * Real.cos q.2.2,
           q.2.1 * Real.sqrt ((1 - q.1.1) * (1 - q.1.2)) * Real.sin q.2.2)) := by fun_prop
      exact ((Polynomial.continuous _).comp h1).mul ((continuous_parabolicHarmonicPoly b k).comp h2)
    obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hF_cont.continuousOn
    have hφ_ae : ∀ᵐ φ ∂(parabolicPolarMeasure1 b), φ ∈ Set.Icc (0 : ℝ) Real.pi := by
      rw [parabolicPolarMeasure1_def]
      exact withDensity_absolutelyContinuous _ _
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    have hF_bound (p : ℝ × ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) (hφ : φ ∈ Set.Icc (0 : ℝ) Real.pi) :
        ‖F p u φ‖ ≤ M := hM ((p, (u, φ))) ⟨hp, ⟨hu, hφ⟩⟩
    have hinner_cont (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        ContinuousOn (fun p ↦ ∫ φ, F p u φ ∂(parabolicPolarMeasure1 b))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      continuousOn_of_dominated (bound := fun _ ↦ M)
        (fun p _ ↦ (hF_cont.comp (Continuous.prodMk continuous_const
          (Continuous.prodMk continuous_const continuous_id))).aestronglyMeasurable)
        (fun p hp ↦ hφ_ae.mono fun φ hφ ↦ hF_bound p hp u hu φ hφ) (integrable_const M)
        (ae_of_all _ fun φ ↦ (hF_cont.comp (Continuous.prodMk continuous_id
          (Continuous.prodMk continuous_const continuous_const))).continuousOn)
    refine continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M)
      ((ae_parabolicRadialMeasure_mem_Icc a b).mono fun u hu ↦ hinner_cont u hu)
    · intro p hp
      have hcu : ContinuousOn (fun u ↦ ∫ φ, F p u φ ∂(parabolicPolarMeasure1 b)) (Set.Icc 0 1) :=
        continuousOn_of_dominated (bound := fun _ ↦ M)
          (fun u _ ↦ (hF_cont.comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_const continuous_id))).aestronglyMeasurable)
          (fun u hu ↦ hφ_ae.mono fun φ hφ ↦ hF_bound p hp u hu φ hφ) (integrable_const M)
          (ae_of_all _ fun φ ↦ (hF_cont.comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_id continuous_const))).continuousOn)
      rw [← Measure.restrict_eq_self_of_ae_mem (ae_parabolicRadialMeasure_mem_Icc a b)]
      exact hcu.aestronglyMeasurable measurableSet_Icc
    · intro p hp
      refine (ae_parabolicRadialMeasure_mem_Icc a b).mono fun u hu ↦ ?_
      calc ‖∫ φ, F p u φ ∂(parabolicPolarMeasure1 b)‖
          ≤ ∫ φ, ‖F p u φ‖ ∂(parabolicPolarMeasure1 b) := norm_integral_le_integral_norm _
        _ ≤ ∫ _φ, M ∂(parabolicPolarMeasure1 b) :=
            integral_mono_ae
              (Integrable.of_bound (hF_cont.comp (Continuous.prodMk continuous_const
                (Continuous.prodMk continuous_const continuous_id))).norm.aestronglyMeasurable M
                (hφ_ae.mono fun φ hφ ↦ by simpa using hF_bound p hp u hu φ hφ))
              (integrable_const M) (hφ_ae.mono fun φ hφ ↦ hF_bound p hp u hu φ hφ)
        _ = M := by simp
  have hRHS_cont : ContinuousOn RHS (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (((ContinuousOn.rpow_const (continuous_fst.mul continuous_snd).continuousOn
      fun _ _ ↦ Or.inr (by positivity)).mul
      ((Polynomial.continuous _).comp (continuous_const.sub
        (continuous_const.mul continuous_fst))).continuousOn).mul
      ((Polynomial.continuous _).comp (continuous_const.sub
        (continuous_const.mul continuous_snd))).continuousOn).mul continuousOn_const
  set S := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hEq_sub : Set.EqOn (S.domRestrict LHS) (S.domRestrict RHS)
      {q : S | q.val ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1} := fun q hq ↦ hEq_Ioo hq
  have hmem_clos : (⟨(x₂, y₂), ⟨hx₂, hy₂⟩⟩ : S) ∈
      closure {q : S | q.val ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1} := by
    rw [Metric.mem_closure_iff]; intro ε hε
    set δ := min (ε / 4) (1 / 4)
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hclamp (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
        min (max z δ) (1 - δ) ∈ Set.Ioo (0 : ℝ) 1 ∧ |z - min (max z δ) (1 - δ)| ≤ δ := by
      have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
      refine ⟨⟨lt_min (lt_of_lt_of_le hδ0 (le_max_right _ _)) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, ?_⟩
      rw [abs_le]
      rcases le_total z δ with h1 | h1
      · rw [max_eq_right h1, min_eq_left (by linarith)]; constructor <;> linarith [hz.1, hz.2]
      · rw [max_eq_left h1]
        rcases le_total z (1 - δ) with h2 | h2
        · rw [min_eq_left h2]; constructor <;> linarith
        · rw [min_eq_right h2]; constructor <;> linarith [hz.1, hz.2]
    obtain ⟨hx', hd1⟩ := hclamp x₂ hx₂
    obtain ⟨hy', hd2⟩ := hclamp y₂ hy₂
    refine ⟨⟨(_, _), ⟨⟨hx'.1.le, hx'.2.le⟩, ⟨hy'.1.le, hy'.2.le⟩⟩⟩, ⟨hx', hy'⟩, ?_⟩
    change dist (x₂, y₂) _ < ε
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact lt_of_le_of_lt (max_le hd1 hd2) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  exact (hEq_sub.closure (continuousOn_iff_continuous_domRestrict.mp hLHS_cont)
    (continuousOn_iff_continuous_domRestrict.mp hRHS_cont)) hmem_clos

end PaperLib.ParabolicBiangle
