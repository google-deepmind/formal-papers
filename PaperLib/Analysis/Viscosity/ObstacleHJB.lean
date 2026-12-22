/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Signed Distance Functions and Obstacle Hamilton–Jacobi Viscosity Solutions

Foundational definitions and structural API for signed distance penalty functions and first-order
obstacle Hamilton–Jacobi equations:

1. **Signed distance function**: `HamiltonJacobi.signedDist` relative to an ambient set `Ω`,
   nonpositivity characterization on closed sets (`HamiltonJacobi.signedDist_nonpos_iff`),
   strict negativity on the interior (`HamiltonJacobi.signedDist_neg_of_mem_interior`), invariance
   under ambient enlargement (`HamiltonJacobi.signedDist_eq_univ_of_subset_interior`), subset
   monotonicity (`HamiltonJacobi.signedDist_le_signedDist_of_subset`), pointwise triangle bound
   (`HamiltonJacobi.abs_signedDist_le_add_dist`), and $1$-Lipschitz regularity on convex domains
   (`HamiltonJacobi.lipschitzOnWith_signedDist`, `HamiltonJacobi.lipschitzWith_signedDist_univ`).
2. **Evolutionary first-order obstacle Hamilton–Jacobi viscosity solutions**: subsolutions,
   supersolutions, and solutions (`HamiltonJacobi.IsEvolutiveObstacleHJSubsolutionOn`,
   `HamiltonJacobi.IsEvolutiveObstacleHJSupersolutionOn`,
   `HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn`) for
   $\min(-\partial_t u(t, x) + H(x, \nabla_x u(t, x)),\, u(t, x) - g(x)) = 0$ on $I \times U$,
   with `_def`, `@[simp, grind =]` `_iff`, congruence, and open-subdomain monotonicity.
3. **Stationary discounted first-order obstacle Hamilton–Jacobi viscosity solutions**:
   subsolutions, supersolutions, and solutions
   (`HamiltonJacobi.IsStationaryObstacleHJSubsolutionOn`,
   `HamiltonJacobi.IsStationaryObstacleHJSupersolutionOn`,
   `HamiltonJacobi.IsStationaryObstacleHJSolutionOn`) for
   $\min(\lambda u(x) + H(x, \nabla u(x)),\, u(x) - g(x)) = 0$ on $U$, with `_def`,
   `@[simp, grind =]` `_iff`, congruence, and open-subdomain monotonicity.

Comparison principles and uniqueness theorems for both equations live in
`PaperLib/Analysis/Viscosity/ObstacleComparison.lean`.

## Main declarations

* `HamiltonJacobi.signedDist`, `HamiltonJacobi.signedDist_def`,
  `HamiltonJacobi.signedDist_nonpos_iff`, `HamiltonJacobi.signedDist_neg_of_mem_interior`,
  `HamiltonJacobi.signedDist_eq_univ_of_subset_interior`,
  `HamiltonJacobi.signedDist_le_signedDist_of_subset`,
  `HamiltonJacobi.abs_signedDist_le_add_dist`, `HamiltonJacobi.lipschitzOnWith_signedDist`,
  `HamiltonJacobi.lipschitzWith_signedDist_univ`.
* `HamiltonJacobi.IsEvolutiveObstacleHJSubsolutionOn`,
  `HamiltonJacobi.IsEvolutiveObstacleHJSupersolutionOn`,
  `HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn`.
* `HamiltonJacobi.IsStationaryObstacleHJSubsolutionOn`,
  `HamiltonJacobi.IsStationaryObstacleHJSupersolutionOn`,
  `HamiltonJacobi.IsStationaryObstacleHJSolutionOn`.

## Formalization notes

None.

## References

* Achraf Bouhmady, Mustapha Serhani, Nadia Raissi, *Dynamic Decision Modeling for Viable Short
  and Long Term Production Policies: An HJB Approach*, arXiv:2509.12205 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

namespace HamiltonJacobi

/-! ### Section 1: Signed Distance Function -/

section SignedDist

/-- Signed distance to `M` relative to `Ω`: `-Metric.infDist x (Ω \ M)` when `x ∈ M`, and
`Metric.infDist x M` when `x ∉ M`. -/
def signedDist {E : Type*} [PseudoMetricSpace E] (M Ω : Set E) (x : E) : ℝ := by
  classical exact if x ∈ M then -Metric.infDist x (Ω \ M) else Metric.infDist x M

/-- Definitional unfolding of `signedDist`. -/
theorem signedDist_def {E : Type*} [PseudoMetricSpace E] (M Ω : Set E) (x : E) :
    signedDist M Ω x =
      @ite _ (x ∈ M) (Classical.propDecidable _) (-Metric.infDist x (Ω \ M))
        (Metric.infDist x M) := by
  rw [signedDist]

@[simp, grind =]
theorem signedDist_of_mem {E : Type*} [PseudoMetricSpace E] {M Ω : Set E} {x : E}
    (hx : x ∈ M) : signedDist M Ω x = -Metric.infDist x (Ω \ M) := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =]
theorem signedDist_of_notMem {E : Type*} [PseudoMetricSpace E] {M Ω : Set E} {x : E}
    (hx : x ∉ M) : signedDist M Ω x = Metric.infDist x M := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- On any pseudometric space, if `M` is closed and nonempty, then `signedDist M Ω x ≤ 0` if and
only if `x ∈ M`. -/
theorem signedDist_nonpos_iff {E : Type*} [PseudoMetricSpace E] {M Ω : Set E}
    (hM : IsClosed M) (hM_ne : M.Nonempty) (x : E) : signedDist M Ω x ≤ 0 ↔ x ∈ M := by
  refine ⟨fun hle ↦ ?_, fun hxM ↦ by
    rw [signedDist_of_mem hxM]; exact neg_nonpos.mpr Metric.infDist_nonneg⟩
  by_contra hxM
  rw [signedDist_of_notMem hxM] at hle
  have hcl : x ∈ closure M :=
    (Metric.mem_closure_iff_infDist_zero hM_ne).mpr (le_antisymm hle Metric.infDist_nonneg)
  exact hxM (hM.closure_eq ▸ hcl)

/-- If `x ∈ interior M` and `Ω \ M` is nonempty, then `signedDist M Ω x < 0`. -/
theorem signedDist_neg_of_mem_interior {E : Type*} [PseudoMetricSpace E] {M Ω : Set E} {x : E}
    (hx : x ∈ interior M) (hne : (Ω \ M).Nonempty) : signedDist M Ω x < 0 := by
  rw [signedDist_of_mem (interior_subset hx), neg_lt_zero]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine lt_of_lt_of_le hr_pos ((Metric.le_infDist hne).mpr fun y hy ↦ by_contra fun hlt ↦ ?_)
  exact hy.2 (hr_sub (Metric.mem_ball'.mpr (lt_of_not_ge hlt)))

/-- Monotonicity with respect to subset inclusion: if `C ⊆ K`, `C` is nonempty, and `Ω \ K` is
nonempty, then `signedDist K Ω x ≤ signedDist C Ω x` for every `x`. -/
theorem signedDist_le_signedDist_of_subset {E : Type*} [PseudoMetricSpace E]
    {C K Ω : Set E} (hCK : C ⊆ K) (hC_ne : C.Nonempty) (hΩK_ne : (Ω \ K).Nonempty) (x : E) :
    signedDist K Ω x ≤ signedDist C Ω x := by
  by_cases hxK : x ∈ K
  · rw [signedDist_of_mem hxK]
    by_cases hxC : x ∈ C
    · rw [signedDist_of_mem hxC, neg_le_neg_iff]
      exact Metric.infDist_le_infDist_of_subset (Set.sdiff_subset_sdiff_right hCK) hΩK_ne
    · rw [signedDist_of_notMem hxC]
      exact (neg_nonpos.mpr Metric.infDist_nonneg).trans Metric.infDist_nonneg
  · have hxC : x ∉ C := fun h ↦ hxK (hCK h)
    rw [signedDist_of_notMem hxK, signedDist_of_notMem hxC]
    exact Metric.infDist_le_infDist_of_subset hCK hC_ne

private lemma exists_mem_frontier_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM : IsClosed M) {x y : E} (hx : x ∈ M) (hy : y ∉ M) :
    ∃ tstar ∈ Set.Ico (0 : ℝ) 1,
      (1 - tstar) • x + tstar • y ∈ M ∧ ∀ t ∈ Set.Ioc tstar 1, (1 - t) • x + t • y ∉ M := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ M}
  have hS_closed : IsClosed S := isClosed_Icc.inter (hM.preimage (by fun_prop))
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp [γ, hx]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have htstar_mem : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ hS_bdd
  have htstar_ne1 : sSup S ≠ 1 := fun h1 ↦ by
    have hγ1 : γ (sSup S) ∈ M := htstar_mem.2
    rw [h1] at hγ1; simp only [γ, sub_self, zero_smul, one_smul, zero_add] at hγ1; exact hy hγ1
  refine ⟨sSup S, ⟨htstar_mem.1.1, lt_of_le_of_ne htstar_mem.1.2 htstar_ne1⟩, htstar_mem.2, ?_⟩
  intro t ht htM
  exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨le_trans htstar_mem.1.1 ht.1.le, ht.2⟩, htM⟩) ht.1

private lemma dist_line_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist x ((1 - t) • x + t • y) = t * dist x y ∧
      dist y ((1 - t) • x + t • y) = (1 - t) * dist x y := by
  have hsub1 : x - ((1 - t) • x + t • y) = t • (x - y) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hsub2 : y - ((1 - t) • x + t • y) = (1 - t) • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]; module
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, hsub1, norm_smul, Real.norm_of_nonneg ht0, dist_eq_norm]
  · rw [dist_eq_norm, hsub2, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), dist_comm,
      dist_eq_norm]

private lemma exists_mem_sdiff_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Ω : Set E} (hM : IsClosed M) (hsub : M ⊆ interior Ω) {x y : E} (hx : x ∈ M) (hy : y ∉ M) :
    ∃ z ∈ Ω \ M, dist x z ≤ dist x y := by
  obtain ⟨tstar, htstar, hpstar, h_out⟩ := exists_mem_frontier_segment hM hx hy
  let pstar : E := (1 - tstar) • x + tstar • y
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hsub hpstar))
  have hd_pos : 0 < dist x y := dist_pos.mpr fun hxy ↦ hy (hxy ▸ hx)
  set δ : ℝ := min ((1 - tstar) / 2) (r / (2 * dist x y))
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr htstar.2)) (by positivity)
  set t : ℝ := tstar + δ
  have ht0 : 0 ≤ t := by linarith [htstar.1]
  have ht1 : t ≤ 1 := by linarith [min_le_left ((1 - tstar) / 2) (r / (2 * dist x y)), htstar.2]
  set z : E := (1 - t) • x + t • y
  have hdiff_p : z - pstar = δ • (y - x) := by
    dsimp only [z, pstar, t]; rw [sub_add_eq_sub_sub, sub_smul, sub_smul, add_smul]; module
  have hz_ball : z ∈ Metric.ball pstar r := by
    rw [Metric.mem_ball, dist_eq_norm, hdiff_p, norm_smul, Real.norm_of_nonneg hδ_pos.le,
      norm_sub_rev y x, ← dist_eq_norm]
    calc δ * dist x y ≤ (r / (2 * dist x y)) * dist x y :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr_pos
  refine ⟨z, ⟨hr_sub hz_ball, h_out t ⟨by linarith, ht1⟩⟩, ?_⟩
  rw [(dist_line_point x y ht0 ht1).1]
  exact mul_le_of_le_one_left dist_nonneg ht1

/-- If `M` is closed and contained in `interior Ω` in a real normed space, then the signed
distance to `M` relative to `Ω` agrees globally with the signed distance relative to `Set.univ`. -/
theorem signedDist_eq_univ_of_subset_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Ω : Set E} (hM : IsClosed M) (hsub : M ⊆ interior Ω) :
    signedDist M Ω = signedDist M Set.univ := by
  ext x
  by_cases hxM : x ∈ M
  · rw [signedDist_of_mem hxM, signedDist_of_mem hxM, neg_inj]
    by_cases hMuniv : M = Set.univ
    · have hΩuniv : Ω = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ interior_subset (hsub (hMuniv ▸ Set.mem_univ z))
      simp [hMuniv, hΩuniv]
    · obtain ⟨y₀, hy₀M⟩ : ∃ y₀, y₀ ∉ M := by
        by_contra hall; push Not at hall; exact hMuniv (Set.eq_univ_of_forall hall)
      obtain ⟨z₀, hz₀_mem, _⟩ := exists_mem_sdiff_dist_le hM hsub hxM hy₀M
      refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset
        (Set.sdiff_subset_sdiff_left (Set.subset_univ Ω)) ⟨z₀, hz₀_mem⟩)
      rw [Metric.le_infDist (s := Set.univ \ M) ⟨y₀, ⟨Set.mem_univ y₀, hy₀M⟩⟩]
      intro y hy
      obtain ⟨z, hz_mem, hz_le⟩ := exists_mem_sdiff_dist_le hM hsub hxM hy.2
      exact (Metric.infDist_le_dist_of_mem hz_mem).trans hz_le
  · rw [signedDist_of_notMem hxM, signedDist_of_notMem hxM]

/-- Pointwise triangle inequality `|signedDist M Ω x| ≤ |signedDist M Ω x₀| + dist x x₀` for any
`x₀ ∈ Ω` in a pseudometric space. -/
theorem abs_signedDist_le_add_dist {E : Type*} [PseudoMetricSpace E]
    {M Ω : Set E} {x x₀ : E} (hx₀ : x₀ ∈ Ω) :
    |signedDist M Ω x| ≤ |signedDist M Ω x₀| + dist x x₀ := by
  by_cases hxM : x ∈ M <;> by_cases hx₀M : x₀ ∈ M
  · rw [signedDist_of_mem hxM, signedDist_of_mem hx₀M, abs_neg, abs_neg,
      abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
    exact Metric.infDist_le_infDist_add_dist
  · rw [signedDist_of_mem hxM, signedDist_of_notMem hx₀M, abs_neg,
      abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
    have hle : Metric.infDist x (Ω \ M) ≤ dist x x₀ := Metric.infDist_le_dist_of_mem ⟨hx₀, hx₀M⟩
    linarith [Metric.infDist_nonneg (x := x₀) (s := M)]
  · rw [signedDist_of_notMem hxM, signedDist_of_mem hx₀M, abs_neg,
      abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
    have hle : Metric.infDist x M ≤ dist x x₀ := Metric.infDist_le_dist_of_mem hx₀M
    linarith [Metric.infDist_nonneg (x := x₀) (s := Ω \ M)]
  · rw [signedDist_of_notMem hxM, signedDist_of_notMem hx₀M,
      abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg]
    exact Metric.infDist_le_infDist_add_dist

private lemma infDist_add_infDist_le_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Ω : Set E} (hΩ : Convex ℝ Ω) (hM : IsClosed M) {x y : E}
    (hxΩ : x ∈ Ω) (hyΩ : y ∈ Ω) (hxM : x ∈ M) (hyM : y ∉ M) :
    Metric.infDist x (Ω \ M) + Metric.infDist y M ≤ dist x y := by
  obtain ⟨tstar, htstar, hpstar, h_out⟩ := exists_mem_frontier_segment hM hxM hyM
  have hp_le : Metric.infDist y M ≤ (1 - tstar) * dist x y :=
    (Metric.infDist_le_dist_of_mem hpstar).trans_eq (dist_line_point x y htstar.1 htstar.2.le).2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hd0 : dist x y = 0
  · exact absurd ((dist_eq_zero.mp hd0) ▸ hxM) hyM
  · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    set δ : ℝ := min ((1 - tstar) / 2) (ε / dist x y)
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr htstar.2)) (div_pos hε hd_pos)
    set t : ℝ := tstar + δ
    have ht0 : 0 ≤ t := by linarith [htstar.1]
    have ht1 : t ≤ 1 := by linarith [min_le_left ((1 - tstar) / 2) (ε / dist x y), htstar.2]
    have hz_mem : (1 - t) • x + t • y ∈ Ω \ M :=
      ⟨hΩ hxΩ hyΩ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t), h_out t ⟨by linarith, ht1⟩⟩
    have hx_le : Metric.infDist x (Ω \ M) ≤ tstar * dist x y + ε := by
      calc Metric.infDist x (Ω \ M) ≤ dist x ((1 - t) • x + t • y) :=
            Metric.infDist_le_dist_of_mem hz_mem
        _ = t * dist x y := (dist_line_point x y ht0 ht1).1
        _ = tstar * dist x y + δ * dist x y := by dsimp only [t]; ring
        _ ≤ tstar * dist x y + ε := by
          have h1 : δ * dist x y ≤ (ε / dist x y) * dist x y :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
          rw [div_mul_cancel₀ _ hd_pos.ne'] at h1; linarith
    have hsum_t : tstar * dist x y + (1 - tstar) * dist x y = dist x y := by ring
    linarith

/-- On a convex subset `Ω` of a real normed space, the signed distance to any closed set `M`
relative to `Ω` is $1$-Lipschitz on `Ω`. -/
theorem lipschitzOnWith_signedDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M Ω : Set E} (hΩ : Convex ℝ Ω) (hM : IsClosed M) :
    LipschitzOnWith 1 (signedDist M Ω) Ω := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  by_cases hxM : x ∈ M <;> by_cases hyM : y ∈ M
  · rw [signedDist_of_mem hxM, signedDist_of_mem hyM, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
    have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ω \ M)
    have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := Ω \ M)
    rw [dist_comm y x] at h2; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rw [signedDist_of_mem hxM, signedDist_of_notMem hyM]
    have h01 := Metric.infDist_nonneg (x := x) (s := Ω \ M)
    have h02 := Metric.infDist_nonneg (x := y) (s := M)
    rw [abs_of_nonpos (by linarith)]
    linarith [infDist_add_infDist_le_dist hΩ hM hx hy hxM hyM]
  · rw [signedDist_of_notMem hxM, signedDist_of_mem hyM, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    have hsum := infDist_add_infDist_le_dist hΩ hM hy hx hyM hxM
    rw [dist_comm] at hsum; linarith
  · rw [signedDist_of_notMem hxM, signedDist_of_notMem hyM, ← Real.dist_eq]
    have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := M)
    have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := M)
    rw [dist_comm y x] at h2; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- In a real normed space, the global signed distance `signedDist M Set.univ` to any closed set
`M` is globally $1$-Lipschitz. -/
theorem lipschitzWith_signedDist_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM : IsClosed M) : LipschitzWith 1 (signedDist M Set.univ) :=
  lipschitzOnWith_univ.mp (lipschitzOnWith_signedDist convex_univ hM)

end SignedDist

/-! ### Section 2: Evolutionary First-Order Obstacle Hamilton–Jacobi Viscosity Solutions -/

section EvolutiveObstacleHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : ℝ → E → ℝ` is a viscosity **subsolution** of the terminal-value obstacle Hamilton–Jacobi
equation $\min(-\partial_t u(t, x) + H(x, \nabla_x u(t, x)),\, u(t, x) - g(x)) = 0$ on `I ×ˢ U`
if whenever a $C^1$ test function `φ` touches `u` from above at `(t₀, x₀)` relative to `I ×ˢ U`,
we have `min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0`. -/
def IsEvolutiveObstacleHJSubsolutionOn (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (U : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromAboveOn I U u φ t₀ x₀ →
    min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0

/-- `u : ℝ → E → ℝ` is a viscosity **supersolution** of the terminal-value obstacle Hamilton–Jacobi
equation $\min(-\partial_t u(t, x) + H(x, \nabla_x u(t, x)),\, u(t, x) - g(x)) = 0$ on `I ×ˢ U`
if whenever a $C^1$ test function `φ` touches `u` from below at `(t₀, x₀)` relative to `I ×ˢ U`,
we have `0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀)`. -/
def IsEvolutiveObstacleHJSupersolutionOn (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (U : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn I U u φ t₀ x₀ →
    0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀)

/-- `u : ℝ → E → ℝ` is a viscosity **solution** of the terminal-value obstacle Hamilton–Jacobi
equation on `I ×ˢ U` if it is both a viscosity subsolution and a viscosity supersolution on
`I ×ˢ U`. -/
def IsEvolutiveObstacleHJSolutionOn (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (U : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  IsEvolutiveObstacleHJSubsolutionOn H g I U u ∧ IsEvolutiveObstacleHJSupersolutionOn H g I U u

/-- Definitional unfolding of `IsEvolutiveObstacleHJSubsolutionOn`. -/
theorem isEvolutiveObstacleHJSubsolutionOn_def (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (U : Set E)
    (u : ℝ → E → ℝ) :
    IsEvolutiveObstacleHJSubsolutionOn H g I U u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I U u φ t₀ x₀ →
        min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0) := by
  rw [IsEvolutiveObstacleHJSubsolutionOn]

/-- Definitional unfolding of `IsEvolutiveObstacleHJSupersolutionOn`. -/
theorem isEvolutiveObstacleHJSupersolutionOn_def (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ)
    (U : Set E) (u : ℝ → E → ℝ) :
    IsEvolutiveObstacleHJSupersolutionOn H g I U u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I U u φ t₀ x₀ →
        0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀)) := by
  rw [IsEvolutiveObstacleHJSupersolutionOn]

/-- Definitional unfolding of `IsEvolutiveObstacleHJSolutionOn`. -/
theorem isEvolutiveObstacleHJSolutionOn_def (H : E → E → ℝ) (g : E → ℝ) (I : Set ℝ) (U : Set E)
    (u : ℝ → E → ℝ) :
    IsEvolutiveObstacleHJSolutionOn H g I U u =
      (IsEvolutiveObstacleHJSubsolutionOn H g I U u ∧
        IsEvolutiveObstacleHJSupersolutionOn H g I U u) := by
  rw [IsEvolutiveObstacleHJSolutionOn]

@[simp, grind =]
theorem isEvolutiveObstacleHJSubsolutionOn_iff {H : E → E → ℝ} {g : E → ℝ} {I : Set ℝ} {U : Set E}
    {u : ℝ → E → ℝ} :
    IsEvolutiveObstacleHJSubsolutionOn H g I U u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I U u φ t₀ x₀ →
        min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 := by
  rw [isEvolutiveObstacleHJSubsolutionOn_def]

@[simp, grind =]
theorem isEvolutiveObstacleHJSupersolutionOn_iff {H : E → E → ℝ} {g : E → ℝ} {I : Set ℝ}
    {U : Set E} {u : ℝ → E → ℝ} :
    IsEvolutiveObstacleHJSupersolutionOn H g I U u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I U u φ t₀ x₀ →
        0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) := by
  rw [isEvolutiveObstacleHJSupersolutionOn_def]

@[simp, grind =]
theorem isEvolutiveObstacleHJSolutionOn_iff {H : E → E → ℝ} {g : E → ℝ} {I : Set ℝ} {U : Set E}
    {u : ℝ → E → ℝ} :
    IsEvolutiveObstacleHJSolutionOn H g I U u ↔
      IsEvolutiveObstacleHJSubsolutionOn H g I U u ∧
        IsEvolutiveObstacleHJSupersolutionOn H g I U u := by
  rw [isEvolutiveObstacleHJSolutionOn_def]

/-- Congruence of `IsEvolutiveObstacleHJSubsolutionOn` under agreement on `I ×ˢ U`. -/
theorem IsEvolutiveObstacleHJSubsolutionOn.congr {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ}
    {I : Set ℝ} {U : Set E} {u₁ u₂ : ℝ → E → ℝ}
    (h : IsEvolutiveObstacleHJSubsolutionOn H₁ g₁ I U u₁)
    (hH : ∀ x ∈ U, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ U, g₁ x = g₂ x)
    (hu : ∀ t ∈ I, ∀ x ∈ U, u₁ t x = u₂ t x) :
    IsEvolutiveObstacleHJSubsolutionOn H₂ g₂ I U u₂ := by
  rw [isEvolutiveObstacleHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  have hsub := h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr
    ⟨ht.1, ht.2.1, (hu t₀ ht.1 x₀ ht.2.1).trans ht.2.2.1, by
      filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hm
      rw [hu q.1 hm.1 q.2 hm.2]; exact hq⟩)
  rwa [← hH x₀ ht.2.1 (gradient (φ t₀) x₀), ← hg x₀ ht.2.1, ← hu t₀ ht.1 x₀ ht.2.1]

/-- Congruence of `IsEvolutiveObstacleHJSupersolutionOn` under agreement on `I ×ˢ U`. -/
theorem IsEvolutiveObstacleHJSupersolutionOn.congr {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ}
    {I : Set ℝ} {U : Set E} {u₁ u₂ : ℝ → E → ℝ}
    (h : IsEvolutiveObstacleHJSupersolutionOn H₁ g₁ I U u₁)
    (hH : ∀ x ∈ U, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ U, g₁ x = g₂ x)
    (hu : ∀ t ∈ I, ∀ x ∈ U, u₁ t x = u₂ t x) :
    IsEvolutiveObstacleHJSupersolutionOn H₂ g₂ I U u₂ := by
  rw [isEvolutiveObstacleHJSupersolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht
  have hsup := h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
    ⟨ht.1, ht.2.1, (hu t₀ ht.1 x₀ ht.2.1).trans ht.2.2.1, by
      filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hm
      rw [hu q.1 hm.1 q.2 hm.2]; exact hq⟩)
  rwa [← hH x₀ ht.2.1 (gradient (φ t₀) x₀), ← hg x₀ ht.2.1, ← hu t₀ ht.1 x₀ ht.2.1]

/-- Congruence of `IsEvolutiveObstacleHJSolutionOn` under agreement on `I ×ˢ U`. -/
theorem IsEvolutiveObstacleHJSolutionOn.congr {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ}
    {I : Set ℝ} {U : Set E} {u₁ u₂ : ℝ → E → ℝ}
    (h : IsEvolutiveObstacleHJSolutionOn H₁ g₁ I U u₁)
    (hH : ∀ x ∈ U, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ U, g₁ x = g₂ x)
    (hu : ∀ t ∈ I, ∀ x ∈ U, u₁ t x = u₂ t x) :
    IsEvolutiveObstacleHJSolutionOn H₂ g₂ I U u₂ :=
  ⟨h.1.congr hH hg hu, h.2.congr hH hg hu⟩

/-- Open-subdomain monotonicity for `IsEvolutiveObstacleHJSubsolutionOn`. -/
theorem IsEvolutiveObstacleHJSubsolutionOn.mono {H : E → E → ℝ} {g : E → ℝ}
    {I I' : Set ℝ} {U U' : Set E} {u : ℝ → E → ℝ}
    (h : IsEvolutiveObstacleHJSubsolutionOn H g I U u) (hIU' : IsOpen (I' ×ˢ U'))
    (hI : I' ⊆ I) (hU : U' ⊆ U) : IsEvolutiveObstacleHJSubsolutionOn H g I' U' u := by
  rw [isEvolutiveObstacleHJSubsolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff,
    nhdsWithin_eq_nhds.mpr (hIU'.mem_nhds ⟨ht.1, ht.2.1⟩)] at ht
  exact h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr
    ⟨hI ht.1, hU ht.2.1, ht.2.2.1, ht.2.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Open-subdomain monotonicity for `IsEvolutiveObstacleHJSupersolutionOn`. -/
theorem IsEvolutiveObstacleHJSupersolutionOn.mono {H : E → E → ℝ} {g : E → ℝ}
    {I I' : Set ℝ} {U U' : Set E} {u : ℝ → E → ℝ}
    (h : IsEvolutiveObstacleHJSupersolutionOn H g I U u) (hIU' : IsOpen (I' ×ˢ U'))
    (hI : I' ⊆ I) (hU : U' ⊆ U) : IsEvolutiveObstacleHJSupersolutionOn H g I' U' u := by
  rw [isEvolutiveObstacleHJSupersolutionOn_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff,
    nhdsWithin_eq_nhds.mpr (hIU'.mem_nhds ⟨ht.1, ht.2.1⟩)] at ht
  exact h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
    ⟨hI ht.1, hU ht.2.1, ht.2.2.1, ht.2.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Open-subdomain monotonicity for `IsEvolutiveObstacleHJSolutionOn`. -/
theorem IsEvolutiveObstacleHJSolutionOn.mono {H : E → E → ℝ} {g : E → ℝ}
    {I I' : Set ℝ} {U U' : Set E} {u : ℝ → E → ℝ}
    (h : IsEvolutiveObstacleHJSolutionOn H g I U u) (hIU' : IsOpen (I' ×ˢ U'))
    (hI : I' ⊆ I) (hU : U' ⊆ U) : IsEvolutiveObstacleHJSolutionOn H g I' U' u :=
  ⟨h.1.mono hIU' hI hU, h.2.mono hIU' hI hU⟩

end EvolutiveObstacleHJ

/-! ### Section 3: Stationary Discounted First-Order Obstacle Hamilton–Jacobi Viscosity Solutions -/

section StationaryObstacleHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : E → ℝ` is a viscosity **subsolution** of the stationary discounted obstacle
Hamilton–Jacobi equation $\min(\lambda u(x) + H(x, \nabla u(x)),\, u(x) - g(x)) = 0$ on `U` if
whenever a $C^1$ test function `φ` touches `u` from above at `x₀` relative to `U`, we have
`min (lam * u x₀ + H x₀ (gradient φ x₀)) (u x₀ - g x₀) ≤ 0`. -/
def IsStationaryObstacleHJSubsolutionOn (lam : ℝ) (H : E → E → ℝ) (g : E → ℝ)
    (U : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TauCeti.PDE.TouchesFromAboveOn U u φ x₀ →
    min (lam * u x₀ + H x₀ (gradient φ x₀)) (u x₀ - g x₀) ≤ 0

/-- `u : E → ℝ` is a viscosity **supersolution** of the stationary discounted obstacle
Hamilton–Jacobi equation $\min(\lambda u(x) + H(x, \nabla u(x)),\, u(x) - g(x)) = 0$ on `U` if
whenever a $C^1$ test function `φ` touches `u` from below at `x₀` relative to `U`, we have
`0 ≤ min (lam * u x₀ + H x₀ (gradient φ x₀)) (u x₀ - g x₀)`. -/
def IsStationaryObstacleHJSupersolutionOn (lam : ℝ) (H : E → E → ℝ) (g : E → ℝ)
    (U : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TauCeti.PDE.TouchesFromBelowOn U u φ x₀ →
    0 ≤ min (lam * u x₀ + H x₀ (gradient φ x₀)) (u x₀ - g x₀)

/-- `u : E → ℝ` is a viscosity **solution** of the stationary discounted obstacle Hamilton–Jacobi
equation on `U` if it is both a viscosity subsolution and a viscosity supersolution on `U`. -/
def IsStationaryObstacleHJSolutionOn (lam : ℝ) (H : E → E → ℝ) (g : E → ℝ)
    (U : Set E) (u : E → ℝ) : Prop :=
  IsStationaryObstacleHJSubsolutionOn lam H g U u ∧
    IsStationaryObstacleHJSupersolutionOn lam H g U u

/-- Definitional unfolding of `IsStationaryObstacleHJSubsolutionOn`. -/
theorem isStationaryObstacleHJSubsolutionOn_def (lam : ℝ) (H : E → E → ℝ) (g : E → ℝ)
    (U : Set E) (u : E → ℝ) :
    IsStationaryObstacleHJSubsolutionOn lam H g U u =
      (∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TauCeti.PDE.TouchesFromAboveOn U u φ x₀ →
        min (lam * u x₀ + H x₀ (gradient φ x₀)) (u x₀ - g x₀) ≤ 0) := by
  rw [IsStationaryObstacleHJSubsolutionOn]

/-- Definitional unfolding of `IsStationaryObstacleHJSupersolutionOn`. -/
theorem isStationaryObstacleHJSupersolutionOn_def (lam : ℝ) (H : E → E → ℝ) (g : E → ℝ)
    (U : Set E) (u : E → ℝ) :
    IsStationaryObstacleHJSupersolutionOn lam H g U u =
      (∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TauCeti.PDE.TouchesFromBelowOn U u φ x₀ →
        0 ≤ min (lam * u x₀ + H x₀ (gradient φ x₀)) (u x₀ - g x₀)) := by
  rw [IsStationaryObstacleHJSupersolutionOn]

/-- Definitional unfolding of `IsStationaryObstacleHJSolutionOn`. -/
theorem isStationaryObstacleHJSolutionOn_def (lam : ℝ) (H : E → E → ℝ) (g : E → ℝ)
    (U : Set E) (u : E → ℝ) :
    IsStationaryObstacleHJSolutionOn lam H g U u =
      (IsStationaryObstacleHJSubsolutionOn lam H g U u ∧
        IsStationaryObstacleHJSupersolutionOn lam H g U u) := by
  rw [IsStationaryObstacleHJSolutionOn]

@[simp, grind =]
theorem isStationaryObstacleHJSubsolutionOn_iff {lam : ℝ} {H : E → E → ℝ} {g : E → ℝ}
    {U : Set E} {u : E → ℝ} :
    IsStationaryObstacleHJSubsolutionOn lam H g U u ↔
      ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TauCeti.PDE.TouchesFromAboveOn U u φ x₀ →
        min (lam * u x₀ + H x₀ (gradient φ x₀)) (u x₀ - g x₀) ≤ 0 := by
  rw [isStationaryObstacleHJSubsolutionOn_def]

@[simp, grind =]
theorem isStationaryObstacleHJSupersolutionOn_iff {lam : ℝ} {H : E → E → ℝ} {g : E → ℝ}
    {U : Set E} {u : E → ℝ} :
    IsStationaryObstacleHJSupersolutionOn lam H g U u ↔
      ∀ x₀ (φ : E → ℝ), ContDiffAt ℝ 1 φ x₀ → TauCeti.PDE.TouchesFromBelowOn U u φ x₀ →
        0 ≤ min (lam * u x₀ + H x₀ (gradient φ x₀)) (u x₀ - g x₀) := by
  rw [isStationaryObstacleHJSupersolutionOn_def]

@[simp, grind =]
theorem isStationaryObstacleHJSolutionOn_iff {lam : ℝ} {H : E → E → ℝ} {g : E → ℝ}
    {U : Set E} {u : E → ℝ} :
    IsStationaryObstacleHJSolutionOn lam H g U u ↔
      IsStationaryObstacleHJSubsolutionOn lam H g U u ∧
        IsStationaryObstacleHJSupersolutionOn lam H g U u := by
  rw [isStationaryObstacleHJSolutionOn_def]

/-- Congruence of `IsStationaryObstacleHJSubsolutionOn` under agreement on `U`. -/
theorem IsStationaryObstacleHJSubsolutionOn.congr {lam : ℝ} {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ}
    {U : Set E} {u₁ u₂ : E → ℝ} (h : IsStationaryObstacleHJSubsolutionOn lam H₁ g₁ U u₁)
    (hH : ∀ x ∈ U, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ U, g₁ x = g₂ x)
    (hu : ∀ x ∈ U, u₁ x = u₂ x) : IsStationaryObstacleHJSubsolutionOn lam H₂ g₂ U u₂ := by
  rw [isStationaryObstacleHJSubsolutionOn_iff] at h ⊢
  intro x₀ φ hφ ht
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hsub := h x₀ φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
    ⟨ht.1, (hu x₀ ht.1).trans ht.2.1, by
      filter_upwards [ht.2.2, self_mem_nhdsWithin] with y hy hm; rw [hu y hm]; exact hy⟩)
  rwa [← hH x₀ ht.1 (gradient φ x₀), ← hg x₀ ht.1, ← hu x₀ ht.1]

/-- Congruence of `IsStationaryObstacleHJSupersolutionOn` under agreement on `U`. -/
theorem IsStationaryObstacleHJSupersolutionOn.congr {lam : ℝ} {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ}
    {U : Set E} {u₁ u₂ : E → ℝ} (h : IsStationaryObstacleHJSupersolutionOn lam H₁ g₁ U u₁)
    (hH : ∀ x ∈ U, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ U, g₁ x = g₂ x)
    (hu : ∀ x ∈ U, u₁ x = u₂ x) : IsStationaryObstacleHJSupersolutionOn lam H₂ g₂ U u₂ := by
  rw [isStationaryObstacleHJSupersolutionOn_iff] at h ⊢
  intro x₀ φ hφ ht
  rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht
  have hsup := h x₀ φ hφ (TauCeti.PDE.touchesFromBelowOn_iff.mpr
    ⟨ht.1, (hu x₀ ht.1).trans ht.2.1, by
      filter_upwards [ht.2.2, self_mem_nhdsWithin] with y hy hm; rw [hu y hm]; exact hy⟩)
  rwa [← hH x₀ ht.1 (gradient φ x₀), ← hg x₀ ht.1, ← hu x₀ ht.1]

/-- Congruence of `IsStationaryObstacleHJSolutionOn` under agreement on `U`. -/
theorem IsStationaryObstacleHJSolutionOn.congr {lam : ℝ} {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ}
    {U : Set E} {u₁ u₂ : E → ℝ} (h : IsStationaryObstacleHJSolutionOn lam H₁ g₁ U u₁)
    (hH : ∀ x ∈ U, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ U, g₁ x = g₂ x)
    (hu : ∀ x ∈ U, u₁ x = u₂ x) : IsStationaryObstacleHJSolutionOn lam H₂ g₂ U u₂ :=
  ⟨h.1.congr hH hg hu, h.2.congr hH hg hu⟩

/-- Open-subdomain monotonicity for `IsStationaryObstacleHJSubsolutionOn`. -/
theorem IsStationaryObstacleHJSubsolutionOn.mono {lam : ℝ} {H : E → E → ℝ} {g : E → ℝ}
    {U U' : Set E} {u : E → ℝ}
    (h : IsStationaryObstacleHJSubsolutionOn lam H g U u) (hU' : IsOpen U') (hU : U' ⊆ U) :
    IsStationaryObstacleHJSubsolutionOn lam H g U' u := by
  rw [isStationaryObstacleHJSubsolutionOn_iff] at h ⊢
  intro x₀ φ hφ ht
  rw [TauCeti.PDE.touchesFromAboveOn_iff, hU'.nhdsWithin_eq ht.1] at ht
  exact h x₀ φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
    ⟨hU ht.1, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Open-subdomain monotonicity for `IsStationaryObstacleHJSupersolutionOn`. -/
theorem IsStationaryObstacleHJSupersolutionOn.mono {lam : ℝ} {H : E → E → ℝ} {g : E → ℝ}
    {U U' : Set E} {u : E → ℝ}
    (h : IsStationaryObstacleHJSupersolutionOn lam H g U u) (hU' : IsOpen U') (hU : U' ⊆ U) :
    IsStationaryObstacleHJSupersolutionOn lam H g U' u := by
  rw [isStationaryObstacleHJSupersolutionOn_iff] at h ⊢
  intro x₀ φ hφ ht
  rw [TauCeti.PDE.touchesFromBelowOn_iff, hU'.nhdsWithin_eq ht.1] at ht
  exact h x₀ φ hφ (TauCeti.PDE.touchesFromBelowOn_iff.mpr
    ⟨hU ht.1, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Open-subdomain monotonicity for `IsStationaryObstacleHJSolutionOn`. -/
theorem IsStationaryObstacleHJSolutionOn.mono {lam : ℝ} {H : E → E → ℝ} {g : E → ℝ}
    {U U' : Set E} {u : E → ℝ}
    (h : IsStationaryObstacleHJSolutionOn lam H g U u) (hU' : IsOpen U') (hU : U' ⊆ U) :
    IsStationaryObstacleHJSolutionOn lam H g U' u :=
  ⟨h.1.mono hU' hU, h.2.mono hU' hU⟩

end StationaryObstacleHJ

end HamiltonJacobi
