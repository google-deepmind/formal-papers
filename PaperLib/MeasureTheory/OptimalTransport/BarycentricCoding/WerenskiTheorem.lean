/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.BarycentricCoding.Basic

import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Characterization of Euclidean Wasserstein Barycenters via the Barycentric Gram Matrix

This module proves the full equivalence between being a Euclidean quadratic Wasserstein barycenter
of a finite dictionary `D : Fin m → Measure (EuclideanSpace ℝ (Fin d))` with simplex weights `w`
and lying in the nullspace of the barycentric Gram matrix `G(μ, D)` (Werenski–Jiang–Tasissa–
Aeron–Murphy characterization), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without Caffarelli regularity:

1. **Open-convex support characterization**
   (`MeasureTheory.isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_open_convex`): if `μ` and
   every `D j` are probability measures with finite second moments supported on `Ω` (either
   `Set.univ` or a bounded, open, convex subset of `EuclideanSpace ℝ (Fin d)`), with `μ ≪ volume`
   and `μ` having full support on `Ω` (`∀ U, IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U`), then `μ` is
   a quadratic Wasserstein barycenter of `(D, w)` if and only if
   `dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0`.
2. **Regularity-regime characterizations**
   (`MeasureTheory.werenski_isWassersteinBarycenter_iff_quadraticForm_eq_zero`,
   `MeasureTheory.werenski_isWassersteinBarycenter_iff_mulVec_eq_zero`,
   `MeasureTheory.werenski_exists_isWassersteinBarycenter_iff_exists_mulVec_eq_zero`,
   `MeasureTheory.werenski_unique_isWassersteinBarycenter_of_mulVec_eq_zero`): under
   `MeasureTheory.IsBarycentricCodingRegular D μ`, the barycenter property is equivalent to
   `dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0` and to
   `(barycentricGramMatrix μ D).mulVec w = 0`, barycentric representability is equivalent to a
   simplex solution of `G(μ, D) w = 0`, and any two regular measures sharing a simplex nullspace
   vector coincide.

The sufficiency proof confines each Brenier potential by Fenchel conjugation to `closure Ω`,
establishes finiteness everywhere on `Ω` from convexity and density of the full-`μ`-measure
subdifferential locus in `Ω`, deduces the quadratic oscillation bound
`|F y - F x| ≤ (1 / 2) * ‖y - x‖ ^ 2` for `F x = ∑ j, w j * (v j x).toReal - (1 / 2) * ‖x‖ ^ 2`
by continuity and density (forcing `F` to be constant on convex `Ω` via segment subdivision),
extends `∑ j, w j * (v j z).toReal ≤ ‖z‖ ^ 2 / 2 + C` globally via convexity of `closure Ω`, and
concludes by Fenchel–Young duality against any finite-second-moment competitor `ν`.

## Main results

- `MeasureTheory.isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_open_convex`: full
  equivalence on `Set.univ` or a bounded open convex support `Ω` with full `μ`-support on `Ω`.
- `MeasureTheory.werenski_isWassersteinBarycenter_iff_quadraticForm_eq_zero`: quadratic-form
  equivalence under `MeasureTheory.IsBarycentricCodingRegular`.
- `MeasureTheory.werenski_isWassersteinBarycenter_iff_mulVec_eq_zero`: matrix-nullspace
  equivalence under `MeasureTheory.IsBarycentricCodingRegular`.
- `MeasureTheory.werenski_exists_isWassersteinBarycenter_iff_exists_mulVec_eq_zero`: barycentric
  representability criterion via intersection of the Gram nullspace with the probability simplex.
- `MeasureTheory.werenski_unique_isWassersteinBarycenter_of_mulVec_eq_zero`: uniqueness of regular
  measures sharing a simplex nullspace vector of their barycentric Gram matrices.

## References

- M. Werenski, R. Jiang, A. Tasissa, S. Aeron, and J. M. Murphy, *Measure Estimation in the
  Barycentric Coding Model*, Proc. 39th Int. Conf. Mach. Learn. (ICML 2022), PMLR **162**,
  23781–23803, Theorem 1.
- M. Agueh and G. Carlier, *Barycenters in the Wasserstein space*, SIAM Journal on Mathematical
  Analysis **43** (2011), no. 2, 904–924, doi:10.1137/100805741, MR2801182.
- N. Bonneel, J. Rabin, G. Peyré, and H. Pfister, *Sliced and Radon Wasserstein Barycenters of
  Measures*, Journal of Mathematical Imaging and Vision **51** (2015), 22–45,
  doi:10.1007/s10851-014-0506-3.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
- F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs, and
  Modeling*, Birkhäuser, Cham, 2015, doi:10.1007/978-3-319-20828-2, ISBN 978-3-319-20827-5.
* Marshall Mueller, Shuchin Aeron, James M. Murphy, Abiy Tasissa, *Geometric Sparse Coding in
  Wasserstein Space*, arXiv:2210.12135 (2022) (source licensed under CC BY 4.0).

## Tags

optimal transport, Wasserstein barycenter, barycentric coding, Gram matrix, Brenier map,
Fenchel duality
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace Topology Gradient

namespace MeasureTheory

/-! ### 1. Elementary Geometric and Analytic Helper Lemmas -/

section Helpers

/-- Any `μ`-full-measure set `S` is dense in `Ω` whenever `μ` gives positive mass to every open set
meeting `Ω`. -/
private theorem subset_closure_of_ae_mem_of_full_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    (hsupp : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U)
    (hS : ∀ᵐ x ∂μ, x ∈ S) : Ω ⊆ closure S := by
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  have hUpos : 0 < μ U := hsupp U hU ⟨x, hxU, hx⟩
  by_contra hdisj
  have hsub : U ⊆ Sᶜ := by
    intro y hyU hyS
    exact hdisj ⟨y, hyU, hyS⟩
  exact hUpos.ne' (measure_mono_null hsub (mem_ae_iff.1 hS))

/-- A convex subset `S` of finite-dimensional `EuclideanSpace ℝ (Fin d)` whose closure contains a
nonempty open set `Ω` contains all of `Ω`. -/
private theorem subset_of_isOpen_of_convex_of_subset_closure {d : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hS : Convex ℝ S) (hdense : Ω ⊆ closure S) : Ω ⊆ S := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : AffineSubspace ℝ E := affineSpan ℝ S
  have hA_closed : IsClosed (A : Set E) := AffineSubspace.isClosed_of_finiteDimensional A
  have hΩ_sub_A : Ω ⊆ (A : Set E) :=
    hdense.trans (closure_minimal (subset_affineSpan ℝ S) hA_closed)
  have hA_top : A = ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ_open x₀ hx₀
    have hx₀A : x₀ ∈ A := hΩ_sub_A hx₀
    rw [eq_top_iff]
    intro y _
    by_cases hy : y = x₀
    · exact hy ▸ hx₀A
    · have hnorm : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      let t : ℝ := r / (2 * ‖y - x₀‖)
      have ht : 0 < t := by positivity
      let z : E := x₀ + t • (y - x₀)
      have hz_ball : z ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - x₀ = t • (y - x₀) := by simp [z]
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp only [t]
        field_simp
        linarith
      have hzA : z ∈ A := hΩ_sub_A (hball hz_ball)
      have hvdir : z -ᵥ x₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hzA hx₀A
      have hdir : y -ᵥ x₀ ∈ A.direction := by
        have hsmul : t⁻¹ • (z -ᵥ x₀) ∈ A.direction := A.direction.smul_mem t⁻¹ hvdir
        have heq : t⁻¹ • (z -ᵥ x₀) = y -ᵥ x₀ := by
          simp only [z, vsub_eq_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne',
            one_smul]
        rwa [heq] at hsmul
      have hmem : (y -ᵥ x₀) +ᵥ x₀ ∈ A := AffineSubspace.vadd_mem_of_mem_direction hdir hx₀A
      rwa [vsub_vadd] at hmem
  have hint_ne : (interior S).Nonempty := hS.interior_nonempty_iff_affineSpan_eq_top.2 hA_top
  have hcl_eq : interior (closure S) = interior S :=
    hS.interior_closure_eq_interior_of_nonempty_interior hint_ne
  calc Ω = interior Ω := hΩ_open.interior_eq.symm
    _ ⊆ interior (closure S) := interior_mono hdense
    _ = interior S := hcl_eq
    _ ⊆ S := interior_subset

/-- A function `F` on a nonempty convex set `Ω` satisfying the quadratic oscillation bound
`|F y - F x| ≤ (1 / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ Ω` is constant on `Ω`. -/
private theorem exists_const_of_abs_sub_le_half_norm_sq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ x ∈ Ω, ∀ y ∈ Ω, |F y - F x| ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2) :
    ∃ C : ℝ, ∀ x ∈ Ω, F x = C := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  refine ⟨F x₀, fun x hx ↦ ?_⟩
  suffices hzero : |F x - F x₀| = 0 by linarith [abs_eq_zero.1 hzero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 / ε)
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < N := by
    have : (1 : ℕ) ≤ N := le_max_right N₀ 1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  let z : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    (1 - (k : ℝ) / N) • x₀ + ((k : ℝ) / N) • x
  have hz_mem : ∀ k ≤ N, z k ∈ Ω := by
    intro k hk
    have hk_le : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).2 (by exact_mod_cast hk)
    exact hΩ_conv hx₀ hx (sub_nonneg.2 hk_le) (by positivity) (by ring)
  have hz_step (k : ℕ) : z (k + 1) - z k = ((1 : ℝ) / N) • (x - x₀) := by
    simp only [z, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - ((k : ℝ) + 1) / N) - (1 - (k : ℝ) / N) = -((1 : ℝ) / N) := by ring
    have h2 : ((k : ℝ) + 1) / N - (k : ℝ) / N = (1 : ℝ) / N := by ring
    calc ((1 - ((k : ℝ) + 1) / N) • x₀ + (((k : ℝ) + 1) / N) • x) -
            ((1 - (k : ℝ) / N) • x₀ + ((k : ℝ) / N) • x)
        = ((1 - ((k : ℝ) + 1) / N) - (1 - (k : ℝ) / N)) • x₀ +
            (((k : ℝ) + 1) / N - (k : ℝ) / N) • x := by
            simp only [sub_smul]; abel
      _ = (-((1 : ℝ) / N)) • x₀ + ((1 : ℝ) / N) • x := by rw [h1, h2]
      _ = ((1 : ℝ) / N) • (x - x₀) := by rw [smul_sub, neg_smul]; abel
  have hz0 : z 0 = x₀ := by simp [z]
  have hzN : z N = x := by simp [z, div_self hN_pos.ne']
  have hbound : |F x - F x₀| ≤ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 / N := by
    calc |F x - F x₀|
        = |F (z N) - F (z 0)| := by rw [hz0, hzN]
      _ = |∑ k ∈ Finset.range N, (F (z (k + 1)) - F (z k))| := by
            rw [Finset.sum_range_sub (fun k ↦ F (z k)) N]
      _ ≤ ∑ k ∈ Finset.range N, |F (z (k + 1)) - F (z k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) * (((1 : ℝ) / N) * ‖x - x₀‖) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < N := Finset.mem_range.1 hk
            have hstep := hF (z k) (hz_mem k hk_lt.le) (z (k + 1)) (hz_mem (k + 1) hk_lt)
            rwa [hz_step k, norm_smul, Real.norm_of_nonneg (by positivity)] at hstep
      _ = (N : ℝ) * ((1 / 2 : ℝ) * (((1 : ℝ) / N) * ‖x - x₀‖) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 / N := by
            field_simp
  have hN_gt : (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 / ε < N :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
  have hdiv_lt : (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 / N < ε := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).1 hN_gt
    linarith
  linarith

/-- If `w` is a simplex weight vector and `dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0`,
then `∑ j, w j • brenierMap μ (D j) x = x` for `μ`-almost every `x`. -/
private theorem ae_sum_smul_brenierMap_eq_id_of_quadraticForm_eq_zero {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμac : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    {w : Fin m → ℝ} (hw : IsSimplexWeight w)
    (hquad : dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0) :
    ∀ᵐ x ∂μ, ∑ j, w j • brenierMap μ (D j) x = x := by
  have hmem : MemLp (fun x ↦ ∑ j, w j • (brenierMap μ (D j) x - x)) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦
      ((memLp_brenierMap hμac hμ2 (hD j).1 (hD j).2).sub hμ2.memLp_id).const_smul (w j)
  have hint : Integrable (fun x ↦ ‖∑ j, w j • (brenierMap μ (D j) x - x)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hzero : ∫ x, ‖∑ j, w j • (brenierMap μ (D j) x - x)‖ ^ 2 ∂μ = 0 := by
    rw [← dotProduct_mulVec_barycentricGramMatrix_eq hμac hμ2 hD w]
    exact hquad
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint).1 hzero
  filter_upwards [hae] with x hx
  have hnorm : ∑ j, w j • (brenierMap μ (D j) x - x) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hx)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.sum_eq_one, one_smul,
    sub_eq_zero] at hnorm
  exact hnorm

private theorem transportCost_norm_sub_sq_div_two_ne_top_aux {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : HasFiniteMoment 2 μ) (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν) :
    transportCost (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
  have h := transportCost_norm_sub_sq_div_two_ne_top
    (WassersteinSpace.mk ⟨μ, ‹_›⟩ hμ2) (WassersteinSpace.mk ⟨ν, hν⟩ hν2)
  rwa [WassersteinSpace.coe_mk ⟨μ, ‹_›⟩ hμ2, WassersteinSpace.coe_mk ⟨ν, hν⟩ hν2] at h

/-- Construction of a Brenier potential `v = φ⋆` confined to `closure Ω` for a single target `ν`
supported on `Ω`, when `μ` has full support on `Ω`. -/
private theorem exists_confined_brenierPotential {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμac : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hν : IsProbabilityMeasure ν) (hν2 : HasFiniteMoment 2 ν)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hνΩ : ν Ωᶜ = 0)
    (hsupp : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U) :
    ∃ (φ v : EuclideanSpace ℝ (Fin d) → EReal),
      v = fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) φ ∧
      (∀ y ∉ closure Ω, φ y = ⊤) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | v p.1 ≤ p.2} ∧
      LowerSemicontinuous v ∧
      (∀ x, v x ≠ ⊥) ∧
      (∀ x ∈ Ω, v x ≠ ⊤) ∧
      (∀ᵐ x ∂μ, brenierMap μ ν x ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) v x) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set E := closure Ω
  -- Step 1: Extract a Brenier potential `u₀` for `(μ, ν)` and restrict its conjugate to `K`.
  have hfin := transportCost_norm_sub_sq_div_two_ne_top_aux hμ2 hν hν2
  obtain ⟨u₀, hu₀_conv, -, hu₀_bot, hu₀_diff, hT, -⟩ :=
    exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hμac hfin
  have hTae : brenierMap μ ν =ᵐ[μ] (∇ fun x ↦ (u₀ x).toReal) :=
    brenierMap_ae_eq hμac hμ2 hν hν2 hT
  let φ : E → EReal := fun y ↦ if y ∈ K then fenchelConjugate (innerₗ E) u₀ y else ⊤
  let v : E → EReal := fenchelConjugate (innerₗ E) φ
  have hφ_ge : fenchelConjugate (innerₗ E) u₀ ≤ φ := fun y ↦ by
    dsimp only [φ]
    split_ifs <;> simp
  have hv_conv : Convex ℝ {p : E × ℝ | v p.1 ≤ p.2} :=
    convex_epigraph_fenchelConjugate (innerₗ E) φ
  have hv_lsc : LowerSemicontinuous v := lowerSemicontinuous_fenchelConjugate_innerₗ φ
  -- Step 2: Preserve the `μ`-a.e. subgradient inclusion because `(brenierMap μ ν)_# μ = ν`
  -- concentrates on `K = closure Ω`.
  have hνK : ν Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 subset_closure) hνΩ
  have hTK : ∀ᵐ x ∂μ, brenierMap μ ν x ∈ K :=
    ae_of_ae_map (measurable_brenierMap μ ν).aemeasurable
      (by rw [(hasLaw_brenierMap hμac hμ2 hν hν2).map_eq]; exact mem_ae_iff.2 hνK)
  have hv_sub : ∀ᵐ x ∂μ, brenierMap μ ν x ∈ subdifferential (innerₗ E) v x := by
    filter_upwards [hu₀_diff, hTae, hTK] with x hx hTeq hxK
    have hgrad_mem : brenierMap μ ν x ∈ subdifferential (innerₗ E) u₀ x := by
      rw [hTeq]
      exact gradient_toReal_mem_subdifferential hu₀_conv hu₀_bot hx.1.self_of_nhds hx.2
    have hφ_eq : φ (brenierMap μ ν x) ≤ fenchelConjugate (innerₗ E) u₀ (brenierMap μ ν x) := by
      have hmem : brenierMap μ ν x ∈ K := hxK
      simp only [φ, hmem, ↓reduceIte, le_rfl]
    simpa only [flip_innerₗ] using
      mem_subdifferential_fenchelConjugate_flip_of_le (innerₗ E) hφ_ge hφ_eq hgrad_mem
  -- Step 3: Deduce properness (`v ≠ ⊥`) and finiteness everywhere on `Ω` from convexity and
  -- density.
  have hv_bot : ∀ x, v x ≠ ⊥ := by
    have : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨x₀, hx₀⟩ := hv_sub.exists
    exact apply_ne_bot_of_mem_subdifferential (innerₗ E) hx₀
  have hv_ne_top_ae : ∀ᵐ x ∂μ, x ∈ {z : E | v z ≠ ⊤} := by
    filter_upwards [hv_sub] with x hx
    exact ne_top_of_mem_subdifferential (innerₗ E) hx
  have hv_dense : Ω ⊆ closure {z : E | v z ≠ ⊤} :=
    subset_closure_of_ae_mem_of_full_support hsupp hv_ne_top_ae
  have hv_ne_top_Ω : ∀ x ∈ Ω, v x ≠ ⊤ :=
    subset_of_isOpen_of_convex_of_subset_closure hΩ_open hΩ_ne
      (convex_setOf_ne_top hv_conv) hv_dense
  exact ⟨φ, v, rfl, fun y hy ↦ ite_eq_right hy, hv_conv, hv_lsc, hv_bot, hv_ne_top_Ω, hv_sub⟩

/-- Global finiteness and upper bound for confined Brenier potentials when `Ω` is bounded, open,
and convex. -/
private theorem bounded_confined_potentials_global_bound {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {w : Fin m → ℝ} (hw : IsSimplexWeight w)
    {φ v : Fin m → EuclideanSpace ℝ (Fin d) → EReal}
    (hv_eq : ∀ j, v j = fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (φ j))
    (hφ_top : ∀ j, ∀ y ∉ closure Ω, φ j y = ⊤)
    (hv_conv : ∀ j, Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | v j p.1 ≤ p.2})
    (hv_bot : ∀ j x, v j x ≠ ⊥) (hv_ne_top_Ω : ∀ j, ∀ x ∈ Ω, v j x ≠ ⊤)
    {C : ℝ} (hconst_Ω : ∀ x ∈ Ω, ∑ j, w j * (v j x).toReal = (1 / 2 : ℝ) * ‖x‖ ^ 2 + C) :
    (∀ j z, v j z ≠ ⊤) ∧
      ∀ z : EuclideanSpace ℝ (Fin d), ∑ j, w j * (v j z).toReal ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 + C := by
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set E := closure Ω
  have hK_conv : Convex ℝ K := hΩ_conv.closure
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.closure.exists_norm_le
  let R : ℝ := max R₀ 0
  have hK_norm : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy ↦ (hR₀ y hy).trans (le_max_left _ _)
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  -- Step 1: Bound every `v j z` uniformly by boundedness of `K = closure Ω`.
  have hv_ne_top : ∀ j z, v j z ≠ ⊤ := by
    intro j z
    have hx₀_top : v j x₀ ≠ ⊤ := hv_ne_top_Ω j x₀ hx₀
    have hφ_bot : ∀ y, φ j y ≠ ⊥ := fun y hy ↦ by
      have htop : v j x₀ = ⊤ := by
        rw [hv_eq j]
        exact fenchelConjugate_eq_top_of_eq_bot (innerₗ E) hy x₀
      exact hx₀_top htop
    have hle : v j z ≤ (((v j x₀).toReal + R * ‖z - x₀‖ : ℝ) : EReal) := by
      conv_lhs => rw [hv_eq j]
      refine fenchelConjugate_le (innerₗ E) fun y ↦ ?_
      by_cases hyK : y ∈ K
      · by_cases hφy : φ j y = ⊤
        · rw [hφy, EReal.sub_top]
          exact bot_le
        · have hsub₀ : (innerₗ E y x₀ : EReal) - φ j y ≤ v j x₀ := by
            rw [hv_eq j]
            exact sub_le_fenchelConjugate (innerₗ E) (φ j) y x₀
          rw [← EReal.coe_toReal hφy (hφ_bot y), ← EReal.coe_toReal hx₀_top (hv_bot j x₀),
            ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub₀
          rw [← EReal.coe_toReal hφy (hφ_bot y), ← EReal.coe_sub, EReal.coe_le_coe_iff]
          simp only [innerₗ_apply_apply] at hsub₀ ⊢
          have hlin : ⟪y, z⟫ = ⟪y, x₀⟫ + ⟪y, z - x₀⟫ := by
            rw [← inner_add_right, add_sub_cancel]
          have hcs : ⟪y, z - x₀⟫ ≤ R * ‖z - x₀‖ :=
            (real_inner_le_norm y (z - x₀)).trans
              (mul_le_mul_of_nonneg_right (hK_norm y hyK) (norm_nonneg _))
          linarith
      · rw [hφ_top j y hyK, EReal.sub_top]
        exact bot_le
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  -- Step 2: Extend the quadratic identity from `Ω` to `K = closure Ω` by continuity of each `v j`.
  have hv_cont : ∀ j, Continuous (fun z : E ↦ (v j z).toReal) := by
    intro j
    have hconv_univ : ConvexOn ℝ Set.univ (fun z : E ↦ (v j z).toReal) := by
      have hdom : {z : E | v j z ≠ ⊤} = Set.univ := Set.eq_univ_of_forall (hv_ne_top j)
      have hc := convexOn_toReal (hv_conv j) (hv_bot j)
      rwa [hdom] at hc
    exact continuousOn_univ.1 (hconv_univ.continuousOn isOpen_univ)
  have hconst_K : ∀ x ∈ K, ∑ j, w j * (v j x).toReal = (1 / 2 : ℝ) * ‖x‖ ^ 2 + C := by
    have hcl : IsClosed {x : E | ∑ j, w j * (v j x).toReal = (1 / 2 : ℝ) * ‖x‖ ^ 2 + C} := by
      refine isClosed_eq ?_ ?_
      · fun_prop
      · exact (continuous_const.mul (continuous_norm.pow 2)).add continuous_const
    exact closure_minimal (fun x hx ↦ hconst_Ω x hx) hcl
  -- Step 3: For any `z : E`, average near-maximizers `y j ∈ K` at `ybar ∈ K` and complete the
  -- square to obtain the global upper bound.
  refine ⟨hv_ne_top, fun z ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hex (j : Fin m) : ∃ y ∈ K, φ j y ≠ ⊥ ∧ φ j y ≠ ⊤ ∧
      (v j z).toReal - ε < ⟪y, z⟫ - (φ j y).toReal := by
    have hlt : (((v j z).toReal - ε : ℝ) : EReal) < v j z := by
      conv_rhs => rw [← EReal.coe_toReal (hv_ne_top j z) (hv_bot j z)]
      rw [EReal.coe_lt_coe_iff]
      linarith
    conv_rhs at hlt => rw [hv_eq j, fenchelConjugate_apply]
    rw [lt_iSup_iff] at hlt
    obtain ⟨y, hy⟩ := hlt
    have hφ_top_y : φ j y ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.sub_top] at hy
      exact not_lt_bot hy
    have hφ_bot_y : φ j y ≠ ⊥ := fun hbot ↦ by
      have htop : v j z = ⊤ := by
        rw [hv_eq j]
        exact fenchelConjugate_eq_top_of_eq_bot (innerₗ E) hbot z
      exact hv_ne_top j z htop
    have hyK : y ∈ K := by
      by_contra hnot
      exact hφ_top_y (hφ_top j y hnot)
    rw [← EReal.coe_toReal hφ_top_y hφ_bot_y, ← EReal.coe_sub, EReal.coe_lt_coe_iff,
      innerₗ_apply_apply] at hy
    exact ⟨y, hyK, hφ_bot_y, hφ_top_y, hy⟩
  choose y hyK hφ_bot hφ_top_y hy_lt using hex
  let ybar : E := ∑ j, w j • y j
  have hybar_K : ybar ∈ K :=
    hK_conv.sum_mem (fun j _ ↦ hw.nonneg j) hw.sum_eq_one (fun j _ ↦ hyK j)
  have hterm (j : Fin m) :
      (v j z).toReal - ε ≤ (v j ybar).toReal + ⟪y j, z - ybar⟫ := by
    have hsub : (innerₗ E (y j) ybar : EReal) - φ j (y j) ≤ v j ybar := by
      rw [hv_eq j]
      exact sub_le_fenchelConjugate (innerₗ E) (φ j) (y j) ybar
    rw [← EReal.coe_toReal (hφ_top_y j) (hφ_bot j),
      ← EReal.coe_toReal (hv_ne_top j ybar) (hv_bot j ybar),
      ← EReal.coe_sub, EReal.coe_le_coe_iff, innerₗ_apply_apply] at hsub
    have hlin : ⟪y j, z⟫ = ⟪y j, ybar⟫ + ⟪y j, z - ybar⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith [hy_lt j]
  have hsum_ineq :
      ∑ j, w j * ((v j z).toReal - ε) ≤
        (∑ j, w j * (v j ybar).toReal) + ⟪ybar, z - ybar⟫ := by
    calc ∑ j, w j * ((v j z).toReal - ε)
        ≤ ∑ j, w j * ((v j ybar).toReal + ⟪y j, z - ybar⟫) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (hw.nonneg j)
      _ = (∑ j, w j * (v j ybar).toReal) + ∑ j, w j * ⟪y j, z - ybar⟫ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = (∑ j, w j * (v j ybar).toReal) + ⟪ybar, z - ybar⟫ := by
          congr 1
          simp only [ybar, sum_inner, real_inner_smul_left]
  have hlhs : ∑ j, w j * ((v j z).toReal - ε) = (∑ j, w j * (v j z).toReal) - ε := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
  have hsq : (1 / 2 : ℝ) * ‖ybar‖ ^ 2 + ⟪ybar, z - ybar⟫ =
      (1 / 2 : ℝ) * ‖z‖ ^ 2 - (1 / 2 : ℝ) * ‖z - ybar‖ ^ 2 := by
    have hnorm := norm_sub_sq_real z ybar
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm z ybar]
    linarith
  rw [hlhs, hconst_K ybar hybar_K] at hsum_ineq
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖z - ybar‖ ^ 2 := by positivity
  linarith

/-- Per-atom Fenchel–Young duality comparison between a competitor `ν` and `μ` against a target
law `σ` with finite convex potential `u` attaining `brenierMap μ σ x ∈ ∂u(x)` `μ`-a.e. -/
private theorem duality_term_le_wasserstein_sq_diff {d : ℕ}
    {μ ν σ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (hμac : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hσ2 : HasFiniteMoment 2 σ) {u : EuclideanSpace ℝ (Fin d) → EReal}
    (hu_lsc : LowerSemicontinuous u) (hu_ne_top : ∀ z, u z ≠ ⊤)
    (hu_int_μ : Integrable (fun x ↦ (u x).toReal) μ)
    (hu_int_ν : Integrable (fun z ↦ (u z).toReal) ν)
    (hu_sub : ∀ᵐ x ∂μ,
      brenierMap μ σ x ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) u x) :
    (∫ z, ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (u z).toReal) ∂ν) -
      (∫ x, ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (u x).toReal) ∂μ) ≤
      (1 / 2 : ℝ) * (wassersteinEDist 2 ν σ).toReal ^ 2 -
        (1 / 2 : ℝ) * (wassersteinEDist 2 μ σ).toReal ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let ustar : E → EReal := fenchelConjugate (innerₗ E) u
  have hustar_meas : Measurable ustar := (lowerSemicontinuous_fenchelConjugate_innerₗ u).measurable
  have hu_meas : Measurable (fun z : E ↦ (u z).toReal) := hu_lsc.measurable.ereal_toReal
  have hlaw := hasLaw_brenierMap hμac hμ2 ‹IsProbabilityMeasure σ› hσ2
  have hTmeas := measurable_brenierMap μ σ
  have hsq_μ : Integrable (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hμ2.memLp_id).const_mul _
  have hsq_ν : Integrable (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ν :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hν2.memLp_id).const_mul _
  have hsq_σ : Integrable (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) σ :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hσ2.memLp_id).const_mul _
  -- Step 1: Establish `σ`-a.e. finiteness and `L^1(σ)` integrability of the conjugate `ustar` via
  -- the Fenchel–Young equality along `brenierMap μ σ`.
  have hfy_ae : ∀ᵐ x ∂μ, ustar (brenierMap μ σ x) ≠ ⊤ ∧
      (u x).toReal + (ustar (brenierMap μ σ x)).toReal = ⟪x, brenierMap μ σ x⟫ := by
    filter_upwards [hu_sub] with x hx
    refine ⟨fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hx, ?_⟩
    simpa only [innerₗ_apply_apply] using
      toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hx
  have hustar_ne_top : ∀ᵐ y ∂σ, ustar y ≠ ⊤ := by
    rw [← hlaw.map_eq]
    exact (ae_map_iff (p := fun y ↦ ustar y ≠ ⊤) hTmeas.aemeasurable
      (hustar_meas (measurableSet_singleton ⊤).compl)).2 (hfy_ae.mono fun _ h ↦ h.1)
  have hustar_int : Integrable (fun y : E ↦ (ustar y).toReal) σ := by
    rw [← hlaw.map_eq]
    refine (integrable_map_measure hustar_meas.ereal_toReal.aestronglyMeasurable
      hTmeas.aemeasurable).2 ?_
    have hinner_int : Integrable (fun x : E ↦ ⟪x, brenierMap μ σ x⟫) μ :=
      hμ2.memLp_id.integrable_inner (memLp_brenierMap hμac hμ2 ‹_› hσ2)
    refine (hinner_int.sub hu_int_μ).congr ?_
    filter_upwards [hfy_ae] with x hx
    dsimp only [Function.comp_apply, Pi.sub_apply]
    linarith [hx.2]
  -- Step 2: Obtain the dual lower bound for any competitor `ν` using an optimal `W_2` coupling.
  obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling_edist_rpow ν σ (2 : ℝ)
  have hγ_prob : IsProbabilityMeasure γ := hγ.toIsCoupling.isProbabilityMeasure
  let ν' : WassersteinSpace 2 E := WassersteinSpace.mk ⟨ν, ‹_›⟩ hν2
  let σ' : WassersteinSpace 2 E := WassersteinSpace.mk ⟨σ, ‹_›⟩ hσ2
  have hν'_eq : ((ν' : ProbabilityMeasure E) : Measure E) = ν :=
    (congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk ⟨ν, ‹_›⟩ hν2)).trans
      (ProbabilityMeasure.coe_mk ν ‹_›)
  have hσ'_eq : ((σ' : ProbabilityMeasure E) : Measure E) = σ :=
    (congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk ⟨σ, ‹_›⟩ hσ2)).trans
      (ProbabilityMeasure.coe_mk σ ‹_›)
  have hWν : (wassersteinEDist 2 ν σ).toReal ^ 2 = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
    have hdist := WassersteinSpace.dist_sq_eq_integral (ν₀ := ν') (ν₁ := σ')
      (by simpa only [hν'_eq, hσ'_eq] using hγ)
    simpa only [WassersteinSpace.dist_def, hν'_eq, hσ'_eq] using hdist
  have hγ_int1 : Integrable (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.1‖ ^ 2 - (u z.1).toReal) γ :=
    hγ.toIsCoupling.integrable_comp_fst (hsq_ν.sub hu_int_ν)
  have hγ_int2 : Integrable (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 - (ustar z.2).toReal) γ :=
    hγ.toIsCoupling.integrable_comp_snd (hsq_σ.sub hustar_int)
  have hγ_int_cost : Integrable (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) γ :=
    (integrable_norm_sub_sq_of_hasFiniteMoment (hγ.toIsCoupling.fst_eq ▸ hν2)
      (hγ.toIsCoupling.snd_eq ▸ hσ2)).const_mul _
  have hν_lb :
      (∫ z, ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (u z).toReal) ∂ν) +
        (∫ y, ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (ustar y).toReal) ∂σ) ≤
        (1 / 2 : ℝ) * (wassersteinEDist 2 ν σ).toReal ^ 2 := by
    have hmono :
        ∫ z, (((1 / 2 : ℝ) * ‖z.1‖ ^ 2 - (u z.1).toReal) +
            ((1 / 2 : ℝ) * ‖z.2‖ ^ 2 - (ustar z.2).toReal)) ∂γ ≤
          ∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂γ := by
      refine integral_mono_ae (hγ_int1.add hγ_int2) hγ_int_cost ?_
      filter_upwards [hγ.toIsCoupling.measurePreserving_snd.quasiMeasurePreserving.ae
        hustar_ne_top] with z hz
      have hfy := le_toReal_add_toReal_fenchelConjugate (innerₗ E) (hu_ne_top z.1) hz
      simp only [innerₗ_apply_apply] at hfy
      have hsq := norm_sub_sq_real z.1 z.2
      linarith
    rw [integral_add hγ_int1 hγ_int2, integral_const_mul, ← hWν] at hmono
    have h1 : ∫ z, ((1 / 2 : ℝ) * ‖z.1‖ ^ 2 - (u z.1).toReal) ∂γ =
        ∫ z, ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (u z).toReal) ∂ν := by
      rw [← hγ.toIsCoupling.fst_eq, Measure.fst]
      exact (integral_map measurable_fst.aemeasurable
        (((continuous_const.mul (continuous_norm.pow 2)).measurable.sub
          hu_meas).aestronglyMeasurable)).symm
    have h2 : ∫ z, ((1 / 2 : ℝ) * ‖z.2‖ ^ 2 - (ustar z.2).toReal) ∂γ =
        ∫ y, ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (ustar y).toReal) ∂σ := by
      rw [← hγ.toIsCoupling.snd_eq, Measure.snd]
      exact (integral_map measurable_snd.aemeasurable
        (((continuous_const.mul (continuous_norm.pow 2)).measurable.sub
          hustar_meas.ereal_toReal).aestronglyMeasurable)).symm
    rwa [h1, h2] at hmono
  -- Step 3: Establish exact Fenchel–Young equality at `μ` and subtract to cancel `ustar`.
  have hμ_eq :
      (1 / 2 : ℝ) * (wassersteinEDist 2 μ σ).toReal ^ 2 =
        (∫ x, ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (u x).toReal) ∂μ) +
          (∫ y, ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (ustar y).toReal) ∂σ) := by
    rw [← integral_norm_brenierMap_sub_sq hμac hμ2 ‹_› hσ2, ← integral_const_mul]
    have hg_meas : AEStronglyMeasurable (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - (ustar y).toReal)
        (μ.map (brenierMap μ σ)) :=
      ((continuous_const.mul (continuous_norm.pow 2)).measurable.sub
        hustar_meas.ereal_toReal).aestronglyMeasurable
    have hmap : ∫ y, ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (ustar y).toReal) ∂σ =
        ∫ x, ((1 / 2 : ℝ) * ‖brenierMap μ σ x‖ ^ 2 -
          (ustar (brenierMap μ σ x)).toReal) ∂μ := by
      conv_lhs => rw [← hlaw.map_eq]
      exact integral_map hTmeas.aemeasurable hg_meas
    have hcomp_int :
        Integrable (fun x : E ↦ (1 / 2 : ℝ) * ‖brenierMap μ σ x‖ ^ 2 -
          (ustar (brenierMap μ σ x)).toReal) μ := by
      refine (integrable_map_measure hg_meas hTmeas.aemeasurable).1 ?_
      rw [hlaw.map_eq]
      exact hsq_σ.sub hustar_int
    have hμ_sub : Integrable (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (u x).toReal) μ :=
      hsq_μ.sub hu_int_μ
    rw [hmap, ← integral_add hμ_sub hcomp_int]
    refine integral_congr_ae ?_
    filter_upwards [hfy_ae] with x hx
    have hsq := norm_sub_sq_real (brenierMap μ σ x) x
    rw [real_inner_comm x (brenierMap μ σ x)] at hsq
    linarith [hx.2]
  linarith

/-- Reassemble the active-weight sum of individual dual potential integrals into a single
integral of `‖x‖ ^ 2 / 2 - ∑ j, w j * (v j x).toReal`. -/
private theorem weighted_sum_integral_quad_sub_eq {d m : ℕ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure σ] (hσ2 : HasFiniteMoment 2 σ)
    {w : Fin m → ℝ} {active : Finset (Fin m)}
    (hw_active : ∑ j ∈ active, w j = 1)
    {v : Fin m → EuclideanSpace ℝ (Fin d) → EReal}
    (hsum_active : ∀ f : Fin m → ℝ, ∑ j ∈ active, w j * f j = ∑ j, w j * f j)
    (hv_int : ∀ {j : Fin m}, j ∈ active →
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (v j z).toReal) σ) :
    ∑ j ∈ active, w j * ∫ z, ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (v j z).toReal) ∂σ =
      ∫ z, ((1 / 2 : ℝ) * ‖z‖ ^ 2 - ∑ j, w j * (v j z).toReal) ∂σ := by
  have hsq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) σ :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hσ2.memLp_id).const_mul _
  have hint_j : ∀ j ∈ active,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        w j * ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (v j z).toReal)) σ :=
    fun j hj ↦ (hsq_int.sub (hv_int hj)).const_mul (w j)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum active hint_j]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_active, one_mul, hsum_active]

/-- Fenchel–Young duality optimality: global finite convex potentials `v j` satisfying
`brenierMap μ (D j) x ∈ ∂(v j)(x)` `μ`-a.e., `∑ j, w j * (v j x).toReal = ‖x‖ ^ 2 / 2 + C` on `Ω`
(with `μ Ωᶜ = 0`), and `∑ j, w j * (v j z).toReal ≤ ‖z‖ ^ 2 / 2 + C` everywhere certify that `μ`
is a quadratic Wasserstein barycenter of `(D, w)`. -/
private theorem isWassersteinBarycenter_of_duality_potentials {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμac : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hμΩ : μ Ωᶜ = 0)
    {w : Fin m → ℝ} (hw : IsSimplexWeight w)
    {v : Fin m → EuclideanSpace ℝ (Fin d) → EReal} {C : ℝ}
    (hv_lsc : ∀ j, LowerSemicontinuous (v j))
    (hv_ne_top : ∀ j z, v j z ≠ ⊤)
    (hv_sub : ∀ j, ∀ᵐ x ∂μ,
      brenierMap μ (D j) x ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (v j) x)
    (hconst_Ω : ∀ x ∈ Ω, ∑ j, w j * (v j x).toReal = (1 / 2 : ℝ) * ‖x‖ ^ 2 + C)
    (hsum_le : ∀ z : EuclideanSpace ℝ (Fin d),
      ∑ j, w j * (v j z).toReal ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 + C) :
    IsWassersteinBarycenter D w μ := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  rw [isWassersteinBarycenter_iff_real]
  refine ⟨hw, ‹_›, hμ2, hD, fun ν ⟨hν, hν2⟩ ↦ ?_⟩
  let active : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ 0 < w j)
  have hsum_active (f : Fin m → ℝ) : ∑ j ∈ active, w j * f j = ∑ j, w j * f j := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hw0 : w j = 0 := le_antisymm (not_lt.1 (by simpa [active] using hj)) (hw.nonneg j)
    simp [hw0]
  have hw_active : ∑ j ∈ active, w j = 1 := by
    have h1 : ∑ j ∈ active, w j = ∑ j, w j := by simpa only [mul_one] using hsum_active (fun _ ↦ 1)
    exact h1.trans hw.sum_eq_one
  have hv_meas (j : Fin m) : Measurable (fun z : E ↦ (v j z).toReal) :=
    (hv_lsc j).measurable.ereal_toReal
  -- Step 1: Sandwich each active potential `(v j ·).toReal` between an affine subgradient minorant
  -- and the weighted global upper bound to obtain `L^1(σ)` integrability for `σ = μ, ν`.
  have hsub_ex (j : Fin m) :
      ∃ x₀ : E, brenierMap μ (D j) x₀ ∈ subdifferential (innerₗ E) (v j) x₀ := by
    have : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
    exact (hv_sub j).exists
  choose x₀ hx₀ using hsub_ex
  let aff : Fin m → E → ℝ := fun j z ↦
    (v j (x₀ j)).toReal + ⟪z - x₀ j, brenierMap μ (D j) (x₀ j)⟫
  have haff_le (j : Fin m) (z : E) : aff j z ≤ (v j z).toReal := by
    simpa only [aff, innerₗ_apply_apply] using
      toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hx₀ j) (hv_ne_top j z)
  have hsq_int (σ : Measure E) [IsProbabilityMeasure σ] (hσ2 : HasFiniteMoment 2 σ) :
      Integrable (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) σ :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hσ2.memLp_id).const_mul _
  have hv_int (σ : Measure E) [IsProbabilityMeasure σ] (hσ2 : HasFiniteMoment 2 σ)
      {j : Fin m} (hj : j ∈ active) : Integrable (fun z : E ↦ (v j z).toReal) σ := by
    have hσ1 : Integrable (fun z : E ↦ z) σ := hσ2.memLp_id.integrable one_le_two
    have haff_int (k : Fin m) : Integrable (aff k) σ :=
      (integrable_const _).add ((hσ1.sub (integrable_const _)).inner_const _)
    have hwj_pos : 0 < w j := (Finset.mem_filter.1 hj).2
    let upper : E → ℝ := fun z ↦
      (w j)⁻¹ * ((1 / 2 : ℝ) * ‖z‖ ^ 2 + C - ∑ k ∈ active.erase j, w k * aff k z)
    have hupper_int : Integrable upper σ := by
      refine (((hsq_int σ hσ2).add (integrable_const C)).sub ?_).const_mul _
      exact integrable_finsetSum (active.erase j) fun k _ ↦ (haff_int k).const_mul (w k)
    refine integrable_of_le_of_le (hv_meas j).aestronglyMeasurable
      (.of_forall fun z ↦ haff_le j z) (.of_forall fun z ↦ ?_) (haff_int j) hupper_int
    have hsplit : w j * (v j z).toReal + ∑ k ∈ active.erase j, w k * (v k z).toReal ≤
        (1 / 2 : ℝ) * ‖z‖ ^ 2 + C := by
      rw [Finset.add_sum_erase active (fun k ↦ w k * (v k z).toReal) hj, hsum_active]
      exact hsum_le z
    have hlower : ∑ k ∈ active.erase j, w k * aff k z ≤
        ∑ k ∈ active.erase j, w k * (v k z).toReal :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (haff_le k z) (hw.nonneg k)
    have hmul : w j * (v j z).toReal ≤
        (1 / 2 : ℝ) * ‖z‖ ^ 2 + C - ∑ k ∈ active.erase j, w k * aff k z := by linarith
    dsimp only [upper]
    rw [inv_mul_eq_div, le_div_iff₀' hwj_pos]
    exact hmul
  -- Step 2: Sum per-atom duality bounds over active weights and compare integrals against `-C`.
  have hsum_step :
      (∑ j ∈ active, w j * ∫ z, ((1 / 2 : ℝ) * ‖z‖ ^ 2 - (v j z).toReal) ∂ν) -
        (∑ j ∈ active, w j * ∫ x, ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (v j x).toReal) ∂μ) ≤
        (1 / 2 : ℝ) * (∑ j, w j * (wassersteinEDist 2 ν (D j)).toReal ^ 2) -
          (1 / 2 : ℝ) * (∑ j, w j * (wassersteinEDist 2 μ (D j)).toReal ^ 2) := by
    have hle := Finset.sum_le_sum fun j hj ↦ by
      have : IsProbabilityMeasure (D j) := (hD j).1
      exact mul_le_mul_of_nonneg_left
        (duality_term_le_wasserstein_sq_diff hμac hμ2 hν2 (hD j).2 (hv_lsc j) (hv_ne_top j)
          (hv_int μ hμ2 hj) (hv_int ν hν2 hj) (hv_sub j))
        (hw.nonneg j)
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hle
    have h1 : ∑ j ∈ active, w j * ((1 / 2 : ℝ) * (wassersteinEDist 2 ν (D j)).toReal ^ 2) =
        (1 / 2 : ℝ) * ∑ j, w j * (wassersteinEDist 2 ν (D j)).toReal ^ 2 := by
      rw [← hsum_active, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j ∈ active, w j * ((1 / 2 : ℝ) * (wassersteinEDist 2 μ (D j)).toReal ^ 2) =
        (1 / 2 : ℝ) * ∑ j, w j * (wassersteinEDist 2 μ (D j)).toReal ^ 2 := by
      rw [← hsum_active, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [h1, h2] at hle
  have hν_int_sum :=
    weighted_sum_integral_quad_sub_eq hν2 hw_active hsum_active (fun hj ↦ hv_int ν hν2 hj)
  have hμ_int_sum :=
    weighted_sum_integral_quad_sub_eq hμ2 hw_active hsum_active (fun hj ↦ hv_int μ hμ2 hj)
  have hν_ge : -C ≤ ∫ z, ((1 / 2 : ℝ) * ‖z‖ ^ 2 - ∑ j, w j * (v j z).toReal) ∂ν := by
    have hint_ν : Integrable (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - ∑ j, w j * (v j z).toReal) ν := by
      refine (hsq_int ν hν2).sub ?_
      have hEq : (fun z : E ↦ ∑ j, w j * (v j z).toReal) =
          fun z : E ↦ ∑ j ∈ active, w j * (v j z).toReal := funext fun z ↦ (hsum_active _).symm
      rw [hEq]
      exact integrable_finsetSum active fun j hj ↦ (hv_int ν hν2 hj).const_mul (w j)
    have hle := integral_mono (integrable_const (-C)) hint_ν fun z ↦ by linarith [hsum_le z]
    simpa [integral_const] using hle
  have hμ_val : ∫ x, ((1 / 2 : ℝ) * ‖x‖ ^ 2 - ∑ j, w j * (v j x).toReal) ∂μ = -C := by
    have hcongr : ∫ x, ((1 / 2 : ℝ) * ‖x‖ ^ 2 - ∑ j, w j * (v j x).toReal) ∂μ =
        ∫ _x, (-C) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.2 hμΩ] with x hx
      linarith [hconst_Ω x hx]
    simpa [integral_const] using hcongr
  change ∑ j, w j * (wassersteinEDist 2 μ (D j)).toReal ^ 2 ≤
    ∑ j, w j * (wassersteinEDist 2 ν (D j)).toReal ^ 2
  rw [hν_int_sum, hμ_int_sum, hμ_val] at hsum_step
  linarith

/-- Extraction of the open-convex support and full-support property of `μ` on `Ω` from
`MeasureTheory.IsBarycentricCodingRegular`. -/
private theorem exists_open_convex_of_isBarycentricCodingRegular {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : IsBarycentricCodingRegular D μ) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
      (Ω = Set.univ ∨ (IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω)) ∧
      μ Ωᶜ = 0 ∧ (∀ j, D j Ωᶜ = 0) ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U) := by
  obtain ⟨Ω, _, _, hΩ, hμΩ, hDΩ, hμsupp, _⟩ :=
    (isBarycentricCodingRegular_iff.1 hreg).2.2.2.2
  exact ⟨Ω, hΩ, hμΩ, hDΩ, hμsupp⟩

end Helpers

/-! ### 2. Main Characterizations -/

section MainTheorems

/-- **Open-convex support characterization of Euclidean Wasserstein barycenters.** Let `μ` and
`D : Fin m → Measure (EuclideanSpace ℝ (Fin d))` be probability measures with finite second moments
supported on `Ω`, where `Ω` is either `Set.univ` or a bounded, open, convex subset of
`EuclideanSpace ℝ (Fin d)`, with `μ ≪ volume` and `μ` having full support on `Ω`
(`∀ U, IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U`). For any simplex weight vector `w`, `μ` is a
quadratic Wasserstein barycenter of `(D, w)` if and only if
`dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0`. -/
theorem isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_open_convex
    {d m : ℕ} {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμac : μ ≪ volume) (hμ2 : HasFiniteMoment 2 μ)
    (hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω = Set.univ ∨ (IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω))
    (hμΩ : μ Ωᶜ = 0) (hDΩ : ∀ j, D j Ωᶜ = 0)
    (hsupp : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → (U ∩ Ω).Nonempty → 0 < μ U)
    {w : Fin m → ℝ} (hw : IsSimplexWeight w) :
    IsWassersteinBarycenter D w μ ↔
      dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 := by
  refine ⟨fun h ↦ dotProduct_mulVec_barycentricGramMatrix_eq_zero_of_isWassersteinBarycenter h hμac,
    fun hquad ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hΩ_open : IsOpen Ω := by
    rcases hΩ with rfl | ⟨ho, -, -⟩
    · exact isOpen_univ
    · exact ho
  have hΩ_conv : Convex ℝ Ω := by
    rcases hΩ with rfl | ⟨-, hc, -⟩
    · exact convex_univ
    · exact hc
  have hΩ_ne : Ω.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.compl_empty, measure_univ] at hμΩ
    exact one_ne_zero hμΩ
  -- Step 1: Confine a Brenier potential `v j = (φ j)⋆` to `closure Ω` for each atom `D j`.
  have hpot (j : Fin m) :=
    exists_confined_brenierPotential hμac hμ2 (hD j).1 (hD j).2 hΩ_open hΩ_ne (hDΩ j) hsupp
  choose φ v hv_eq hφ_top hv_conv hv_lsc hv_bot hv_ne_top_Ω hv_sub using hpot
  let F : E → ℝ := fun x ↦ (∑ j, w j * (v j x).toReal) - (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hv_cont_Ω (j : Fin m) : ContinuousOn (fun z : E ↦ (v j z).toReal) Ω :=
    ((convexOn_toReal (hv_conv j) (hv_bot j)).subset (hv_ne_top_Ω j) hΩ_conv).continuousOn hΩ_open
  have hF_cont_Ω : ContinuousOn F Ω := by
    have hsum_cont : ContinuousOn (fun z : E ↦ ∑ j, w j * (v j z).toReal) Ω := by fun_prop
    exact hsum_cont.sub ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)
  -- Step 2: Use `wᵀ G w = 0` and the full-measure barycentric balance locus `S` (dense in `Ω`)
  -- to establish the quadratic oscillation bound `|F y - F x| ≤ (1 / 2) * ‖y - x‖ ^ 2` on `Ω`.
  have hbar_ae : ∀ᵐ x ∂μ, ∑ j, w j • brenierMap μ (D j) x = x :=
    ae_sum_smul_brenierMap_eq_id_of_quadraticForm_eq_zero hμac hμ2 hD hw hquad
  let S : Set E := {x ∈ Ω |
    (∀ j, brenierMap μ (D j) x ∈ subdifferential (innerₗ E) (v j) x) ∧
      ∑ j, w j • brenierMap μ (D j) x = x}
  have hS_ae : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [mem_ae_iff.2 hμΩ, ae_all_iff.2 hv_sub, hbar_ae] with x hxΩ hxsub hxbar
    exact ⟨hxΩ, hxsub, hxbar⟩
  have hS_dense : Ω ⊆ closure S := subset_closure_of_ae_mem_of_full_support hsupp hS_ae
  have hF_lower_S : ∀ x ∈ S, ∀ y ∈ Ω, -(1 / 2 : ℝ) * ‖y - x‖ ^ 2 ≤ F y - F x := by
    intro x hx y hy
    have hterm (j : Fin m) :
        (v j x).toReal + ⟪y - x, brenierMap μ (D j) x⟫ ≤ (v j y).toReal := by
      simpa only [innerₗ_apply_apply] using
        toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hx.2.1 j) (hv_ne_top_Ω j y hy)
    have hsum_ineq :
        (∑ j, w j * (v j x).toReal) + ⟪y - x, x⟫ ≤ ∑ j, w j * (v j y).toReal := by
      have hinner_sum : ⟪y - x, x⟫ = ∑ j, w j * ⟪y - x, brenierMap μ (D j) x⟫ := by
        calc ⟪y - x, x⟫ = ⟪y - x, ∑ j, w j • brenierMap μ (D j) x⟫ := by rw [hx.2.2]
          _ = ∑ j, w j * ⟪y - x, brenierMap μ (D j) x⟫ := by
                simp only [inner_sum, real_inner_smul_right]
      calc (∑ j, w j * (v j x).toReal) + ⟪y - x, x⟫
          = (∑ j, w j * (v j x).toReal) + ∑ j, w j * ⟪y - x, brenierMap μ (D j) x⟫ := by
              rw [hinner_sum]
        _ = ∑ j, w j * ((v j x).toReal + ⟪y - x, brenierMap μ (D j) x⟫) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j, w j * (v j y).toReal :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (hw.nonneg j)
    have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real y x
    have hinner : ⟪y - x, x⟫ = ⟪y, x⟫ - ‖x‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    dsimp only [F]
    linarith
  have hF_lower : ∀ x ∈ Ω, ∀ y ∈ Ω, -(1 / 2 : ℝ) * ‖y - x‖ ^ 2 ≤ F y - F x := by
    intro x hx y hy
    let g : E → ℝ := fun z ↦ F y - F z + (1 / 2 : ℝ) * ‖y - z‖ ^ 2
    have hg_cont : ContinuousAt g x := by
      have hFx : ContinuousAt F x := hF_cont_Ω.continuousAt (hΩ_open.mem_nhds hx)
      have hnorm : ContinuousAt (fun z : E ↦ (1 / 2 : ℝ) * ‖y - z‖ ^ 2) x :=
        (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousAt
      exact (continuousAt_const.sub hFx).add hnorm
    have hneBot : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hS_dense hx)
    have hlim : Tendsto g (𝓝[S] x) (𝓝 (g x)) := hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hnonneg : 0 ≤ g x :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun z hz ↦ by
        dsimp only [g]; linarith [hF_lower_S z hz y hy])
    dsimp only [g] at hnonneg
    linarith
  have hF_abs : ∀ x ∈ Ω, ∀ y ∈ Ω, |F y - F x| ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    intro x hx y hy
    rw [abs_le]
    have h1 := hF_lower x hx y hy
    have h2 := hF_lower y hy x hx
    rw [norm_sub_rev] at h2
    exact ⟨by linarith, by linarith⟩
  -- Step 3: Deduce constancy of `F` on `Ω`, extend the upper bound globally on `E`, and conclude
  -- barycentric optimality via Fenchel–Young duality.
  obtain ⟨C, hC⟩ := exists_const_of_abs_sub_le_half_norm_sq hΩ_conv hΩ_ne hF_abs
  have hconst_Ω : ∀ x ∈ Ω, ∑ j, w j * (v j x).toReal = (1 / 2 : ℝ) * ‖x‖ ^ 2 + C := fun x hx ↦ by
    have h := hC x hx
    dsimp only [F] at h
    linarith
  have hglobal : (∀ j z, v j z ≠ ⊤) ∧
      ∀ z : E, ∑ j, w j * (v j z).toReal ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 + C := by
    rcases hΩ with rfl | ⟨-, -, hΩ_bdd⟩
    · exact ⟨fun j z ↦ hv_ne_top_Ω j z trivial, fun z ↦ (hconst_Ω z trivial).le⟩
    · exact bounded_confined_potentials_global_bound hΩ_conv hΩ_bdd hΩ_ne hw hv_eq hφ_top
        hv_conv hv_bot hv_ne_top_Ω hconst_Ω
  exact isWassersteinBarycenter_of_duality_potentials hμac hμ2 hD hμΩ hw hv_lsc hglobal.1 hv_sub
    hconst_Ω hglobal.2

/-- **Werenski–Jiang–Tasissa–Aeron–Murphy characterization (quadratic form).** Under the
barycentric coding regularity assumptions `MeasureTheory.IsBarycentricCodingRegular D μ`, a
simplex weight vector `w` realizes `μ` as a quadratic Wasserstein barycenter of `D` if and only if
`dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0`. -/
theorem werenski_isWassersteinBarycenter_iff_quadraticForm_eq_zero
    {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : IsBarycentricCodingRegular D μ)
    {w : Fin m → ℝ} (hw : IsSimplexWeight w) :
    IsWassersteinBarycenter D w μ ↔
      dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 := by
  have := hreg.isProbabilityMeasure_target
  have hD (j : Fin m) : IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j) :=
    ⟨hreg.isProbabilityMeasure_atom j, hreg.hasFiniteMoment_atom j⟩
  obtain ⟨Ω, hΩ, hμΩ, hDΩ, hsupp⟩ := exists_open_convex_of_isBarycentricCodingRegular hreg
  exact isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_open_convex
    hreg.absolutelyContinuous_target hreg.hasFiniteMoment_target hD hΩ hμΩ hDΩ hsupp hw

/-- **Werenski–Jiang–Tasissa–Aeron–Murphy characterization (nullspace form).** Under
`MeasureTheory.IsBarycentricCodingRegular D μ`, a simplex weight vector `w` realizes `μ` as a
quadratic Wasserstein barycenter of `D` if and only if `(barycentricGramMatrix μ D).mulVec w = 0`.
-/
theorem werenski_isWassersteinBarycenter_iff_mulVec_eq_zero
    {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : IsBarycentricCodingRegular D μ)
    {w : Fin m → ℝ} (hw : IsSimplexWeight w) :
    IsWassersteinBarycenter D w μ ↔
      (barycentricGramMatrix μ D).mulVec w = 0 := by
  have := hreg.isProbabilityMeasure_target
  have hD (j : Fin m) : IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j) :=
    ⟨hreg.isProbabilityMeasure_atom j, hreg.hasFiniteMoment_atom j⟩
  rw [werenski_isWassersteinBarycenter_iff_quadraticForm_eq_zero hreg hw,
    mulVec_barycentricGramMatrix_eq_zero_iff hreg.absolutelyContinuous_target
      hreg.hasFiniteMoment_target hD w]

/-- **Barycentric representability characterization.** Under
`MeasureTheory.IsBarycentricCodingRegular D μ`, `μ` is a quadratic Wasserstein barycenter of `D`
for some simplex weight vector `w` if and only if the nullspace of `barycentricGramMatrix μ D`
intersects the probability simplex. -/
theorem werenski_exists_isWassersteinBarycenter_iff_exists_mulVec_eq_zero
    {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg : IsBarycentricCodingRegular D μ) :
    (∃ w, IsSimplexWeight w ∧ IsWassersteinBarycenter D w μ) ↔
      (∃ w, IsSimplexWeight w ∧ (barycentricGramMatrix μ D).mulVec w = 0) :=
  exists_congr fun _ ↦ and_congr_right fun hw ↦
    werenski_isWassersteinBarycenter_iff_mulVec_eq_zero hreg hw

/-- **Uniqueness from a shared barycentric Gram nullspace vector.** If two regular measures `μ₁`
and `μ₂` both annihilate the same simplex weight vector `w` under their barycentric Gram matrices
with respect to `D`, then `μ₁ = μ₂`. -/
theorem werenski_unique_isWassersteinBarycenter_of_mulVec_eq_zero
    {d m : ℕ}
    {D : Fin m → Measure (EuclideanSpace ℝ (Fin d))}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hreg₁ : IsBarycentricCodingRegular D μ₁)
    (hreg₂ : IsBarycentricCodingRegular D μ₂)
    {w : Fin m → ℝ} (hw : IsSimplexWeight w)
    (h₁ : (barycentricGramMatrix μ₁ D).mulVec w = 0)
    (h₂ : (barycentricGramMatrix μ₂ D).mulVec w = 0) :
    μ₁ = μ₂ := by
  have hb₁ := (werenski_isWassersteinBarycenter_iff_mulVec_eq_zero hreg₁ hw).2 h₁
  have hb₂ := (werenski_isWassersteinBarycenter_iff_mulVec_eq_zero hreg₂ hw).2 h₂
  obtain ⟨j₀, hj₀⟩ := hw.exists_pos
  exact unique_isWassersteinBarycenter hb₁ hb₂ ⟨j₀, hj₀, hreg₁.absolutelyContinuous_atom j₀⟩

end MainTheorems

end MeasureTheory
