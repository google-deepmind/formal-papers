/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BallDirichletModes
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Invariance
public import PaperLib.Analysis.Spectral.TorsionalRigidity.BoundaryDistance

import PaperLib.Analysis.SpecialFunctions.BesselMcMahon

/-!
# Inscribed-Ball Inradius Upper Bound for the First Dirichlet Eigenvalue

Establishes under standard Lean axioms geometric properties of the domain inradius `ρ(Ω)` and the
inscribed-ball upper bound on the principal Courant–Fischer variational Dirichlet eigenvalue
`λ₁(Ω)` for arbitrary nonempty bounded open domains `Ω ⊆ ℝ^d` (`d ≥ 1`).

## Main declarations

* `DirichletLaplacian.inradius_pos_of_nonempty_isBounded`: strict positivity `0 < ρ(Ω)` on every
  nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`).
* `DirichletLaplacian.exists_mem_boundaryDist_eq_inradius`: attainment of `ρ(Ω)` at an interior
  point `x₀ ∈ Ω`.
* `DirichletLaplacian.inradius_mapOpen`, `DirichletLaplacian.inradius_scaleOpen`: rigid affine
  isometry invariance `ρ(e Ω) = ρ(Ω)` and dilation scaling `ρ(a Ω) = a ρ(Ω)` (`a > 0`).
* `DirichletLaplacian.dirichletVariationalEigenvalue_ballOpen_one_le`: variational ball upper bound
  `λ₁(B(x₀, R)) ≤ (j_{d/2 - 1, 1} / R)²` for every `d ≥ 1`, `x₀ ∈ ℝ^d`, and `R > 0`.
* `DirichletLaplacian.dirichletVariationalEigenvalue_one_le_besselJOrderZero_div_inradius_sq`:
  inscribed-ball upper bound `λ₁(Ω) ≤ (j_{d/2 - 1, 1} / ρ(Ω))²` on every nonempty bounded open
  domain `Ω ⊆ ℝ^d` (`d ≥ 1`).
* `DirichletLaplacian.ballOpen_half_eq_intervalDomain_zero_one`,
  `DirichletLaplacian.inradius_intervalDomain_zero_one`,
  `DirichletLaplacian.dirichletVariationalEigenvalue_intervalDomain_zero_one_eq_bessel`,
  `DirichletLaplacian.pi_sq_eq_besselJOrderZero_neg_one_half_div_half_sq`,
  `DirichletLaplacian.inradius_unitSquareDomain`,
  `DirichletLaplacian.two_mul_pi_sq_le_besselJOrderZero_zero_one_div_half_sq`: concrete
  one-dimensional sharpness and two-dimensional unit-square witnesses.

## References

* Kei Funano, *Some universal inequalities for Dirichlet eigenvalues of the Laplacian on a
  Euclidean convex domain*, arXiv:2604.11114 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DirichletLaplacian

open Bornology Filter _root_.MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise Real Topology

/-! ### Geometric Properties of the Domain Inradius -/

section InradiusGeometry

private theorem compl_nonempty_of_isBounded {d : ℕ} [NeZero d]
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsBounded s) : sᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hs.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
  set y : EuclideanSpace ℝ (Fin d) := ((max R 0 + 1) / ‖v‖) • v
  refine ⟨y, fun hy ↦ ?_⟩
  have hlt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hy
  have hnorm : ‖y‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
  linarith [le_max_left R 0]

/-- **Strict positivity of the domain inradius**: every nonempty bounded open subset `Ω ⊆ ℝ^d`
(`d ≥ 1`) satisfies `0 < inradius Ω`. -/
theorem inradius_pos_of_nonempty_isBounded {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < inradius Ω := by
  obtain ⟨x, hx⟩ := hne
  exact (boundaryDist_pos_of_mem (compl_nonempty_of_isBounded hbd) hx).trans_le
    (boundaryDist_le_inradius hbd hx)

/-- **Attainment of the domain inradius**: on every nonempty bounded open subset `Ω ⊆ ℝ^d`
(`d ≥ 1`), there exists an interior point `x₀ ∈ Ω` with `boundaryDist Ω x₀ = inradius Ω`. -/
theorem exists_mem_boundaryDist_eq_inradius {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Ω x₀ = inradius Ω := by
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hbd.isCompact_closure.exists_isMaxOn hne.closure
    (continuous_boundaryDist Ω).continuousOn
  have hcompl := compl_nonempty_of_isBounded hbd
  have hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    by_contra hx₀_not
    obtain ⟨x₁, hx₁⟩ := hne
    have hpos : 0 < boundaryDist Ω x₁ := boundaryDist_pos_of_mem hcompl hx₁
    have hle : boundaryDist Ω x₁ ≤ boundaryDist Ω x₀ := hx₀_max (subset_closure hx₁)
    rw [boundaryDist_eq_zero_of_notMem hx₀_not] at hle
    exact hpos.not_ge hle
  refine ⟨x₀, hx₀, le_antisymm (boundaryDist_le_inradius hbd hx₀) ?_⟩
  rw [inradius_def]
  refine csSup_le (hne.image (boundaryDist Ω)) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hx₀_max (subset_closure hy)

private theorem boundaryDist_mapOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist (mapOpen e Ω) (e x) = boundaryDist Ω x := by
  have hcompl : (mapOpen e Ω : Set (EuclideanSpace ℝ (Fin d)))ᶜ =
      e '' (Ω : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
    ext y
    simp only [mem_compl_iff, coe_mapOpen, mem_image, not_exists, not_and]
    constructor
    · intro hy
      exact ⟨e.symm y, fun hmem ↦ hy (e.symm y) hmem (e.apply_symm_apply y),
        e.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩ w hw hwe
      exact hz (e.injective hwe ▸ hw)
  rw [boundaryDist_def, boundaryDist_def, hcompl]
  exact Metric.infDist_image e.isometry

/-- **Rigid isometry invariance of the domain inradius**: `inradius (mapOpen e Ω) = inradius Ω`
for every affine isometry equivalence `e` of `ℝ^d` and every open set `Ω ⊆ ℝ^d`. -/
theorem inradius_mapOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    inradius (mapOpen e Ω) = inradius Ω := by
  have himg : boundaryDist (mapOpen e Ω) '' (mapOpen e Ω : Set (EuclideanSpace ℝ (Fin d))) =
      boundaryDist Ω '' (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    ext r
    simp only [coe_mapOpen, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (boundaryDist_mapOpen e Ω x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, boundaryDist_mapOpen e Ω x⟩
  rw [inradius_def, inradius_def, himg]

private theorem scaleOpen_eq_comap {d : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    scaleOpen a ha Ω =
      Opens.comap ⟨fun z ↦ a⁻¹ • z, continuous_const_smul a⁻¹⟩ Ω := by
  ext y
  simp only [coe_scaleOpen, Opens.coe_comap, ContinuousMap.coe_mk, mem_image, mem_preimage]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx,
    fun hy ↦ ⟨a⁻¹ • y, hy, smul_inv_smul₀ ha.ne' y⟩⟩

private theorem boundaryDist_scaleOpen {d : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist (scaleOpen a ha Ω) (a • x) = a * boundaryDist Ω x := by
  rw [scaleOpen_eq_comap a ha Ω, boundaryDist_dilate Ω ha (a • x), inv_smul_smul₀ ha.ne']

/-- **Dilation scaling of the domain inradius**: `inradius (scaleOpen a ha Ω) = a * inradius Ω`
for every `a > 0` and every open set `Ω ⊆ ℝ^d`. -/
theorem inradius_scaleOpen {d : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    inradius (scaleOpen a ha Ω) = a * inradius Ω := by
  have himg : boundaryDist (scaleOpen a ha Ω) ''
      (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin d))) =
      a • (boundaryDist Ω '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    ext r
    simp only [coe_scaleOpen, mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨boundaryDist Ω x, ⟨x, hx, rfl⟩, (boundaryDist_scaleOpen a ha Ω x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a • x, ⟨x, hx, rfl⟩, boundaryDist_scaleOpen a ha Ω x⟩
  rw [inradius_def, inradius_def, himg, Real.sSup_smul_of_nonneg ha.le, smul_eq_mul]

end InradiusGeometry

/-! ### Ball Variational Eigenvalue Upper Bound and Inscribed-Ball Bound -/

section BallAndInradiusUpperBound

private theorem mapOpen_vaddConst_ballOpen {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    mapOpen (AffineIsometryEquiv.vaddConst ℝ (-x₀)) (ballOpen x₀ R) = Real.openBallOpens d R := by
  rw [← SetLike.coe_set_eq]
  ext y
  rw [coe_mapOpen, Real.coe_openBallOpens, mem_image, mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [vadd_eq_add, sub_eq_add_neg, mem_ball, dist_eq_norm] using hz
  · intro hy
    refine ⟨y + x₀, ?_, ?_⟩
    · simpa [mem_ball, dist_eq_norm] using hy
    · simp [vadd_eq_add]

/-- **Principal variational eigenvalue upper bound on Euclidean balls**: for `d ≥ 1`, `x₀ ∈ ℝ^d`,
and `R > 0`, the fundamental harmonic-Bessel radial mode yields
`λ₁(B(x₀, R)) ≤ (j_{d/2 - 1, 1} / R)²`. -/
theorem dirichletVariationalEigenvalue_ballOpen_one_le {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    dirichletVariationalEigenvalue (ballOpen x₀ R) 1 ≤
      (Real.besselJOrderZero ((d : ℝ) / 2 - 1) 1 / R) ^ 2 := by
  have hmap : dirichletVariationalEigenvalue (ballOpen x₀ R) 1 =
      dirichletVariationalEigenvalue (Real.openBallOpens d R) 1 := by
    rw [← mapOpen_vaddConst_ballOpen x₀ R, dirichletVariationalEigenvalue_mapOpen]
  rw [hmap]
  set ν : ℝ := ((0 : ℕ) : ℝ) + ((d : ℝ) - 2) / 2
  have hν_eq : ν = (d : ℝ) / 2 - 1 := by simp only [ν, Nat.cast_zero, zero_add]; ring
  have hν : -1 < ν := by
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set s : ℝ := Real.besselJOrderZero ν 1 / R
  have hs : 0 < s := div_pos (Real.besselJOrderZero_pos hν le_rfl) hR
  have hz : Real.besselJ ν (s * R) = 0 := by
    rw [show s * R = Real.besselJOrderZero ν 1 from div_mul_cancel₀ _ hR.ne']
    exact Real.besselJ_besselJOrderZero hν le_rfl
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 0 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    exact ⟨MvPolynomial.isHomogeneous_one _ _, by simp [MvPolynomial.laplacian_apply]⟩
  let P : MvPolynomial.harmonicSubmodule (Fin d) ℝ 0 := ⟨1, h1⟩
  let L := Real.ballHarmonicModeW1p0LinearMap (d := d) 0 hR hs hz
  let u : W1p0 volume (Real.openBallOpens d R) 2 := L P
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val
    (Real.ballHarmonicModeW1p0LinearMap_injective hd 0 hR hs hz (h0.trans (map_zero L).symm)))
  have hE : dirichletEnergy u = s ^ 2 * dirichletL2NormSq u := by
    rw [dirichletEnergy_eq_energyFormH1,
      Real.energyFormH1_ballHarmonicModeW1p0LinearMap 0 hR hs hz P u,
      dirichletL2NormSq_def, real_inner_self_eq_norm_sq]
  have hL2_pos : 0 < dirichletL2NormSq u := dirichletL2NormSq_pos_iff.2 hu_ne
  have hR_eq : dirichletRayleighQuotient u = s ^ 2 := by
    rw [dirichletRayleighQuotient_def, hE, mul_div_cancel_right₀ _ hL2_pos.ne']
  calc dirichletVariationalEigenvalue (Real.openBallOpens d R) 1
      ≤ dirichletRayleighQuotient u := dirichletVariationalEigenvalue_one_le hu_ne
    _ = s ^ 2 := hR_eq
    _ = (Real.besselJOrderZero ((d : ℝ) / 2 - 1) 1 / R) ^ 2 := by rw [← hν_eq]

/-- **Inscribed-ball upper bound for the first variational Dirichlet eigenvalue**: on every nonempty
bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`),
`λ₁(Ω) ≤ (j_{d/2 - 1, 1} / inradius Ω)²`. -/
theorem dirichletVariationalEigenvalue_one_le_besselJOrderZero_div_inradius_sq {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    dirichletVariationalEigenvalue Ω 1 ≤
      (Real.besselJOrderZero ((d : ℝ) / 2 - 1) 1 / inradius Ω) ^ 2 := by
  obtain ⟨x₀, _, hx₀_eq⟩ := exists_mem_boundaryDist_eq_inradius hbd hne
  have hρ : 0 < inradius Ω := inradius_pos_of_nonempty_isBounded hbd hne
  have hsub : ballOpen x₀ (inradius Ω) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, coe_ballOpen, ← hx₀_eq]
    exact ball_boundaryDist_subset Ω x₀
  have hball_ne : (ballOpen x₀ (inradius Ω) : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    rw [coe_ballOpen]
    exact Metric.nonempty_ball.2 hρ
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  exact (dirichletVariationalEigenvalue_anti_domain hsub hball_ne 1).trans
    (dirichletVariationalEigenvalue_ballOpen_one_le hd x₀ hρ)

end BallAndInradiusUpperBound

/-! ### Concrete One-Dimensional Sharpness and Unit-Square Witnesses -/

section Witnesses

/-- In dimension `1`, the open ball `B(1/2, 1/2)` coincides with `(0, 1)`. -/
theorem ballOpen_half_eq_intervalDomain_zero_one :
    ballOpen (WithLp.toLp 2 ![1 / 2]) (1 / 2) = intervalDomain 0 1 := by
  rw [← SetLike.coe_set_eq]
  ext x
  rw [coe_ballOpen, mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    coe_intervalDomain, mem_ofPred_eq, Set.mem_Ioo]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs, abs_sub_lt_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Exact inradius of the unit interval `(0, 1) ⊂ ℝ¹`: `inradius (intervalDomain 0 1) = 1 / 2`. -/
theorem inradius_intervalDomain_zero_one : inradius (intervalDomain 0 1) = 1 / 2 := by
  rw [← ballOpen_half_eq_intervalDomain_zero_one]
  exact inradius_ballOpen _ (by norm_num)

/-- One-dimensional sharpness witness: on `(0, 1)`, the inscribed-ball Bessel upper bound is an
exact equality `λ₁((0, 1)) = (j_{-1/2, 1} / ρ((0, 1)))²`. -/
theorem dirichletVariationalEigenvalue_intervalDomain_zero_one_eq_bessel :
    dirichletVariationalEigenvalue (intervalDomain 0 1) 1 =
      (Real.besselJOrderZero ((1 : ℝ) / 2 - 1) 1 / inradius (intervalDomain 0 1)) ^ 2 := by
  rw [dirichletVariationalEigenvalue_intervalDomain_zero_one, inradius_intervalDomain_zero_one,
    show (1 : ℝ) / 2 - 1 = -1 / 2 by norm_num, Real.besselJOrderZero_neg_one_half le_rfl]
  push_cast
  ring

/-- Explicit arithmetic sharpness identity in `d = 1`: `π² = (j_{-1/2, 1} / (1 / 2))²`. -/
theorem pi_sq_eq_besselJOrderZero_neg_one_half_div_half_sq :
    Real.pi ^ 2 = (Real.besselJOrderZero (-1 / 2) 1 / (1 / 2)) ^ 2 := by
  rw [Real.besselJOrderZero_neg_one_half le_rfl]
  push_cast
  ring

/-- Exact inradius of the planar unit square `(0, 1)² ⊂ ℝ²`: `inradius unitSquareDomain = 1 / 2`. -/
theorem inradius_unitSquareDomain : inradius unitSquareDomain = 1 / 2 := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hc_mem : c ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, unitSquareDomain_def, mem_openBox_iff]
    intro i
    fin_cases i <;> norm_num [c]
  have hbd : IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitSquareDomain_def]
    exact isBounded_openBox _ _
  have hne : (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨c, hc_mem⟩
  have hcompl := compl_nonempty_of_isBounded hbd
  refine le_antisymm ?_ ?_
  · rw [inradius_def]
    refine csSup_le (hne.image (boundaryDist unitSquareDomain)) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, unitSquareDomain_def, mem_openBox_iff] at hx
    have hx0 := hx 0
    by_cases hhalf : x 0 ≤ 1 / 2
    · let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, x 1]
      have hy : y ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
        rw [mem_compl_iff, SetLike.mem_coe, unitSquareDomain_def, mem_openBox_iff]
        intro h
        have hy0 := (h 0).1
        simp [y] at hy0
      have hdist : dist x y ≤ 1 / 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, y]
        rw [abs_of_pos hx0.1]
        exact hhalf
      rw [boundaryDist_def]
      exact (Metric.infDist_le_dist_of_mem hy).trans hdist
    · let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, x 1]
      have hy : y ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
        rw [mem_compl_iff, SetLike.mem_coe, unitSquareDomain_def, mem_openBox_iff]
        intro h
        have hy0 := (h 0).2
        simp [y] at hy0
      have hdist : dist x y ≤ 1 / 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, y]
        rw [abs_of_neg (sub_neg.mpr hx0.2)]
        linarith
      rw [boundaryDist_def]
      exact (Metric.infDist_le_dist_of_mem hy).trans hdist
  · have hlower : 1 / 2 ≤ boundaryDist unitSquareDomain c := by
      rw [boundaryDist_def, Metric.le_infDist hcompl]
      intro y hy
      rw [mem_compl_iff, SetLike.mem_coe, unitSquareDomain_def, mem_openBox_iff] at hy
      push Not at hy
      obtain ⟨i, hi⟩ := hy
      have hle_norm : ‖(c - y) i‖ ≤ ‖c - y‖ := PiLp.norm_apply_le (c - y) i
      rw [Real.norm_eq_abs, PiLp.sub_apply, ← dist_eq_norm] at hle_norm
      have hci : c i = 1 / 2 := by fin_cases i <;> rfl
      rw [hci] at hle_norm
      by_cases hyi : y i ≤ 0
      · exact (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 - y i).trans ((le_abs_self _).trans hle_norm)
      · have hyi' : 1 ≤ y i := hi (lt_of_not_ge hyi)
        exact (by linarith : (1 / 2 : ℝ) ≤ -(1 / 2 - y i)).trans
          ((neg_le_abs _).trans hle_norm)
    exact hlower.trans (boundaryDist_le_inradius hbd hc_mem)

/-- Concrete non-vacuity witness on the planar unit square `(0, 1)²`: combining
`λ₁((0, 1)²) = 2π²` and `ρ((0, 1)²) = 1 / 2` with the inscribed-ball upper bound yields
`2π² ≤ (j_{0, 1} / (1 / 2))²`. -/
theorem two_mul_pi_sq_le_besselJOrderZero_zero_one_div_half_sq :
    2 * Real.pi ^ 2 ≤ (Real.besselJOrderZero 0 1 / (1 / 2)) ^ 2 := by
  have hbd : IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitSquareDomain_def]
    exact isBounded_openBox _ _
  have hne : (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    rw [unitSquareDomain_def, nonempty_openBox_iff]
    exact fun _ ↦ zero_lt_one
  have h := dirichletVariationalEigenvalue_one_le_besselJOrderZero_div_inradius_sq hbd hne
  rw [dirichletVariationalEigenvalue_unitSquareDomain_one, inradius_unitSquareDomain,
    show ((2 : ℕ) : ℝ) / 2 - 1 = 0 by norm_num] at h
  exact h

end Witnesses

end DirichletLaplacian
