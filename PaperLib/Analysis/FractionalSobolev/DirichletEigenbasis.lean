module

public import PaperLib.Analysis.FractionalSobolev.VectorSpace

import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

/-!
# Variational Fractional Dirichlet Eigenbases and Galerkin Spectral Projections

For a finite-dimensional real inner product space `E`, target multiplicity `m : ℕ`, fractional
order `s : ℝ`, and domain `Ω ⊆ E`, this module develops the variational spectral theory of the
restricted vector-valued fractional Dirichlet form on `zeroOutsideSubmodule E m s Ω`:
`zeroOutsideDirichletFormCLM` and its unconditional coercivity for **all** `0 < s` on bounded `Ω`,
infinite-dimensionality of `L²(Ω; ℝ^m)` on nonempty open `Ω`, the variational eigenbasis
`DirichletEigenbasis` / `dirichletEigenbasis` with Parseval's identity for `[φ]_{H^s}^2`, Galerkin
projections `galerkinSubmodule` / `galerkinL2Proj` / `galerkinProj` with contraction, convergence,
and `(√(eigval M))⁻¹` `L²` tail bounds, and positive/sharpness witnesses.

## Main declarations

* `FractionalSobolev.VecFracSobolev.zeroOutsideDirichletFormCLM`,
  `zeroOutsideDirichletFormCLM_apply`, `zeroOutsideDirichletFormCLM_symm`,
  `norm_zeroOutsideDirichletFormCLM_le`, `isCoercive_zeroOutsideDirichletFormCLM`,
  `not_finiteDimensional_lp_restrict_of_isOpen`.
* `FractionalSobolev.VecFracSobolev.exists_dirichletEigenbasis`,
  `FractionalSobolev.VecFracSobolev.DirichletEigenbasis`,
  `FractionalSobolev.VecFracSobolev.dirichletEigenbasis`, `DirichletEigenbasis.inner_toL2_basis_eq`,
  `DirichletEigenbasis.fracSeminormSq_eigvec`, `DirichletEigenbasis.norm_toL2_eigvec`,
  `DirichletEigenbasis.fracDirichletForm_eigvec_eq_zero_of_ne`,
  `DirichletEigenbasis.hasSum_eigval_mul_sq_inner`.
* `DirichletEigenbasis.galerkinSubmodule`, `DirichletEigenbasis.galerkinL2Proj`,
  `DirichletEigenbasis.galerkinProj`, `DirichletEigenbasis.galerkinProj_mem_galerkinSubmodule`,
  `DirichletEigenbasis.galerkinProj_eq_self_of_mem`,
  `DirichletEigenbasis.toL2DomainCLM_galerkinProj`,
  `DirichletEigenbasis.inner_galerkinL2Proj_sub_eq_zero`,
  `DirichletEigenbasis.norm_galerkinL2Proj_le`,
  `DirichletEigenbasis.fracSeminormSq_galerkinProj_le`,
  `DirichletEigenbasis.norm_toL2DomainCLM_galerkinProj_le`,
  `DirichletEigenbasis.norm_galerkinProj_le`, `DirichletEigenbasis.tendsto_galerkinL2Proj`,
  `DirichletEigenbasis.tendsto_galerkinProj`,
  `DirichletEigenbasis.norm_toL2DomainCLM_sub_galerkinProj_le_fracSeminorm`,
  `DirichletEigenbasis.norm_toL2DomainCLM_sub_galerkinProj_le`,
  `DirichletEigenbasis.norm_toL2DomainCLM_sub_galerkinProj_le_pred`.
* `FractionalSobolev.VecFracSobolev.unitIntervalDirichletEigenbasis`,
  `unitIntervalDirichletEigenbasis_spec`, `not_nonempty_dirichletEigenbasis_empty`,
  `not_nonempty_dirichletEigenbasis_zero`.

## References

* Mauro Bonafini, Van Phu Cuong Le, Riccardo Molinarolo, *On fractional semilinear wave
  equations in non-cylindrical domains*, arXiv:2601.18355 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
namespace FractionalSobolev.VecFracSobolev
open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal InnerProductSpace NNReal Topology

section DomainFormAndInfiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The homogeneous fractional seminorm `u.fracSeminorm` is bounded by the `H^s` norm `‖u‖`. -/
theorem fracSeminorm_le {m : ℕ} {s : ℝ} (u : VecFracSobolev E m s) : u.fracSeminorm ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [sq_fracSeminorm, norm_sq_eq]; linarith [sq_nonneg ‖u.toLp‖])
    (norm_nonneg u)

/-- Unconditional `L²` norm preservation `‖toL2DomainCLM E m s Ω u‖ = ‖u.1.toLp‖` for every
`Ω : Set E` (without requiring measurability of `Ω`). -/
theorem norm_toL2DomainCLM_apply_eq {m : ℕ} {s : ℝ} {Ω : Set E}
    (u : zeroOutsideSubmodule E m s Ω) : ‖toL2DomainCLM E m s Ω u‖ = ‖u.val.toLp‖ := by
  let f : E → EuclideanSpace ℝ (Fin m) := u.val.toLp
  let g : E → EuclideanSpace ℝ (Fin m) := (Lp.aestronglyMeasurable u.val.toLp).mk u.val.toLp
  have hg_sm : StronglyMeasurable g := (Lp.aestronglyMeasurable u.val.toLp).stronglyMeasurable_mk
  have hfg : f =ᵐ[volume] g := (Lp.aestronglyMeasurable u.val.toLp).ae_eq_mk
  let S : Set E := {x : E | g x ≠ 0}
  have hS : MeasurableSet S := by
    rw [show S = (fun x ↦ ‖g x‖) ⁻¹' ({0} : Set ℝ)ᶜ by ext x; simp [S]]
    exact hg_sm.norm.measurable isClosed_singleton.isOpen_compl.measurableSet
  have hdiff_zero : volume (S \ Ω) = 0 := by
    have hae : ∀ᵐ x ∂volume, x ∉ Ω → g x = 0 := by
      filter_upwards [mem_zeroOutsideSubmodule_iff.mp u.property, hfg] with x hx hfx hxΩ
      exact hfx.symm.trans (hx hxΩ)
    simpa only [show {x : E | ¬ (x ∉ Ω → g x = 0)} = S \ Ω by ext x; simp [S, and_comm]]
      using ae_iff.mp hae
  let N : Set E := toMeasurable volume (S \ Ω)
  have hN_zero : volume N = 0 := by rw [measure_toMeasurable]; exact hdiff_zero
  let Ω₀ : Set E := S \ N
  have hΩ₀_meas : MeasurableSet Ω₀ := hS.diff (measurableSet_toMeasurable volume (S \ Ω))
  have hΩ₀_sub : Ω₀ ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ; exact hx.2 (subset_toMeasurable volume (S \ Ω) ⟨hx.1, hxΩ⟩)
  have hf_ind : f =ᵐ[volume] Ω₀.indicator g := by
    have hnotN : ∀ᵐ x ∂volume, x ∉ N := by
      rw [ae_iff, show {x : E | ¬ x ∉ N} = N by ext x; simp]; exact hN_zero
    filter_upwards [hfg, hnotN] with x hfx hxN
    by_cases hxS : g x = 0
    · rw [hfx, hxS, indicator_of_notMem (fun h : x ∈ Ω₀ ↦ h.1 hxS)]
    · rw [hfx, indicator_of_mem (⟨hxS, hxN⟩ : x ∈ Ω₀)]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (toL2DomainCLM_ae u),
    eLpNorm_congr_ae (hf_ind.filter_mono (ae_mono Measure.restrict_le_self)),
    eLpNorm_indicator_eq_eLpNorm_restrict hΩ₀_meas.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hΩ₀_sub,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ₀_meas.nullMeasurableSet,
    eLpNorm_congr_ae hf_ind.symm]

private theorem toL2DomainCLM_injective_all {m : ℕ} {s : ℝ} {Ω : Set E} :
    Function.Injective (toL2DomainCLM E m s Ω) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hnorm : ‖u.val.toLp‖ = 0 := by rw [← norm_toL2DomainCLM_apply_eq u, hu, norm_zero]
  exact Subtype.ext (toLp_injective ((norm_eq_zero.mp hnorm).trans toLp_zero.symm))

/-- Squared Hilbert norm decomposition on `zeroOutsideSubmodule E m s Ω` in terms of
`fracSeminormSq` and `toL2DomainCLM`. -/
theorem norm_sq_eq_fracSeminormSq_add_toL2DomainCLM {m : ℕ} {s : ℝ} {Ω : Set E}
    (u : zeroOutsideSubmodule E m s Ω) :
    ‖u‖ ^ 2 = u.val.fracSeminormSq + ‖toL2DomainCLM E m s Ω u‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = _; rw [norm_sq_eq, norm_toL2DomainCLM_apply_eq]

variable (E) in
/-- Continuous symmetric bilinear form restricting `VecFracSobolev.fracDirichletFormCLM` to
`zeroOutsideSubmodule E m s Ω`. -/
def zeroOutsideDirichletFormCLM (m : ℕ) (s : ℝ) (Ω : Set E) :
    zeroOutsideSubmodule E m s Ω →L[ℝ] zeroOutsideSubmodule E m s Ω →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (zeroOutsideSubmodule E m s Ω).subtypeL).comp
    (fracDirichletFormCLM.comp (zeroOutsideSubmodule E m s Ω).subtypeL)

/-- Definitional formula for `zeroOutsideDirichletFormCLM`. -/
theorem zeroOutsideDirichletFormCLM_def (m : ℕ) (s : ℝ) (Ω : Set E) :
    zeroOutsideDirichletFormCLM E m s Ω =
      (ContinuousLinearMap.precomp ℝ (zeroOutsideSubmodule E m s Ω).subtypeL).comp
        (fracDirichletFormCLM.comp (zeroOutsideSubmodule E m s Ω).subtypeL) := by rfl

@[simp, grind =] theorem zeroOutsideDirichletFormCLM_apply {m : ℕ} {s : ℝ} {Ω : Set E}
    (u v : zeroOutsideSubmodule E m s Ω) :
    zeroOutsideDirichletFormCLM E m s Ω u v = u.val.fracDirichletForm v.val :=
  fracDirichletFormCLM_apply u.val v.val

/-- Symmetry of `zeroOutsideDirichletFormCLM`. -/
theorem zeroOutsideDirichletFormCLM_symm {m : ℕ} {s : ℝ} {Ω : Set E}
    (u v : zeroOutsideSubmodule E m s Ω) :
    zeroOutsideDirichletFormCLM E m s Ω u v = zeroOutsideDirichletFormCLM E m s Ω v u := by
  rw [zeroOutsideDirichletFormCLM_apply, zeroOutsideDirichletFormCLM_apply]
  exact fracDirichletForm_symm u.val v.val

/-- Diagonal evaluation `zeroOutsideDirichletFormCLM E m s Ω u u = u.1.fracSeminormSq`. -/
theorem zeroOutsideDirichletFormCLM_self {m : ℕ} {s : ℝ} {Ω : Set E}
    (u : zeroOutsideSubmodule E m s Ω) :
    zeroOutsideDirichletFormCLM E m s Ω u u = u.val.fracSeminormSq := by
  rw [zeroOutsideDirichletFormCLM_apply]; exact (fracSeminormSq_eq_fracDirichletForm u.val).symm

/-- Nonnegativity `0 ≤ zeroOutsideDirichletFormCLM E m s Ω u u`. -/
theorem zeroOutsideDirichletFormCLM_self_nonneg {m : ℕ} {s : ℝ} {Ω : Set E}
    (u : zeroOutsideSubmodule E m s Ω) : 0 ≤ zeroOutsideDirichletFormCLM E m s Ω u u := by
  rw [zeroOutsideDirichletFormCLM_self]; exact fracSeminormSq_nonneg u.val

/-- Continuity bound `|zeroOutsideDirichletFormCLM E m s Ω u v| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_zeroOutsideDirichletFormCLM_le {m : ℕ} {s : ℝ} {Ω : Set E}
    (u v : zeroOutsideSubmodule E m s Ω) :
    |zeroOutsideDirichletFormCLM E m s Ω u v| ≤ ‖u‖ * ‖v‖ := by
  rw [zeroOutsideDirichletFormCLM_apply]
  exact (abs_fracDirichletForm_le u.val v.val).trans
    (mul_le_mul (fracSeminorm_le u.val) (fracSeminorm_le v.val)
      (fracSeminorm_nonneg v.val) (norm_nonneg u))

/-- Operator norm bound `‖zeroOutsideDirichletFormCLM E m s Ω‖ ≤ 1`. -/
theorem norm_zeroOutsideDirichletFormCLM_le (m : ℕ) (s : ℝ) (Ω : Set E) :
    ‖zeroOutsideDirichletFormCLM E m s Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg u]) fun v ↦ by
      rw [Real.norm_eq_abs, one_mul]; exact abs_zeroOutsideDirichletFormCLM_le u v

/-- **Unconditional coercivity of `zeroOutsideDirichletFormCLM`** on bounded domains `Ω ⊆ E` for
all `0 < s`, nontrivial `E`, and `m : ℕ`. -/
theorem isCoercive_zeroOutsideDirichletFormCLM [Nontrivial E] {m : ℕ} {s : ℝ} (hs : 0 < s)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCoercive (zeroOutsideDirichletFormCLM E m s Ω) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_fracSeminormSq_on_zeroOutside hs hΩ_bdd m
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun u ↦ ?_⟩; rw [zeroOutsideDirichletFormCLM_self]
  have hmul := mul_le_mul_of_nonneg_left (hC u.val u.property) (inv_nonneg.mpr hC_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at hmul
  change C⁻¹ * ‖u.val‖ * ‖u.val‖ ≤ u.val.fracSeminormSq; linarith [sq (‖u.val‖)]

/-- For nontrivial `E`, `1 ≤ m`, and any nonempty open set `Ω ⊆ E`, the Hilbert space
`Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_restrict_of_isOpen [Nontrivial E] {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ FiniteDimensional ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) := by
  intro hfin; obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let e : E := ‖v₀‖⁻¹ • v₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  let rad : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2) * r
  have hrad_pos : ∀ k, 0 < rad k := fun _ ↦ by positivity
  let cen : ℕ → E := fun k ↦ x₀ + (3 * rad k) • e
  let B : ℕ → Set E := fun k ↦ ball (cen k) (rad k)
  have hB_ann : ∀ {k : ℕ} {x : E}, x ∈ B k →
      (1 / 2 : ℝ) ^ (k + 1) * r < ‖x - x₀‖ ∧ ‖x - x₀‖ < (1 / 2 : ℝ) ^ k * r := by
    intro k x hx; rw [mem_ball, dist_eq_norm] at hx
    have h3 : ‖(3 * rad k) • e‖ = 3 * rad k := by
      rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hd1 : x - x₀ = (x - cen k) + (3 * rad k) • e := by dsimp only [cen]; abel
    have hd2 : (3 * rad k) • e = (x - x₀) - (x - cen k) := by dsimp only [cen]; abel
    have hup : ‖x - x₀‖ < 4 * rad k :=
      (congrArg norm hd1).trans_le (norm_add_le _ _) |>.trans_lt (by linarith [h3])
    have htri : 3 * rad k ≤ ‖x - x₀‖ + ‖x - cen k‖ :=
      h3.symm.trans (congrArg norm hd2) |>.trans_le (norm_sub_le _ _)
    exact ⟨(show (1 / 2 : ℝ) ^ (k + 1) * r = 2 * rad k by dsimp [rad]; ring).trans_lt (by linarith),
      hup.trans_eq (by dsimp [rad]; ring)⟩
  have hB_sub : ∀ k, B k ⊆ Ω := fun k x hx ↦ hr_sub <| by
    rw [mem_ball, dist_eq_norm]
    exact (hB_ann hx).2.trans_le
      (mul_le_of_le_one_left hr_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hB_disj_lt : ∀ {j k : ℕ}, j < k → Disjoint (B j) (B k) := fun {j k} hjk ↦
    Set.disjoint_left.mpr fun x hxj hxk ↦ by
      have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hjk)
      have hle := mul_le_mul_of_nonneg_right hpow hr_pos.le
      linarith [(hB_ann hxj).1, (hB_ann hxk).2]
  have hB_disj : ∀ {j k : ℕ}, j ≠ k → Disjoint (B j) (B k) := fun {j k} hjk ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hB_disj_lt hlt
    · exact absurd rfl hjk
    · exact (hB_disj_lt hgt).symm
  let μ : Measure E := volume.restrict Ω
  have hμB_eq : ∀ k, μ (B k) = volume (B k) := fun k ↦ by
    rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_self_of_subset_left (hB_sub k)]
  have hμB_lt_top : ∀ k, μ (B k) ≠ ∞ := fun k ↦ by rw [hμB_eq k]; exact measure_ball_lt_top.ne
  have hμB_real_pos : ∀ k, 0 < μ.real (B k) := fun k ↦
    ENNReal.toReal_pos (by rw [hμB_eq k]; exact (measure_ball_pos volume _ (hrad_pos k)).ne')
      (hμB_lt_top k)
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
  let ψ : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 2 μ := fun k ↦
    (Real.sqrt (μ.real (B k)))⁻¹ • indicatorConstLp 2 isOpen_ball.measurableSet (hμB_lt_top k) e₀
  have horth : Orthonormal ℝ ψ := ⟨fun k ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
    dsimp only [ψ]
    rw [inner_smul_left, inner_smul_right, L2.inner_indicatorConstLp_indicatorConstLp,
      inter_self, he₀_inner, smul_eq_mul, mul_one, RCLike.conj_to_real]
    have hpos := hμB_real_pos k; have hsq := Real.mul_self_sqrt hpos.le
    field_simp [(Real.sqrt_pos.mpr hpos).ne']; linarith,
    fun {j k} hjk ↦ by
      dsimp only [ψ]
      rw [inner_smul_left, inner_smul_right, L2.inner_indicatorConstLp_indicatorConstLp,
        (hB_disj hjk).inter_eq, measureReal_empty, zero_smul, mul_zero, mul_zero]⟩
  have hfin_nat : Finite ℕ := horth.linearIndependent.finite; exact _root_.not_finite ℕ

/-- **Variational fractional Dirichlet eigenbasis existence**: on any nonempty bounded open domain
`Ω ⊆ E` with `dim E ≥ 1`, `1 ≤ m`, and `0 < s`, there exist an `ℕ`-indexed orthonormal Hilbert
basis of `L²(Ω; ℝ^m)`, a positive nondecreasing divergent sequence of Dirichlet eigenvalues, and
corresponding eigenfunctions in `zeroOutsideSubmodule E m s Ω`. -/
theorem exists_dirichletEigenbasis [Nontrivial E] {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)))
      (eigval : ℕ → ℝ) (eigvec : ℕ → zeroOutsideSubmodule E m s Ω),
      (∀ k, 0 < eigval k) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ k, toL2DomainCLM E m s Ω (eigvec k) = basis k) ∧
      ∀ k (φ : zeroOutsideSubmodule E m s Ω),
        (eigvec k).val.fracDirichletForm φ.val =
          eigval k * ⟪basis k, toL2DomainCLM E m s Ω φ⟫_ℝ := by
  obtain ⟨basis, eigval, eigvec, hmono, htend, hpos, hJ, heig, -, -⟩ :=
    (isCoercive_zeroOutsideDirichletFormCLM (E := E) (m := m) hs hΩ_bdd
      ).exists_hilbertBasis_nat_monotone
      (isCompactOperator_toL2DomainCLM hs hΩ_bdd) (denseRange_toL2DomainCLM hΩ_open)
      zeroOutsideDirichletFormCLM_symm
      (not_finiteDimensional_lp_restrict_of_isOpen hm hΩ_open hΩ_ne)
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hJ, fun k φ ↦ by
    simpa only [zeroOutsideDirichletFormCLM_apply, hJ k] using heig k φ⟩
end DomainFormAndInfiniteDim

/-- A variational fractional Dirichlet eigenbasis for `zeroOutsideSubmodule E m s Ω` relative to
the pivot space `Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)`. -/
@[ext] structure DirichletEigenbasis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (s : ℝ) (Ω : Set E) where
  /-- Orthonormal Hilbert basis of `L²(Ω; ℝ^m)` formed by the domain restrictions of `eigvec`. -/
  basis : HilbertBasis ℕ ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  /-- Nondecreasing sequence of positive variational Dirichlet eigenvalues. -/
  eigval : ℕ → ℝ
  /-- Sequence of variational Dirichlet eigenfunctions in `zeroOutsideSubmodule E m s Ω`. -/
  eigvec : ℕ → zeroOutsideSubmodule E m s Ω
  /-- Strict positivity `0 < eigval k` of every variational Dirichlet eigenvalue. -/
  eigval_pos : ∀ k, 0 < eigval k
  /-- Nondecreasing ordering of the variational Dirichlet eigenvalues. -/
  eigval_mono : Monotone eigval
  /-- Divergence of the variational Dirichlet eigenvalues to `+∞`. -/
  eigval_tendsto : Tendsto eigval atTop atTop
  /-- Compatibility of `eigvec` with `basis` under `toL2DomainCLM`. -/
  toL2_eigvec : ∀ k, toL2DomainCLM E m s Ω (eigvec k) = basis k
  /-- Variational fractional Dirichlet eigenvalue equation on `zeroOutsideSubmodule E m s Ω`. -/
  dirichlet_eigvec : ∀ k (φ : zeroOutsideSubmodule E m s Ω),
    (eigvec k).val.fracDirichletForm φ.val = eigval k * ⟪basis k, toL2DomainCLM E m s Ω φ⟫_ℝ

section Constructor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Canonical variational fractional Dirichlet eigenbasis on a nonempty bounded open domain
`Ω ⊆ E` for nontrivial `E`, `1 ≤ m`, and `0 < s`. -/
def dirichletEigenbasis [Nontrivial E] {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    DirichletEigenbasis E m s Ω :=
  let h := exists_dirichletEigenbasis (E := E) hm hs hΩ_open hΩ_ne hΩ_bdd
  { basis := h.choose, eigval := h.choose_spec.choose, eigvec := h.choose_spec.choose_spec.choose
    eigval_pos := h.choose_spec.choose_spec.choose_spec.1
    eigval_mono := h.choose_spec.choose_spec.choose_spec.2.1
    eigval_tendsto := h.choose_spec.choose_spec.choose_spec.2.2.1
    toL2_eigvec := h.choose_spec.choose_spec.choose_spec.2.2.2.1
    dirichlet_eigvec := h.choose_spec.choose_spec.choose_spec.2.2.2.2 }
end Constructor

namespace DirichletEigenbasis

private structure EnergyCarrier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (s : ℝ) (Ω : Set E) where
  val : zeroOutsideSubmodule E m s Ω

section EigenbasisAPI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {s : ℝ} {Ω : Set E}

/-- Every Dirichlet eigenfunction has unit `L²(Ω; ℝ^m)` norm. -/
theorem norm_toL2_eigvec (eb : DirichletEigenbasis E m s Ω) (k : ℕ) :
    ‖toL2DomainCLM E m s Ω (eb.eigvec k)‖ = 1 := by
  rw [eb.toL2_eigvec k]; exact eb.basis.orthonormal.1 k

/-- Fourier-Dirichlet coefficient identity for `⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ`. -/
theorem inner_toL2_basis_eq (eb : DirichletEigenbasis E m s Ω)
    (φ : zeroOutsideSubmodule E m s Ω) (k : ℕ) :
    ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ =
      (eb.eigval k)⁻¹ * φ.val.fracDirichletForm (eb.eigvec k).val := by
  have heig := eb.dirichlet_eigvec k φ; rw [fracDirichletForm_symm, real_inner_comm] at heig
  rw [heig, ← mul_assoc, inv_mul_cancel₀ (eb.eigval_pos k).ne', one_mul]

/-- Kronecker delta formula for the fractional Dirichlet form on eigenfunctions. -/
theorem fracDirichletForm_eigvec_eigvec (eb : DirichletEigenbasis E m s Ω) (j k : ℕ) :
    (eb.eigvec j).val.fracDirichletForm (eb.eigvec k).val = if j = k then eb.eigval j else 0 := by
  classical
  rw [eb.dirichlet_eigvec j (eb.eigvec k), eb.toL2_eigvec k,
    orthonormal_iff_ite.mp eb.basis.orthonormal j k]; split_ifs <;> simp

@[simp, grind =] theorem fracSeminormSq_eigvec (eb : DirichletEigenbasis E m s Ω) (k : ℕ) :
    (eb.eigvec k).val.fracSeminormSq = eb.eigval k := by
  rw [fracSeminormSq_eq_fracDirichletForm, eb.fracDirichletForm_eigvec_eigvec k k]; simp

/-- Distinct Dirichlet eigenfunctions are orthogonal with respect to `fracDirichletForm`. -/
theorem fracDirichletForm_eigvec_eq_zero_of_ne (eb : DirichletEigenbasis E m s Ω) {j k : ℕ}
    (hjk : j ≠ k) : (eb.eigvec j).val.fracDirichletForm (eb.eigvec k).val = 0 := by
  rw [eb.fracDirichletForm_eigvec_eigvec j k]; simp [hjk]

private theorem energyCarrier_val_injective :
    Function.Injective (EnergyCarrier.val (E := E) (m := m) (s := s) (Ω := Ω)) := by
  rintro ⟨_⟩ ⟨_⟩ h; exact congrArg EnergyCarrier.mk h

private instance : Zero (EnergyCarrier E m s Ω) := ⟨⟨0⟩⟩

private instance : Add (EnergyCarrier E m s Ω) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

private instance : Neg (EnergyCarrier E m s Ω) := ⟨fun u ↦ ⟨-u.val⟩⟩

private instance : Sub (EnergyCarrier E m s Ω) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

private instance : SMul ℝ (EnergyCarrier E m s Ω) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

private instance : SMul ℕ (EnergyCarrier E m s Ω) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

private instance : SMul ℤ (EnergyCarrier E m s Ω) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

private instance : AddCommGroup (EnergyCarrier E m s Ω) :=
  energyCarrier_val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance : Module ℝ (EnergyCarrier E m s Ω) :=
  energyCarrier_val_injective.module ℝ
    { toFun := EnergyCarrier.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

private abbrev energyInnerCore [Nontrivial E] (hs : 0 < s) :
    InnerProductSpace.Core ℝ (EnergyCarrier E m s Ω) where
  inner u v := u.val.val.fracDirichletForm v.val.val
  conj_inner_symm u v := by
      simp only [conj_trivial]; exact fracDirichletForm_symm v.val.val u.val.val
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, ← fracSeminormSq_eq_fracDirichletForm]
    exact fracSeminormSq_nonneg u.val.val
  definite u hu := by
    rw [← fracSeminormSq_eq_fracDirichletForm] at hu
    exact energyCarrier_val_injective
      (Subtype.ext ((fracSeminormSq_eq_zero_iff hs.le u.val.val).mp hu))
  add_left u v w := fracDirichletForm_add_left u.val.val v.val.val w.val.val
  smul_left u v c := by
    change (c • u.val.val).fracDirichletForm v.val.val = _
    rw [fracDirichletForm_smul_left, RCLike.conj_to_real]

/-- **Parseval's identity for the squared fractional seminorm**: on any bounded domain `Ω ⊆ E`
with nontrivial `E` and `0 < s`, `[φ]_{H^s}^2` equals the unconditionally convergent series
`∑_k λ_k ⟪toL2DomainCLM φ, basis k⟫²`. -/
theorem hasSum_eigval_mul_sq_inner [Nontrivial E] (hs : 0 < s) (hΩ_bdd : Bornology.IsBounded Ω)
    (eb : DirichletEigenbasis E m s Ω) (φ : zeroOutsideSubmodule E m s Ω) :
    HasSum (fun k : ℕ ↦ eb.eigval k * ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ ^ 2)
      φ.val.fracSeminormSq := by
  let core := energyInnerCore (E := E) (m := m) (Ω := Ω) hs
  let : NormedAddCommGroup (EnergyCarrier E m s Ω) :=
    InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  let : InnerProductSpace ℝ (EnergyCarrier E m s Ω) := InnerProductSpace.ofCore core.toCore
  have hnorm_sq : ∀ u : EnergyCarrier E m s Ω, ‖u‖ ^ 2 = u.val.val.fracSeminormSq := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq]; exact (fracSeminormSq_eq_fracDirichletForm u.val.val).symm
  have : CompleteSpace (EnergyCarrier E m s Ω) := by
    obtain ⟨C, hC_pos, hC⟩ := exists_norm_sq_le_fracSeminormSq_on_zeroOutside hs hΩ_bdd m
    let T : EnergyCarrier E m s Ω →L[ℝ] zeroOutsideSubmodule E m s Ω :=
      LinearMap.mkContinuous
        { toFun := EnergyCarrier.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        (Real.sqrt C) fun u ↦ le_of_sq_le_sq
          (by rw [mul_pow, Real.sq_sqrt hC_pos.le, hnorm_sq]; exact hC u.val.val u.val.property)
          (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u))
    let S : zeroOutsideSubmodule E m s Ω →L[ℝ] EnergyCarrier E m s Ω :=
      LinearMap.mkContinuous
        { toFun := EnergyCarrier.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 fun v ↦ by
          rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg v)
          change ‖(⟨v⟩ : EnergyCarrier E m s Ω)‖ ^ 2 ≤ ‖v‖ ^ 2
          rw [hnorm_sq ⟨v⟩, ← sq_fracSeminorm]
          exact pow_le_pow_left₀ (fracSeminorm_nonneg _) (fracSeminorm_le _) 2
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (T.uniformContinuous.comp_cauchySeq hu)
    exact ⟨S v, (S.continuous.tendsto v).comp hv⟩
  let w : ℕ → EnergyCarrier E m s Ω := fun k ↦ ⟨(Real.sqrt (eb.eigval k))⁻¹ • eb.eigvec k⟩
  have hw_orth : Orthonormal ℝ w := ⟨fun k ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_sq]
    change ((Real.sqrt (eb.eigval k))⁻¹ • (eb.eigvec k).val).fracSeminormSq = 1
    rw [fracSeminormSq_smul, eb.fracSeminormSq_eigvec k, inv_pow,
      Real.sq_sqrt (eb.eigval_pos k).le, inv_mul_cancel₀ (eb.eigval_pos k).ne'],
    fun {j k} hjk ↦ by
      change ((Real.sqrt (eb.eigval j))⁻¹ • (eb.eigvec j).val).fracDirichletForm
        ((Real.sqrt (eb.eigval k))⁻¹ • (eb.eigvec k).val) = 0
      rw [fracDirichletForm_smul_left, fracDirichletForm_smul_right,
        eb.fracDirichletForm_eigvec_eq_zero_of_ne hjk, mul_zero, mul_zero]⟩
  have hw_bot : (Submodule.span ℝ (Set.range w))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have horth_all : ∀ k : ℕ, (eb.eigvec k).val.fracDirichletForm u.val.val = 0 := fun k ↦ by
      have hk : ⟪w k, u⟫_ℝ = 0 := hu (w k) (Submodule.subset_span ⟨k, rfl⟩)
      change ((Real.sqrt (eb.eigval k))⁻¹ • (eb.eigvec k).val).fracDirichletForm u.val.val = 0 at hk
      rw [fracDirichletForm_smul_left] at hk
      exact (mul_eq_zero.mp hk).resolve_left
        (inv_ne_zero (Real.sqrt_pos.mpr (eb.eigval_pos k)).ne')
    have hrepr : eb.basis.repr (toL2DomainCLM E m s Ω u.val) = 0 := by
      ext k; rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
      have heig := eb.dirichlet_eigvec k u.val; rw [horth_all k] at heig
      exact (mul_eq_zero.mp heig.symm).resolve_left (eb.eigval_pos k).ne'
    have hL2 : toL2DomainCLM E m s Ω u.val = 0 := eb.basis.repr.map_eq_zero_iff.mp hrepr
    exact energyCarrier_val_injective (toL2DomainCLM_injective_all (hL2.trans (map_zero _).symm))
  let hbE : HilbertBasis ℕ ℝ (EnergyCarrier E m s Ω) :=
    HilbertBasis.mkOfOrthogonalEqBot hw_orth hw_bot
  have hparseval := hbE.hasSum_inner_mul_inner ⟨φ⟩ ⟨φ⟩
  have hself : ⟪(⟨φ⟩ : EnergyCarrier E m s Ω), ⟨φ⟩⟫_ℝ = φ.val.fracSeminormSq :=
    (fracSeminormSq_eq_fracDirichletForm φ.val).symm
  rw [hself] at hparseval; refine hparseval.congr_fun fun k ↦ ?_
  have hinner : ⟪(⟨φ⟩ : EnergyCarrier E m s Ω), hbE k⟫_ℝ =
      Real.sqrt (eb.eigval k) * ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ := by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    change φ.val.fracDirichletForm ((Real.sqrt (eb.eigval k))⁻¹ • (eb.eigvec k).val) = _
    rw [fracDirichletForm_smul_right, fracDirichletForm_symm, eb.dirichlet_eigvec k φ,
      real_inner_comm]
    have hpos := eb.eigval_pos k
    calc (Real.sqrt (eb.eigval k))⁻¹ * (eb.eigval k * ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ)
        = ((Real.sqrt (eb.eigval k))⁻¹ * (Real.sqrt (eb.eigval k) * Real.sqrt (eb.eigval k))) *
            ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ := by
          rw [Real.mul_self_sqrt hpos.le, mul_assoc]
      _ = Real.sqrt (eb.eigval k) * ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]
  rw [real_inner_comm ⟨φ⟩ (hbE k), hinner]
  have hsq := Real.mul_self_sqrt (eb.eigval_pos k).le; nlinarith
end EigenbasisAPI

section GalerkinProjections
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {s : ℝ} {Ω : Set E}

/-- The `M`-mode Galerkin spectral subspace spanned by `{eb.eigvec 0, …, eb.eigvec (M - 1)}`. -/
def galerkinSubmodule (eb : DirichletEigenbasis E m s Ω) (M : ℕ) :
    Submodule ℝ (zeroOutsideSubmodule E m s Ω) :=
  Submodule.span ℝ (Set.image eb.eigvec (Finset.range M))

/-- Definitional formula for `DirichletEigenbasis.galerkinSubmodule`. -/
theorem galerkinSubmodule_def (eb : DirichletEigenbasis E m s Ω) (M : ℕ) :
    eb.galerkinSubmodule M = Submodule.span ℝ (Set.image eb.eigvec (Finset.range M)) := by rfl

/-- For `k < M`, `eb.eigvec k` belongs to `eb.galerkinSubmodule M`. -/
theorem eigvec_mem_galerkinSubmodule (eb : DirichletEigenbasis E m s Ω) {k M : ℕ} (hk : k < M) :
    eb.eigvec k ∈ eb.galerkinSubmodule M :=
  Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩

private theorem inner_sum_basis_eq (eb : DirichletEigenbasis E m s Ω) (s₀ : Finset ℕ)
    (c : ℕ → ℝ) (k : ℕ) :
    ⟪∑ j ∈ s₀, c j • eb.basis j, eb.basis k⟫_ℝ = if k ∈ s₀ then c k else 0 := by
  classical rw [sum_inner]
  have hcongr : ∀ j ∈ s₀, ⟪c j • eb.basis j, eb.basis k⟫_ℝ = if j = k then c j else 0 :=
    fun j _ ↦ by
      rw [inner_smul_left, orthonormal_iff_ite.mp eb.basis.orthonormal j k, RCLike.conj_to_real]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' s₀ k]

private theorem norm_sum_l2_basis_sq (eb : DirichletEigenbasis E m s Ω) (s₀ : Finset ℕ)
    (c : ℕ → ℝ) : ‖∑ k ∈ s₀, c k • eb.basis k‖ ^ 2 = ∑ k ∈ s₀, (c k) ^ 2 := by
  classical
  induction s₀ using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← real_inner_self_eq_norm_sq]
    have horth : ⟪∑ k ∈ t, c k • eb.basis k, c a • eb.basis a⟫_ℝ = 0 := by
      rw [inner_smul_right, eb.inner_sum_basis_eq t c a]; simp [ha]
    rw [inner_add_left, inner_add_right, inner_add_right, horth,
      real_inner_comm (∑ k ∈ t, c k • eb.basis k) (c a • eb.basis a), horth, add_zero, zero_add,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ih, norm_smul,
      eb.basis.orthonormal.1 a, mul_one, Real.norm_eq_abs, sq_abs]

private theorem sum_sq_inner_basis_le (eb : DirichletEigenbasis E m s Ω) (s₀ : Finset ℕ)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ∑ k ∈ s₀, ⟪g, eb.basis k⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 := by
  have hhas : HasSum (fun k : ℕ ↦ ⟪g, eb.basis k⟫_ℝ ^ 2) (‖g‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (eb.basis _) g, sq] using
      eb.basis.hasSum_inner_mul_inner g g
  exact sum_le_hasSum s₀ (fun _ _ ↦ sq_nonneg _) hhas

/-- The `M`-mode spectral orthogonal projection on `L²(Ω; ℝ^m)` onto the span of
`{eb.basis 0, …, eb.basis (M - 1)}`. -/
def galerkinL2Proj (eb : DirichletEigenbasis E m s Ω) (M : ℕ) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun g := ∑ k ∈ Finset.range M, ⟪g, eb.basis k⟫_ℝ • eb.basis k
      map_add' g₁ g₂ := by simp [inner_add_left, add_smul, Finset.sum_add_distrib]
      map_smul' c g := by simp [inner_smul_left, mul_smul, Finset.smul_sum] }
    1 fun g ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg g)
      change ‖∑ k ∈ Finset.range M, ⟪g, eb.basis k⟫_ℝ • eb.basis k‖ ^ 2 ≤ ‖g‖ ^ 2
      rw [eb.norm_sum_l2_basis_sq]; exact eb.sum_sq_inner_basis_le (Finset.range M) g

/-- Definitional formula for `DirichletEigenbasis.galerkinL2Proj` on elements. -/
theorem galerkinL2Proj_def (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    eb.galerkinL2Proj M g = ∑ k ∈ Finset.range M, ⟪g, eb.basis k⟫_ℝ • eb.basis k := by rfl

@[simp, grind =] theorem galerkinL2Proj_zero (eb : DirichletEigenbasis E m s Ω) :
    eb.galerkinL2Proj 0 = 0 := by ext g; simp [galerkinL2Proj_def]

/-- Squared `L²` norm formula `‖eb.galerkinL2Proj M g‖ ^ 2 = ∑ k ∈ range M, ⟪g, eb.basis k⟫²`. -/
theorem norm_galerkinL2Proj_sq (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ‖eb.galerkinL2Proj M g‖ ^ 2 = ∑ k ∈ Finset.range M, ⟪g, eb.basis k⟫_ℝ ^ 2 := by
  rw [galerkinL2Proj_def, eb.norm_sum_l2_basis_sq]

/-- Contraction bound `‖eb.galerkinL2Proj M g‖ ≤ ‖g‖`. -/
theorem norm_galerkinL2Proj_le (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) : ‖eb.galerkinL2Proj M g‖ ≤ ‖g‖ :=
  le_of_sq_le_sq
    ((eb.norm_galerkinL2Proj_sq M g).trans_le (eb.sum_sq_inner_basis_le (Finset.range M) g))
    (norm_nonneg g)

private theorem fracDirichletForm_sum_eigvec_left (eb : DirichletEigenbasis E m s Ω)
    (s₀ : Finset ℕ) (c : ℕ → ℝ) (v : zeroOutsideSubmodule E m s Ω) :
    (∑ k ∈ s₀, c k • eb.eigvec k : zeroOutsideSubmodule E m s Ω).val.fracDirichletForm v.val =
      ∑ k ∈ s₀, c k * eb.eigval k * ⟪eb.basis k, toL2DomainCLM E m s Ω v⟫_ℝ := by
  classical
  induction s₀ using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (c a • (eb.eigvec a).val + (∑ k ∈ t, c k • eb.eigvec k).val).fracDirichletForm v.val = _
    rw [fracDirichletForm_add_left, fracDirichletForm_smul_left, eb.dirichlet_eigvec a v, ih,
      mul_assoc]

private theorem fracSeminormSq_sum_eigvec (eb : DirichletEigenbasis E m s Ω) (s₀ : Finset ℕ)
    (c : ℕ → ℝ) :
    (∑ k ∈ s₀, c k • eb.eigvec k : zeroOutsideSubmodule E m s Ω).val.fracSeminormSq =
      ∑ k ∈ s₀, eb.eigval k * (c k) ^ 2 := by
  rw [fracSeminormSq_eq_fracDirichletForm, eb.fracDirichletForm_sum_eigvec_left]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hL2 : toL2DomainCLM E m s Ω (∑ j ∈ s₀, c j • eb.eigvec j) = ∑ j ∈ s₀, c j • eb.basis j := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, eb.toL2_eigvec j]
  rw [hL2, real_inner_comm, eb.inner_sum_basis_eq s₀ c k]; simp [hk]; ring

private theorem fracSeminormSq_sub_of_cross {u p : zeroOutsideSubmodule E m s Ω}
    (hcross : p.val.fracDirichletForm u.val = p.val.fracSeminormSq) :
    (u - p).val.fracSeminormSq = u.val.fracSeminormSq - p.val.fracSeminormSq := by
  have hsub : (u - p).val = u.val + (-1 : ℝ) • p.val := by
    rw [Submodule.coe_sub, sub_eq_add_neg, neg_one_smul]
  rw [hsub, fracSeminormSq_eq_fracDirichletForm, fracDirichletForm_add_left,
    fracDirichletForm_add_right, fracDirichletForm_add_right, fracDirichletForm_smul_left,
    fracDirichletForm_smul_right, fracDirichletForm_smul_left, fracDirichletForm_smul_right,
    fracDirichletForm_symm u.val p.val, ← fracSeminormSq_eq_fracDirichletForm u.val,
    ← fracSeminormSq_eq_fracDirichletForm p.val, hcross]; ring

private theorem galerkinRawSum_sub_fracSeminormSq (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    (φ - ∑ k ∈ Finset.range M,
        ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ • eb.eigvec k).val.fracSeminormSq =
      φ.val.fracSeminormSq -
        (∑ k ∈ Finset.range M, ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ • eb.eigvec k :
          zeroOutsideSubmodule E m s Ω).val.fracSeminormSq :=
  fracSeminormSq_sub_of_cross <| by
    rw [eb.fracDirichletForm_sum_eigvec_left, eb.fracSeminormSq_sum_eigvec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [real_inner_comm (eb.basis k)]; ring

private theorem norm_galerkinRawSum_le (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    ‖(∑ k ∈ Finset.range M, ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ • eb.eigvec k :
        zeroOutsideSubmodule E m s Ω)‖ ≤ ‖φ‖ := by
  let p : zeroOutsideSubmodule E m s Ω :=
    ∑ k ∈ Finset.range M, ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ • eb.eigvec k
  have hL2_eq : toL2DomainCLM E m s Ω p = eb.galerkinL2Proj M (toL2DomainCLM E m s Ω φ) := by
    rw [galerkinL2Proj_def, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, eb.toL2_eigvec k]
  have hL2_le : ‖toL2DomainCLM E m s Ω p‖ ^ 2 ≤ ‖toL2DomainCLM E m s Ω φ‖ ^ 2 := by
    rw [hL2_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (eb.norm_galerkinL2Proj_le M _) 2
  have hsem_le : p.val.fracSeminormSq ≤ φ.val.fracSeminormSq := by
    linarith [fracSeminormSq_nonneg (φ - p).val, eb.galerkinRawSum_sub_fracSeminormSq M φ]
  refine le_of_sq_le_sq ?_ (norm_nonneg φ)
  rw [norm_sq_eq_fracSeminormSq_add_toL2DomainCLM p,
    norm_sq_eq_fracSeminormSq_add_toL2DomainCLM φ]; linarith

/-- The `M`-mode Galerkin spectral projection on `zeroOutsideSubmodule E m s Ω`, mapping `φ` to
`∑ k ∈ Finset.range M, ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ • eb.eigvec k`. -/
def galerkinProj (eb : DirichletEigenbasis E m s Ω) (M : ℕ) :
    zeroOutsideSubmodule E m s Ω →L[ℝ] zeroOutsideSubmodule E m s Ω :=
  LinearMap.mkContinuous
    { toFun φ := ∑ k ∈ Finset.range M, ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ • eb.eigvec k
      map_add' φ₁ φ₂ := by simp [map_add, inner_add_left, add_smul, Finset.sum_add_distrib]
      map_smul' c φ := by simp [map_smul, inner_smul_left, mul_smul, Finset.smul_sum] }
    1 fun φ ↦ by rw [one_mul]; exact eb.norm_galerkinRawSum_le M φ

/-- Definitional formula for `DirichletEigenbasis.galerkinProj` on elements. -/
theorem galerkinProj_def (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    eb.galerkinProj M φ =
      ∑ k ∈ Finset.range M, ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ • eb.eigvec k := by rfl

@[simp, grind =] theorem galerkinProj_zero (eb : DirichletEigenbasis E m s Ω) :
    eb.galerkinProj 0 = 0 := by ext φ; simp [galerkinProj_def]

/-- `eb.galerkinProj M φ` takes values in `eb.galerkinSubmodule M`. -/
theorem galerkinProj_mem_galerkinSubmodule (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) : eb.galerkinProj M φ ∈ eb.galerkinSubmodule M := by
  rw [galerkinProj_def]
  exact Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (eb.eigvec_mem_galerkinSubmodule (Finset.mem_range.mp hk))

@[simp, grind =] theorem toL2DomainCLM_galerkinProj (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    toL2DomainCLM E m s Ω (eb.galerkinProj M φ) =
      eb.galerkinL2Proj M (toL2DomainCLM E m s Ω φ) := by
  rw [galerkinProj_def, galerkinL2Proj_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, eb.toL2_eigvec k]

/-- `eb.galerkinProj M` fixes `eb.eigvec j` for every `j < M`. -/
theorem galerkinProj_eigvec_of_lt (eb : DirichletEigenbasis E m s Ω) {j M : ℕ} (hj : j < M) :
    eb.galerkinProj M (eb.eigvec j) = eb.eigvec j := by
  classical rw [galerkinProj_def, eb.toL2_eigvec j]
  have hcongr : ∀ k ∈ Finset.range M, ⟪eb.basis j, eb.basis k⟫_ℝ • eb.eigvec k =
      if j = k then eb.eigvec k else 0 := fun k _ ↦ by
    rw [orthonormal_iff_ite.mp eb.basis.orthonormal j k]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq (Finset.range M) j]; simp [hj]

/-- `eb.galerkinProj M` acts as the identity on `eb.galerkinSubmodule M`. -/
theorem galerkinProj_eq_self_of_mem (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    {ψ : zeroOutsideSubmodule E m s Ω} (hψ : ψ ∈ eb.galerkinSubmodule M) :
    eb.galerkinProj M ψ = ψ := by
  have hle : eb.galerkinSubmodule M ≤
      LinearMap.eqLocus (eb.galerkinProj M).toLinearMap LinearMap.id := by
    rw [galerkinSubmodule_def, Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
    exact eb.galerkinProj_eigvec_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hk))
  exact hle hψ

@[simp, grind =] theorem galerkinProj_idem (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    eb.galerkinProj M (eb.galerkinProj M φ) = eb.galerkinProj M φ :=
  eb.galerkinProj_eq_self_of_mem M (eb.galerkinProj_mem_galerkinSubmodule M φ)

@[simp, grind =] theorem galerkinL2Proj_idem (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    eb.galerkinL2Proj M (eb.galerkinL2Proj M g) = eb.galerkinL2Proj M g := by
  rw [galerkinL2Proj_def, galerkinL2Proj_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [eb.inner_sum_basis_eq (Finset.range M) _ k]; simp [Finset.mem_range.mp hk]

/-- **Galerkin `L²`-orthogonality**: `eb.galerkinL2Proj M g - g` is orthogonal in `L²(Ω; ℝ^m)` to
`toL2DomainCLM E m s Ω ψ` for every `ψ ∈ eb.galerkinSubmodule M`. -/
theorem inner_galerkinL2Proj_sub_eq_zero (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    {ψ : zeroOutsideSubmodule E m s Ω} (hψ : ψ ∈ eb.galerkinSubmodule M) :
    ⟪eb.galerkinL2Proj M g - g, toL2DomainCLM E m s Ω ψ⟫_ℝ = 0 := by
  have hle : eb.galerkinSubmodule M ≤
      LinearMap.ker ((innerSL ℝ (eb.galerkinL2Proj M g - g)).comp
        (toL2DomainCLM E m s Ω)).toLinearMap := by
    rw [galerkinSubmodule_def, Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
    change ⟪eb.galerkinL2Proj M g - g, toL2DomainCLM E m s Ω (eb.eigvec k)⟫_ℝ = 0
    rw [eb.toL2_eigvec k, inner_sub_left, galerkinL2Proj_def,
      eb.inner_sum_basis_eq (Finset.range M) _ k]; simp [Finset.mem_coe.mp hk]
  exact hle hψ

/-- `L²` contraction `‖toL2DomainCLM (eb.galerkinProj M φ)‖ ≤ ‖toL2DomainCLM φ‖`. -/
theorem norm_toL2DomainCLM_galerkinProj_le (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    ‖toL2DomainCLM E m s Ω (eb.galerkinProj M φ)‖ ≤ ‖toL2DomainCLM E m s Ω φ‖ := by
  rw [eb.toL2DomainCLM_galerkinProj M φ]; exact eb.norm_galerkinL2Proj_le M _

/-- Exact spectral sum formula for `(eb.galerkinProj M φ).1.fracSeminormSq`. -/
theorem fracSeminormSq_galerkinProj (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    (eb.galerkinProj M φ).val.fracSeminormSq =
      ∑ k ∈ Finset.range M, eb.eigval k * ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ ^ 2 := by
  rw [galerkinProj_def]; exact eb.fracSeminormSq_sum_eigvec (Finset.range M) _

/-- Pythagorean identity for `(φ - eb.galerkinProj M φ).1.fracSeminormSq`. -/
theorem fracSeminormSq_sub_galerkinProj (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    (φ - eb.galerkinProj M φ).val.fracSeminormSq =
      φ.val.fracSeminormSq - (eb.galerkinProj M φ).val.fracSeminormSq := by
  rw [galerkinProj_def]; exact eb.galerkinRawSum_sub_fracSeminormSq M φ

/-- Contraction `(eb.galerkinProj M φ).1.fracSeminormSq ≤ φ.1.fracSeminormSq`. -/
theorem fracSeminormSq_galerkinProj_le (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    (eb.galerkinProj M φ).val.fracSeminormSq ≤ φ.val.fracSeminormSq := by
  linarith [fracSeminormSq_nonneg (φ - eb.galerkinProj M φ).val,
    eb.fracSeminormSq_sub_galerkinProj M φ]

/-- Fractional-seminorm contraction `(eb.galerkinProj M φ).1.fracSeminorm ≤ φ.1.fracSeminorm`. -/
theorem fracSeminorm_galerkinProj_le (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    (eb.galerkinProj M φ).val.fracSeminorm ≤ φ.val.fracSeminorm := by
  rw [fracSeminorm_def, fracSeminorm_def]
  exact Real.sqrt_le_sqrt (eb.fracSeminormSq_galerkinProj_le M φ)

/-- Full `H̃^s(Ω; ℝ^m)` norm contraction `‖eb.galerkinProj M φ‖ ≤ ‖φ‖`. -/
theorem norm_galerkinProj_le (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) : ‖eb.galerkinProj M φ‖ ≤ ‖φ‖ := by
  rw [galerkinProj_def]; exact eb.norm_galerkinRawSum_le M φ

/-- Strong convergence `eb.galerkinL2Proj M g → g` in `L²(Ω; ℝ^m)` as `M → ∞`. -/
theorem tendsto_galerkinL2Proj (eb : DirichletEigenbasis E m s Ω)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    Tendsto (fun M : ℕ ↦ eb.galerkinL2Proj M g) atTop (𝓝 g) := by
  have hhas : HasSum (fun k : ℕ ↦ ⟪g, eb.basis k⟫_ℝ • eb.basis k) g := by
    simpa only [HilbertBasis.repr_apply_apply, real_inner_comm (eb.basis _) g] using
      eb.basis.hasSum_repr g
  exact hhas.tendsto_sum_nat

/-- Strong convergence `eb.galerkinProj M φ → φ` in `zeroOutsideSubmodule E m s Ω` as `M → ∞`
on bounded domains with nontrivial `E` and `0 < s`. -/
theorem tendsto_galerkinProj [Nontrivial E] (hs : 0 < s) (hΩ_bdd : Bornology.IsBounded Ω)
    (eb : DirichletEigenbasis E m s Ω) (φ : zeroOutsideSubmodule E m s Ω) :
    Tendsto (fun M : ℕ ↦ eb.galerkinProj M φ) atTop (𝓝 φ) := by
  have hsem_lim : Tendsto (fun M : ℕ ↦ (φ -
      eb.galerkinProj M φ).val.fracSeminormSq) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := φ.val.fracSeminormSq)).sub
      (eb.hasSum_eigval_mul_sq_inner hs hΩ_bdd φ).tendsto_sum_nat
    rw [sub_self] at hsub
    exact hsub.congr fun M ↦ by
      rw [eb.fracSeminormSq_sub_galerkinProj M φ, eb.fracSeminormSq_galerkinProj M φ]
  have hL2_lim : Tendsto (fun M : ℕ ↦ ‖toL2DomainCLM E m s Ω (φ - eb.galerkinProj M φ)‖ ^ 2)
      atTop (𝓝 0) := by
    have hsq := (tendsto_iff_norm_sub_tendsto_zero.mp
      (eb.tendsto_galerkinL2Proj (toL2DomainCLM E m s Ω φ))).pow 2
    rw [zero_pow (by norm_num)] at hsq
    exact hsq.congr fun M ↦ by rw [map_sub, eb.toL2DomainCLM_galerkinProj M φ, norm_sub_rev]
  have hnorm_sq_lim : Tendsto (fun M : ℕ ↦ ‖φ - eb.galerkinProj M φ‖ ^ 2) atTop (𝓝 0) := by
    simpa only [add_zero] using (hsem_lim.add hL2_lim).congr fun M ↦
      (norm_sq_eq_fracSeminormSq_add_toL2DomainCLM (φ - eb.galerkinProj M φ)).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun M : ℕ ↦ Real.sqrt (‖φ - eb.galerkinProj M φ‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
  exact hsqrt.congr fun M ↦ by rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

private theorem inner_toL2_sub_galerkinProj_basis (eb : DirichletEigenbasis E m s Ω) (M k : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    ⟪toL2DomainCLM E m s Ω (φ - eb.galerkinProj M φ), eb.basis k⟫_ℝ =
      if k < M then 0 else ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ := by
  rw [map_sub, inner_sub_left, eb.toL2DomainCLM_galerkinProj M φ, galerkinL2Proj_def,
    eb.inner_sum_basis_eq (Finset.range M) _ k]; by_cases hk : k < M <;> simp [hk]

/-- **Quantitative `L²` Galerkin remainder bound in fractional seminorm**:
`‖toL2DomainCLM (φ - eb.galerkinProj M φ)‖ ≤ (√(eb.eigval M))⁻¹ * φ.1.fracSeminorm`. -/
theorem norm_toL2DomainCLM_sub_galerkinProj_le_fracSeminorm
    (eb : DirichletEigenbasis E m s Ω) (M : ℕ) (φ : zeroOutsideSubmodule E m s Ω) :
    ‖toL2DomainCLM E m s Ω (φ - eb.galerkinProj M φ)‖ ≤
      (Real.sqrt (eb.eigval M))⁻¹ * φ.val.fracSeminorm := by
  set r := toL2DomainCLM E m s Ω (φ - eb.galerkinProj M φ)
  have hr_hasSum : HasSum (fun k : ℕ ↦ ⟪r, eb.basis k⟫_ℝ ^ 2) (‖r‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (eb.basis _) r, sq] using
      eb.basis.hasSum_inner_mul_inner r r
  have hfin_le : ∀ s₀ : Finset ℕ,
      ∑ k ∈ s₀, ⟪r, eb.basis k⟫_ℝ ^ 2 ≤ (eb.eigval M)⁻¹ * φ.val.fracSeminormSq := fun s₀ ↦ by
    classical let N : ℕ := s₀.sup id + 1
    have hs₀_sub : s₀ ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have h1 : ∑ k ∈ s₀, ⟪r, eb.basis k⟫_ℝ ^ 2 ≤ ∑ k ∈ Finset.range N, ⟪r, eb.basis k⟫_ℝ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs₀_sub fun _ _ _ ↦ sq_nonneg _
    have hterm : ∀ k ∈ Finset.range N,
        eb.eigval M * ⟪r, eb.basis k⟫_ℝ ^ 2 ≤
          eb.eigval k * ⟪toL2DomainCLM E m s Ω φ, eb.basis k⟫_ℝ ^ 2 := fun k _ ↦ by
      rw [eb.inner_toL2_sub_galerkinProj_basis M k φ]; by_cases hk : k < M
      · simp only [hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]; exact mul_nonneg (eb.eigval_pos k).le (sq_nonneg _)
      · simp only [hk, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (eb.eigval_mono (not_lt.mp hk)) (sq_nonneg _)
    have hmul_le : eb.eigval M * ∑ k ∈ Finset.range N, ⟪r, eb.basis k⟫_ℝ ^ 2 ≤
        φ.val.fracSeminormSq :=
      (Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum hterm) |>.trans_eq
        (eb.fracSeminormSq_galerkinProj N φ).symm |>.trans (eb.fracSeminormSq_galerkinProj_le N φ)
    have hinv := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr (eb.eigval_pos M).le)
    rw [← mul_assoc, inv_mul_cancel₀ (eb.eigval_pos M).ne', one_mul] at hinv; exact h1.trans hinv
  refine le_of_sq_le_sq ?_
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (fracSeminorm_nonneg φ.val))
  rw [mul_pow, inv_pow, Real.sq_sqrt (eb.eigval_pos M).le, sq_fracSeminorm]
  exact hasSum_le_of_sum_le hr_hasSum hfin_le

/-- **Quantitative `L²` Galerkin remainder bound in `H̃^s` norm**:
`‖toL2DomainCLM (φ - eb.galerkinProj M φ)‖ ≤ (√(eb.eigval M))⁻¹ * ‖φ‖`. -/
theorem norm_toL2DomainCLM_sub_galerkinProj_le (eb : DirichletEigenbasis E m s Ω) (M : ℕ)
    (φ : zeroOutsideSubmodule E m s Ω) :
    ‖toL2DomainCLM E m s Ω (φ - eb.galerkinProj M φ)‖ ≤ (Real.sqrt (eb.eigval M))⁻¹ * ‖φ‖ :=
  (eb.norm_toL2DomainCLM_sub_galerkinProj_le_fracSeminorm M φ).trans
    (mul_le_mul_of_nonneg_left (fracSeminorm_le φ.val) (inv_nonneg.mpr (Real.sqrt_nonneg _)))

/-- Predecessor-indexed quantitative `L²` Galerkin remainder bound for `1 ≤ M`:
`‖toL2DomainCLM (φ - eb.galerkinProj M φ)‖ ≤ (√(eb.eigval (M - 1)))⁻¹ * ‖φ‖`. -/
theorem norm_toL2DomainCLM_sub_galerkinProj_le_pred (eb : DirichletEigenbasis E m s Ω) {M : ℕ}
    (hM : 1 ≤ M) (φ : zeroOutsideSubmodule E m s Ω) :
    ‖toL2DomainCLM E m s Ω (φ - eb.galerkinProj M φ)‖ ≤ (Real.sqrt (eb.eigval (M - 1)))⁻¹ * ‖φ‖ :=
  (eb.norm_toL2DomainCLM_sub_galerkinProj_le M φ).trans <| mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr (eb.eigval_pos (M - 1)))
      (Real.sqrt_le_sqrt (eb.eigval_mono (Nat.sub_lt hM zero_lt_one).le))) (norm_nonneg φ)
end GalerkinProjections
end DirichletEigenbasis

section Witnesses
/-- Concrete variational fractional Dirichlet eigenbasis on the unit interval
`Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1` at `s = 1 / 2` and target multiplicity `m = 1`. -/
def unitIntervalDirichletEigenbasis :
    DirichletEigenbasis (EuclideanSpace ℝ (Fin 1)) 1 (1 / 2)
      (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  dirichletEigenbasis (le_refl 1) (by norm_num) isOpen_ball
    (nonempty_ball.mpr zero_lt_one) isBounded_ball

/-- Definitional formula for `unitIntervalDirichletEigenbasis`. -/
theorem unitIntervalDirichletEigenbasis_def :
    unitIntervalDirichletEigenbasis =
      dirichletEigenbasis (E := EuclideanSpace ℝ (Fin 1)) (le_refl 1) (by norm_num)
        isOpen_ball (nonempty_ball.mpr zero_lt_one) isBounded_ball := by rfl

/-- Domain-authentic positive witness exercising `unitIntervalDirichletEigenbasis`: strictly
positive divergent eigenvalues, Parseval's identity, Galerkin contraction, strong convergence, and
quantitative `L²` tail decay on a nonzero element of `zeroOutsideSubmodule`. -/
theorem unitIntervalDirichletEigenbasis_spec :
    (∀ k : ℕ, 0 < unitIntervalDirichletEigenbasis.eigval k) ∧
    Tendsto unitIntervalDirichletEigenbasis.eigval atTop atTop ∧
    ∃ φ : zeroOutsideSubmodule (EuclideanSpace ℝ (Fin 1)) 1 (1 / 2)
        (ball (0 : EuclideanSpace ℝ (Fin 1)) 1),
      φ ≠ 0 ∧
      HasSum (fun k : ℕ ↦ unitIntervalDirichletEigenbasis.eigval k *
        ⟪toL2DomainCLM (EuclideanSpace ℝ (Fin 1)) 1 (1 / 2) (ball 0 1) φ,
          unitIntervalDirichletEigenbasis.basis k⟫_ℝ ^ 2) φ.val.fracSeminormSq ∧
      Tendsto (fun M : ℕ ↦ unitIntervalDirichletEigenbasis.galerkinProj M φ) atTop (𝓝 φ) ∧
      ∀ M : ℕ, ‖toL2DomainCLM (EuclideanSpace ℝ (Fin 1)) 1 (1 / 2) (ball 0 1)
          (φ - unitIntervalDirichletEigenbasis.galerkinProj M φ)‖ ≤
        (Real.sqrt (unitIntervalDirichletEigenbasis.eigval M))⁻¹ * ‖φ‖ := by
  let eb := unitIntervalDirichletEigenbasis
  obtain ⟨u, hu_mem, hu_ne⟩ := exists_nonzero_mem_zeroOutsideSubmodule
    (E := EuclideanSpace ℝ (Fin 1)) (s := 1 / 2) (le_refl 1) isOpen_ball
    (nonempty_ball.mpr zero_lt_one)
  let φ : zeroOutsideSubmodule (EuclideanSpace ℝ (Fin 1)) 1 (1 / 2) (ball 0 1) := ⟨u, hu_mem⟩
  exact ⟨eb.eigval_pos, eb.eigval_tendsto, φ, fun h ↦ hu_ne (congrArg Subtype.val h),
    eb.hasSum_eigval_mul_sq_inner (by norm_num) isBounded_ball φ,
    eb.tendsto_galerkinProj (by norm_num) isBounded_ball φ,
    fun M ↦ eb.norm_toL2DomainCLM_sub_galerkinProj_le M φ⟩

/-- **Sharpness of `Ω.Nonempty`**: no `DirichletEigenbasis` exists on the empty domain `Ω = ∅`,
since `Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict ∅)` is trivial and admits no unit vector. -/
theorem not_nonempty_dirichletEigenbasis_empty (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : ℕ) (s : ℝ) : ¬ Nonempty (DirichletEigenbasis E m s ∅) := by
  rintro ⟨eb⟩; have h1 : ‖eb.basis 0‖ = 1 := eb.basis.orthonormal.1 0
  have hzero : eb.basis 0 = 0 := Lp.ext (by simp [Filter.EventuallyEq])
  rw [hzero, norm_zero] at h1; norm_num at h1

/-- **Sharpness of `1 ≤ m`**: no `DirichletEigenbasis` exists when `m = 0`, since
`EuclideanSpace ℝ (Fin 0)` is trivial and `Lp (EuclideanSpace ℝ (Fin 0)) 2 (volume.restrict Ω)`
admits no unit vector. -/
theorem not_nonempty_dirichletEigenbasis_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (Ω : Set E) : ¬ Nonempty (DirichletEigenbasis E 0 s Ω) := by
  rintro ⟨eb⟩; have h1 : ‖eb.basis 0‖ = 1 := eb.basis.orthonormal.1 0
  have hzero : eb.basis 0 = 0 := Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _)
  rw [hzero, norm_zero] at h1; norm_num at h1
end Witnesses
end FractionalSobolev.VecFracSobolev
