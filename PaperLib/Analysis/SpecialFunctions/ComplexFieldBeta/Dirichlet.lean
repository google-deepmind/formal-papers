module

public import PaperLib.Analysis.SpecialFunctions.ComplexFieldBeta.Beta

import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Complex-Field Dirichlet Integrals

This module develops the Gelfand–Graev–Retakh complex-field Dirichlet integrand and integral
`Complex.dirichletC` on `Complex.FieldExponent`, its sharp integrability criterion in every
positive dimension, its exact `ENNReal` norm integral, its closed-form Gamma-quotient evaluation,
and its rescaled and `Fin.snoc`-split variants:

1. **Complex-field Dirichlet integrand and integral (`Complex.dirichletCIntegrand`,
   `Complex.dirichletC`)**:
   $$D_n^{\mathbb{C}}(\mathbf{a}_0, \dots, \mathbf{a}_n) := \int_{\mathbb{C}^n}
   \left(\prod_{j=0}^{n-1} t_j^{\mathbf{a}_j - \mathbf{1}}\right)
   \left(1 - \sum_{j=0}^{n-1} t_j\right)^{\mathbf{a}_n - \mathbf{1}}\,\mathrm{d}t,$$
   together with its `n = 0` and `n = 1` evaluations (`dirichletC_zero`, `dirichletC_one`),
   conjugation symmetry (`dirichletC_conj`), measurability (`measurable_dirichletCIntegrand`),
   modulus formula (`norm_dirichletCIntegrand_eq`), and `Fin.snoc` splitting
   (`dirichletCIntegrand_snoc`).
2. **Sharp integrability criterion (`integrable_dirichletCIntegrand`,
   `integrable_dirichletCIntegrand_iff`)**:
   unconditional integrability in dimension `n = 0`, sufficiency of
   `(∀ j, 0 < (α j).floor) ∧ (∑ j, α j).floor < 1` in all dimensions `n` (via Tonelli and
   `lintegral_norm_fieldPow_mul_sub_eq`), and necessity in every positive dimension `0 < n`
   (`not_integrable_dirichletCIntegrand_of_not_floor_pos`,
   `not_integrable_dirichletCIntegrand_of_one_le_floor_sum`).
3. **Exact `ENNReal` norm integral and Gamma-quotient evaluation
   (`lintegral_norm_dirichletCIntegrand_eq`, `dirichletC_eq`)**:
   for `0 < (α j).floor` and `(∑ j, α j).floor < 1`,
   `dirichletC α = (π : ℂ) ^ n * (∏ j, gammaC (α j)) / gammaC (∑ j, α j)`,
   proved by induction on `n` via `volume_preserving_piFinSuccAbove`, Fubini, and
   `integral_fieldPow_mul_sub_eq`, together with positivity on real weights
   (`dirichletC_ofComplex_real_pos`), the rescaled/translated variant for arbitrary `u : ℂ`
   (`integrable_dirichletCIntegrand_sub`, `integral_dirichletCIntegrand_sub`), and the
   iterated/product `Fin.snoc` forms (`dirichletC_snoc_snoc`,
   `integrable_dirichletCIntegrand_prod_snoc`, `integral_dirichletCIntegrand_prod_snoc`,
   `integral_dirichletCIntegrand_snoc`, `integral_dirichletCIntegrand_snoc_symm`).
4. **Non-vacuity and sharpness witnesses**: concrete `n = 2` evaluation with nonzero angular spin
   (`dirichletC_two_witness`) and `n = 2` divergence witnesses at the sum-to-one boundary
   (`not_integrable_dirichletCIntegrand_two_boundary`) and vanishing-weight boundary
   (`not_integrable_dirichletCIntegrand_two_zero_coord`).

## Main declarations

- `Complex.dirichletCIntegrand`, `Complex.dirichletCIntegrand_def`,
  `Complex.dirichletCIntegrand_zero`, `Complex.dirichletCIntegrand_fin_two`,
  `Complex.dirichletCIntegrand_one`, `Complex.dirichletCIntegrand_conj`,
  `Complex.measurable_dirichletCIntegrand`, `Complex.norm_dirichletCIntegrand_eq`,
  `Complex.norm_dirichletCIntegrand_eq_dirichletCIntegrand_ofComplex`,
  `Complex.dirichletCIntegrand_snoc`:
  complex-field Dirichlet integrand and its algebraic/analytic API.
- `Complex.dirichletC`, `Complex.dirichletC_def`, `Complex.dirichletC_zero`,
  `Complex.dirichletC_one`, `Complex.dirichletC_conj`:
  complex-field Dirichlet integral and its base evaluations and conjugation symmetry.
- `Complex.integrable_dirichletCIntegrand_zero`, `Complex.integrable_dirichletCIntegrand`,
  `Complex.integrable_dirichletCIntegrand_iff`,
  `Complex.not_integrable_dirichletCIntegrand_of_not_floor_pos`,
  `Complex.not_integrable_dirichletCIntegrand_of_one_le_floor_sum`:
  sharp necessary and sufficient integrability criterion.
- `Complex.lintegral_norm_dirichletCIntegrand_eq`, `Complex.dirichletC_eq`,
  `Complex.dirichletC_ofComplex_real_pos`, `Complex.integrable_dirichletCIntegrand_sub`,
  `Complex.integral_dirichletCIntegrand_sub`, `Complex.dirichletC_snoc_snoc`,
  `Complex.integrable_dirichletCIntegrand_prod_snoc`,
  `Complex.integral_dirichletCIntegrand_prod_snoc`, `Complex.integral_dirichletCIntegrand_snoc`,
  `Complex.integral_dirichletCIntegrand_snoc_symm`:
  exact `ENNReal` norm integral, Gamma-quotient evaluation, and rescaled/`Fin.snoc` identities.
- `Complex.dirichletC_two_witness`, `Complex.not_integrable_dirichletCIntegrand_two_boundary`,
  `Complex.not_integrable_dirichletCIntegrand_two_zero_coord`:
  concrete non-vacuity and integrability-sharpness witnesses.

## Source correspondence

- I. M. Gelfand, M. I. Graev, and V. S. Retakh, *Hypergeometric functions over an arbitrary
  field*, Russian Math. Surveys 59 (2004), 831–905; G. E. Andrews, R. Askey, and R. Roy,
  *Special functions*, Cambridge University Press (1999), Theorem 1.8.6 (complex-field analogue).

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Complex-field Dirichlet integrand and integral -/

/-- The $n$-dimensional Gelfand–Graev–Retakh complex-field Dirichlet integrand
`(∏ j : Fin n, fieldPow (t j) (α j.castSucc - 1)) * fieldPow (1 - ∑ j, t j) (α (Fin.last n) - 1)`
on `Fin n → ℂ`. -/
noncomputable def dirichletCIntegrand {n : ℕ} (α : Fin (n + 1) → FieldExponent)
    (t : Fin n → ℂ) : ℂ :=
  (∏ j : Fin n, fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
    fieldPow (1 - ∑ j : Fin n, t j) (α (Fin.last n) - FieldExponent.unit)

/-- Unfolding identity for `Complex.dirichletCIntegrand`. -/
theorem dirichletCIntegrand_def {n : ℕ} (α : Fin (n + 1) → FieldExponent) (t : Fin n → ℂ) :
    dirichletCIntegrand α t =
      (∏ j : Fin n, fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
        fieldPow (1 - ∑ j : Fin n, t j) (α (Fin.last n) - FieldExponent.unit) :=
  rfl

/-- In dimension `0`, `Complex.dirichletCIntegrand` is identically `1`. -/
@[simp, grind =]
theorem dirichletCIntegrand_zero (α : Fin 1 → FieldExponent) (t : Fin 0 → ℂ) :
    dirichletCIntegrand α t = 1 := by
  simp [dirichletCIntegrand_def]

/-- Evaluation of `Complex.dirichletCIntegrand` in dimension `1` for an arbitrary parameter pair. -/
theorem dirichletCIntegrand_fin_two (α : Fin 2 → FieldExponent) (t : Fin 1 → ℂ) :
    dirichletCIntegrand α t = betaCIntegrand (α 0) (α 1) (t 0) := by
  rw [dirichletCIntegrand_def, betaCIntegrand_def]
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, Fin.castSucc_zero]
  rfl

/-- In dimension `1`, `Complex.dirichletCIntegrand ![α, β]` reduces to
`Complex.betaCIntegrand α β`. -/
@[simp, grind =]
theorem dirichletCIntegrand_one (α β : FieldExponent) (t : Fin 1 → ℂ) :
    dirichletCIntegrand ![α, β] t = betaCIntegrand α β (t 0) := by
  simpa using dirichletCIntegrand_fin_two ![α, β] t

/-- Conjugation symmetry:
`dirichletCIntegrand (fun j ↦ (α j).conj) (fun j ↦ starRingEnd ℂ (t j)) =
  dirichletCIntegrand α t`. -/
theorem dirichletCIntegrand_conj {n : ℕ} (α : Fin (n + 1) → FieldExponent) (t : Fin n → ℂ) :
    dirichletCIntegrand (fun j ↦ (α j).conj) (fun j ↦ starRingEnd ℂ (t j)) =
      dirichletCIntegrand α t := by
  rw [dirichletCIntegrand_def, dirichletCIntegrand_def]
  have hsum : 1 - ∑ j : Fin n, starRingEnd ℂ (t j) = starRingEnd ℂ (1 - ∑ j : Fin n, t j) := by
    simp
  rw [hsum, fieldPow_conj, FieldExponent.conj_sub, FieldExponent.conj_unit,
    FieldExponent.conj_conj]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fieldPow_conj, FieldExponent.conj_sub, FieldExponent.conj_unit, FieldExponent.conj_conj]

/-- Measurability of `t ↦ dirichletCIntegrand α t` on `Fin n → ℂ`. -/
theorem measurable_dirichletCIntegrand {n : ℕ} (α : Fin (n + 1) → FieldExponent) :
    Measurable (dirichletCIntegrand α) := by
  have h : dirichletCIntegrand α = fun t : Fin n → ℂ ↦
      (∏ j : Fin n, fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
        fieldPow (1 - ∑ j : Fin n, t j) (α (Fin.last n) - FieldExponent.unit) := rfl
  rw [h]
  exact (Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_fieldPow _).comp (continuous_apply j).measurable).mul
    ((measurable_fieldPow _).comp (measurable_const.sub
      (Finset.measurable_sum Finset.univ fun j _ ↦ (continuous_apply j).measurable)))

/-- Modulus of `dirichletCIntegrand α t` away from the coordinate and sum-to-one hyperplanes. -/
theorem norm_dirichletCIntegrand_eq {n : ℕ} (α : Fin (n + 1) → FieldExponent) {t : Fin n → ℂ}
    (ht : ∀ j : Fin n, t j ≠ 0) (hsum : 1 - ∑ j : Fin n, t j ≠ 0) :
    ‖dirichletCIntegrand α t‖ =
      (∏ j : Fin n, ‖t j‖ ^ (2 * (α j.castSucc).floor - 2)) *
        ‖1 - ∑ j : Fin n, t j‖ ^ (2 * (α (Fin.last n)).floor - 2) := by
  rw [dirichletCIntegrand_def, norm_mul, norm_prod, norm_fieldPow hsum,
    FieldExponent.floor_sub, FieldExponent.floor_unit]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_fieldPow (ht j), FieldExponent.floor_sub, FieldExponent.floor_unit]; ring_nf
  · ring_nf

/-- Embedding of `‖dirichletCIntegrand α t‖` into `ℂ` for all `t : Fin n → ℂ`. -/
theorem norm_dirichletCIntegrand_eq_dirichletCIntegrand_ofComplex {n : ℕ}
    (α : Fin (n + 1) → FieldExponent) (t : Fin n → ℂ) :
    (‖dirichletCIntegrand α t‖ : ℂ) =
      dirichletCIntegrand (fun j ↦ FieldExponent.ofComplex (α j).floor) t := by
  rw [dirichletCIntegrand_def, dirichletCIntegrand_def, norm_mul, ofReal_mul, norm_prod,
    ofReal_prod, norm_fieldPow_eq_fieldPow_ofComplex]
  simp only [FieldExponent.floor_sub, FieldExponent.floor_unit, ofReal_sub, ofReal_one,
    FieldExponent.ofComplex_sub]
  rw [← FieldExponent.unit_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [norm_fieldPow_eq_fieldPow_ofComplex]
  simp only [FieldExponent.floor_sub, FieldExponent.floor_unit, ofReal_sub, ofReal_one,
    FieldExponent.ofComplex_sub]
  rw [← FieldExponent.unit_def]

/-- Splitting `Complex.dirichletCIntegrand` at the last coordinate via `Fin.snoc`. -/
theorem dirichletCIntegrand_snoc {n : ℕ} (α : Fin (n + 2) → FieldExponent)
    (t : Fin n → ℂ) (s : ℂ) :
    dirichletCIntegrand α (Fin.snoc t s) =
      (∏ j : Fin n, fieldPow (t j) (α j.castSucc.castSucc - FieldExponent.unit)) *
        (fieldPow s (α (Fin.last n).castSucc - FieldExponent.unit) *
          fieldPow ((1 - ∑ j : Fin n, t j) - s) (α (Fin.last (n + 1)) - FieldExponent.unit)) := by
  rw [dirichletCIntegrand_def, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [show 1 - (∑ j : Fin n, t j + s) = (1 - ∑ j : Fin n, t j) - s by ring]; ring

/-- The $n$-dimensional Gelfand–Graev–Retakh complex-field Dirichlet integral over `Fin n → ℂ`. -/
noncomputable def dirichletC {n : ℕ} (α : Fin (n + 1) → FieldExponent) : ℂ :=
  ∫ t : Fin n → ℂ, dirichletCIntegrand α t

/-- Unfolding identity for `Complex.dirichletC`. -/
theorem dirichletC_def {n : ℕ} (α : Fin (n + 1) → FieldExponent) :
    dirichletC α = ∫ t : Fin n → ℂ, dirichletCIntegrand α t :=
  rfl

/-- In dimension `0`, `Complex.dirichletC` evaluates to `1`. -/
@[simp, grind =]
theorem dirichletC_zero (α : Fin 1 → FieldExponent) : dirichletC α = 1 := by
  rw [dirichletC_def]
  simp_rw [dirichletCIntegrand_zero]
  rw [integral_const, measureReal_def, Measure.volume_pi_eq_dirac, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- In dimension `1`, `Complex.dirichletC ![α, β]` equals `π * betaC α β`. -/
@[simp, grind =]
theorem dirichletC_one (α β : FieldExponent) : dirichletC ![α, β] = (π : ℂ) * betaC α β := by
  rw [dirichletC_def, betaC_def]
  simp_rw [dirichletCIntegrand_one]
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he := volume_preserving_funUnique (Fin 1) ℂ
  have hcomp : ∫ t : Fin 1 → ℂ, betaCIntegrand α β (t 0) = ∫ z : ℂ, betaCIntegrand α β z := by
    change ∫ t : Fin 1 → ℂ, betaCIntegrand α β (e t) = ∫ z : ℂ, betaCIntegrand α β z
    exact he.integral_comp e.measurableEmbedding (betaCIntegrand α β)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hcomp]; field_simp [hpi]

/-- Conjugation symmetry `dirichletC (fun j ↦ (α j).conj) = dirichletC α`. -/
theorem dirichletC_conj {n : ℕ} (α : Fin (n + 1) → FieldExponent) :
    dirichletC (fun j ↦ (α j).conj) = dirichletC α := by
  rw [dirichletC_def, dirichletC_def]
  let e : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ conjLIE.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume :=
    volume_preserving_pi fun _ ↦ conjLIE.measurePreserving
  rw [← he.integral_comp e.measurableEmbedding (dirichletCIntegrand (fun j ↦ (α j).conj))]
  congr 1; ext t; exact dirichletCIntegrand_conj α t

/-! ### Coordinate-splitting, scaling, and measure-zero helpers -/

private lemma floor_sum {ι : Type*} (s : Finset ι) (α : ι → FieldExponent) :
    (∑ j ∈ s, α j).floor = ∑ j ∈ s, (α j).floor := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, FieldExponent.floor_add, ih]

private lemma partial_floor_sum_lt_one {n : ℕ} {α : Fin (n + 2) → FieldExponent}
    (hpos : ∀ j : Fin (n + 2), 0 < (α j).floor)
    (hsum : (∑ j : Fin (n + 2), α j).floor < 1) :
    (α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor < 1 := by
  have hsum' : ∑ j : Fin (n + 2), (α j).floor < 1 := by rwa [← floor_sum Finset.univ α]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum'
  have hnonneg : 0 ≤ ∑ j : Fin n, (α j.castSucc.castSucc).floor :=
    Finset.sum_nonneg fun j _ ↦ (hpos j.castSucc.castSucc).le
  rw [FieldExponent.floor_add]; linarith

private lemma volume_one_sub_sum_eq_zero (n : ℕ) :
    volume {t : Fin n → ℂ | 1 - ∑ j : Fin n, t j = 0} = 0 := by
  cases n with
  | zero =>
    have hempty : ({t : Fin 0 → ℂ | 1 - ∑ j : Fin 0, t j = 0} : Set (Fin 0 → ℂ)) = ∅ := by
      ext t; simp
    rw [hempty, measure_empty]
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
    let S : Set (ℂ × (Fin m → ℂ)) := {p : ℂ × (Fin m → ℂ) | p.1 = 1 - ∑ i : Fin m, p.2 i}
    have hpre : e ⁻¹' S = {t : Fin (m + 1) → ℂ | 1 - ∑ j : Fin (m + 1), t j = 0} := by
      ext t
      simp only [mem_preimage, Set.mem_ofPred_eq, S, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Fin.sum_univ_succ, Fin.zero_succAbove]
      constructor <;> intro h
      · rw [h]; ring
      · rw [sub_eq_zero, eq_comm] at h; rw [eq_sub_iff_add_eq, ← h]
    have hS_meas : MeasurableSet S := by
      have hm : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ p.1 - (1 - ∑ i : Fin m, p.2 i)) :=
        measurable_fst.sub (measurable_const.sub
          (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd))
      rw [show S = (fun p : ℂ × (Fin m → ℂ) ↦ p.1 - (1 - ∑ i : Fin m, p.2 i)) ⁻¹' {0} by
        ext p; simp [S, sub_eq_zero]]
      exact hm (measurableSet_singleton 0)
    rw [← hpre, he.measure_preimage hS_meas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm hS_meas]
    have hslice : ∀ t' : Fin m → ℂ, (fun s : ℂ ↦ (s, t')) ⁻¹' S = {1 - ∑ i : Fin m, t' i} :=
      fun t' ↦ by ext s; simp [S]
    simp_rw [hslice, measure_singleton, lintegral_zero]

private lemma ae_one_sub_sum_ne_zero (n : ℕ) :
    ∀ᵐ t : Fin n → ℂ, 1 - ∑ j : Fin n, t j ≠ 0 :=
  compl_mem_ae_iff.mpr (volume_one_sub_sum_eq_zero n)

private lemma ae_coord_ne_zero_and_one_sub_sum_ne_zero (n : ℕ) :
    ∀ᵐ t : Fin n → ℂ, (∀ j : Fin n, t j ≠ 0) ∧ 1 - ∑ j : Fin n, t j ≠ 0 := by
  have hcoords : ∀ᵐ t : Fin n → ℂ, ∀ j : Fin n, t j ≠ 0 := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun j ↦ Measure.ae_eval_ne (fun _ : Fin n ↦ (volume : Measure ℂ)) j 0
  exact hcoords.and (ae_one_sub_sum_ne_zero n)

private lemma lintegral_comp_smul_complex {n : ℕ} (g : (Fin n → ℂ) → ℝ≥0∞)
    (hg : Measurable g) {u : ℂ} (hu : u ≠ 0) :
    ∫⁻ z : Fin n → ℂ, g (u • z) = (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ n * ∫⁻ z : Fin n → ℂ, g z := by
  induction n with
  | zero =>
    rw [show (fun z : Fin 0 → ℂ ↦ g (u • z)) = g by ext z; rw [Subsingleton.elim (u • z) z]]
    simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hsmul : ∀ (s : ℂ) (z' : Fin m → ℂ),
        u • e.symm (s, z') = e.symm (u * s, u • z') := fun s z' ↦ by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [e]
    have hg_comp : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ g (e.symm p)) := hg.comp e.symm.measurable
    have hg_smul : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ g (u • e.symm p)) :=
      hg.comp ((continuous_const_smul u).measurable.comp e.symm.measurable)
    have h_us_meas : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ g (e.symm (u * p.1, p.2))) :=
      hg_comp.comp ((measurable_const_mul u).comp measurable_fst |>.prodMk measurable_snd)
    have hswap : ∫⁻ s : ℂ, ∫⁻ z' : Fin m → ℂ, g (e.symm (u * s, z')) =
        ∫⁻ z' : Fin m → ℂ, ∫⁻ s : ℂ, g (e.symm (u * s, z')) := by
      rw [← lintegral_prod _ h_us_meas.aemeasurable, lintegral_prod_symm' _ h_us_meas]
    calc
      ∫⁻ z : Fin (m + 1) → ℂ, g (u • z)
          = ∫⁻ p : ℂ × (Fin m → ℂ), g (u • e.symm p) :=
        (he.symm.lintegral_comp_emb e.symm.measurableEmbedding (fun z ↦ g (u • z))).symm
      _ = ∫⁻ s : ℂ, ∫⁻ z' : Fin m → ℂ, g (e.symm (u * s, u • z')) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hg_smul.aemeasurable]; simp_rw [hsmul]
      _ = ∫⁻ s : ℂ, (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ m *
            ∫⁻ z' : Fin m → ℂ, g (e.symm (u * s, z')) :=
        lintegral_congr fun s ↦ ih (fun z' ↦ g (e.symm (u * s, z')))
          (hg_comp.comp (measurable_const.prodMk measurable_id))
      _ = (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ m *
            ∫⁻ z' : Fin m → ℂ, ∫⁻ s : ℂ, g (e.symm (u * s, z')) := by
        rw [lintegral_const_mul _ h_us_meas.lintegral_prod_right', hswap]
      _ = (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ m *
            ∫⁻ z' : Fin m → ℂ, (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ *
              ∫⁻ s : ℂ, g (e.symm (s, z')) := by
        congr 1
        exact lintegral_congr fun z' ↦ lintegral_comp_mul_complex (fun s ↦ g (e.symm (s, z'))) hu
      _ = (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ (m + 1) * ∫⁻ z : Fin (m + 1) → ℂ, g z := by
        rw [lintegral_const_mul _ hg_comp.lintegral_prod_left', ← mul_assoc, ← pow_succ,
          ← lintegral_prod_symm' _ hg_comp, ← Measure.volume_eq_prod,
          he.symm.lintegral_comp_emb e.symm.measurableEmbedding]

private lemma integrable_comp_smul_complex_iff {n : ℕ} (f : (Fin n → ℂ) → ℂ) (hf : Measurable f)
    {u : ℂ} (hu : u ≠ 0) :
    Integrable (fun z : Fin n → ℂ ↦ f (u • z)) volume ↔ Integrable f volume := by
  have hf_smul : Measurable (fun z : Fin n → ℂ ↦ f (u • z)) :=
    hf.comp (continuous_const_smul u).measurable
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hinv_pos : (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ n ≠ 0 :=
    pow_ne_zero n (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  have hinv_top : (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ n ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hu_pos).ne')
  have hlin : ∫⁻ z : Fin n → ℂ, ENNReal.ofReal ‖f (u • z)‖ =
      (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ n * ∫⁻ z : Fin n → ℂ, ENNReal.ofReal ‖f z‖ :=
    lintegral_comp_smul_complex (fun z ↦ ENNReal.ofReal ‖f z‖) hf.norm.ennreal_ofReal hu
  refine ⟨fun h ↦ ⟨hf.aestronglyMeasurable, ?_⟩, fun h ↦ ⟨hf_smul.aestronglyMeasurable, ?_⟩⟩
  · have hfin := h.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm, hlin] at hfin
    rw [hasFiniteIntegral_iff_norm]
    by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop), ENNReal.mul_top hinv_pos] at hfin
    exact lt_irrefl ⊤ hfin
  · rw [hasFiniteIntegral_iff_norm, hlin]
    exact ENNReal.mul_lt_top hinv_top.lt_top
      (by simpa only [hasFiniteIntegral_iff_norm] using h.hasFiniteIntegral)

private lemma integral_comp_smul_complex {n : ℕ} (f : (Fin n → ℂ) → ℂ) (hf : Measurable f)
    {u : ℂ} (hu : u ≠ 0) :
    ∫ z : Fin n → ℂ, f (u • z) = ((‖u‖ ^ 2)⁻¹ ^ n) • ∫ z : Fin n → ℂ, f z := by
  induction n with
  | zero =>
    rw [show (fun z : Fin 0 → ℂ ↦ f (u • z)) = f by ext z; rw [Subsingleton.elim (u • z) z]]; simp
  | succ m ih =>
    by_cases hint : Integrable f volume
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
      have hsmul : ∀ (s : ℂ) (z' : Fin m → ℂ),
          u • e.symm (s, z') = e.symm (u * s, u • z') := fun s z' ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [e]
      have hint_p : Integrable (fun p : ℂ × (Fin m → ℂ) ↦ f (e.symm p)) volume :=
        (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
      have hint_smul : Integrable (fun p : ℂ × (Fin m → ℂ) ↦ f (u • e.symm p)) volume :=
        (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
          ((integrable_comp_smul_complex_iff f hf hu).mpr hint)
      have hmeas_p : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ f (e.symm p)) :=
        hf.comp e.symm.measurable
      have hmeas_us : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ f (e.symm (u * p.1, p.2))) :=
        hmeas_p.comp ((measurable_const_mul u).comp measurable_fst |>.prodMk measurable_snd)
      have hint_us : Integrable (fun p : ℂ × (Fin m → ℂ) ↦ f (e.symm (u * p.1, p.2))) volume := by
        refine ⟨hmeas_us.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        have hlin : ∫⁻ p : ℂ × (Fin m → ℂ), ENNReal.ofReal ‖f (e.symm (u * p.1, p.2))‖ =
            (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ *
              ∫⁻ p : ℂ × (Fin m → ℂ), ENNReal.ofReal ‖f (e.symm p)‖ := by
          rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hmeas_us.norm.ennreal_ofReal,
            lintegral_prod_symm' _ hmeas_p.norm.ennreal_ofReal,
            ← lintegral_const_mul _ hmeas_p.norm.ennreal_ofReal.lintegral_prod_left']
          exact lintegral_congr fun z' ↦
            lintegral_comp_mul_complex (fun s ↦ ENNReal.ofReal ‖f (e.symm (s, z'))‖) hu
        rw [hlin]
        exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
          (sq_pos_of_pos (norm_pos_iff.mpr hu))).ne').lt_top
          (by simpa only [hasFiniteIntegral_iff_norm] using hint_p.hasFiniteIntegral)
      have hlhs : ∫ z : Fin (m + 1) → ℂ, f (u • z) =
          ∫ s : ℂ, ∫ z' : Fin m → ℂ, f (e.symm (u * s, u • z')) := by
        rw [← he.symm.integral_comp' (fun z ↦ f (u • z)), Measure.volume_eq_prod,
          integral_prod _ (by rwa [← Measure.volume_eq_prod])]
        exact integral_congr_ae (Eventually.of_forall fun s ↦
          integral_congr_ae (Eventually.of_forall fun z' ↦ congrArg f (hsmul s z')))
      have hstep1 : ∫ s : ℂ, ∫ z' : Fin m → ℂ, f (e.symm (u * s, u • z')) =
          ((‖u‖ ^ 2)⁻¹ ^ m) • ∫ s : ℂ, ∫ z' : Fin m → ℂ, f (e.symm (u * s, z')) := by
        rw [← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ ih (fun z' ↦ f (e.symm (u * s, z')))
          (hmeas_p.comp (measurable_const.prodMk measurable_id)))
      have hstep2 : ∫ s : ℂ, ∫ z' : Fin m → ℂ, f (e.symm (u * s, z')) =
          (‖u‖ ^ 2)⁻¹ • ∫ z' : Fin m → ℂ, ∫ s : ℂ, f (e.symm (s, z')) := by
        have hint_us_prod : Integrable (fun p : ℂ × (Fin m → ℂ) ↦ f (e.symm (u * p.1, p.2)))
            (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
        rw [← integral_prod _ hint_us_prod, integral_prod_symm _ hint_us_prod, ← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun z' ↦
          integral_comp_mul_complex (fun s ↦ f (e.symm (s, z'))) hu)
      have hrhs : ∫ z' : Fin m → ℂ, ∫ s : ℂ, f (e.symm (s, z')) = ∫ z : Fin (m + 1) → ℂ, f z := by
        have hint_p_prod : Integrable (fun p : ℂ × (Fin m → ℂ) ↦ f (e.symm p))
            (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
        rw [← integral_prod_symm _ hint_p_prod, ← Measure.volume_eq_prod, he.symm.integral_comp']
      rw [hlhs, hstep1, hstep2, hrhs, smul_smul, mul_comm ((‖u‖ ^ 2)⁻¹ ^ m), ← pow_succ']
    · have hnot : ¬ Integrable (fun z : Fin (m + 1) → ℂ ↦ f (u • z)) volume :=
        fun h ↦ hint ((integrable_comp_smul_complex_iff f hf hu).mp h)
      rw [integral_undef hnot, integral_undef hint, smul_zero]

/-! ### Sharp integrability criterion and exact `ENNReal` norm integral -/

private lemma gammaC_quotient_ofComplex_real_pos {n : ℕ} {r : Fin (n + 1) → ℝ}
    (hr : ∀ j : Fin (n + 1), 0 < r j) (hsum : ∑ j : Fin (n + 1), r j < 1) :
    0 < ((∏ j : Fin (n + 1), gammaC (FieldExponent.ofComplex (r j : ℂ))) /
        gammaC (FieldExponent.ofComplex ((∑ j : Fin (n + 1), r j : ℝ) : ℂ))).re ∧
      ((∏ j : Fin (n + 1), gammaC (FieldExponent.ofComplex (r j : ℂ))) /
        gammaC (FieldExponent.ofComplex ((∑ j : Fin (n + 1), r j : ℝ) : ℂ))).im = 0 := by
  have hsingle : ∀ j : Fin (n + 1), r j < 1 := fun j ↦
    lt_of_le_of_lt (Finset.single_le_sum (fun k _ ↦ (hr k).le) (Finset.mem_univ j)) hsum
  have hsum_pos : 0 < ∑ j : Fin (n + 1), r j :=
    Finset.sum_pos (fun j _ ↦ hr j) Finset.univ_nonempty
  let a : Fin (n + 1) → ℝ := fun j ↦ (gammaC (FieldExponent.ofComplex (r j : ℂ))).re
  let b : ℝ := (gammaC (FieldExponent.ofComplex ((∑ j : Fin (n + 1), r j : ℝ) : ℂ))).re
  have ha_pos : ∀ j, 0 < a j := fun j ↦ (gammaC_ofComplex_real_pos (hr j) (hsingle j)).1
  have ha_eq : ∀ j, gammaC (FieldExponent.ofComplex (r j : ℂ)) = (a j : ℂ) := fun j ↦
    Complex.ext rfl (gammaC_ofComplex_real_pos (hr j) (hsingle j)).2
  have hb_pos : 0 < b := (gammaC_ofComplex_real_pos hsum_pos hsum).1
  have hb_eq : gammaC (FieldExponent.ofComplex ((∑ j : Fin (n + 1), r j : ℝ) : ℂ)) = (b : ℂ) :=
    Complex.ext rfl (gammaC_ofComplex_real_pos hsum_pos hsum).2
  have hcast :
      (∏ j : Fin (n + 1), gammaC (FieldExponent.ofComplex (r j : ℂ))) /
          gammaC (FieldExponent.ofComplex ((∑ j : Fin (n + 1), r j : ℝ) : ℂ)) =
        (((∏ j : Fin (n + 1), a j) / b : ℝ) : ℂ) := by
    simp_rw [ha_eq, hb_eq, ← ofReal_prod, ← ofReal_div]
  rw [hcast, ofReal_re, ofReal_im]
  exact ⟨div_pos (Finset.prod_pos fun j _ ↦ ha_pos j) hb_pos, rfl⟩

/-- Exact `ENNReal` Lebesgue integral evaluation of `‖dirichletCIntegrand α t‖` under
`0 < (α j).floor` and `(∑ j, α j).floor < 1`. -/
theorem lintegral_norm_dirichletCIntegrand_eq {n : ℕ} {α : Fin (n + 1) → FieldExponent}
    (hpos : ∀ j : Fin (n + 1), 0 < (α j).floor)
    (hsum : (∑ j : Fin (n + 1), α j).floor < 1) :
    ∫⁻ t : Fin n → ℂ, ENNReal.ofReal ‖dirichletCIntegrand α t‖ =
      ENNReal.ofReal (π ^ n * ((∏ j : Fin (n + 1),
        gammaC (FieldExponent.ofComplex ((α j).floor : ℂ))) /
        gammaC (FieldExponent.ofComplex (((∑ j : Fin (n + 1), α j).floor : ℝ) : ℂ))).re) := by
  induction n with
  | zero =>
    have h1 : ∫⁻ t : Fin 0 → ℂ, ENNReal.ofReal ‖dirichletCIntegrand α t‖ = 1 := by
      simp_rw [dirichletCIntegrand_zero, norm_one, ENNReal.ofReal_one]
      rw [lintegral_one, Measure.volume_pi_eq_dirac, measure_univ]
    have hne : gammaC (FieldExponent.ofComplex ((α 0).floor : ℂ)) ≠ 0 :=
      gammaC_ne_zero_of_floor_mem_Ioo (by simpa using hpos 0) (by simpa using hsum)
    rw [h1, pow_zero, Fin.prod_univ_one, Fin.sum_univ_one, one_mul, div_self hne, one_re,
      ENNReal.ofReal_one]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)
    let β : Fin (n + 1) → FieldExponent :=
      Fin.snoc (fun i : Fin n ↦ α i.castSucc.castSucc)
        (α (Fin.last n).castSucc + α (Fin.last (n + 1)))
    have hβ_pos : ∀ j : Fin (n + 1), 0 < (β j).floor :=
      Fin.lastCases
        (by simp only [β, Fin.snoc_last, FieldExponent.floor_add]; exact add_pos (hpos _) (hpos _))
        fun i ↦ by simpa only [β, Fin.snoc_castSucc] using hpos i.castSucc.castSucc
    have hβ_sum : ∑ j : Fin (n + 1), β j = ∑ j : Fin (n + 2), α j := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [β, Fin.snoc_last, Fin.snoc_castSucc]; abel
    have hβ_floor : (∑ j : Fin (n + 1), β j).floor < 1 := by rwa [hβ_sum]
    have hpair_lt : (α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor < 1 :=
      partial_floor_sum_lt_one hpos hsum
    let q_step : ℂ :=
      gammaC (FieldExponent.ofComplex ((α (Fin.last n).castSucc).floor : ℂ)) *
        gammaC (FieldExponent.ofComplex ((α (Fin.last (n + 1))).floor : ℂ)) /
        gammaC (FieldExponent.ofComplex
          (((α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor : ℝ) : ℂ))
    let q_ih : ℂ :=
      (∏ j : Fin (n + 1), gammaC (FieldExponent.ofComplex ((β j).floor : ℂ))) /
        gammaC (FieldExponent.ofComplex (((∑ j : Fin (n + 1), β j).floor : ℝ) : ℂ))
    have hq_step_pos : 0 < q_step.re ∧ q_step.im = 0 := by
      let r : Fin 2 → ℝ := ![(α (Fin.last n).castSucc).floor, (α (Fin.last (n + 1))).floor]
      have hrsum : ∑ j : Fin 2, r j < 1 := by
        rw [Fin.sum_univ_two]
        simpa [r, FieldExponent.floor_add] using hpair_lt
      have hq := gammaC_quotient_ofComplex_real_pos (r := r)
        (Fin.forall_fin_two.mpr ⟨hpos _, hpos _⟩) hrsum
      rwa [show (∏ j : Fin 2, gammaC (FieldExponent.ofComplex (r j : ℂ))) /
          gammaC (FieldExponent.ofComplex ((∑ j : Fin 2, r j : ℝ) : ℂ)) = q_step by
        rw [Fin.prod_univ_two, Fin.sum_univ_two]
        simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, FieldExponent.floor_add, q_step]]
        at hq
    have hq_ih_pos : 0 < q_ih.re ∧ q_ih.im = 0 := by
      let r : Fin (n + 1) → ℝ := fun j ↦ (β j).floor
      have hq := gammaC_quotient_ofComplex_real_pos (r := r) hβ_pos
        (by simpa only [r, ← floor_sum Finset.univ β] using hβ_floor)
      rwa [show (∏ j : Fin (n + 1), gammaC (FieldExponent.ofComplex (r j : ℂ))) /
          gammaC (FieldExponent.ofComplex ((∑ j : Fin (n + 1), r j : ℝ) : ℂ)) = q_ih by
        simp only [r, ← floor_sum Finset.univ β, q_ih]] at hq
    have hinner_ae : ∀ᵐ t' : Fin n → ℂ,
        ∫⁻ s : ℂ, ENNReal.ofReal ‖dirichletCIntegrand α (e.symm (s, t'))‖ =
          ENNReal.ofReal (π * q_step.re) * ENNReal.ofReal ‖dirichletCIntegrand β t'‖ := by
      filter_upwards [ae_one_sub_sum_ne_zero n] with t' ht'
      let u : ℂ := 1 - ∑ i : Fin n, t' i
      let c : ℝ := ‖∏ i : Fin n, fieldPow (t' i) (α i.castSucc.castSucc - FieldExponent.unit)‖
      have hsnoc : ∀ s : ℂ,
          ENNReal.ofReal ‖dirichletCIntegrand α (e.symm (s, t'))‖ =
            ENNReal.ofReal c * ENNReal.ofReal ‖fieldPow s (α (Fin.last n).castSucc -
              FieldExponent.unit) * fieldPow (u - s) (α (Fin.last (n + 1)) -
              FieldExponent.unit)‖ := fun s ↦ by
        have he_eq : e.symm (s, t') = Fin.snoc t' s := by
          ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [e]
        rw [he_eq, dirichletCIntegrand_snoc, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
      simp_rw [hsnoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_norm_fieldPow_mul_sub_eq (hpos _) (hpos _) hpair_lt ht']
      have hbeta_norm : ‖dirichletCIntegrand β t'‖ =
          c * ‖u‖ ^ (2 * (α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor - 2) := by
        rw [dirichletCIntegrand_def, norm_mul]
        congr 1
        · simp only [c, β, Fin.snoc_castSucc]
        · simp only [β, Fin.snoc_last, norm_fieldPow ht', FieldExponent.floor_sub,
            FieldExponent.floor_unit, u]; ring_nf
      rw [← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le hq_step_pos.1.le)]
      congr 1; rw [hbeta_norm]
      change c * (π * ‖u‖ ^ (2 * (α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor - 2) *
          q_step.re) =
        π * q_step.re * (c * ‖u‖ ^ (2 * (α (Fin.last n).castSucc +
          α (Fin.last (n + 1))).floor - 2))
      ring
    have hmeas_comp : Measurable (fun p : ℂ × (Fin n → ℂ) ↦
        ENNReal.ofReal ‖dirichletCIntegrand α (e.symm p)‖) :=
      ((measurable_dirichletCIntegrand α).comp e.symm.measurable).norm.ennreal_ofReal
    have hprod_eq :
        ∫⁻ t : Fin (n + 1) → ℂ, ENNReal.ofReal ‖dirichletCIntegrand α t‖ =
          ENNReal.ofReal (π * q_step.re) *
            ∫⁻ t' : Fin n → ℂ, ENNReal.ofReal ‖dirichletCIntegrand β t'‖ := by
      calc
        ∫⁻ t : Fin (n + 1) → ℂ, ENNReal.ofReal ‖dirichletCIntegrand α t‖
            = ∫⁻ p : ℂ × (Fin n → ℂ), ENNReal.ofReal ‖dirichletCIntegrand α (e.symm p)‖ :=
          (he.symm.lintegral_comp_emb e.symm.measurableEmbedding
            (fun t ↦ ENNReal.ofReal ‖dirichletCIntegrand α t‖)).symm
        _ = ∫⁻ t' : Fin n → ℂ, ∫⁻ s : ℂ,
              ENNReal.ofReal ‖dirichletCIntegrand α (e.symm (s, t'))‖ := by
          rw [Measure.volume_eq_prod]; exact lintegral_prod_symm' _ hmeas_comp
        _ = ∫⁻ t' : Fin n → ℂ,
              ENNReal.ofReal (π * q_step.re) * ENNReal.ofReal ‖dirichletCIntegrand β t'‖ :=
          lintegral_congr_ae hinner_ae
        _ = ENNReal.ofReal (π * q_step.re) *
              ∫⁻ t' : Fin n → ℂ, ENNReal.ofReal ‖dirichletCIntegrand β t'‖ :=
          lintegral_const_mul _ (measurable_dirichletCIntegrand β).norm.ennreal_ofReal
    rw [hprod_eq, ih hβ_pos hβ_floor,
      ← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le hq_step_pos.1.le)]
    congr 1
    have hq_prod : q_step * q_ih =
        (∏ j : Fin (n + 2), gammaC (FieldExponent.ofComplex ((α j).floor : ℂ))) /
          gammaC (FieldExponent.ofComplex (((∑ j : Fin (n + 2), α j).floor : ℝ) : ℂ)) := by
      have hG_ne : gammaC (FieldExponent.ofComplex (((α (Fin.last n).castSucc +
            α (Fin.last (n + 1))).floor : ℝ) : ℂ)) ≠ 0 :=
        gammaC_ne_zero_of_floor_mem_Ioo
          (by simpa [FieldExponent.floor_add] using add_pos (hpos _) (hpos _))
          (by simpa using hpair_lt)
      have hprod_eq' : ∏ j : Fin (n + 1), gammaC (FieldExponent.ofComplex ((β j).floor : ℂ)) =
          (∏ i : Fin n, gammaC (FieldExponent.ofComplex ((α i.castSucc.castSucc).floor : ℂ))) *
            gammaC (FieldExponent.ofComplex (((α (Fin.last n).castSucc +
              α (Fin.last (n + 1))).floor : ℝ) : ℂ)) := by
        rw [Fin.prod_univ_castSucc]; simp only [β, Fin.snoc_castSucc, Fin.snoc_last]
      dsimp only [q_step, q_ih]
      rw [show (∑ j : Fin (n + 1), β j).floor = (∑ j : Fin (n + 2), α j).floor by rw [hβ_sum],
        hprod_eq', Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      field_simp [hG_ne]
    have hre_mul : q_step.re * q_ih.re = (q_step * q_ih).re := by
      rw [mul_re, hq_step_pos.2, hq_ih_pos.2, mul_zero, sub_zero]
    rw [show (π * q_step.re) * (π ^ n * q_ih.re) = π ^ (n + 1) * (q_step.re * q_ih.re) by ring,
      hre_mul, hq_prod]

/-- In dimension `0`, `Complex.dirichletCIntegrand` is unconditionally integrable. -/
theorem integrable_dirichletCIntegrand_zero (α : Fin 1 → FieldExponent) :
    Integrable (dirichletCIntegrand α) volume := by
  rw [show dirichletCIntegrand α = fun _ : Fin 0 → ℂ ↦ (1 : ℂ) from
    funext (dirichletCIntegrand_zero α)]
  exact integrable_const (1 : ℂ)

/-- Sufficiency of the sharp integrability condition in every dimension `n : ℕ`:
if `∀ j, 0 < (α j).floor` and `(∑ j, α j).floor < 1`, then `dirichletCIntegrand α` is
integrable on `Fin n → ℂ`. -/
theorem integrable_dirichletCIntegrand {n : ℕ} {α : Fin (n + 1) → FieldExponent}
    (hpos : ∀ j : Fin (n + 1), 0 < (α j).floor)
    (hsum : (∑ j : Fin (n + 1), α j).floor < 1) :
    Integrable (dirichletCIntegrand α) volume := by
  refine ⟨(measurable_dirichletCIntegrand α).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_norm_dirichletCIntegrand_eq hpos hsum]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_closedBall_compl_rpow_eq_top {R p : ℝ} (hR : 0 ≤ R)
    (hnot : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (p + 1)) (Ioi R) volume) :
    ∫⁻ s in (Metric.closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖s‖ ^ p) = ⊤ := by
  let S : Set ℂ := (Metric.closedBall (0 : ℂ) R)ᶜ
  have hS_meas : MeasurableSet S := measurableSet_closedBall.compl
  have hsub : Ioi R ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := fun q hq ↦
    ⟨lt_of_le_of_lt hR hq.1, hq.2⟩
  have hprod_meas : MeasurableSet (Ioi R ×ˢ Ioo (-π) π) := measurableSet_Ioi.prod measurableSet_Ioo
  have hcongr : EqOn
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 •
        S.indicator (fun s : ℂ ↦ ENNReal.ofReal (‖s‖ ^ p)) (Complex.polarCoord.symm q))
      (fun q : ℝ × ℝ ↦ (Ioi R ×ˢ Ioo (-π) π).indicator
        (fun w : ℝ × ℝ ↦ ENNReal.ofReal (w.1 ^ (p + 1))) q)
      Complex.polarCoord.target := by
    intro q hq
    have hq0 : 0 < q.1 := hq.1
    simp only [smul_eq_mul]
    have hmem : Complex.polarCoord.symm q ∈ S ↔ q.1 ∈ Ioi R := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm,
        abs_of_pos hq0, mem_Ioi, not_le]
    by_cases hqR : q ∈ Ioi R ×ˢ Ioo (-π) π
    · rw [indicator_of_mem (hmem.mpr hqR.1), indicator_of_mem hqR, Complex.norm_polarCoord_symm,
        abs_of_pos hq0, ← ENNReal.ofReal_mul hq0.le, mul_comm q.1, Real.rpow_add_one hq0.ne']
    · have hnotS : Complex.polarCoord.symm q ∉ S := fun hs ↦ hqR ⟨hmem.mp hs, hq.2⟩
      rw [indicator_of_notMem hnotS, indicator_of_notMem hqR, mul_zero]
  have hpol : ∫⁻ s in S, ENNReal.ofReal (‖s‖ ^ p) =
      ∫⁻ q in Ioi R ×ˢ Ioo (-π) π, ENNReal.ofReal (q.1 ^ (p + 1)) * 1 := by
    rw [← lintegral_indicator hS_meas,
      ← Complex.lintegral_comp_polarCoord_symm (S.indicator fun s : ℂ ↦ ENNReal.ofReal (‖s‖ ^ p)),
      show _root_.polarCoord.target = Complex.polarCoord.target from rfl,
      setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hcongr,
      ← lintegral_indicator Complex.polarCoord.open_target.measurableSet,
      Set.indicator_indicator, Set.inter_eq_right.mpr hsub, lintegral_indicator hprod_meas]
    refine setLIntegral_congr_fun hprod_meas fun q _ ↦ ?_
    rw [mul_one]
  have hrad_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (p + 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hfac : ∫⁻ s in S, ENNReal.ofReal (‖s‖ ^ p) =
      (∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (p + 1))) * volume (Ioo (-π) π) := by
    rw [hpol, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      lintegral_prod_mul hrad_meas.aemeasurable aemeasurable_const, setLIntegral_const, one_mul]
  have hV_pos : volume (Ioo (-π) π) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hrad_top : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (p + 1)) = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (p + 1)) < ⊤ := lt_top_iff_ne_top.mpr hne
    refine hnot ⟨(measurable_id.pow_const (p + 1)).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
      by rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_trans hR (le_of_lt hr)) _)]
  rw [hfac, hrad_top, ENNReal.top_mul hV_pos]

private lemma fieldPow_mul_sub_comp_mul_local (α β : FieldExponent) (u z : ℂ) :
    fieldPow (u * z) (α - FieldExponent.unit) * fieldPow (u - u * z) (β - FieldExponent.unit) =
      fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) * betaCIntegrand α β z := by
  rw [show u - u * z = u * (1 - z) by ring, fieldPow_mul, fieldPow_mul, betaCIntegrand_def]
  have hcomb :
      fieldPow u (α - FieldExponent.unit) * fieldPow u (β - FieldExponent.unit) =
        fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) := by
    rw [← fieldPow_add]; congr 1; simp only [two_nsmul]; abel
  calc
    fieldPow u (α - FieldExponent.unit) * fieldPow z (α - FieldExponent.unit) *
        (fieldPow u (β - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit))
        = (fieldPow u (α - FieldExponent.unit) * fieldPow u (β - FieldExponent.unit)) *
            (fieldPow z (α - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit)) := by
      ring
    _ = fieldPow u (α + β - (2 : ℕ) • FieldExponent.unit) *
          (fieldPow z (α - FieldExponent.unit) * fieldPow (1 - z) (β - FieldExponent.unit)) := by
      rw [hcomb]

private lemma volume_fin_complex_ne_zero (m : ℕ) : (volume : Measure (Fin m → ℂ)) ≠ 0 := by
  intro hzero
  have hbox : volume (Set.pi Set.univ fun _ : Fin m ↦ Metric.ball (0 : ℂ) 1) = 0 := by simp [hzero]
  have hne : volume (Set.pi Set.univ fun _ : Fin m ↦ Metric.ball (0 : ℂ) 1) ≠ 0 := by
    rw [volume_pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  exact hne hbox

/-- Necessity of `0 < (α j).floor` for every `j` in any positive dimension `0 < n`. -/
theorem not_integrable_dirichletCIntegrand_of_not_floor_pos {n : ℕ} (hn : 0 < n)
    {α : Fin (n + 1) → FieldExponent} {j : Fin (n + 1)} (hj : (α j).floor ≤ 0) :
    ¬ Integrable (dirichletCIntegrand α) volume := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  intro hint
  have h_slice : ∀ k : Fin (m + 1),
      0 < (α k.castSucc).floor ∧ 0 < (α (Fin.last (m + 1))).floor := by
    intro k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) k
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) k
    have hint_p : Integrable (fun p : ℂ × (Fin m → ℂ) ↦ dirichletCIntegrand α (e.symm p))
        ((volume : Measure ℂ).prod (volume : Measure (Fin m → ℂ))) := by
      rw [← Measure.volume_eq_prod]
      exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    have hae : ∀ᵐ t' : Fin m → ℂ,
        Integrable (fun s : ℂ ↦ dirichletCIntegrand α (e.symm (s, t'))) volume ∧
          (∀ i : Fin m, t' i ≠ 0) ∧ 1 - ∑ i : Fin m, t' i ≠ 0 :=
      hint_p.prod_left_ae.and (ae_coord_ne_zero_and_one_sub_sum_ne_zero m)
    have hnb : (ae (volume : Measure (Fin m → ℂ))).NeBot :=
      ae_neBot.mpr (volume_fin_complex_ne_zero m)
    obtain ⟨t', ht'_int, ht'_coords, hu⟩ := hae.exists
    let u : ℂ := 1 - ∑ i : Fin m, t' i
    let c : ℂ := ∏ i : Fin m, fieldPow (t' i) (α (k.succAbove i).castSucc - FieldExponent.unit)
    have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ fieldPow_ne_zero (ht'_coords i) _
    have hslice_eq : (fun s : ℂ ↦ dirichletCIntegrand α (e.symm (s, t'))) = fun s : ℂ ↦
        c * (fieldPow s (α k.castSucc - FieldExponent.unit) *
          fieldPow (u - s) (α (Fin.last (m + 1)) - FieldExponent.unit)) := by
      ext s
      have he_eq : e.symm (s, t') = Fin.insertNth k s t' := rfl
      rw [dirichletCIntegrand_def, he_eq, Fin.prod_univ_succAbove _ k, Fin.sum_univ_succAbove _ k]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [show 1 - (s + ∑ i : Fin m, t' i) = u - s by dsimp only [u]; ring]
      dsimp only [c]; ring
    rw [hslice_eq] at ht'_int
    have hint_sub : Integrable (fun s : ℂ ↦
        fieldPow s (α k.castSucc - FieldExponent.unit) *
          fieldPow (u - s) (α (Fin.last (m + 1)) - FieldExponent.unit)) volume := by
      refine (ht'_int.const_mul c⁻¹).congr (Eventually.of_forall fun s ↦ ?_)
      simp [← mul_assoc, inv_mul_cancel₀ hc_ne]
    rw [← integrable_comp_mul_complex_iff _ hu] at hint_sub
    have hcomp_eq : (fun z : ℂ ↦
        fieldPow (u * z) (α k.castSucc - FieldExponent.unit) *
          fieldPow (u - u * z) (α (Fin.last (m + 1)) - FieldExponent.unit)) = fun z : ℂ ↦
        fieldPow u (α k.castSucc + α (Fin.last (m + 1)) - (2 : ℕ) • FieldExponent.unit) *
          betaCIntegrand (α k.castSucc) (α (Fin.last (m + 1))) z :=
      funext (fieldPow_mul_sub_comp_mul_local (α k.castSucc) (α (Fin.last (m + 1))) u)
    rw [hcomp_eq] at hint_sub
    let w₀ : ℂ := fieldPow u (α k.castSucc + α (Fin.last (m + 1)) - (2 : ℕ) • FieldExponent.unit)
    have hw₀_ne : w₀ ≠ 0 := fieldPow_ne_zero hu _
    have hint_beta : Integrable (betaCIntegrand (α k.castSucc) (α (Fin.last (m + 1)))) volume := by
      refine (hint_sub.const_mul w₀⁻¹).congr (Eventually.of_forall fun z ↦ ?_)
      change w₀⁻¹ * (w₀ * betaCIntegrand (α k.castSucc) (α (Fin.last (m + 1))) z) =
        betaCIntegrand (α k.castSucc) (α (Fin.last (m + 1))) z
      rw [← mul_assoc, inv_mul_cancel₀ hw₀_ne, one_mul]
    obtain ⟨hk_pos, hlast_pos, _⟩ := integrable_betaCIntegrand_iff.mp hint_beta
    exact ⟨hk_pos, hlast_pos⟩
  cases j using Fin.lastCases with
  | last => linarith [(h_slice 0).2]
  | cast i => linarith [(h_slice i).1]

private lemma rpow_mem_Icc_lower {a b x p : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (a ^ p) (b ^ p) ≤ x ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hax hp)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le hax) hxb hp.le)

private lemma dirichlet_annulus_props (m : ℕ) :
    let r₁ : ℝ := 1 / (4 * ((m : ℝ) + 1))
    let r₂ : ℝ := 1 / (2 * ((m : ℝ) + 1))
    let A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
    let B : Set (Fin m → ℂ) := Set.pi Set.univ fun _ : Fin m ↦ A
    0 < r₁ ∧ r₁ < r₂ ∧ MeasurableSet B ∧ volume B ≠ 0 ∧ volume B < ⊤ ∧
      ∀ u ∈ B, (∀ i : Fin m, r₁ < ‖u i‖ ∧ ‖u i‖ < r₂) ∧
        1 / 2 < ‖1 + ∑ i : Fin m, u i‖ ∧ ‖1 + ∑ i : Fin m, u i‖ < 3 / 2 := by
  intro r₁ r₂ A B
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; positivity
  have hr₁₂ : r₁ < r₂ := by
    dsimp only [r₁, r₂]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_ne : A.Nonempty := by
    refine ⟨(((r₁ + r₂) / 2 : ℝ) : ℂ), ?_⟩
    have hm_pos : 0 < (r₁ + r₂) / 2 := by linarith
    rw [Set.mem_ofPred_eq, norm_real, Real.norm_of_nonneg hm_pos.le]
    exact ⟨by linarith, by linarith⟩
  have hA_pos : volume A ≠ 0 := (hA_open.measure_pos volume hA_ne).ne'
  have hA_lt : volume A < ⊤ := by
    refine (measure_mono (fun z hz ↦ ?_)).trans_lt
      (ProperSpace.isCompact_closedBall (0 : ℂ) 1).measure_lt_top
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.2.le.trans (div_le_self zero_le_one (by linarith : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1)))
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ hA_open.measurableSet
  have hB_pos : volume B ≠ 0 := by
    rw [show B = Set.pi Set.univ fun _ : Fin m ↦ A from rfl, volume_pi_pi]; simp [hA_pos]
  have hB_lt : volume B < ⊤ := by
    rw [show B = Set.pi Set.univ fun _ : Fin m ↦ A from rfl, volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ hA_lt
  refine ⟨hr₁, hr₁₂, hB_meas, hB_pos, hB_lt, fun u hu ↦ ?_⟩
  have hu' : ∀ i : Fin m, r₁ < ‖u i‖ ∧ ‖u i‖ < r₂ := fun i ↦ hu i (mem_univ i)
  have hsum_bound : ‖∑ i : Fin m, u i‖ < 1 / 2 := by
    calc ‖∑ i : Fin m, u i‖
        ≤ ∑ i : Fin m, ‖u i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, r₂ := Finset.sum_le_sum fun i _ ↦ (hu' i).2.le
      _ = (m : ℝ) / (2 * ((m : ℝ) + 1)) := by
          dsimp only [r₂]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hlow : 1 / 2 < ‖1 + ∑ i : Fin m, u i‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-(∑ i : Fin m, u i))
    rw [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith
  have hupp : ‖1 + ∑ i : Fin m, u i‖ < 3 / 2 := by
    have htri := norm_add_le (1 : ℂ) (∑ i : Fin m, u i); rw [norm_one] at htri; linarith
  exact ⟨hu', hlow, hupp⟩

private lemma dirichlet_scaling_rpow_lower {m : ℕ} (a : Fin (m + 2) → ℝ) {r₁ r₂ l U : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hl : 0 < l)
    {s : ℂ} (hs : s ≠ 0) {u : Fin m → ℂ} (hu : ∀ i : Fin m, r₁ < ‖u i‖ ∧ ‖u i‖ < r₂)
    {z : ℂ} (hz_low : l * ‖s‖ ≤ ‖z‖) (hz_upp : ‖z‖ ≤ U * ‖s‖) :
    (∏ i : Fin m, min (r₁ ^ (2 * a i.castSucc.castSucc - 2))
        (r₂ ^ (2 * a i.castSucc.castSucc - 2))) *
      min (l ^ (2 * a (Fin.last (m + 1)) - 2)) (U ^ (2 * a (Fin.last (m + 1)) - 2)) *
      ‖s‖ ^ (2 * (∑ j : Fin (m + 2), a j) - 2 * ((m : ℝ) + 2)) ≤
      (∏ i : Fin m, (‖s‖ * ‖u i‖) ^ (2 * a i.castSucc.castSucc - 2)) *
        ‖s‖ ^ (2 * a (Fin.last m).castSucc - 2) * ‖z‖ ^ (2 * a (Fin.last (m + 1)) - 2) := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hU_pos : 0 < U := by nlinarith [hz_low, hz_upp, hs_pos]
  let S : ℝ := ∑ j : Fin (m + 2), a j
  let c_i : Fin m → ℝ := fun i ↦
    min (r₁ ^ (2 * a i.castSucc.castSucc - 2)) (r₂ ^ (2 * a i.castSucc.castSucc - 2))
  let c_last : ℝ :=
    min (l ^ (2 * a (Fin.last (m + 1)) - 2)) (U ^ (2 * a (Fin.last (m + 1)) - 2))
  have hc_i_pos : ∀ i, 0 < c_i i := fun i ↦
    lt_min (Real.rpow_pos_of_pos hr₁ _) (Real.rpow_pos_of_pos (hr₁.trans hr₁₂) _)
  have hc_last_nn : 0 ≤ c_last :=
    le_min (Real.rpow_nonneg hl.le _) (Real.rpow_nonneg hU_pos.le _)
  have hprod_split :
      (∏ i : Fin m, (‖s‖ * ‖u i‖) ^ (2 * a i.castSucc.castSucc - 2)) =
        (∏ i : Fin m, ‖s‖ ^ (2 * a i.castSucc.castSucc - 2)) *
          (∏ i : Fin m, ‖u i‖ ^ (2 * a i.castSucc.castSucc - 2)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_rpow hs_pos.le (norm_nonneg _)
  have hlast_split : ‖z‖ ^ (2 * a (Fin.last (m + 1)) - 2) =
      ‖s‖ ^ (2 * a (Fin.last (m + 1)) - 2) * (‖z‖ / ‖s‖) ^ (2 * a (Fin.last (m + 1)) - 2) := by
    rw [← Real.mul_rpow hs_pos.le (div_nonneg (norm_nonneg _) hs_pos.le),
      mul_div_cancel₀ _ hs_pos.ne']
  have hs_pow_comb :
      (∏ i : Fin m, ‖s‖ ^ (2 * a i.castSucc.castSucc - 2)) *
          ‖s‖ ^ (2 * a (Fin.last m).castSucc - 2) *
          ‖s‖ ^ (2 * a (Fin.last (m + 1)) - 2) =
        ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)) := by
    have hprod_sum :
        ∏ i : Fin m, ‖s‖ ^ (2 * a i.castSucc.castSucc - 2) =
          ‖s‖ ^ (∑ i : Fin m, (2 * a i.castSucc.castSucc - 2)) := by
      clear hprod_split hlast_split
      induction Finset.univ (α := Fin m) using Finset.induction with
      | empty => simp
      | @insert i s_fin hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.rpow_add hs_pos]
    rw [hprod_sum, ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
    congr 1
    have hsum_split : S = (∑ i : Fin m, a i.castSucc.castSucc) +
        a (Fin.last m).castSucc + a (Fin.last (m + 1)) := by
      dsimp only [S]; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [hsum_split]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hprod_c_le : ∏ i : Fin m, c_i i ≤ ∏ i : Fin m, ‖u i‖ ^ (2 * a i.castSucc.castSucc - 2) :=
    Finset.prod_le_prod₀ (fun i _ ↦ (hc_i_pos i).le) fun i _ ↦
      rpow_mem_Icc_lower hr₁ (hu i).1.le (hu i).2.le
  have hlast_c_le : c_last ≤ (‖z‖ / ‖s‖) ^ (2 * a (Fin.last (m + 1)) - 2) :=
    rpow_mem_Icc_lower hl (by rw [le_div_iff₀ hs_pos]; exact hz_low)
      (by rw [div_le_iff₀ hs_pos]; exact hz_upp)
  rw [hprod_split, hlast_split]
  calc
    (∏ i : Fin m, c_i i) * c_last * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2))
        = ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)) * ((∏ i : Fin m, c_i i) * c_last) := by ring
    _ ≤ ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)) *
          ((∏ i : Fin m, ‖u i‖ ^ (2 * a i.castSucc.castSucc - 2)) *
            (‖z‖ / ‖s‖) ^ (2 * a (Fin.last (m + 1)) - 2)) := by gcongr
    _ = ((∏ i : Fin m, ‖s‖ ^ (2 * a i.castSucc.castSucc - 2)) *
            (∏ i : Fin m, ‖u i‖ ^ (2 * a i.castSucc.castSucc - 2))) *
          ‖s‖ ^ (2 * a (Fin.last m).castSucc - 2) *
          (‖s‖ ^ (2 * a (Fin.last (m + 1)) - 2) *
            (‖z‖ / ‖s‖) ^ (2 * a (Fin.last (m + 1)) - 2)) := by rw [← hs_pow_comb]; ring

private lemma not_integrable_of_dirichlet_scaling {m : ℕ} (S : ℝ)
    {g : (Fin (m + 1) → ℂ) → ℂ} (hg : Measurable g)
    {R c₀ : ℝ} (hR : 0 ≤ R) (hc₀ : 0 < c₀)
    (hnot : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (2 * S - 3)) (Ioi R) volume)
    (hpt : ∀ (s : ℂ) (u : Fin m → ℂ), s ∈ (Metric.closedBall (0 : ℂ) R)ᶜ →
      (∀ i : Fin m, 1 / (4 * ((m : ℝ) + 1)) < ‖u i‖ ∧ ‖u i‖ < 1 / (2 * ((m : ℝ) + 1))) →
      c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)) ≤
        ‖g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)).symm
          (s, s • u))‖) :
    ¬ Integrable g volume := by
  intro hint
  let r₁ : ℝ := 1 / (4 * ((m : ℝ) + 1))
  let r₂ : ℝ := 1 / (2 * ((m : ℝ) + 1))
  let A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  let B : Set (Fin m → ℂ) := Set.pi Set.univ fun _ : Fin m ↦ A
  obtain ⟨_, _, hB_meas, hB_pos, hB_lt, hB_prop⟩ := dirichlet_annulus_props m
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
  have hfin : ∫⁻ t : Fin (m + 1) → ℂ, ENNReal.ofReal ‖g t‖ < ⊤ := by
    have hf := hint.hasFiniteIntegral; rwa [hasFiniteIntegral_iff_norm] at hf
  have hmeas_comp : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ ENNReal.ofReal ‖g (e.symm p)‖) :=
    (hg.comp e.symm.measurable).norm.ennreal_ofReal
  have hprod_fin : ∫⁻ s : ℂ, ∫⁻ t' : Fin m → ℂ, ENNReal.ofReal ‖g (e.symm (s, t'))‖ < ⊤ := by
    rw [← lintegral_prod _ hmeas_comp.aemeasurable, ← Measure.volume_eq_prod,
      he.symm.lintegral_comp_emb e.symm.measurableEmbedding (fun t ↦ ENNReal.ofReal ‖g t‖)]
    exact hfin
  have hlow_s : ∀ s ∈ (Metric.closedBall (0 : ℂ) R)ᶜ,
      volume B * ENNReal.ofReal c₀ * ENNReal.ofReal (‖s‖ ^ (2 * S - 4)) ≤
        ∫⁻ t' : Fin m → ℂ, ENNReal.ofReal ‖g (e.symm (s, t'))‖ := by
    intro s hs
    have hsR : R < ‖s‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hs
    have hs_pos : 0 < ‖s‖ := lt_of_le_of_lt hR hsR
    have hs0 : s ≠ 0 := norm_ne_zero_iff.mp hs_pos.ne'
    have hs_sq_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos hs_pos
    have hscale := lintegral_comp_smul_complex
      (fun t' : Fin m → ℂ ↦ ENNReal.ofReal ‖g (e.symm (s, t'))‖)
      (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))).norm.ennreal_ofReal
      hs0
    have hsolve : ∫⁻ t' : Fin m → ℂ, ENNReal.ofReal ‖g (e.symm (s, t'))‖ =
        (ENNReal.ofReal (‖s‖ ^ 2)) ^ m *
          ∫⁻ u : Fin m → ℂ, ENNReal.ofReal ‖g (e.symm (s, s • u))‖ := by
      rw [hscale, ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hs_sq_pos).ne' ENNReal.ofReal_ne_top,
        one_pow, one_mul]
    have hB_le :
        volume B * ENNReal.ofReal (c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2))) ≤
          ∫⁻ u : Fin m → ℂ, ENNReal.ofReal ‖g (e.symm (s, s • u))‖ := by
      calc
        volume B * ENNReal.ofReal (c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)))
            = ∫⁻ _u in B, ENNReal.ofReal (c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2))) := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ u in B, ENNReal.ofReal ‖g (e.symm (s, s • u))‖ :=
              setLIntegral_mono_ae' hB_meas (Eventually.of_forall fun u hu ↦
                ENNReal.ofReal_le_ofReal (hpt s u hs (hB_prop u hu).1))
        _ ≤ ∫⁻ u : Fin m → ℂ, ENNReal.ofReal ‖g (e.symm (s, s • u))‖ :=
              setLIntegral_le_lintegral _ _
    have hexp_eq :
        (‖s‖ ^ 2) ^ m * (c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2))) = c₀ * ‖s‖ ^ (2 * S - 4) := by
      rw [← pow_mul, ← Real.rpow_natCast ‖s‖ (2 * m), Nat.cast_mul, Nat.cast_ofNat]
      calc
        ‖s‖ ^ ((2 : ℝ) * m) * (c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)))
            = c₀ * (‖s‖ ^ ((2 : ℝ) * m) * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2))) := by ring
        _ = c₀ * ‖s‖ ^ (2 * S - 4) := by rw [← Real.rpow_add hs_pos]; congr 2; ring
    have hlhs_eq :
        volume B * ENNReal.ofReal c₀ * ENNReal.ofReal (‖s‖ ^ (2 * S - 4)) =
          (ENNReal.ofReal (‖s‖ ^ 2)) ^ m *
            (volume B * ENNReal.ofReal (c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)))) := by
      rw [← ENNReal.ofReal_pow hs_sq_pos.le,
        mul_left_comm (ENNReal.ofReal ((‖s‖ ^ 2) ^ m)) (volume B),
        ← ENNReal.ofReal_mul (pow_nonneg hs_sq_pos.le m), hexp_eq,
        ENNReal.ofReal_mul hc₀.le, mul_assoc]
    rw [hsolve, hlhs_eq]
    exact mul_le_mul_right hB_le _
  have hcompl_lt :
      volume B * ENNReal.ofReal c₀ *
          ∫⁻ s in (Metric.closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖s‖ ^ (2 * S - 4)) < ⊤ := by
    calc
      volume B * ENNReal.ofReal c₀ *
          ∫⁻ s in (Metric.closedBall (0 : ℂ) R)ᶜ, ENNReal.ofReal (‖s‖ ^ (2 * S - 4))
          = ∫⁻ s in (Metric.closedBall (0 : ℂ) R)ᶜ,
              volume B * ENNReal.ofReal c₀ * ENNReal.ofReal (‖s‖ ^ (2 * S - 4)) := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hB_lt.ne ENNReal.ofReal_ne_top)]
      _ ≤ ∫⁻ s in (Metric.closedBall (0 : ℂ) R)ᶜ,
            ∫⁻ t' : Fin m → ℂ, ENNReal.ofReal ‖g (e.symm (s, t'))‖ :=
            setLIntegral_mono_ae' measurableSet_closedBall.compl (Eventually.of_forall hlow_s)
      _ ≤ ∫⁻ s : ℂ, ∫⁻ t' : Fin m → ℂ, ENNReal.ofReal ‖g (e.symm (s, t'))‖ :=
            setLIntegral_le_lintegral _ _
      _ < ⊤ := hprod_fin
  have hnot' : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (2 * S - 4 + 1)) (Ioi R) volume := by
    simpa only [show (2 * S - 4 + 1 : ℝ) = 2 * S - 3 by ring] using hnot
  have htop := lintegral_closedBall_compl_rpow_eq_top hR hnot'
  rw [htop, ENNReal.mul_top (mul_ne_zero hB_pos (ENNReal.ofReal_pos.mpr hc₀).ne')] at hcompl_lt
  exact hcompl_lt.false

/-- Necessity of `(∑ j, α j).floor < 1` in any positive dimension `0 < n`. -/
theorem not_integrable_dirichletCIntegrand_of_one_le_floor_sum {n : ℕ} (hn : 0 < n)
    {α : Fin (n + 1) → FieldExponent} (hsum : 1 ≤ (∑ j : Fin (n + 1), α j).floor) :
    ¬ Integrable (dirichletCIntegrand α) volume := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  let r₁ : ℝ := 1 / (4 * ((m : ℝ) + 1))
  let r₂ : ℝ := 1 / (2 * ((m : ℝ) + 1))
  obtain ⟨hr₁, hr₁₂, _, _, _, hB_prop⟩ := dirichlet_annulus_props m
  let a : Fin (m + 2) → ℝ := fun j ↦ (α j).floor
  let S : ℝ := (∑ j : Fin (m + 2), α j).floor
  have hS_eq : ∑ j : Fin (m + 2), a j = S := (floor_sum Finset.univ α).symm
  let c₀ : ℝ :=
    (∏ i : Fin m, min (r₁ ^ (2 * a i.castSucc.castSucc - 2))
        (r₂ ^ (2 * a i.castSucc.castSucc - 2))) *
      min ((1 / 4 : ℝ) ^ (2 * a (Fin.last (m + 1)) - 2)) ((2 : ℝ) ^ (2 * a (Fin.last (m + 1)) - 2))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Finset.prod_pos fun i _ ↦
      lt_min (Real.rpow_pos_of_pos hr₁ _) (Real.rpow_pos_of_pos (hr₁.trans hr₁₂) _))
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos zero_lt_two _))
  have hnot : ¬ IntegrableOn (fun r : ℝ ↦ r ^ (2 * S - 3)) (Ioi (4 : ℝ)) volume := by
    rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 4)]; linarith
  refine not_integrable_of_dirichlet_scaling S (measurable_dirichletCIntegrand α)
    (by norm_num : (0 : ℝ) ≤ 4) hc₀_pos hnot fun s u hs hu_coords ↦ ?_
  have hs4 : 4 < ‖s‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hs
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  obtain ⟨_, hw_low, hw_upp⟩ := hB_prop u fun i _ ↦ hu_coords i
  let w : ℂ := 1 + ∑ i : Fin m, u i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
  have he_eq : e.symm (s, s • u) = Fin.snoc (s • u) s := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [e]
  have hcoords : ∀ j : Fin (m + 1), (e.symm (s, s • u)) j ≠ 0 := by
    refine Fin.lastCases (by simpa [he_eq] using hs0) fun i ↦ ?_
    simp only [he_eq, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hs0 (norm_ne_zero_iff.mp (lt_trans hr₁ (hu_coords i).1).ne')
  have h1sw_low : (1 / 4 : ℝ) * ‖s‖ ≤ ‖1 - s * w‖ := by
    have htri := norm_sub_norm_le (s * w) (1 : ℂ)
    rw [norm_sub_rev, norm_one, norm_mul] at htri; nlinarith
  have h1sw_upp : ‖1 - s * w‖ ≤ 2 * ‖s‖ := by
    have htri := norm_sub_le (1 : ℂ) (s * w); rw [norm_one, norm_mul] at htri; nlinarith
  have hsum_eq : 1 - ∑ j : Fin (m + 1), (e.symm (s, s • u)) j = 1 - s * w := by
    rw [he_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    dsimp only [w]; ring
  have h1sum_ne : 1 - ∑ j : Fin (m + 1), (e.symm (s, s • u)) j ≠ 0 := by
    rw [hsum_eq]; exact norm_ne_zero_iff.mp (by linarith)
  change c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)) ≤ ‖dirichletCIntegrand α (e.symm (s, s • u))‖
  rw [norm_dirichletCIntegrand_eq α hcoords h1sum_ne, hsum_eq, he_eq, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, norm_mul]
  simpa only [hS_eq] using dirichlet_scaling_rpow_lower a hr₁ hr₁₂ (by positivity : (0 : ℝ) < 1 / 4)
    hs0 hu_coords h1sw_low h1sw_upp

/-- Sharp necessary and sufficient condition for Lebesgue integrability of `dirichletCIntegrand α`
on `Fin n → ℂ` in every positive dimension `0 < n`:
`(∀ j, 0 < (α j).floor) ∧ (∑ j, α j).floor < 1`. -/
theorem integrable_dirichletCIntegrand_iff {n : ℕ} (hn : 0 < n)
    (α : Fin (n + 1) → FieldExponent) :
    Integrable (dirichletCIntegrand α) volume ↔
      (∀ j : Fin (n + 1), 0 < (α j).floor) ∧ (∑ j : Fin (n + 1), α j).floor < 1 := by
  refine ⟨fun hint ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hpos, hsum⟩ ↦ integrable_dirichletCIntegrand hpos hsum⟩
  · by_contra hle
    exact not_integrable_dirichletCIntegrand_of_not_floor_pos hn (not_lt.mp hle) hint
  · by_contra hle
    exact not_integrable_dirichletCIntegrand_of_one_le_floor_sum hn (not_lt.mp hle) hint

/-! ### Exact evaluation, real positivity, rescaled integral, and `Fin.snoc` forms -/

/-- Exact Gamma-quotient evaluation of the complex-field Dirichlet integral
: for `∀ j, 0 < (α j).floor` and `(∑ j, α j).floor < 1`,
`dirichletC α = (π: ℂ) ^ n * (∏ j, gammaC (α j)) / gammaC (∑ j, α j)`. -/
theorem dirichletC_eq {n : ℕ} {α : Fin (n + 1) → FieldExponent}
    (hpos : ∀ j : Fin (n + 1), 0 < (α j).floor)
    (hsum : (∑ j : Fin (n + 1), α j).floor < 1) :
    dirichletC α =
      (π : ℂ) ^ n * (∏ j : Fin (n + 1), gammaC (α j)) / gammaC (∑ j : Fin (n + 1), α j) := by
  induction n with
  | zero =>
    have h0_lt : (α 0).floor < 1 := by simpa using hsum
    have hne : gammaC (α 0) ≠ 0 := gammaC_ne_zero_of_floor_mem_Ioo (hpos 0) h0_lt
    rw [dirichletC_zero, pow_zero, Fin.prod_univ_one, Fin.sum_univ_one, one_mul, div_self hne]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)
    let β : Fin (n + 1) → FieldExponent :=
      Fin.snoc (fun i : Fin n ↦ α i.castSucc.castSucc)
        (α (Fin.last n).castSucc + α (Fin.last (n + 1)))
    have hβ_pos : ∀ j : Fin (n + 1), 0 < (β j).floor :=
      Fin.lastCases
        (by simp only [β, Fin.snoc_last, FieldExponent.floor_add]; exact add_pos (hpos _) (hpos _))
        fun i ↦ by simpa only [β, Fin.snoc_castSucc] using hpos i.castSucc.castSucc
    have hβ_sum : ∑ j : Fin (n + 1), β j = ∑ j : Fin (n + 2), α j := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [β, Fin.snoc_last, Fin.snoc_castSucc]; abel
    have hβ_floor : (∑ j : Fin (n + 1), β j).floor < 1 := by rwa [hβ_sum]
    have hpair_lt : (α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor < 1 :=
      partial_floor_sum_lt_one hpos hsum
    have hpair_pos : 0 < (α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor := by
      rw [FieldExponent.floor_add]; exact add_pos (hpos _) (hpos _)
    have hG_pair_ne : gammaC (α (Fin.last n).castSucc + α (Fin.last (n + 1))) ≠ 0 :=
      gammaC_ne_zero_of_floor_mem_Ioo hpair_pos hpair_lt
    have hint_p : Integrable (fun p : ℂ × (Fin n → ℂ) ↦ dirichletCIntegrand α (e.symm p))
        ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) := by
      rw [← Measure.volume_eq_prod]
      exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (integrable_dirichletCIntegrand hpos hsum)
    have hsplit : dirichletC α =
        ∫ t' : Fin n → ℂ, ∫ s : ℂ, dirichletCIntegrand α (e.symm (s, t')) := by
      rw [dirichletC_def, ← he.symm.integral_comp', Measure.volume_eq_prod]
      exact integral_prod_symm _ hint_p
    let K : ℂ := (π : ℂ) * (gammaC (α (Fin.last n).castSucc) * gammaC (α (Fin.last (n + 1))) /
      gammaC (α (Fin.last n).castSucc + α (Fin.last (n + 1))))
    have hinner : ∀ t' : Fin n → ℂ,
        ∫ s : ℂ, dirichletCIntegrand α (e.symm (s, t')) = K * dirichletCIntegrand β t' := by
      intro t'
      have he_eq : ∀ s : ℂ, e.symm (s, t') = Fin.snoc t' s := fun s ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [e]
      simp_rw [he_eq, dirichletCIntegrand_snoc]
      rw [integral_const_mul,
        integral_fieldPow_mul_sub_eq (hpos _) (hpos _) hpair_lt (1 - ∑ i : Fin n, t' i),
        dirichletCIntegrand_def]
      simp only [β, Fin.snoc_castSucc, Fin.snoc_last, K]; ring
    rw [hsplit]
    simp_rw [hinner]
    rw [integral_const_mul, ← dirichletC_def, ih hβ_pos hβ_floor, hβ_sum]
    have hprod_β : ∏ j : Fin (n + 1), gammaC (β j) =
        (∏ i : Fin n, gammaC (α i.castSucc.castSucc)) *
          gammaC (α (Fin.last n).castSucc + α (Fin.last (n + 1))) := by
      rw [Fin.prod_univ_castSucc]; simp only [β, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hprod_β, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    dsimp only [K]; field_simp [hG_pair_ne]; ring

/-- For real weights `a : Fin (n + 1) → ℝ` with `∀ j, 0 < a j` and `∑ j, a j < 1`,
`dirichletC (fun j ↦ FieldExponent.ofComplex (a j : ℂ))` is real and strictly positive. -/
theorem dirichletC_ofComplex_real_pos {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ j : Fin (n + 1), 0 < a j) (hsum : ∑ j : Fin (n + 1), a j < 1) :
    0 < (dirichletC (fun j ↦ FieldExponent.ofComplex (a j : ℂ))).re ∧
      (dirichletC (fun j ↦ FieldExponent.ofComplex (a j : ℂ))).im = 0 := by
  have hpos : ∀ j : Fin (n + 1), 0 < (FieldExponent.ofComplex (a j : ℂ)).floor := by simpa using ha
  have hfl_sum : (∑ j : Fin (n + 1), FieldExponent.ofComplex (a j : ℂ)).floor < 1 := by
    simpa [floor_sum Finset.univ] using hsum
  rw [dirichletC_eq hpos hfl_sum]
  have hsum_eq : ∑ j : Fin (n + 1), FieldExponent.ofComplex (a j : ℂ) =
      FieldExponent.ofComplex ((∑ j : Fin (n + 1), a j : ℝ) : ℂ) := by
    rw [ofReal_sum]; clear hpos hfl_sum hsum ha
    induction Finset.univ (α := Fin (n + 1)) using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, ← FieldExponent.ofComplex_add]
  rw [hsum_eq]
  obtain ⟨hq_re, hq_im⟩ := gammaC_quotient_ofComplex_real_pos ha hsum
  let q : ℂ := (∏ j : Fin (n + 1), gammaC (FieldExponent.ofComplex (a j : ℂ))) /
    gammaC (FieldExponent.ofComplex ((∑ j : Fin (n + 1), a j : ℝ) : ℂ))
  have hq_cast : q = (q.re : ℂ) := Complex.ext rfl hq_im
  rw [mul_div_assoc, show (∏ j, gammaC (FieldExponent.ofComplex (a j : ℂ))) /
      gammaC (FieldExponent.ofComplex ((∑ j, a j : ℝ) : ℂ)) = (q.re : ℂ) from hq_cast,
    ← ofReal_pow, ← ofReal_mul, ofReal_re, ofReal_im]
  exact ⟨mul_pos (pow_pos Real.pi_pos n) hq_re, rfl⟩

private lemma dirichletCIntegrand_sub_comp_smul {n : ℕ} (α : Fin (n + 1) → FieldExponent)
    {u : ℂ} (hu : u ≠ 0) (z : Fin n → ℂ) :
    (∏ j : Fin n, fieldPow ((u • z) j) (α j.castSucc - FieldExponent.unit)) *
        fieldPow (u - ∑ j : Fin n, (u • z) j) (α (Fin.last n) - FieldExponent.unit) =
      fieldPow u (∑ j : Fin (n + 1), α j - (n + 1) • FieldExponent.unit) *
        dirichletCIntegrand α z := by
  have hprod :
      (∏ j : Fin n, fieldPow (u * z j) (α j.castSucc - FieldExponent.unit)) =
        (∏ j : Fin n, fieldPow u (α j.castSucc - FieldExponent.unit)) *
          (∏ j : Fin n, fieldPow (z j) (α j.castSucc - FieldExponent.unit)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ fieldPow_mul u (z j) _
  have hsum_z : u - ∑ j : Fin n, u * z j = u * (1 - ∑ j : Fin n, z j) := by
    rw [← Finset.mul_sum]; ring
  have hu_prod :
      (∏ j : Fin n, fieldPow u (α j.castSucc - FieldExponent.unit)) *
          fieldPow u (α (Fin.last n) - FieldExponent.unit) =
        fieldPow u (∑ j : Fin (n + 1), α j - (n + 1) • FieldExponent.unit) := by
    have hprod_sum : ∀ (s : Finset (Fin n)),
        ∏ j ∈ s, fieldPow u (α j.castSucc - FieldExponent.unit) =
          fieldPow u (∑ j ∈ s, (α j.castSucc - FieldExponent.unit)) := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp [fieldPow_zero_right hu]
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, fieldPow_add]
    rw [hprod_sum, ← fieldPow_add]; congr 1
    rw [Fin.sum_univ_castSucc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, succ_nsmul]; abel
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod, hsum_z, fieldPow_mul, dirichletCIntegrand_def, ← hu_prod]; ring

/-- Integrability of the rescaled/translated Dirichlet integrand for `u ≠ 0` when
`0 < (α j).floor` and `(∑ j, α j).floor < 1`. -/
theorem integrable_dirichletCIntegrand_sub {n : ℕ} {α : Fin (n + 1) → FieldExponent}
    (hpos : ∀ j : Fin (n + 1), 0 < (α j).floor)
    (hsum : (∑ j : Fin (n + 1), α j).floor < 1) {u : ℂ} (hu : u ≠ 0) :
    Integrable (fun t : Fin n → ℂ ↦
      (∏ j : Fin n, fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
        fieldPow (u - ∑ j : Fin n, t j) (α (Fin.last n) - FieldExponent.unit)) volume := by
  let f : (Fin n → ℂ) → ℂ := fun t ↦
    (∏ j : Fin n, fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
      fieldPow (u - ∑ j : Fin n, t j) (α (Fin.last n) - FieldExponent.unit)
  have hf_meas : Measurable f :=
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_fieldPow _).comp (continuous_apply j).measurable).mul
      ((measurable_fieldPow _).comp (measurable_const.sub
        (Finset.measurable_sum Finset.univ fun j _ ↦ (continuous_apply j).measurable)))
  change Integrable f volume
  rw [← integrable_comp_smul_complex_iff f hf_meas hu,
    show (fun z : Fin n → ℂ ↦ f (u • z)) = fun z : Fin n → ℂ ↦
      fieldPow u (∑ j : Fin (n + 1), α j - (n + 1) • FieldExponent.unit) *
        dirichletCIntegrand α z from funext (dirichletCIntegrand_sub_comp_smul α hu)]
  exact (integrable_dirichletCIntegrand hpos hsum).const_mul _

private lemma not_integrable_dirichletCIntegrand_sub_zero {m : ℕ}
    (α : Fin (m + 2) → FieldExponent) :
    ¬ Integrable (fun t : Fin (m + 1) → ℂ ↦
      (∏ j : Fin (m + 1), fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
        fieldPow (-∑ j : Fin (m + 1), t j) (α (Fin.last (m + 1)) - FieldExponent.unit))
      volume := by
  let g : (Fin (m + 1) → ℂ) → ℂ := fun t ↦
    (∏ j : Fin (m + 1), fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
      fieldPow (-∑ j : Fin (m + 1), t j) (α (Fin.last (m + 1)) - FieldExponent.unit)
  change ¬ Integrable g volume
  let r₁ : ℝ := 1 / (4 * ((m : ℝ) + 1))
  let r₂ : ℝ := 1 / (2 * ((m : ℝ) + 1))
  obtain ⟨hr₁, hr₁₂, _, _, _, hB_prop⟩ := dirichlet_annulus_props m
  let a : Fin (m + 2) → ℝ := fun j ↦ (α j).floor
  let S : ℝ := (∑ j : Fin (m + 2), α j).floor
  have hS_eq : ∑ j : Fin (m + 2), a j = S := (floor_sum Finset.univ α).symm
  let c₀ : ℝ :=
    (∏ i : Fin m, min (r₁ ^ (2 * a i.castSucc.castSucc - 2))
        (r₂ ^ (2 * a i.castSucc.castSucc - 2))) *
      min ((1 / 2 : ℝ) ^ (2 * a (Fin.last (m + 1)) - 2))
        ((3 / 2 : ℝ) ^ (2 * a (Fin.last (m + 1)) - 2))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Finset.prod_pos fun i _ ↦
      lt_min (Real.rpow_pos_of_pos hr₁ _) (Real.rpow_pos_of_pos (hr₁.trans hr₁₂) _))
      (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  have hg_meas : Measurable g :=
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_fieldPow _).comp (continuous_apply j).measurable).mul
      ((measurable_fieldPow _).comp
        (Finset.measurable_sum Finset.univ fun j _ ↦ (continuous_apply j).measurable).neg)
  refine not_integrable_of_dirichlet_scaling S hg_meas le_rfl hc₀_pos
    (not_integrableOn_Ioi_rpow (2 * S - 3)) fun s u hs hu_coords ↦ ?_
  have hs0 : s ≠ 0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
  obtain ⟨_, hw_low, hw_upp⟩ := hB_prop u fun i _ ↦ hu_coords i
  let w : ℂ := 1 + ∑ i : Fin m, u i
  have hsw_ne : -(s * w) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hs0 (norm_ne_zero_iff.mp (by linarith)))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
  have he_eq : e.symm (s, s • u) = Fin.snoc (s • u) s := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [e]
  have hsum_eq : -∑ j : Fin (m + 1), (e.symm (s, s • u)) j = -(s * w) := by
    rw [he_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    dsimp only [w]; ring
  have hnorm_g : ‖g (e.symm (s, s • u))‖ =
      (∏ i : Fin m, (‖s‖ * ‖u i‖) ^ (2 * a i.castSucc.castSucc - 2)) *
        ‖s‖ ^ (2 * a (Fin.last m).castSucc - 2) *
        ‖-(s * w)‖ ^ (2 * a (Fin.last (m + 1)) - 2) := by
    dsimp only [g, a]
    rw [norm_mul, norm_prod, hsum_eq, norm_fieldPow hsw_ne, FieldExponent.floor_sub,
      FieldExponent.floor_unit, he_eq, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
    rw [norm_fieldPow hs0, FieldExponent.floor_sub, FieldExponent.floor_unit]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [norm_fieldPow (mul_ne_zero hs0 (norm_ne_zero_iff.mp
          (lt_trans hr₁ (hu_coords i).1).ne')), norm_mul, FieldExponent.floor_sub,
          FieldExponent.floor_unit]; ring_nf
      · ring_nf
    · ring_nf
  change c₀ * ‖s‖ ^ (2 * S - 2 * ((m : ℝ) + 2)) ≤ ‖g (e.symm (s, s • u))‖
  rw [hnorm_g]
  have hz_low : (1 / 2 : ℝ) * ‖s‖ ≤ ‖-(s * w)‖ := by
    rw [norm_neg, norm_mul]; nlinarith [norm_nonneg s]
  have hz_upp : ‖-(s * w)‖ ≤ (3 / 2 : ℝ) * ‖s‖ := by
    rw [norm_neg, norm_mul]; nlinarith [norm_nonneg s]
  simpa only [hS_eq] using dirichlet_scaling_rpow_lower a hr₁ hr₁₂ (by positivity : (0 : ℝ) < 1 / 2)
    hs0 hu_coords hz_low hz_upp

/-- Rescaled and translated complex-field Dirichlet integral for ALL `u : ℂ` (including `u = 0`):
for `∀ j, 0 < (α j).floor` and `(∑ j, α j).floor < 1`,
`∫ t, (∏ j, t_j^(α_j - 1)) * (u - ∑ t_j)^(α_n - 1) =
  π^n * u^(∑ α_j - 1) * (∏ gammaC (α_j)) / gammaC (∑ α_j)`. -/
theorem integral_dirichletCIntegrand_sub {n : ℕ} {α : Fin (n + 1) → FieldExponent}
    (hpos : ∀ j : Fin (n + 1), 0 < (α j).floor)
    (hsum : (∑ j : Fin (n + 1), α j).floor < 1) (u : ℂ) :
    ∫ t : Fin n → ℂ,
        (∏ j : Fin n, fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
          fieldPow (u - ∑ j : Fin n, t j) (α (Fin.last n) - FieldExponent.unit) =
      (π : ℂ) ^ n * fieldPow u (∑ j : Fin (n + 1), α j - FieldExponent.unit) *
        ((∏ j : Fin (n + 1), gammaC (α j)) / gammaC (∑ j : Fin (n + 1), α j)) := by
  by_cases hu : u = 0
  · subst hu
    simp only [zero_sub, fieldPow_zero_left, mul_zero, zero_mul]
    cases n with
    | zero => simp
    | succ m => exact integral_undef (not_integrable_dirichletCIntegrand_sub_zero α)
  · let f : (Fin n → ℂ) → ℂ := fun t ↦
      (∏ j : Fin n, fieldPow (t j) (α j.castSucc - FieldExponent.unit)) *
        fieldPow (u - ∑ j : Fin n, t j) (α (Fin.last n) - FieldExponent.unit)
    have hf_meas : Measurable f :=
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_fieldPow _).comp (continuous_apply j).measurable).mul
        ((measurable_fieldPow _).comp (measurable_const.sub
          (Finset.measurable_sum Finset.univ fun j _ ↦ (continuous_apply j).measurable)))
    have hscale := integral_comp_smul_complex f hf_meas hu
    have hfun : (fun z : Fin n → ℂ ↦ f (u • z)) = fun z : Fin n → ℂ ↦
        fieldPow u (∑ j : Fin (n + 1), α j - (n + 1) • FieldExponent.unit) *
          dirichletCIntegrand α z :=
      funext (dirichletCIntegrand_sub_comp_smul α hu)
    rw [hfun, integral_const_mul, ← dirichletC_def, real_smul, ofReal_pow, ofReal_inv, ofReal_pow,
      inv_pow] at hscale
    have hu_pow_ne : ((‖u‖ : ℂ) ^ 2) ^ n ≠ 0 :=
      pow_ne_zero n (pow_ne_zero 2 (ofReal_ne_zero.mpr (norm_pos_iff.mpr hu).ne'))
    have hsol : ∫ t : Fin n → ℂ, f t =
        ((‖u‖ : ℂ) ^ 2) ^ n *
          (fieldPow u (∑ j : Fin (n + 1), α j - (n + 1) • FieldExponent.unit) * dirichletC α) := by
      calc
        ∫ t : Fin n → ℂ, f t
            = ((‖u‖ : ℂ) ^ 2) ^ n * ((((‖u‖ : ℂ) ^ 2) ^ n)⁻¹ * ∫ t : Fin n → ℂ, f t) := by
              rw [← mul_assoc, mul_inv_cancel₀ hu_pow_ne, one_mul]
        _ = ((‖u‖ : ℂ) ^ 2) ^ n *
              (fieldPow u (∑ j : Fin (n + 1), α j - (n + 1) • FieldExponent.unit) *
                dirichletC α) := by rw [← hscale]
    have hcomb : ((‖u‖ : ℂ) ^ 2) ^ n *
          fieldPow u (∑ j : Fin (n + 1), α j - (n + 1) • FieldExponent.unit) =
        fieldPow u (∑ j : Fin (n + 1), α j - FieldExponent.unit) := by
      rw [← fieldPow_unit u, ← fieldPow_nsmul hu n, ← fieldPow_add]
      congr 1; rw [succ_nsmul]; abel
    rw [hsol, ← mul_assoc, hcomb, dirichletC_eq hpos hsum]; ring

private lemma dirichletCIntegrand_snoc_prod_eq {n : ℕ} (θ : Fin n → FieldExponent)
    (σ τ : FieldExponent) (p : ℂ × (Fin n → ℂ)) :
    dirichletCIntegrand (Fin.snoc (Fin.snoc θ σ) τ)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).symm p) =
      fieldPow p.1 (σ - FieldExponent.unit) *
        (∏ j : Fin n, fieldPow (p.2 j) (θ j - FieldExponent.unit)) *
        fieldPow (1 - p.1 - ∑ j : Fin n, p.2 j) (τ - FieldExponent.unit) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)
  have he_eq : e.symm p = Fin.snoc p.2 p.1 := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [e]
  change dirichletCIntegrand (Fin.snoc (Fin.snoc θ σ) τ) (e.symm p) = _
  rw [he_eq, dirichletCIntegrand_snoc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [show 1 - p.1 - ∑ j : Fin n, p.2 j = (1 - ∑ j : Fin n, p.2 j) - p.1 by ring]; ring

/-- Evaluation of `Complex.dirichletC` at a `Fin.snoc` parameter tuple `(θ, σ, τ)`. -/
theorem dirichletC_snoc_snoc {n : ℕ} {θ : Fin n → FieldExponent} {σ τ : FieldExponent}
    (hθ : ∀ j : Fin n, 0 < (θ j).floor) (hσ : 0 < σ.floor) (hτ : 0 < τ.floor)
    (hsum : (σ + τ + ∑ j : Fin n, θ j).floor < 1) :
    dirichletC (Fin.snoc (Fin.snoc θ σ) τ) =
      (π : ℂ) ^ (n + 1) * (gammaC σ * gammaC τ * ∏ j : Fin n, gammaC (θ j)) /
        gammaC (σ + τ + ∑ j : Fin n, θ j) := by
  let α : Fin (n + 2) → FieldExponent := Fin.snoc (Fin.snoc θ σ) τ
  have hpos : ∀ j : Fin (n + 2), 0 < (α j).floor :=
    Fin.lastCases (by simpa [α] using hτ) (Fin.lastCases (by simpa [α] using hσ)
      fun i ↦ by simpa [α] using hθ i)
  have hsum_eq : ∑ j : Fin (n + 2), α j = σ + τ + ∑ j : Fin n, θ j := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [α, Fin.snoc_last, Fin.snoc_castSucc]; abel
  rw [dirichletC_eq hpos (by rwa [hsum_eq]), hsum_eq]
  have hprod_eq : ∏ j : Fin (n + 2), gammaC (α j) =
      gammaC σ * gammaC τ * ∏ j : Fin n, gammaC (θ j) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [α, Fin.snoc_last, Fin.snoc_castSucc]; ring
  rw [hprod_eq]

/-- Product-space integrability of the `Fin.snoc`-split Dirichlet integrand on
`ℂ × (Fin n → ℂ)`. -/
theorem integrable_dirichletCIntegrand_prod_snoc {n : ℕ} {θ : Fin n → FieldExponent}
    {σ τ : FieldExponent} (hθ : ∀ j : Fin n, 0 < (θ j).floor) (hσ : 0 < σ.floor)
    (hτ : 0 < τ.floor) (hsum : (σ + τ + ∑ j : Fin n, θ j).floor < 1) :
    Integrable (fun p : ℂ × (Fin n → ℂ) ↦
      fieldPow p.1 (σ - FieldExponent.unit) *
        (∏ j : Fin n, fieldPow (p.2 j) (θ j - FieldExponent.unit)) *
        fieldPow (1 - p.1 - ∑ j : Fin n, p.2 j) (τ - FieldExponent.unit)) volume := by
  let α : Fin (n + 2) → FieldExponent := Fin.snoc (Fin.snoc θ σ) τ
  have hpos : ∀ j : Fin (n + 2), 0 < (α j).floor :=
    Fin.lastCases (by simpa [α] using hτ) (Fin.lastCases (by simpa [α] using hσ)
      fun i ↦ by simpa [α] using hθ i)
  have hsum_eq : ∑ j : Fin (n + 2), α j = σ + τ + ∑ j : Fin n, θ j := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [α, Fin.snoc_last, Fin.snoc_castSucc]; abel
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)
  exact ((he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
    (integrable_dirichletCIntegrand hpos (by rwa [hsum_eq]))).congr
    (Eventually.of_forall (dirichletCIntegrand_snoc_prod_eq θ σ τ))

/-- Product-space evaluation of the `Fin.snoc`-split Dirichlet integral on `ℂ × (Fin n → ℂ)`. -/
theorem integral_dirichletCIntegrand_prod_snoc {n : ℕ} {θ : Fin n → FieldExponent}
    {σ τ : FieldExponent} (hθ : ∀ j : Fin n, 0 < (θ j).floor) (hσ : 0 < σ.floor)
    (hτ : 0 < τ.floor) (hsum : (σ + τ + ∑ j : Fin n, θ j).floor < 1) :
    ∫ p : ℂ × (Fin n → ℂ),
        fieldPow p.1 (σ - FieldExponent.unit) *
          (∏ j : Fin n, fieldPow (p.2 j) (θ j - FieldExponent.unit)) *
          fieldPow (1 - p.1 - ∑ j : Fin n, p.2 j) (τ - FieldExponent.unit) =
      (π : ℂ) ^ (n + 1) * (gammaC σ * gammaC τ * ∏ j : Fin n, gammaC (θ j)) /
        gammaC (σ + τ + ∑ j : Fin n, θ j) := by
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)
  rw [← dirichletC_snoc_snoc hθ hσ hτ hsum, dirichletC_def, ← he.symm.integral_comp']
  exact integral_congr_ae (Eventually.of_forall fun p ↦
    (dirichletCIntegrand_snoc_prod_eq θ σ τ p).symm)

/-- Iterated integral evaluation separating `s : ℂ` outside `t : Fin n → ℂ`. -/
theorem integral_dirichletCIntegrand_snoc {n : ℕ} {θ : Fin n → FieldExponent}
    {σ τ : FieldExponent} (hθ : ∀ j : Fin n, 0 < (θ j).floor) (hσ : 0 < σ.floor)
    (hτ : 0 < τ.floor) (hsum : (σ + τ + ∑ j : Fin n, θ j).floor < 1) :
    ∫ s : ℂ, ∫ t : Fin n → ℂ,
        fieldPow s (σ - FieldExponent.unit) *
          (∏ j : Fin n, fieldPow (t j) (θ j - FieldExponent.unit)) *
          fieldPow (1 - s - ∑ j : Fin n, t j) (τ - FieldExponent.unit) =
      (π : ℂ) ^ (n + 1) * (gammaC σ * gammaC τ * ∏ j : Fin n, gammaC (θ j)) /
        gammaC (σ + τ + ∑ j : Fin n, θ j) := by
  have hint : Integrable (fun p : ℂ × (Fin n → ℂ) ↦
      fieldPow p.1 (σ - FieldExponent.unit) *
        (∏ j : Fin n, fieldPow (p.2 j) (θ j - FieldExponent.unit)) *
        fieldPow (1 - p.1 - ∑ j : Fin n, p.2 j) (τ - FieldExponent.unit))
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) := by
    rw [← Measure.volume_eq_prod]; exact integrable_dirichletCIntegrand_prod_snoc hθ hσ hτ hsum
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod]
  exact integral_dirichletCIntegrand_prod_snoc hθ hσ hτ hsum

/-- Iterated integral evaluation separating `t : Fin n → ℂ` outside `s : ℂ`. -/
theorem integral_dirichletCIntegrand_snoc_symm {n : ℕ} {θ : Fin n → FieldExponent}
    {σ τ : FieldExponent} (hθ : ∀ j : Fin n, 0 < (θ j).floor) (hσ : 0 < σ.floor)
    (hτ : 0 < τ.floor) (hsum : (σ + τ + ∑ j : Fin n, θ j).floor < 1) :
    ∫ t : Fin n → ℂ, ∫ s : ℂ,
        fieldPow s (σ - FieldExponent.unit) *
          (∏ j : Fin n, fieldPow (t j) (θ j - FieldExponent.unit)) *
          fieldPow (1 - s - ∑ j : Fin n, t j) (τ - FieldExponent.unit) =
      (π : ℂ) ^ (n + 1) * (gammaC σ * gammaC τ * ∏ j : Fin n, gammaC (θ j)) /
        gammaC (σ + τ + ∑ j : Fin n, θ j) := by
  have hint : Integrable (fun p : ℂ × (Fin n → ℂ) ↦
      fieldPow p.1 (σ - FieldExponent.unit) *
        (∏ j : Fin n, fieldPow (p.2 j) (θ j - FieldExponent.unit)) *
        fieldPow (1 - p.1 - ∑ j : Fin n, p.2 j) (τ - FieldExponent.unit))
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) := by
    rw [← Measure.volume_eq_prod]; exact integrable_dirichletCIntegrand_prod_snoc hθ hσ hτ hsum
  rw [← integral_prod_symm _ hint, ← Measure.volume_eq_prod]
  exact integral_dirichletCIntegrand_prod_snoc hθ hσ hτ hsum

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness in dimension `n = 2` with nonzero angular spin:
`dirichletC ![⟨1 / 4, 0⟩, ⟨1 / 4, 0⟩, ⟨3 / 4, 1⟩] = 16 * (π : ℂ) ^ 2`. -/
theorem dirichletC_two_witness :
    dirichletC ![⟨1 / 4, 0⟩, ⟨1 / 4, 0⟩, ⟨3 / 4, 1⟩] = 16 * (π : ℂ) ^ 2 := by
  let α : Fin 3 → FieldExponent := ![⟨1 / 4, 0⟩, ⟨1 / 4, 0⟩, ⟨3 / 4, 1⟩]
  have hα0 : α 0 = ⟨1 / 4, 0⟩ := rfl
  have hα1 : α 1 = ⟨1 / 4, 0⟩ := rfl
  have hα2 : α 2 = ⟨3 / 4, 1⟩ := rfl
  have hpos : ∀ j : Fin 3, 0 < (α j).floor := by
    refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [hα0, FieldExponent.floor_eq_fst_sub]; norm_num
    · rw [show α (Fin.succ 0) = α 1 from rfl, hα1, FieldExponent.floor_eq_fst_sub]; norm_num
    · rw [show α (Fin.succ 1) = α 2 from rfl, hα2, FieldExponent.floor_eq_fst_sub]; norm_num
  have hsum : (∑ j : Fin 3, α j).floor < 1 := by
    rw [floor_sum Finset.univ α, Fin.sum_univ_three, hα0, hα1, hα2]
    simp only [FieldExponent.floor_eq_fst_sub]; norm_num
  have hsum_eq : ∑ j : Fin 3, α j = ⟨5 / 4, 1⟩ := by
    rw [Fin.sum_univ_three, hα0, hα1, hα2]; ext <;> simp; norm_num
  change dirichletC α = 16 * (π : ℂ) ^ 2
  rw [dirichletC_eq hpos hsum, Fin.prod_univ_three, hsum_eq, gammaC_five_fourths_one_fourth]
  have h0 : gammaC (α 0) = Gamma (1 / 4) / Gamma (3 / 4) := by
    rw [hα0, gammaC_eq_fst_div_of_diff_nonneg (by norm_num : (0 : ℤ) ≤ 0)]
    simp only [FieldExponent.snd_def, Int.cast_zero, sub_zero, zpow_zero, one_mul]
    congr 2; norm_num
  have h1 : gammaC (α 1) = Gamma (1 / 4) / Gamma (3 / 4) := by
    rw [hα1, gammaC_eq_fst_div_of_diff_nonneg (by norm_num : (0 : ℤ) ≤ 0)]
    simp only [FieldExponent.snd_def, Int.cast_zero, sub_zero, zpow_zero, one_mul]
    congr 2; norm_num
  have h2 : gammaC (α 2) = I * (Gamma (3 / 4) / Gamma (5 / 4)) := by
    rw [hα2, gammaC_eq_fst_div_of_diff_nonneg (by norm_num : (0 : ℤ) ≤ 1)]
    simp only [FieldExponent.snd_def, Int.cast_one, zpow_one]; congr 3; norm_num
  have hG54 : Gamma (5 / 4 : ℂ) = (1 / 4 : ℂ) * Gamma (1 / 4 : ℂ) := by
    rw [show (5 / 4 : ℂ) = (1 / 4 : ℂ) + 1 by norm_num, Gamma_add_one (1 / 4) (by norm_num)]
  have hG14 : Gamma (1 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hG34 : Gamma (3 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [h0, h1, h2, hG54]; field_simp [hG14, hG34, I_ne_zero]; ring

/-- Sharpness witness in dimension `n = 2`: when the total weight reaches the boundary
`(∑ j, α j).floor = 1` (with every coordinate weight strictly positive and nonzero spin),
`dirichletCIntegrand` fails integrability. -/
theorem not_integrable_dirichletCIntegrand_two_boundary :
    ¬ Integrable (dirichletCIntegrand ![⟨1 / 4, 0⟩, ⟨1 / 4, 0⟩, ⟨1, 1⟩]) volume := by
  refine not_integrable_dirichletCIntegrand_of_one_le_floor_sum (by norm_num) ?_
  rw [floor_sum Finset.univ, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    FieldExponent.floor_eq_fst_sub]; norm_num

/-- Sharpness witness in dimension `n = 2`: when a single coordinate weight vanishes
`(α 0).floor = 0` (even while `(∑ j, α j).floor < 1`), `dirichletCIntegrand` fails
integrability. -/
theorem not_integrable_dirichletCIntegrand_two_zero_coord :
    ¬ Integrable (dirichletCIntegrand ![0, ⟨1 / 4, 0⟩, ⟨1 / 4, 0⟩]) volume := by
  refine not_integrable_dirichletCIntegrand_of_not_floor_pos (by norm_num) (j := 0) ?_
  simp

end Complex
