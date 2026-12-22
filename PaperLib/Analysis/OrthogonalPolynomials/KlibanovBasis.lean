module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Klibanov Exponential-Monomial Orthonormal Basis in `L²(a, b)`

Constructs Klibanov's exponential-monomial orthonormal basis
`ψ_n(θ) = P_n(θ) exp(θ - (a + b)/2)` on a bounded open interval `(a, b)` (`a < b`), where `P_n`
is obtained by applying the Gram–Schmidt orthonormalization process to the shifted monomials
`(X - (a + b)/2)^n` in `L²((a, b), exp(2(θ - (a + b)/2)) dθ)`.

Establishes exact polynomial degrees (`deg P_n = n`), interval orthonormality of both `{P_n}` and
`{ψ_n}`, `C^∞` regularity, shift-derivative formulas for all iterated derivatives `ψ_n^{(k)}`,
non-vanishing of every iterated derivative on `(a, b)`, completeness as a `HilbertBasis` of
`MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo a b))` for any `[RCLike 𝕜]`, and
the upper-triangular unit-determinant property (`det S = 1`) of the finite-dimensional `N × N`
derivative Gram matrix `S_{m, n} = ∫_a^b ψ_m(θ) ψ_n'(θ) dθ`.

## Main declarations

* `Polynomial.klibanovMidpoint`, `Polynomial.klibanovMidpoint_def`,
  `Polynomial.klibanovWeight`, `Polynomial.klibanovWeight_def`, `Polynomial.klibanovWeight_pos`,
  `Polynomial.klibanovWeightMeasure`, `Polynomial.klibanovWeightMeasure_def`.
* `Polynomial.klibanovBasisPoly`, `Polynomial.degree_klibanovBasisPoly`,
  `Polynomial.natDegree_klibanovBasisPoly`, `Polynomial.leadingCoeff_klibanovBasisPoly_pos`,
  `Polynomial.klibanovBasisPoly_ne_zero`, `Polynomial.klibanovBasisPoly_of_le`,
  `Polynomial.klibanovBasisPoly_zero`, `Polynomial.intervalIntegral_klibanovBasisPoly_mul_exp`,
  `Polynomial.klibanovBasisPoly_eq_of_orthonormal`.
* `Polynomial.klibanovBasisFun`, `Polynomial.klibanovBasisFun_def`,
  `Polynomial.klibanovBasisFun_of_le`, `Polynomial.contDiff_klibanovBasisFun`,
  `Polynomial.continuous_klibanovBasisFun`, `Polynomial.differentiable_klibanovBasisFun`,
  `Polynomial.memLp_klibanovBasisFun`, `Polynomial.hasDerivAt_klibanovBasisFun`,
  `Polynomial.deriv_klibanovBasisFun`, `Polynomial.klibanovShiftDerivPoly`,
  `Polynomial.iteratedDeriv_klibanovBasisFun`,
  `Polynomial.exists_mem_Ioo_iteratedDeriv_klibanovBasisFun_ne_zero`,
  `Polynomial.integral_Ioo_iteratedDeriv_klibanovBasisFun_sq_pos`,
  `Polynomial.intervalIntegral_klibanovBasisFun_mul`,
  `Polynomial.integral_Ioo_klibanovBasisFun_mul`,
  `Polynomial.klibanovHilbertBasis`, `Polynomial.coeFn_klibanovHilbertBasis`.
* `Polynomial.klibanovDerivEntry`, `Polynomial.klibanovDerivEntry_def`,
  `Polynomial.klibanovDerivEntry_self`, `Polynomial.klibanovDerivEntry_of_lt`,
  `Polynomial.klibanovDerivMatrix`, `Polynomial.klibanovDerivMatrix_def`,
  `Polynomial.klibanovDerivMatrix_apply`, `Polynomial.klibanovDerivMatrix_eq_zero_of_lt`,
  `Polynomial.klibanovDerivMatrix_diag`, `Polynomial.det_klibanovDerivMatrix_eq_one`,
  `Polynomial.isUnit_det_klibanovDerivMatrix`.

## References

* Loc H. Nguyen, Huong T. Vu, *Reconstructing a space-dependent source term via the
  quasi-reversibility method*, arXiv:2210.09112 (2022) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Nat

namespace Polynomial

section WeightAndMeasure

/-- Midpoint `(a + b) / 2` of the interval `(a, b)`. -/
@[expose] def klibanovMidpoint (a b : ℝ) : ℝ :=
  (a + b) / 2

/-- Definitional expansion of `klibanovMidpoint`. -/
theorem klibanovMidpoint_def (a b : ℝ) :
    klibanovMidpoint a b = (a + b) / 2 :=
  rfl

/-- Klibanov exponential weight `θ ↦ exp(2 * (θ - (a + b) / 2))` on `(a, b)`. -/
@[expose] def klibanovWeight (a b θ : ℝ) : ℝ :=
  Real.exp (2 * (θ - klibanovMidpoint a b))

/-- Definitional expansion of `klibanovWeight`. -/
theorem klibanovWeight_def (a b θ : ℝ) :
    klibanovWeight a b θ = Real.exp (2 * (θ - klibanovMidpoint a b)) :=
  rfl

/-- Strict positivity of `klibanovWeight a b θ` for all `a, b, θ : ℝ`. -/
theorem klibanovWeight_pos (a b θ : ℝ) :
    0 < klibanovWeight a b θ :=
  Real.exp_pos _

/-- Weighted Lebesgue measure `(volume.restrict (Ioo a b)).withDensity` with weight
`klibanovWeight a b`. -/
@[expose] def klibanovWeightMeasure (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo a b)).withDensity (fun θ ↦ ENNReal.ofReal (klibanovWeight a b θ))

/-- Definitional expansion of `klibanovWeightMeasure`. -/
theorem klibanovWeightMeasure_def (a b : ℝ) :
    klibanovWeightMeasure a b =
      (volume.restrict (Ioo a b)).withDensity (fun θ ↦ ENNReal.ofReal (klibanovWeight a b θ)) :=
  rfl

private lemma continuous_klibanovWeight (a b : ℝ) : Continuous (klibanovWeight a b) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))

private lemma measurable_klibanovWeight (a b : ℝ) : Measurable (klibanovWeight a b) :=
  (continuous_klibanovWeight a b).measurable

private lemma integrable_of_continuous_klibanovWeightMeasure (a b : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Integrable f (klibanovWeightMeasure a b) := by
  rw [klibanovWeightMeasure_def,
    integrable_withDensity_iff (measurable_klibanovWeight a b).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcont : Continuous fun θ : ℝ ↦ klibanovWeight a b θ * f θ :=
    (continuous_klibanovWeight a b).mul hf
  have hint : IntegrableOn (fun θ : ℝ ↦ klibanovWeight a b θ * f θ) (Ioo a b) volume :=
    (hcont.integrableOn_Icc (μ := volume) (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  refine hint.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
  rw [ENNReal.toReal_ofReal (klibanovWeight_pos a b θ).le, mul_comm]

private lemma exp_moment_klibanovWeightMeasure (a b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun θ : ℝ ↦ Real.exp (c * |θ|))
      ((volume.restrict (Ioo a b)).withDensity
        fun θ ↦ ENNReal.ofReal (klibanovWeight a b θ)) :=
  ⟨1, one_pos, (klibanovWeightMeasure_def a b) ▸
    integrable_of_continuous_klibanovWeightMeasure a b
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))⟩

private lemma ae_klibanovWeightMeasure_iff_ae_Ioo (a b : ℝ) {p : ℝ → Prop} :
    (∀ᵐ θ ∂(klibanovWeightMeasure a b), p θ) ↔
      ∀ᵐ θ ∂(volume.restrict (Ioo a b)), p θ := by
  rw [klibanovWeightMeasure_def,
    ae_withDensity_iff (measurable_klibanovWeight a b).ennreal_ofReal]
  constructor
  · intro h
    filter_upwards [h] with θ hθ
    exact hθ (ENNReal.ofReal_pos.mpr (klibanovWeight_pos a b θ)).ne'
  · intro h
    filter_upwards [h] with θ hθ _
    exact hθ

end WeightAndMeasure

section OrthogonalPolynomials

private def klibanovShiftedMonomial (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  (X - C (klibanovMidpoint a b)) ^ n

private lemma monic_klibanovShiftedMonomial (a b : ℝ) (n : ℕ) :
    (klibanovShiftedMonomial a b n).Monic :=
  (monic_X_sub_C (klibanovMidpoint a b)).pow n

private lemma degree_klibanovShiftedMonomial (a b : ℝ) (n : ℕ) :
    (klibanovShiftedMonomial a b n).degree = (n : WithBot ℕ) := by
  have hm := monic_klibanovShiftedMonomial a b n
  have hnat : (klibanovShiftedMonomial a b n).natDegree = n := by
    simp [klibanovShiftedMonomial]
  rw [degree_eq_natDegree hm.ne_zero, hnat]

private lemma memLp_eval_klibanovWeightMeasure (a b : ℝ) (p : Polynomial ℝ) :
    MemLp p.eval 2 (klibanovWeightMeasure a b) := by
  have h := TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ)
    (exp_moment_klibanovWeightMeasure a b) p
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, ← klibanovWeightMeasure_def] using h

private noncomputable def toLpKlibanov (a b : ℝ) :
    Polynomial ℝ →ₗ[ℝ] Lp ℝ 2 (klibanovWeightMeasure a b) where
  toFun p := (memLp_eval_klibanovWeightMeasure a b p).toLp p.eval
  map_add' p q := by
    have hev : (p + q).eval = p.eval + q.eval := by ext θ; simp only [eval_add, Pi.add_apply]
    simp_rw [hev]
    exact MemLp.toLp_add (memLp_eval_klibanovWeightMeasure a b p)
      (memLp_eval_klibanovWeightMeasure a b q)
  map_smul' r p := by
    rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [(memLp_eval_klibanovWeightMeasure a b (r • p)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_eval_klibanovWeightMeasure a b p).toLp p.eval),
      (memLp_eval_klibanovWeightMeasure a b p).coeFn_toLp] with θ h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, eval_smul]

private lemma toLpKlibanov_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (toLpKlibanov a b) := by
  rw [injective_iff_map_eq_zero' (toLpKlibanov a b)]
  intro p
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ map_zero _⟩
  have hae : p.eval =ᵐ[klibanovWeightMeasure a b] 0 :=
    (memLp_eval_klibanovWeightMeasure a b p).coeFn_toLp.symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hp)
  have haeIoo : ∀ᵐ θ ∂(volume.restrict (Ioo a b)), p.eval θ = 0 :=
    (ae_klibanovWeightMeasure_iff_ae_Ioo a b).mp hae
  have hzero : ∀ θ ∈ Ioo a b, p.eval θ = 0 := by
    have hopen : IsOpen {θ ∈ Ioo a b | p.eval θ ≠ 0} :=
      isOpen_Ioo.inter (isOpen_ne_fun p.continuous continuous_const)
    have hmeas : volume {θ ∈ Ioo a b | p.eval θ ≠ 0} = 0 := by
      rw [ae_iff] at haeIoo
      rw [Measure.restrict_apply' measurableSet_Ioo] at haeIoo
      rwa [Set.inter_comm] at haeIoo
    have hemp : {θ ∈ Ioo a b | p.eval θ ≠ 0} = ∅ :=
      (hopen.measure_eq_zero_iff volume).mp hmeas
    intro θ hθ
    by_contra hne
    have hmem : θ ∈ ({θ ∈ Ioo a b | p.eval θ ≠ 0} : Set ℝ) := ⟨hθ, hne⟩
    rw [hemp] at hmem
    exact hmem
  exact eq_zero_of_infinite_isRoot p ((Ioo_infinite hab).mono fun θ hθ ↦ hzero θ hθ)

private lemma linearIndependent_toLpKlibanov_shiftedMonomial {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ (fun n ↦ toLpKlibanov a b (klibanovShiftedMonomial a b n)) := by
  let S : Polynomial.Sequence ℝ :=
    ⟨klibanovShiftedMonomial a b, degree_klibanovShiftedMonomial a b⟩
  exact S.linearIndependent.map' (toLpKlibanov a b)
    (LinearMap.ker_eq_bot.mpr (toLpKlibanov_injective hab))

private noncomputable def klibanovUnnormedPoly (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  klibanovShiftedMonomial a b n -
    ∑ i ∈ (Finset.Iio n).attach,
      (inner ℝ (toLpKlibanov a b (klibanovUnnormedPoly a b i.val))
          (toLpKlibanov a b (klibanovShiftedMonomial a b n)) /
        ‖toLpKlibanov a b (klibanovUnnormedPoly a b i.val)‖ ^ 2) •
      klibanovUnnormedPoly a b i.val
termination_by n
decreasing_by exact Finset.mem_Iio.mp i.property

private lemma toLpKlibanov_klibanovUnnormedPoly (a b : ℝ) (n : ℕ) :
    toLpKlibanov a b (klibanovUnnormedPoly a b n) =
      InnerProductSpace.gramSchmidt ℝ
        (fun k ↦ toLpKlibanov a b (klibanovShiftedMonomial a b k)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [klibanovUnnormedPoly,
      Finset.sum_attach (Finset.Iio n) fun i ↦
        (inner ℝ (toLpKlibanov a b (klibanovUnnormedPoly a b i))
            (toLpKlibanov a b (klibanovShiftedMonomial a b n)) /
          ‖toLpKlibanov a b (klibanovUnnormedPoly a b i)‖ ^ 2) •
        klibanovUnnormedPoly a b i,
      map_sub, map_sum]
    have hgs := InnerProductSpace.gramSchmidt_def'' ℝ
      (fun k ↦ toLpKlibanov a b (klibanovShiftedMonomial a b k)) n
    have hsub := eq_sub_of_add_eq hgs.symm
    rw [hsub]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_Iio.mp hi
    rw [map_smul, ih i hin, RCLike.ofReal_real_eq_id, id_eq]

private lemma monic_and_degree_klibanovUnnormedPoly (a b : ℝ) (n : ℕ) :
    (klibanovUnnormedPoly a b n).Monic ∧
      (klibanovUnnormedPoly a b n).degree = (n : WithBot ℕ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [klibanovUnnormedPoly,
      Finset.sum_attach (Finset.Iio n) fun i ↦
        (inner ℝ (toLpKlibanov a b (klibanovUnnormedPoly a b i))
            (toLpKlibanov a b (klibanovShiftedMonomial a b n)) /
          ‖toLpKlibanov a b (klibanovUnnormedPoly a b i)‖ ^ 2) •
        klibanovUnnormedPoly a b i]
    have hlt :
        (∑ i ∈ Finset.Iio n,
          (inner ℝ (toLpKlibanov a b (klibanovUnnormedPoly a b i))
              (toLpKlibanov a b (klibanovShiftedMonomial a b n)) /
            ‖toLpKlibanov a b (klibanovUnnormedPoly a b i)‖ ^ 2) •
          klibanovUnnormedPoly a b i).degree <
        (klibanovShiftedMonomial a b n).degree := by
      rw [degree_klibanovShiftedMonomial]
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_
      have hin : i < n := Finset.mem_Iio.mp hi
      refine lt_of_le_of_lt (degree_smul_le _ _) ?_
      rw [(ih i hin).2]
      exact WithBot.coe_lt_coe.mpr hin
    refine ⟨(monic_klibanovShiftedMonomial a b n).sub_of_left hlt, ?_⟩
    rw [degree_sub_eq_left_of_degree_lt hlt, degree_klibanovShiftedMonomial]

private lemma degree_klibanovUnnormedPoly (a b : ℝ) (n : ℕ) :
    (klibanovUnnormedPoly a b n).degree = (n : WithBot ℕ) :=
  (monic_and_degree_klibanovUnnormedPoly a b n).2

/-- The `n`-th Klibanov orthogonal polynomial on `(a, b)`, obtained by Gram–Schmidt
orthonormalization of `(X - (a + b) / 2)^n` in `L²((a, b), exp(2(θ - (a + b) / 2)) dθ)`. -/
def klibanovBasisPoly (a b : ℝ) (n : ℕ) : Polynomial ℝ :=
  (‖toLpKlibanov a b (klibanovUnnormedPoly a b n)‖)⁻¹ • klibanovUnnormedPoly a b n

private lemma toLpKlibanov_klibanovBasisPoly (a b : ℝ) (n : ℕ) :
    toLpKlibanov a b (klibanovBasisPoly a b n) =
      InnerProductSpace.gramSchmidtNormed ℝ
        (fun k ↦ toLpKlibanov a b (klibanovShiftedMonomial a b k)) n := by
  unfold klibanovBasisPoly
  rw [map_smul, InnerProductSpace.gramSchmidtNormed,
    toLpKlibanov_klibanovUnnormedPoly, RCLike.ofReal_real_eq_id, id_eq]

/-- Exact degree of `klibanovBasisPoly a b n` in `WithBot ℕ` for `a < b`. -/
theorem degree_klibanovBasisPoly {a b : ℝ} (hab : a < b) (n : ℕ) :
    (klibanovBasisPoly a b n).degree = (n : WithBot ℕ) := by
  have hne : toLpKlibanov a b (klibanovUnnormedPoly a b n) ≠ 0 := by
    rw [toLpKlibanov_klibanovUnnormedPoly]
    exact InnerProductSpace.gramSchmidt_ne_zero n
      (linearIndependent_toLpKlibanov_shiftedMonomial hab)
  have hsc : (‖toLpKlibanov a b (klibanovUnnormedPoly a b n)‖)⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr hne)
  unfold klibanovBasisPoly
  rw [degree_smul_of_smul_regular _ (smul_right_injective ℝ hsc),
    degree_klibanovUnnormedPoly]

/-- Exact natural degree of `klibanovBasisPoly a b n` for `a < b`. -/
theorem natDegree_klibanovBasisPoly {a b : ℝ} (hab : a < b) (n : ℕ) :
    (klibanovBasisPoly a b n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_klibanovBasisPoly hab n)

/-- Strict positivity of the leading coefficient of `klibanovBasisPoly a b n` for `a < b`. -/
theorem leadingCoeff_klibanovBasisPoly_pos {a b : ℝ} (hab : a < b) (n : ℕ) :
    0 < (klibanovBasisPoly a b n).leadingCoeff := by
  have hne : toLpKlibanov a b (klibanovUnnormedPoly a b n) ≠ 0 := by
    rw [toLpKlibanov_klibanovUnnormedPoly]
    exact InnerProductSpace.gramSchmidt_ne_zero n
      (linearIndependent_toLpKlibanov_shiftedMonomial hab)
  have hpos : 0 < (‖toLpKlibanov a b (klibanovUnnormedPoly a b n)‖)⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr hne)
  unfold klibanovBasisPoly
  rw [leadingCoeff_smul_of_smul_regular _ (smul_right_injective ℝ hpos.ne'),
    (monic_and_degree_klibanovUnnormedPoly a b n).1.leadingCoeff, smul_eq_mul, mul_one]
  exact hpos

/-- Non-vanishing of `klibanovBasisPoly a b n` for `a < b`. -/
theorem klibanovBasisPoly_ne_zero {a b : ℝ} (hab : a < b) (n : ℕ) :
    klibanovBasisPoly a b n ≠ 0 :=
  leadingCoeff_ne_zero.mp (leadingCoeff_klibanovBasisPoly_pos hab n).ne'

/-- Degenerate-interval vanishing: when `b ≤ a`, `klibanovBasisPoly a b n = 0`. -/
theorem klibanovBasisPoly_of_le {a b : ℝ} (hba : b ≤ a) (n : ℕ) :
    klibanovBasisPoly a b n = 0 := by
  have hmeas : klibanovWeightMeasure a b = 0 := Measure.ext fun s _ ↦ by
    simp [klibanovWeightMeasure_def, Set.Ioo_eq_empty_of_le hba]
  have hnorm : ‖toLpKlibanov a b (klibanovUnnormedPoly a b n)‖ = 0 := by
    rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hint0 : ∀ f : ℝ → ℝ, ∫ θ, f θ ∂(klibanovWeightMeasure a b) = 0 := fun f ↦ by
      rw [hmeas, integral_zero_measure]
    exact hint0 _
  unfold klibanovBasisPoly
  rw [hnorm, inv_zero, zero_smul]

private lemma inner_toLpKlibanov_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (p q : Polynomial ℝ) :
    inner ℝ (toLpKlibanov a b p) (toLpKlibanov a b q) =
      ∫ θ in a..b, p.eval θ * q.eval θ * Real.exp (2 * (θ - klibanovMidpoint a b)) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : ∫ θ, inner ℝ (toLpKlibanov a b p θ) (toLpKlibanov a b q θ)
        ∂(klibanovWeightMeasure a b) =
      ∫ θ, p.eval θ * q.eval θ ∂(klibanovWeightMeasure a b) := by
    dsimp only [toLpKlibanov, LinearMap.coe_mk, AddHom.coe_mk]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_eval_klibanovWeightMeasure a b p).coeFn_toLp,
      (memLp_eval_klibanovWeightMeasure a b q).coeFn_toLp] with θ hθp hθq
    rw [hθp, hθq, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hae, klibanovWeightMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_klibanovWeight a b).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [intervalIntegral.integral_of_le hab, ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [ENNReal.toReal_ofReal (klibanovWeight_pos a b θ).le, smul_eq_mul, klibanovWeight_def]
  ring

/-- Weighted interval orthonormality of `klibanovBasisPoly a b` on `(a, b)` for `a < b`:
`∫ θ in a..b, P_m(θ) P_n(θ) exp(2 (θ - (a + b) / 2)) = δ_{m, n}`. -/
theorem intervalIntegral_klibanovBasisPoly_mul_exp {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ θ in a..b,
      (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
        Real.exp (2 * (θ - klibanovMidpoint a b)) =
      if m = n then 1 else 0 := by
  have horth : Orthonormal ℝ
      (InnerProductSpace.gramSchmidtNormed ℝ
        (fun k ↦ toLpKlibanov a b (klibanovShiftedMonomial a b k))) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal
      (linearIndependent_toLpKlibanov_shiftedMonomial hab)
  have hinner : inner ℝ (toLpKlibanov a b (klibanovBasisPoly a b m))
      (toLpKlibanov a b (klibanovBasisPoly a b n)) = if m = n then 1 else 0 := by
    rw [toLpKlibanov_klibanovBasisPoly, toLpKlibanov_klibanovBasisPoly]
    exact orthonormal_iff_ite.mp horth m n
  rwa [inner_toLpKlibanov_eq_intervalIntegral hab.le] at hinner

/-- Closed-form initial polynomial `P_0 = ((exp(b - a) - exp(a - b)) / 2)^{-1/2}` for `a < b`. -/
theorem klibanovBasisPoly_zero {a b : ℝ} (hab : a < b) :
    klibanovBasisPoly a b 0 =
      C (Real.sqrt ((Real.exp (b - a) - Real.exp (a - b)) / 2))⁻¹ := by
  have h0 : klibanovUnnormedPoly a b 0 = 1 := by
    have hIio : (Finset.Iio 0 : Finset ℕ) = ∅ := rfl
    rw [klibanovUnnormedPoly, hIio]
    simp [klibanovShiftedMonomial]
  have hsq : ‖toLpKlibanov a b 1‖ ^ 2 = (Real.exp (b - a) - Real.exp (a - b)) / 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLpKlibanov_eq_intervalIntegral hab.le]
    simp only [eval_one, one_mul]
    have hderiv : ∀ θ ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ Real.exp (2 * (t - klibanovMidpoint a b)) / 2)
          (Real.exp (2 * (θ - klibanovMidpoint a b))) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t - klibanovMidpoint a b)) 2 θ := by
        simpa using ((hasDerivAt_id θ).sub_const (klibanovMidpoint a b)).const_mul 2
      convert (h1.exp).div_const (2 : ℝ) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_klibanovWeight a b).intervalIntegrable a b)]
    rw [klibanovMidpoint_def]
    have hb : 2 * (b - (a + b) / 2) = b - a := by ring
    have ha : 2 * (a - (a + b) / 2) = a - b := by ring
    rw [hb, ha, sub_div]
  have hnorm : ‖toLpKlibanov a b (klibanovUnnormedPoly a b 0)‖ =
      Real.sqrt ((Real.exp (b - a) - Real.exp (a - b)) / 2) := by
    rw [h0, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  unfold klibanovBasisPoly
  rw [hnorm, h0, smul_eq_C_mul, mul_one]

/-- Uniqueness of `klibanovBasisPoly a b` among degree-`n`, positive-leading-coefficient
orthonormal polynomial sequences on `(a, b)` with respect to `klibanovWeight a b` (`a < b`). -/
theorem klibanovBasisPoly_eq_of_orthonormal {a b : ℝ} (hab : a < b)
    {P : ℕ → Polynomial ℝ}
    (hdeg : ∀ n, (P n).degree = (n : WithBot ℕ))
    (hlc : ∀ n, 0 < (P n).leadingCoeff)
    (horth : ∀ m n,
      ∫ θ in a..b, (P m).eval θ * (P n).eval θ * klibanovWeight a b θ =
        if m = n then 1 else 0)
    (n : ℕ) :
    P n = klibanovBasisPoly a b n := by
  let Q := klibanovBasisPoly a b
  let SQ : Polynomial.Sequence ℝ := ⟨Q, degree_klibanovBasisPoly hab⟩
  have hcoeffQ : ∀ i < n + 1, IsUnit (SQ i).leadingCoeff := fun i _ ↦
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (klibanovBasisPoly_ne_zero hab i))
  have hPmem : P n ∈ Submodule.span ℝ (Q '' Set.Iio (n + 1)) := by
    rw [SQ.span_degreeLT hcoeffQ, mem_degreeLT, hdeg n]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  rw [Submodule.mem_span_image_iff_exists_fun] at hPmem
  obtain ⟨t, ht, c, hc⟩ := hPmem
  let cf : ℕ → ℝ := fun i ↦ if hi : i ∈ t then c ⟨i, hi⟩ else 0
  have hcf : ∑ i ∈ Finset.range (n + 1), cf i • Q i = P n := by
    have htsub : t ⊆ Finset.range (n + 1) := fun i hi ↦
      Finset.mem_range.mpr (Set.mem_Iio.mp (ht hi))
    rw [← Finset.sum_subset htsub]
    · rw [← hc]
      symm
      rw [← Finset.sum_coe_sort t]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [cf, i.property]
    · intro i _ hit
      simp [cf, hit]
  let SP : Polynomial.Sequence ℝ := ⟨P, hdeg⟩
  have hcoeffP : ∀ i < n, IsUnit (SP i).leadingCoeff := fun i _ ↦
    isUnit_iff_ne_zero.mpr (hlc i).ne'
  let mkLin (r₀ : Polynomial ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∫ θ in a..b, q.eval θ * r₀.eval θ * klibanovWeight a b θ
      map_add' := fun u v ↦ by
        have hint (w : Polynomial ℝ) : IntervalIntegrable
            (fun θ ↦ w.eval θ * r₀.eval θ * klibanovWeight a b θ) volume a b :=
          ((w.continuous.mul r₀.continuous).mul
            (continuous_klibanovWeight a b)).intervalIntegrable a b
        have heq : (fun θ ↦ (u + v).eval θ * r₀.eval θ * klibanovWeight a b θ) =
            fun θ ↦ u.eval θ * r₀.eval θ * klibanovWeight a b θ +
              v.eval θ * r₀.eval θ * klibanovWeight a b θ := by
          ext θ; rw [eval_add]; ring
        rw [heq, intervalIntegral.integral_add (hint u) (hint v)]
      map_smul' := fun s u ↦ by
        have heq : (fun θ ↦ (s • u).eval θ * r₀.eval θ * klibanovWeight a b θ) =
            fun θ ↦ s * (u.eval θ * r₀.eval θ * klibanovWeight a b θ) := by
          ext θ; simp only [eval_smul, smul_eq_mul]; ring
        rw [RingHom.id_apply, smul_eq_mul, heq, intervalIntegral.integral_const_mul] }
  have hP_orth_lt : ∀ r : Polynomial ℝ, r.degree < (n : WithBot ℕ) →
      ∫ θ in a..b, (P n).eval θ * r.eval θ * klibanovWeight a b θ = 0 := by
    intro r hr
    have hrmem : r ∈ Submodule.span ℝ (P '' Set.Iio n) := by
      rw [SP.span_degreeLT hcoeffP, mem_degreeLT]; exact hr
    let L := mkLin (P n)
    have hcomm : (∫ θ in a..b, (P n).eval θ * r.eval θ * klibanovWeight a b θ) = L r := by
      dsimp only [L, mkLin, LinearMap.coe_mk, AddHom.coe_mk]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcomm]
    refine Submodule.span_induction ?_ (map_zero L)
      (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun s u _ hu ↦ by rw [map_smul, hu, smul_zero]) hrmem
    rintro _ ⟨i, hi, rfl⟩
    have hcommi : L (SP i) =
        ∫ θ in a..b, (P n).eval θ * (P i).eval θ * klibanovWeight a b θ := by
      dsimp only [L, mkLin, LinearMap.coe_mk, AddHom.coe_mk, SP]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcommi, horth n i, ite_eq_right (Set.mem_Iio.mp hi).ne']
  have hc_zero : ∀ j ∈ Finset.range n, cf j = 0 := by
    intro j hj
    have hjlt : (Q j).degree < (n : WithBot ℕ) := by
      rw [degree_klibanovBasisPoly hab j]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)
    have hint_zero := hP_orth_lt (Q j) hjlt
    have hint_eval :
        ∫ θ in a..b, (P n).eval θ * (Q j).eval θ * klibanovWeight a b θ = cf j := by
      have hcomm : (∫ θ in a..b, (P n).eval θ * (Q j).eval θ * klibanovWeight a b θ) =
          (mkLin (Q j)) (P n) := rfl
      rw [hcomm, ← hcf, map_sum]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          (mkLin (Q j)) (cf i • Q i) = if i = j then cf j else 0 := by
        intro i _
        rw [map_smul, smul_eq_mul]
        dsimp only [mkLin, LinearMap.coe_mk, AddHom.coe_mk]
        have hQij := intervalIntegral_klibanovBasisPoly_mul_exp hab i j
        simp_rw [← klibanovWeight_def] at hQij
        rw [hQij]
        split_ifs with hij
        · rw [hij, mul_one]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hjmem : j ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      simp [hjmem]
    linarith
  have hPeq : P n = cf n • Q n := by
    rw [← hcf, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun j hj ↦ by rw [hc_zero j hj, zero_smul]), zero_add]
  have hsq : cf n ^ 2 = 1 := by
    have h1 := horth n n
    rw [ite_eq_left rfl, hPeq] at h1
    have hcongr :
        (fun θ ↦ (cf n • Q n).eval θ * (cf n • Q n).eval θ * klibanovWeight a b θ) =
        fun θ ↦ cf n ^ 2 * ((Q n).eval θ * (Q n).eval θ * klibanovWeight a b θ) := by
      ext θ; simp only [eval_smul, smul_eq_mul]; ring
    rw [hcongr, intervalIntegral.integral_const_mul] at h1
    have hQnn := intervalIntegral_klibanovBasisPoly_mul_exp hab n n
    simp only [← klibanovWeight_def, ↓reduceIte] at hQnn
    rw [hQnn, mul_one] at h1
    exact h1
  have hcn_pos : 0 < cf n := by
    have hlcP := hlc n
    have hlcQ := leadingCoeff_klibanovBasisPoly_pos hab n
    rw [hPeq] at hlcP
    by_cases hcn0 : cf n = 0
    · simp [hcn0] at hlcP
    · rw [leadingCoeff_smul_of_smul_regular _ (smul_right_injective ℝ hcn0), smul_eq_mul] at hlcP
      exact pos_of_mul_pos_left hlcP hlcQ.le
  have hcn1 : cf n = 1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · linarith
  rw [hPeq, hcn1, one_smul]

end OrthogonalPolynomials

section KlibanovBasisFunctions

/-- The `n`-th Klibanov exponential-monomial basis function
`ψ_n(θ) = P_n(θ) exp(θ - (a + b) / 2)` on `(a, b)`. -/
@[expose] def klibanovBasisFun (a b : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (klibanovBasisPoly a b n).eval θ * Real.exp (θ - klibanovMidpoint a b)

/-- Definitional expansion of `klibanovBasisFun`. -/
theorem klibanovBasisFun_def (a b : ℝ) (n : ℕ) (θ : ℝ) :
    klibanovBasisFun a b n θ =
      (klibanovBasisPoly a b n).eval θ * Real.exp (θ - klibanovMidpoint a b) :=
  rfl

/-- Degenerate-interval vanishing: when `b ≤ a`, `klibanovBasisFun a b n θ = 0`. -/
theorem klibanovBasisFun_of_le {a b : ℝ} (hba : b ≤ a) (n : ℕ) (θ : ℝ) :
    klibanovBasisFun a b n θ = 0 := by
  rw [klibanovBasisFun_def, klibanovBasisPoly_of_le hba n, eval_zero, zero_mul]

private lemma contDiff_eval_polynomial (p : Polynomial ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hev : (p + q).eval = p.eval + q.eval := by ext θ; simp only [eval_add, Pi.add_apply]
    rw [hev]
    exact hp.add hq
  | monomial n c =>
    have hev : (monomial n c).eval = fun θ : ℝ ↦ c * θ ^ n := by
      ext θ; simp only [eval_monomial]
    rw [hev]
    exact contDiff_const.mul (contDiff_id.pow n)

/-- Smoothness (`ContDiff ℝ m`) of `klibanovBasisFun a b n` for every order `m`. -/
theorem contDiff_klibanovBasisFun (a b : ℝ) (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (klibanovBasisFun a b n) :=
  (contDiff_eval_polynomial (klibanovBasisPoly a b n)).mul
    (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))

/-- Continuity of `klibanovBasisFun a b n` on `ℝ`. -/
theorem continuous_klibanovBasisFun (a b : ℝ) (n : ℕ) :
    Continuous (klibanovBasisFun a b n) :=
  (contDiff_klibanovBasisFun a b n (m := ⊤)).continuous

/-- Differentiability of `klibanovBasisFun a b n` on `ℝ`. -/
theorem differentiable_klibanovBasisFun (a b : ℝ) (n : ℕ) :
    Differentiable ℝ (klibanovBasisFun a b n) :=
  (contDiff_klibanovBasisFun a b n (m := ⊤)).differentiable (by simp)

/-- Every Klibanov basis function `klibanovBasisFun a b n` belongs to `L²((a, b))`. -/
theorem memLp_klibanovBasisFun (a b : ℝ) (n : ℕ) :
    MemLp (klibanovBasisFun a b n) 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_klibanovBasisFun a b n).continuousOn
  refine MemLp.of_bound (continuous_klibanovBasisFun a b n).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact hC θ (Ioo_subset_Icc_self hθ)

/-- Pointwise derivative `HasDerivAt` of `klibanovBasisFun a b n` at `θ : ℝ`. -/
theorem hasDerivAt_klibanovBasisFun (a b : ℝ) (n : ℕ) (θ : ℝ) :
    HasDerivAt (klibanovBasisFun a b n)
      (((klibanovBasisPoly a b n).derivative.eval θ + (klibanovBasisPoly a b n).eval θ) *
        Real.exp (θ - klibanovMidpoint a b)) θ := by
  have hp := (klibanovBasisPoly a b n).hasDerivAt θ
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (t - klibanovMidpoint a b))
      (Real.exp (θ - klibanovMidpoint a b) * 1) θ :=
    HasDerivAt.exp ((hasDerivAt_id θ).sub_const (klibanovMidpoint a b))
  have hmul : HasDerivAt (klibanovBasisFun a b n)
      ((klibanovBasisPoly a b n).derivative.eval θ * Real.exp (θ - klibanovMidpoint a b) +
        (klibanovBasisPoly a b n).eval θ * (Real.exp (θ - klibanovMidpoint a b) * 1)) θ :=
    hp.mul he
  convert hmul using 1
  ring

/-- Derivative formula for `klibanovBasisFun a b n` at any `θ : ℝ`:
`deriv (klibanovBasisFun a b n) θ = (P_n'(θ) + P_n(θ)) exp(θ - (a + b) / 2)`. -/
theorem deriv_klibanovBasisFun (a b : ℝ) (n : ℕ) (θ : ℝ) :
    deriv (klibanovBasisFun a b n) θ =
      ((klibanovBasisPoly a b n).derivative.eval θ + (klibanovBasisPoly a b n).eval θ) *
        Real.exp (θ - klibanovMidpoint a b) :=
  (hasDerivAt_klibanovBasisFun a b n θ).deriv

/-- Shift-derivative polynomial sequence `D_sh^k p = (I + d/dX)^k p` on `ℝ[X]`. -/
@[expose] def klibanovShiftDerivPoly (p : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => p
  | k + 1 => klibanovShiftDerivPoly p k + (klibanovShiftDerivPoly p k).derivative

/-- Base step of `klibanovShiftDerivPoly`: `D_sh^0 p = p`. -/
@[simp, grind =] theorem klibanovShiftDerivPoly_zero (p : Polynomial ℝ) :
    klibanovShiftDerivPoly p 0 = p :=
  rfl

/-- Inductive step of `klibanovShiftDerivPoly`: `D_sh^{k+1} p = D_sh^k p + (D_sh^k p)'`. -/
@[simp, grind =] theorem klibanovShiftDerivPoly_succ (p : Polynomial ℝ) (k : ℕ) :
    klibanovShiftDerivPoly p (k + 1) =
      klibanovShiftDerivPoly p k + (klibanovShiftDerivPoly p k).derivative :=
  rfl

/-- First step of `klibanovShiftDerivPoly`: `D_sh^1 p = p + p'`. -/
theorem klibanovShiftDerivPoly_one (p : Polynomial ℝ) :
    klibanovShiftDerivPoly p 1 = p + p.derivative :=
  rfl

/-- `klibanovShiftDerivPoly` preserves polynomial `degree`. -/
@[simp, grind =] theorem degree_klibanovShiftDerivPoly (p : Polynomial ℝ) (k : ℕ) :
    (klibanovShiftDerivPoly p k).degree = p.degree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [klibanovShiftDerivPoly_succ]
    by_cases h0 : klibanovShiftDerivPoly p k = 0
    · simp [h0, ← ih]
    · rw [degree_add_eq_left_of_degree_lt (degree_derivative_lt h0), ih]

/-- `klibanovShiftDerivPoly` preserves `natDegree`. -/
@[simp, grind =] theorem natDegree_klibanovShiftDerivPoly (p : Polynomial ℝ) (k : ℕ) :
    (klibanovShiftDerivPoly p k).natDegree = p.natDegree :=
  natDegree_eq_natDegree (degree_klibanovShiftDerivPoly p k)

/-- `klibanovShiftDerivPoly` preserves `leadingCoeff`. -/
@[simp, grind =] theorem leadingCoeff_klibanovShiftDerivPoly (p : Polynomial ℝ) (k : ℕ) :
    (klibanovShiftDerivPoly p k).leadingCoeff = p.leadingCoeff := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [klibanovShiftDerivPoly_succ]
    by_cases h0 : klibanovShiftDerivPoly p k = 0
    · simp [h0, ← ih]
    · rw [leadingCoeff_add_of_degree_lt' (degree_derivative_lt h0), ih]

private lemma deriv_eval_mul_klibanovExp (a b : ℝ) (p : Polynomial ℝ) (θ : ℝ) :
    deriv (fun t ↦ p.eval t * Real.exp (t - klibanovMidpoint a b)) θ =
      (p + p.derivative).eval θ * Real.exp (θ - klibanovMidpoint a b) := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (t - klibanovMidpoint a b))
      (Real.exp (θ - klibanovMidpoint a b) * 1) θ :=
    HasDerivAt.exp ((hasDerivAt_id θ).sub_const (klibanovMidpoint a b))
  have hd := (p.hasDerivAt θ).fun_mul he
  rw [hd.deriv, eval_add]
  ring

/-- Iterated derivative formula for `klibanovBasisFun`:
`iteratedDeriv k (klibanovBasisFun a b n) θ = (D_sh^k P_n)(θ) * exp(θ - (a + b) / 2)`. -/
theorem iteratedDeriv_klibanovBasisFun (a b : ℝ) (n k : ℕ) (θ : ℝ) :
    iteratedDeriv k (klibanovBasisFun a b n) θ =
      (klibanovShiftDerivPoly (klibanovBasisPoly a b n) k).eval θ *
        Real.exp (θ - klibanovMidpoint a b) := by
  have hfn : ∀ p : Polynomial ℝ,
      iteratedDeriv k (fun t ↦ p.eval t * Real.exp (t - klibanovMidpoint a b)) =
        fun t ↦ (klibanovShiftDerivPoly p k).eval t *
          Real.exp (t - klibanovMidpoint a b) := by
    intro p
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      rw [deriv_eval_mul_klibanovExp, klibanovShiftDerivPoly_succ]
  exact congrFun (hfn (klibanovBasisPoly a b n)) θ

/-- Non-vanishing of every iterated derivative of `klibanovBasisFun a b n` on `(a, b)`
for `a < b`. -/
theorem exists_mem_Ioo_iteratedDeriv_klibanovBasisFun_ne_zero {a b : ℝ} (hab : a < b)
    (n k : ℕ) : ∃ θ ∈ Ioo a b, iteratedDeriv k (klibanovBasisFun a b n) θ ≠ 0 := by
  have hne : klibanovShiftDerivPoly (klibanovBasisPoly a b n) k ≠ 0 := fun h0 ↦ by
    have hd := degree_klibanovShiftDerivPoly (klibanovBasisPoly a b n) k
    rw [h0, degree_zero, degree_klibanovBasisPoly hab n] at hd
    exact WithBot.bot_ne_coe hd
  have hnot : ¬ ∀ θ ∈ Ioo a b,
      (klibanovShiftDerivPoly (klibanovBasisPoly a b n) k).eval θ = 0 := fun hz ↦
    hne (eq_zero_of_infinite_isRoot _ ((Ioo_infinite hab).mono fun θ hθ ↦ hz θ hθ))
  push Not at hnot
  obtain ⟨θ, hθ, hval⟩ := hnot
  refine ⟨θ, hθ, ?_⟩
  rw [iteratedDeriv_klibanovBasisFun]
  exact mul_ne_zero hval (Real.exp_pos _).ne'

/-- Strict positivity of the squared `L²((a, b))` norm of every iterated derivative of
`klibanovBasisFun a b n` for `a < b`. -/
theorem integral_Ioo_iteratedDeriv_klibanovBasisFun_sq_pos {a b : ℝ} (hab : a < b)
    (n k : ℕ) : 0 < ∫ θ in Ioo a b, (iteratedDeriv k (klibanovBasisFun a b n) θ) ^ 2 := by
  obtain ⟨θ₀, hθ₀, hne⟩ := exists_mem_Ioo_iteratedDeriv_klibanovBasisFun_ne_zero hab n k
  have hcont : Continuous (iteratedDeriv k (klibanovBasisFun a b n)) :=
    (contDiff_klibanovBasisFun a b n (m := ⊤)).continuous_iteratedDeriv k (by simp)
  have hint : IntegrableOn (fun θ ↦ (iteratedDeriv k (klibanovBasisFun a b n) θ) ^ 2)
      (Ioo a b) volume :=
    ((hcont.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  have hopen : IsOpen
      (Function.support (fun θ ↦ (iteratedDeriv k (klibanovBasisFun a b n) θ) ^ 2) ∩
        Ioo a b) :=
    ((hcont.pow 2).isOpen_support).inter isOpen_Ioo
  exact hopen.measure_pos volume ⟨θ₀, pow_ne_zero 2 hne, hθ₀⟩

/-- Interval orthonormality of `klibanovBasisFun a b` on `(a, b)` for `a < b`:
`∫ θ in a..b, ψ_m(θ) ψ_n(θ) = δ_{m, n}`. -/
theorem intervalIntegral_klibanovBasisFun_mul {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ θ in a..b, klibanovBasisFun a b m θ * klibanovBasisFun a b n θ =
      if m = n then 1 else 0 := by
  have hcongr : ∫ θ in a..b, klibanovBasisFun a b m θ * klibanovBasisFun a b n θ =
      ∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [klibanovBasisFun_def, klibanovBasisFun_def,
      show 2 * (θ - klibanovMidpoint a b) =
        (θ - klibanovMidpoint a b) + (θ - klibanovMidpoint a b) by ring,
      Real.exp_add]
    ring
  rw [hcongr, intervalIntegral_klibanovBasisPoly_mul_exp hab m n]

/-- Set-integral orthonormality of `klibanovBasisFun a b` on `Ioo a b` for `a < b`:
`∫ θ in Ioo a b, ψ_m(θ) ψ_n(θ) = δ_{m, n}`. -/
theorem integral_Ioo_klibanovBasisFun_mul {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ θ in Ioo a b, klibanovBasisFun a b m θ * klibanovBasisFun a b n θ =
      if m = n then 1 else 0 := by
  rw [← intervalIntegral_klibanovBasisFun_mul hab m n,
    intervalIntegral.integral_of_le hab.le, ← integral_Ioc_eq_integral_Ioo]

private lemma integral_klibanovBasisPoly_mul_klibanovWeight_Ioo {a b : ℝ} (hab : a < b)
    (m n : ℕ) :
    (∫ θ in Ioo a b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          klibanovWeight a b θ) =
      if m = n then 1 else 0 := by
  rw [← intervalIntegral_klibanovBasisPoly_mul_exp hab m n,
    intervalIntegral.integral_of_le hab.le, ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [klibanovWeight_def]

private lemma memLp_klibanovBasisPoly (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) (n : ℕ) :
    MemLp (fun θ : ℝ ↦ (algebraMap ℝ 𝕜)
        ((klibanovBasisPoly a b n).eval θ / Real.sqrt (1 : ℝ))) 2
      ((volume.restrict (Ioo a b)).withDensity
        fun θ ↦ ENNReal.ofReal (klibanovWeight a b θ)) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := 𝕜) (exp_moment_klibanovWeightMeasure a b)
    (klibanovBasisPoly a b) (fun _ ↦ (1 : ℝ)) n

/-- **Klibanov's exponential-monomial `HilbertBasis` of `L²(a, b)`**: for `a < b` and any scalar
field `[RCLike 𝕜]`, the functions `θ ↦ algebraMap ℝ 𝕜 (klibanovBasisFun a b n θ)` form a complete
orthonormal basis of `MeasureTheory.Lp 𝕜 2 (MeasureTheory.volume.restrict (Set.Ioo a b))`. -/
def klibanovHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioo a b))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := 𝕜)
    (fun n θ ↦ (klibanovBasisPoly a b n).eval θ)
    (klibanovWeight a b) (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall (klibanovWeight_pos a b))
    (measurable_klibanovWeight a b).aemeasurable
    (fun _ ↦ one_pos)
    (integral_klibanovBasisPoly_mul_klibanovWeight_Ioo hab)
    (memLp_klibanovBasisPoly 𝕜 a b)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜)
      (klibanovBasisPoly a b) (klibanovWeight a b) (fun _ ↦ (1 : ℝ))
      (degree_klibanovBasisPoly hab) (fun _ ↦ one_pos)
      (exp_moment_klibanovWeightMeasure a b) (memLp_klibanovBasisPoly 𝕜 a b))

/-- **Element-level characterization of `klibanovHilbertBasis`**: the `n`-th basis vector is
represented almost everywhere on `(a, b)` by `θ ↦ algebraMap ℝ 𝕜 (klibanovBasisFun a b n θ)`. -/
theorem coeFn_klibanovHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {a b : ℝ} (hab : a < b) (n : ℕ) :
    ⇑(klibanovHilbertBasis 𝕜 hab n) =ᵐ[volume.restrict (Ioo a b)]
      fun θ ↦ algebraMap ℝ 𝕜 (klibanovBasisFun a b n θ) := by
  unfold klibanovHilbertBasis
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := 𝕜)
    (fun n θ ↦ (klibanovBasisPoly a b n).eval θ)
    (klibanovWeight a b) (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall (klibanovWeight_pos a b))
    (measurable_klibanovWeight a b).aemeasurable
    (fun _ ↦ one_pos)
    (integral_klibanovBasisPoly_mul_klibanovWeight_Ioo hab)
    (memLp_klibanovBasisPoly 𝕜 a b)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜)
      (klibanovBasisPoly a b) (klibanovWeight a b) (fun _ ↦ (1 : ℝ))
      (degree_klibanovBasisPoly hab) (fun _ ↦ one_pos)
      (exp_moment_klibanovWeightMeasure a b) (memLp_klibanovBasisPoly 𝕜 a b)) n] with θ hθ
  rw [hθ]
  congr 1
  rw [klibanovBasisFun_def, Real.sqrt_one, div_one, klibanovWeight_def,
    show 2 * (θ - klibanovMidpoint a b) =
      (θ - klibanovMidpoint a b) + (θ - klibanovMidpoint a b) by ring,
    Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_nonneg _)]

end KlibanovBasisFunctions

section DerivativeMatrix

private lemma intervalIntegral_klibanovBasisPoly_mul_of_degree_lt {a b : ℝ} (hab : a < b)
    {m : ℕ} {r : Polynomial ℝ} (hr : r.degree < (m : WithBot ℕ)) :
    ∫ θ in a..b,
      (klibanovBasisPoly a b m).eval θ * r.eval θ *
        Real.exp (2 * (θ - klibanovMidpoint a b)) = 0 := by
  let S : Polynomial.Sequence ℝ := ⟨klibanovBasisPoly a b, degree_klibanovBasisPoly hab⟩
  have hcoeff : ∀ i < m, IsUnit (S i).leadingCoeff := fun i _ ↦
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i))
  have hrspan : r ∈ Submodule.span ℝ (S '' Set.Iio m) := by
    rw [S.span_degreeLT hcoeff, Polynomial.mem_degreeLT]
    exact hr
  let L : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * q.eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))
      map_add' := fun p q ↦ by
        have hint_p : IntervalIntegrable
            (fun θ ↦ (klibanovBasisPoly a b m).eval θ * p.eval θ *
              Real.exp (2 * (θ - klibanovMidpoint a b))) volume a b :=
          (((klibanovBasisPoly a b m).continuous.mul p.continuous).mul
            (continuous_klibanovWeight a b)).intervalIntegrable a b
        have hint_q : IntervalIntegrable
            (fun θ ↦ (klibanovBasisPoly a b m).eval θ * q.eval θ *
              Real.exp (2 * (θ - klibanovMidpoint a b))) volume a b :=
          (((klibanovBasisPoly a b m).continuous.mul q.continuous).mul
            (continuous_klibanovWeight a b)).intervalIntegrable a b
        have heq : (fun θ ↦ (klibanovBasisPoly a b m).eval θ * (p + q).eval θ *
            Real.exp (2 * (θ - klibanovMidpoint a b))) =
            fun θ ↦ ((klibanovBasisPoly a b m).eval θ * p.eval θ *
              Real.exp (2 * (θ - klibanovMidpoint a b))) +
              ((klibanovBasisPoly a b m).eval θ * q.eval θ *
                Real.exp (2 * (θ - klibanovMidpoint a b))) := by
          ext θ; rw [eval_add]; ring
        rw [heq, intervalIntegral.integral_add hint_p hint_q]
      map_smul' := fun c p ↦ by
        have heq : (fun θ ↦ (klibanovBasisPoly a b m).eval θ * (c • p).eval θ *
            Real.exp (2 * (θ - klibanovMidpoint a b))) =
            fun θ ↦ c * ((klibanovBasisPoly a b m).eval θ * p.eval θ *
              Real.exp (2 * (θ - klibanovMidpoint a b))) := by
          ext θ; simp only [eval_smul, smul_eq_mul]; ring
        rw [RingHom.id_apply, smul_eq_mul, heq, intervalIntegral.integral_const_mul] }
  have hL : ∀ q ∈ Submodule.span ℝ (S '' Set.Iio m), L q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ (map_zero L)
      (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [map_smul, hu, smul_zero]) hq
    rintro _ ⟨i, hi, rfl⟩
    have him : m ≠ i := (Set.mem_Iio.mp hi).ne'
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, S]
    rw [intervalIntegral_klibanovBasisPoly_mul_exp hab m i, ite_eq_right him]
  exact hL r hrspan

private lemma degree_derivative_klibanovBasisPoly_lt {a b : ℝ} (hab : a < b)
    {m n : ℕ} (hnm : n ≤ m) :
    ((klibanovBasisPoly a b n).derivative).degree < (m : WithBot ℕ) := by
  have hne : klibanovBasisPoly a b n ≠ 0 :=
    degree_ne_bot.mp (by rw [degree_klibanovBasisPoly hab n]; exact WithBot.coe_ne_bot)
  exact lt_of_lt_of_le (degree_derivative_lt hne)
    (by rw [degree_klibanovBasisPoly hab n]; exact WithBot.coe_le_coe.mpr hnm)

/-- Matrix entry `S_{m, n} = ∫ θ in a..b, ψ_m(θ) ψ_n'(θ)` of Klibanov's derivative operator in the
exponential-monomial basis on `(a, b)`. -/
@[expose] def klibanovDerivEntry (a b : ℝ) (m n : ℕ) : ℝ :=
  ∫ θ in a..b, klibanovBasisFun a b m θ * deriv (klibanovBasisFun a b n) θ

/-- Definitional expansion of `klibanovDerivEntry`. -/
theorem klibanovDerivEntry_def (a b : ℝ) (m n : ℕ) :
    klibanovDerivEntry a b m n =
      ∫ θ in a..b, klibanovBasisFun a b m θ * deriv (klibanovBasisFun a b n) θ :=
  rfl

private lemma klibanovDerivEntry_eq_add (a b : ℝ) (m n : ℕ) :
    klibanovDerivEntry a b m n =
      (∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).derivative.eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))) +
      (∫ θ in a..b,
        (klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))) := by
  rw [klibanovDerivEntry_def]
  have heq : (fun θ : ℝ ↦ klibanovBasisFun a b m θ * deriv (klibanovBasisFun a b n) θ) =
      fun θ : ℝ ↦
        ((klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).derivative.eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))) +
        ((klibanovBasisPoly a b m).eval θ * (klibanovBasisPoly a b n).eval θ *
          Real.exp (2 * (θ - klibanovMidpoint a b))) := by
    ext θ
    rw [klibanovBasisFun_def, deriv_klibanovBasisFun,
      show 2 * (θ - klibanovMidpoint a b) =
        (θ - klibanovMidpoint a b) + (θ - klibanovMidpoint a b) by ring,
      Real.exp_add]
    ring
  rw [heq]
  exact intervalIntegral.integral_add
    ((((klibanovBasisPoly a b m).continuous.mul
        (klibanovBasisPoly a b n).derivative.continuous).mul
      (continuous_klibanovWeight a b)).intervalIntegrable a b)
    ((((klibanovBasisPoly a b m).continuous.mul
        (klibanovBasisPoly a b n).continuous).mul
      (continuous_klibanovWeight a b)).intervalIntegrable a b)

/-- Diagonal entries of Klibanov's derivative matrix equal `1` whenever `a < b`. -/
theorem klibanovDerivEntry_self {a b : ℝ} (hab : a < b) (n : ℕ) :
    klibanovDerivEntry a b n n = 1 := by
  rw [klibanovDerivEntry_eq_add,
    intervalIntegral_klibanovBasisPoly_mul_of_degree_lt hab
      (degree_derivative_klibanovBasisPoly_lt hab le_rfl),
    intervalIntegral_klibanovBasisPoly_mul_exp hab n n, ite_eq_left rfl, zero_add]

/-- Strictly lower-triangular entries (`n < m`) of Klibanov's derivative matrix vanish whenever
`a < b`. -/
theorem klibanovDerivEntry_of_lt {a b : ℝ} (hab : a < b) {m n : ℕ} (hnm : n < m) :
    klibanovDerivEntry a b m n = 0 := by
  rw [klibanovDerivEntry_eq_add,
    intervalIntegral_klibanovBasisPoly_mul_of_degree_lt hab
      (degree_derivative_klibanovBasisPoly_lt hab hnm.le),
    intervalIntegral_klibanovBasisPoly_mul_exp hab m n, ite_eq_right hnm.ne', zero_add]

/-- Finite-dimensional `N × N` derivative Gram matrix `S_{i, j} = ∫ θ in a..b, ψ_i(θ) ψ_j'(θ)` in
Klibanov's exponential-monomial basis on `(a, b)`. -/
@[expose] def klibanovDerivMatrix (a b : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ klibanovDerivEntry a b i.val j.val

/-- Definitional expansion of `klibanovDerivMatrix`. -/
theorem klibanovDerivMatrix_def (a b : ℝ) (N : ℕ) :
    klibanovDerivMatrix a b N = Matrix.of fun i j ↦ klibanovDerivEntry a b i.val j.val :=
  rfl

/-- Entrywise evaluation of `klibanovDerivMatrix`. -/
@[simp, grind =]
theorem klibanovDerivMatrix_apply (a b : ℝ) (N : ℕ) (i j : Fin N) :
    klibanovDerivMatrix a b N i j = klibanovDerivEntry a b i.val j.val :=
  rfl

/-- Upper-triangularity of `klibanovDerivMatrix a b N` for `a < b`: entries with `j < i` vanish. -/
theorem klibanovDerivMatrix_eq_zero_of_lt {a b : ℝ} (hab : a < b) (N : ℕ)
    {i j : Fin N} (hji : j < i) :
    klibanovDerivMatrix a b N i j = 0 :=
  klibanovDerivEntry_of_lt hab hji

/-- Unit diagonal of `klibanovDerivMatrix a b N` for `a < b`: `S_{i, i} = 1`. -/
theorem klibanovDerivMatrix_diag {a b : ℝ} (hab : a < b) (N : ℕ) (i : Fin N) :
    klibanovDerivMatrix a b N i i = 1 :=
  klibanovDerivEntry_self hab i.val

/-- Determinant of `klibanovDerivMatrix a b N` equals `1` for all `a < b` and `N : ℕ`. -/
theorem det_klibanovDerivMatrix_eq_one {a b : ℝ} (hab : a < b) (N : ℕ) :
    (klibanovDerivMatrix a b N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := klibanovDerivMatrix a b N)
    fun i j hji ↦ klibanovDerivMatrix_eq_zero_of_lt hab N hji]
  exact Finset.prod_eq_one fun i _ ↦ klibanovDerivMatrix_diag hab N i

/-- Invertibility of `klibanovDerivMatrix a b N` (`IsUnit det`) for all `a < b` and `N : ℕ`. -/
theorem isUnit_det_klibanovDerivMatrix {a b : ℝ} (hab : a < b) (N : ℕ) :
    IsUnit (klibanovDerivMatrix a b N).det := by
  rw [det_klibanovDerivMatrix_eq_one hab N]
  exact isUnit_one

end DerivativeMatrix

section Witnesses

-- Concrete witness on `(0, 2 * π)` for `N = 2`: the `2 × 2` Klibanov derivative matrix has
-- determinant `1`, diagonal entries `1`, and lower-triangular `(1, 0)` entry `0`.
example :
    (klibanovDerivMatrix 0 (2 * Real.pi) 2).det = 1 ∧
      klibanovDerivMatrix 0 (2 * Real.pi) 2 0 0 = 1 ∧
      klibanovDerivMatrix 0 (2 * Real.pi) 2 1 1 = 1 ∧
      klibanovDerivMatrix 0 (2 * Real.pi) 2 1 0 = 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  exact ⟨det_klibanovDerivMatrix_eq_one hpi 2,
    klibanovDerivMatrix_diag hpi 2 0,
    klibanovDerivMatrix_diag hpi 2 1,
    klibanovDerivMatrix_eq_zero_of_lt hpi 2 (by decide : (0 : Fin 2) < 1)⟩

end Witnesses

end Polynomial
