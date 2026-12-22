module

public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import PaperLib.Dynamics.Torus.HausdorffDimension
public import Mathlib.Analysis.Fourier.AddCircleMulti

import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Ergodic Toral Automorphisms, Halmos's Strong Mixing Theorem, and Non-Isomorphism with Rotations

This module develops the ergodic and mixing theory of hyperbolic/ergodic integer toral
automorphisms and establishes the genuine measure-theoretic (mod-0 / almost-everywhere factor)
non-isomorphism between ergodic toral automorphisms and circle rotations (Halmos 1943;
Einsiedler–Ward, Ch. 2):

1. **Non-mixing of circle rotations**: combining discrete spectrum
   (`AddCircle.hasDiscreteSpectrum_add_left`) with the infinite rank of `Lp ℂ 2 haarAddCircle`, no
   circle rotation `(α + ·)` or `(· + α)` on `AddCircle p` (`p > 0`) is weakly mixing or strongly
   mixing for either `haarAddCircle` or `volume`.
2. **Integer matrix endomorphisms and automorphisms on `UnitAddTorus d`**: canonical additive
   group homomorphisms `UnitAddTorus.matrixEndomorphism A` (for `A : Matrix d d ℤ`) and
   topological group automorphisms `UnitAddTorus.matrixAutomorphism A` (for `A : GL d ℤ`), their
   Haar-measure preservation (`A.det ≠ 0`), and the dual character action
   `mFourier k (matrixEndomorphism A x) = mFourier (Aᵀ *ᵥ k) x`.
3. **Halmos's five-way characterization**: for every `A : GL d ℤ`, the following five conditions
   are equivalent (`UnitAddTorus.ergodic_matrixAutomorphism_tfae`):
   (i) `matrixAutomorphism A` is ergodic for `volume`,
   (ii) `matrixAutomorphism A` is weakly mixing for `volume`,
   (iii) `matrixAutomorphism A` is strongly mixing for `volume`,
   (iv) no nonzero dual vector `k : d → ℤ` is periodic under `Aᵀ`,
   (v) `det (1 - A ^ m) ≠ 0` for all `m > 0`.
   The implication `(iv) → (iii)` uses the dense spanning-set Koopman criterion
   `MeasurePreserving.isStronglyMixing_prob_iff_span_tendsto_inner` applied to the Fourier modes
   `mFourier k`.
4. **Arnold's cat map and one-dimensional obstruction**: explicit witness `UnitAddTorus.catMapGL`
   for `TauCeti.catMap` satisfying strong mixing, weak mixing, and ergodicity, contrasted with the
   non-ergodicity of every `GL (Fin 1) ℤ` automorphism and the identity map on any nonempty
   `UnitAddTorus d`.
5. **Genuine measure-theoretic non-factor and non-isomorphism with circle rotations**: no ergodic
   toral automorphism admits an almost-everywhere measure-preserving factor map onto any circle
   rotation, nor a mod-0 measurable isomorphism (`MeasureTheory.IsMeasurablyIsomorphic`), nor a
   full-measure invariant-subset measurable equivalence, nor a global almost-everywhere equivariant
   measurable equivalence, with both `UnitAddTorus d` and `Dynamics.FlatTorus n` formulations.

## Main declarations

- `AddCircle.one_lt_rank_Lp_two_haarAddCircle`, `AddCircle.not_isWeaklyMixing_add_left`,
  `AddCircle.not_isStronglyMixing_add_left`, `AddCircle.not_isWeaklyMixing_add_right`,
  `AddCircle.not_isStronglyMixing_add_right`, `AddCircle.not_isWeaklyMixing_add_left_volume`,
  `AddCircle.not_isStronglyMixing_add_left_volume`,
  `AddCircle.not_isWeaklyMixing_add_right_volume`,
  `AddCircle.not_isStronglyMixing_add_right_volume`.
- `UnitAddTorus.matrixEndomorphism`, `UnitAddTorus.matrixEndomorphism_def`,
  `UnitAddTorus.matrixEndomorphism_apply`, `UnitAddTorus.continuous_matrixEndomorphism`,
  `UnitAddTorus.measurable_matrixEndomorphism`, `UnitAddTorus.matrixEndomorphism_one`,
  `UnitAddTorus.matrixEndomorphism_mul`, `UnitAddTorus.matrixEndomorphism_iterate`,
  `UnitAddTorus.matrixEndomorphism_coe`, `UnitAddTorus.matrixEndomorphism_surjective`,
  `UnitAddTorus.measurePreserving_matrixEndomorphism`.
- `UnitAddTorus.matrixAutomorphism`, `UnitAddTorus.matrixAutomorphism_def`,
  `UnitAddTorus.matrixAutomorphism_apply`, `UnitAddTorus.matrixAutomorphism_symm_apply`,
  `UnitAddTorus.matrixAutomorphism_iterate`,
  `UnitAddTorus.measurePreserving_matrixAutomorphism`,
  `UnitAddTorus.measurePreserving_matrixAutomorphism_symm`,
  `UnitAddTorus.mFourier_matrixEndomorphism`,
  `UnitAddTorus.mFourier_matrixEndomorphism_iterate`,
  `UnitAddTorus.mFourier_matrixAutomorphism_iterate`.
- `UnitAddTorus.ergodic_matrixAutomorphism_tfae`,
  `UnitAddTorus.isStronglyMixing_of_ergodic_matrixAutomorphism`,
  `UnitAddTorus.isWeaklyMixing_of_ergodic_matrixAutomorphism`,
  `UnitAddTorus.ergodic_matrixAutomorphism_iff_no_periodic_dual`,
  `UnitAddTorus.ergodic_matrixAutomorphism_iff_det_one_sub_pow_ne_zero`,
  `UnitAddTorus.isStronglyMixing_matrixAutomorphism_iff_det_one_sub_pow_ne_zero`.
- `UnitAddTorus.catMapGL`, `UnitAddTorus.catMapGL_def`, `UnitAddTorus.catMapGL_val`,
  `UnitAddTorus.isStronglyMixing_catMap`, `UnitAddTorus.isWeaklyMixing_catMap`,
  `UnitAddTorus.ergodic_catMap`, `UnitAddTorus.not_ergodic_matrixAutomorphism_fin_one`,
  `UnitAddTorus.not_ergodic_matrixAutomorphism_one`.
- `UnitAddTorus.not_exists_ae_semiconj_add_left`,
  `UnitAddTorus.not_exists_ae_semiconj_add_right`,
  `UnitAddTorus.not_exists_ae_semiconj_add_left_volume`,
  `UnitAddTorus.not_exists_ae_semiconj_add_right_volume`,
  `UnitAddTorus.not_isMeasurablyIsomorphic_add_left`,
  `UnitAddTorus.not_isMeasurablyIsomorphic_add_right`,
  `UnitAddTorus.not_isMeasurablyIsomorphic_add_left_volume`,
  `UnitAddTorus.not_isMeasurablyIsomorphic_add_right_volume`,
  `UnitAddTorus.not_exists_measurableEquiv_fullMeasure_add_left`,
  `UnitAddTorus.not_exists_measurableEquiv_ae_semiconj_add_left`,
  `UnitAddTorus.exists_ergodic_automorphism_not_isMeasurablyIsomorphic_rotation`.
- `Dynamics.flatTorusContinuousAddEquivUnitAddTorus_toralEndomorphism`,
  `Dynamics.measurePreserving_toralEndomorphism`,
  `Dynamics.isMeasurablyIsomorphic_toralEndomorphism_matrixEndomorphism`,
  `Dynamics.ergodic_toralEndomorphism_tfae`,
  `Dynamics.isStronglyMixing_of_ergodic_toralEndomorphism`,
  `Dynamics.isStronglyMixing_toralEndomorphism_catMap`,
  `Dynamics.ergodic_toralEndomorphism_catMap`,
  `Dynamics.not_exists_ae_semiconj_toralEndomorphism_add_left`,
  `Dynamics.not_isMeasurablyIsomorphic_toralEndomorphism_add_left`,
  `Dynamics.not_exists_measurableEquiv_fullMeasure_toralEndomorphism_add_left`.

## References

* Nicholas Chiem, *Uniform positivity of the Lyapunov exponent for $C^1$ monotone potentials
  generated by the cat map*, arXiv:2502.18628 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

/-! ### 1. Circle rotations are never weakly or strongly mixing -/

namespace AddCircle

section NonMixing

private lemma isWeaklyMixing_of_smul {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) (hwm : IsWeaklyMixing T (c • μ)) :
    IsWeaklyMixing T μ := by
  have hfin_c : IsFiniteMeasure (c • μ) := hwm.isFiniteMeasure
  have hμ_lt : μ Set.univ < ⊤ := by
    have h := hfin_c.measure_univ_lt_top
    rw [smul_apply, smul_eq_mul] at h
    exact (ENNReal.mul_lt_top_iff.mp h).elim (fun h1 ↦ h1.2)
      (fun h2 ↦ h2.elim (fun h0 ↦ absurd h0 hc0) (fun h0 ↦ h0.symm ▸ ENNReal.zero_lt_top))
  have hfin : IsFiniteMeasure μ := ⟨hμ_lt⟩
  have hmp_c : MeasurePreserving T (c • μ) (c • μ) := hwm.measurePreserving
  have hmp : MeasurePreserving T μ μ := by
    refine ⟨hmp_c.measurable, Measure.ext fun s hs ↦ ?_⟩
    have hmap := congrArg (fun m : Measure X ↦ m s) hmp_c.map_eq
    rw [Measure.map_apply hmp_c.measurable hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      at hmap
    rw [Measure.map_apply hmp_c.measurable hs]
    exact (ENNReal.mul_right_inj hc0 hc_top).mp hmap
  have hr_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
  refine isWeaklyMixing_iff.mpr ⟨hfin, hmp, fun A B hA hB ↦ ?_⟩
  have hlim := hwm.tendsto_cesaro_abs_sub hA hB
  have hreal (s : Set X) : (c • μ).real s = c.toReal * μ.real s := by
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, measureReal_def]
  have hscaled := hlim.const_mul (c.toReal ^ 2)⁻¹
  rw [mul_zero] at hscaled
  refine hscaled.congr fun N ↦ ?_
  have hterm (k : ℕ) :
      |(c • μ).real (T^[k] ⁻¹' A ∩ B) * (c • μ).real Set.univ -
          (c • μ).real A * (c • μ).real B| =
        c.toReal ^ 2 * |μ.real Set.univ * μ.real (T^[k] ⁻¹' A ∩ B) - μ.real A * μ.real B| := by
    simp only [hreal]
    have hfac :
        (c.toReal * μ.real (T^[k] ⁻¹' A ∩ B)) * (c.toReal * μ.real Set.univ) -
          (c.toReal * μ.real A) * (c.toReal * μ.real B) =
        c.toReal ^ 2 * (μ.real Set.univ * μ.real (T^[k] ⁻¹' A ∩ B) - μ.real A * μ.real B) := by
      ring
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg c.toReal)]
  simp_rw [hterm, ← Finset.mul_sum]
  have hr2 : c.toReal ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
  field_simp [hr2]

/-- The Hilbert space `Lp ℂ 2 haarAddCircle` has rank strictly greater than `1` (in fact at least
`ℵ₀`, witnessed by the orthonormal Fourier characters `fourierLp 2 n`). -/
theorem one_lt_rank_Lp_two_haarAddCircle (p : ℝ) [hp : Fact (0 < p)] :
    1 < Module.rank ℂ (Lp ℂ 2 (@haarAddCircle p hp)) :=
  lt_of_lt_of_le Cardinal.one_lt_aleph0
    ((orthonormal_fourier (T := p)).linearIndependent.aleph0_le_rank)

variable {p : ℝ} [hp : Fact (0 < p)]

/-- No left circle rotation `(α + ·)` on `AddCircle p` is weakly mixing for `haarAddCircle`. -/
theorem not_isWeaklyMixing_add_left (α : AddCircle p) :
    ¬ IsWeaklyMixing (α + ·) (@haarAddCircle p hp) := fun hwm ↦
  hwm.not_hasDiscreteSpectrum_of_one_lt_rank (one_lt_rank_Lp_two_haarAddCircle p)
    (hasDiscreteSpectrum_add_left α)

/-- No left circle rotation `(α + ·)` on `AddCircle p` is strongly mixing for `haarAddCircle`. -/
theorem not_isStronglyMixing_add_left (α : AddCircle p) :
    ¬ IsStronglyMixing (α + ·) (@haarAddCircle p hp) := fun hsm ↦
  not_isWeaklyMixing_add_left α hsm.isWeaklyMixing

/-- No right circle rotation `(· + α)` on `AddCircle p` is weakly mixing for `haarAddCircle`. -/
theorem not_isWeaklyMixing_add_right (α : AddCircle p) :
    ¬ IsWeaklyMixing (· + α) (@haarAddCircle p hp) := by
  have heq : (· + α) = (α + ·) := funext fun x ↦ add_comm x α
  rw [heq]
  exact not_isWeaklyMixing_add_left α

/-- No right circle rotation `(· + α)` on `AddCircle p` is strongly mixing for `haarAddCircle`. -/
theorem not_isStronglyMixing_add_right (α : AddCircle p) :
    ¬ IsStronglyMixing (· + α) (@haarAddCircle p hp) := fun hsm ↦
  not_isWeaklyMixing_add_right α hsm.isWeaklyMixing

/-- No left circle rotation `(α + ·)` on `AddCircle p` is weakly mixing for `volume`. -/
theorem not_isWeaklyMixing_add_left_volume (α : AddCircle p) :
    ¬ IsWeaklyMixing (α + ·) (volume : Measure (AddCircle p)) := fun hwm ↦ by
  rw [volume_eq_smul_haarAddCircle] at hwm
  exact not_isWeaklyMixing_add_left α
    (isWeaklyMixing_of_smul (ENNReal.ofReal_pos.mpr hp.out).ne' ENNReal.ofReal_ne_top hwm)

/-- No left circle rotation `(α + ·)` on `AddCircle p` is strongly mixing for `volume`. -/
theorem not_isStronglyMixing_add_left_volume (α : AddCircle p) :
    ¬ IsStronglyMixing (α + ·) (volume : Measure (AddCircle p)) := fun hsm ↦
  not_isWeaklyMixing_add_left_volume α hsm.isWeaklyMixing

/-- No right circle rotation `(· + α)` on `AddCircle p` is weakly mixing for `volume`. -/
theorem not_isWeaklyMixing_add_right_volume (α : AddCircle p) :
    ¬ IsWeaklyMixing (· + α) (volume : Measure (AddCircle p)) := by
  have heq : (· + α) = (α + ·) := funext fun x ↦ add_comm x α
  rw [heq]
  exact not_isWeaklyMixing_add_left_volume α

/-- No right circle rotation `(· + α)` on `AddCircle p` is strongly mixing for `volume`. -/
theorem not_isStronglyMixing_add_right_volume (α : AddCircle p) :
    ¬ IsStronglyMixing (· + α) (volume : Measure (AddCircle p)) := fun hsm ↦
  not_isWeaklyMixing_add_right_volume α hsm.isWeaklyMixing

end NonMixing

end AddCircle

/-! ### 2. Integer matrix endomorphisms and automorphisms of `UnitAddTorus d` -/

namespace UnitAddTorus

section MatrixEndomorphism

variable {d : Type*} [Fintype d]

/-- The additive group endomorphism of `UnitAddTorus d = d → UnitAddCircle` induced by an integer
matrix `A : Matrix d d ℤ`, given coordinatewise by `(A x)_i = ∑ j, A i j • x j`. -/
def matrixEndomorphism (A : Matrix d d ℤ) : UnitAddTorus d →+ UnitAddTorus d where
  toFun x i := ∑ j : d, A i j • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]

/-- Definitional formula for `UnitAddTorus.matrixEndomorphism`. -/
lemma matrixEndomorphism_def (A : Matrix d d ℤ) :
    (matrixEndomorphism A : UnitAddTorus d → UnitAddTorus d) =
      fun x i ↦ ∑ j : d, A i j • x j := by rfl

/-- Coordinate evaluation of `UnitAddTorus.matrixEndomorphism`. -/
@[simp, grind =]
lemma matrixEndomorphism_apply (A : Matrix d d ℤ) (x : UnitAddTorus d) (i : d) :
    matrixEndomorphism A x i = ∑ j : d, A i j • x j := by rfl

/-- Every integer matrix endomorphism of `UnitAddTorus d` is continuous. -/
@[fun_prop]
theorem continuous_matrixEndomorphism (A : Matrix d d ℤ) :
    Continuous (matrixEndomorphism A) := by
  change Continuous (fun x : UnitAddTorus d ↦ fun i : d ↦ ∑ j : d, A i j • x j)
  fun_prop

/-- Every integer matrix endomorphism of `UnitAddTorus d` is Borel measurable. -/
@[fun_prop]
theorem measurable_matrixEndomorphism (A : Matrix d d ℤ) :
    Measurable (matrixEndomorphism A) :=
  (continuous_matrixEndomorphism A).measurable

/-- The identity matrix induces the identity endomorphism of `UnitAddTorus d`. -/
@[simp]
theorem matrixEndomorphism_one [DecidableEq d] :
    matrixEndomorphism (1 : Matrix d d ℤ) = AddMonoidHom.id (UnitAddTorus d) := by
  refine AddMonoidHom.ext fun x ↦ funext fun i ↦ ?_
  rw [matrixEndomorphism_apply, AddMonoidHom.id_apply]
  have hterm (j : d) : (1 : Matrix d d ℤ) i j • x j = if i = j then x j else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, hij]
  simp_rw [hterm]
  simp

/-- Matrix multiplication corresponds to composition of toral endomorphisms. -/
theorem matrixEndomorphism_mul (A B : Matrix d d ℤ) :
    matrixEndomorphism (A * B) = (matrixEndomorphism A).comp (matrixEndomorphism B) := by
  refine AddMonoidHom.ext fun x ↦ funext fun i ↦ ?_
  rw [matrixEndomorphism_apply, AddMonoidHom.comp_apply, matrixEndomorphism_apply]
  have hlhs : ∑ j : d, (A * B) i j • x j = ∑ j : d, ∑ k : d, (A i k * B k j) • x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
  have hrhs : ∑ k : d, A i k • (matrixEndomorphism B x k) =
      ∑ k : d, ∑ j : d, (A i k * B k j) • x j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [matrixEndomorphism_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (mul_zsmul _ _ _).symm
  rw [hlhs, hrhs]
  exact Finset.sum_comm

/-- Matrix powers correspond to iterates of `UnitAddTorus.matrixEndomorphism`. -/
theorem matrixEndomorphism_iterate [DecidableEq d] (A : Matrix d d ℤ) (m : ℕ) :
    (matrixEndomorphism A)^[m] = matrixEndomorphism (A ^ m) := by
  induction m with
  | zero =>
    ext x i
    simp [matrixEndomorphism_one]
  | succ m ih =>
    ext x i
    rw [Function.iterate_succ', Function.comp_apply, ih, pow_succ', matrixEndomorphism_mul,
      AddMonoidHom.comp_apply]

/-- Action of `UnitAddTorus.matrixEndomorphism A` on the quotient projection from `d → ℝ`. -/
theorem matrixEndomorphism_coe (A : Matrix d d ℤ) (v : d → ℝ) :
    matrixEndomorphism A (fun j ↦ (v j : UnitAddCircle)) =
      fun i ↦ (((A.map (Int.castRingHom ℝ)) *ᵥ v) i : UnitAddCircle) := by
  ext i
  rw [matrixEndomorphism_apply, Matrix.mulVec, dotProduct]
  have hcoe (k : ℤ) (r : ℝ) : k • (r : UnitAddCircle) = ((k : ℝ) * r : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  simp_rw [hcoe]
  have hsum : ∀ (s : Finset d) (f : d → ℝ),
      (∑ j ∈ s, (f j : UnitAddCircle)) = ((∑ j ∈ s, f j : ℝ) : UnitAddCircle) := by
    classical
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      rfl
  rw [hsum]
  simp [Matrix.map_apply]

/-- Every nonsingular integer matrix (`A.det ≠ 0`) induces a surjective endomorphism of
`UnitAddTorus d`. -/
theorem matrixEndomorphism_surjective [DecidableEq d] {A : Matrix d d ℤ} (hA : A.det ≠ 0) :
    Function.Surjective (matrixEndomorphism A) := by
  intro y
  obtain ⟨v, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe y
  let Aℝ : Matrix d d ℝ := A.map (Int.castRingHom ℝ)
  have hdet : IsUnit Aℝ.det := by
    have hmap : Aℝ.det = (A.det : ℝ) := by
      simpa [Aℝ] using (RingHom.map_det (Int.castRingHom ℝ) A).symm
    rw [hmap, isUnit_iff_ne_zero]
    exact_mod_cast hA
  refine ⟨fun j ↦ ((Aℝ⁻¹ *ᵥ v) j : UnitAddCircle), ?_⟩
  rw [matrixEndomorphism_coe]
  change (fun i ↦ ((Aℝ *ᵥ (Aℝ⁻¹ *ᵥ v)) i : UnitAddCircle)) = fun i ↦ (v i : UnitAddCircle)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aℝ hdet, Matrix.one_mulVec]

/-- Every nonsingular integer matrix (`A.det ≠ 0`) induces a Haar-measure-preserving endomorphism
of `(UnitAddTorus d, volume)`. -/
theorem measurePreserving_matrixEndomorphism [DecidableEq d] {A : Matrix d d ℤ} (hA : A.det ≠ 0) :
    MeasurePreserving (matrixEndomorphism A)
      (volume : Measure (UnitAddTorus d)) (volume : Measure (UnitAddTorus d)) :=
  (matrixEndomorphism A).measurePreserving (continuous_matrixEndomorphism A)
    (matrixEndomorphism_surjective hA) rfl

/-- The topological additive group automorphism of `UnitAddTorus d` induced by `A : GL d ℤ`. -/
def matrixAutomorphism [DecidableEq d] (A : GL d ℤ) :
    UnitAddTorus d ≃ₜ+ UnitAddTorus d where
  toFun := matrixEndomorphism A.val
  invFun := matrixEndomorphism (A⁻¹ : GL d ℤ).val
  left_inv x := by
    change ((matrixEndomorphism (A⁻¹ : GL d ℤ).val).comp (matrixEndomorphism A.val)) x = x
    rw [← matrixEndomorphism_mul, show (A⁻¹ : GL d ℤ).val * A.val = 1 from A.inv_mul,
      matrixEndomorphism_one, AddMonoidHom.id_apply]
  right_inv x := by
    change ((matrixEndomorphism A.val).comp (matrixEndomorphism (A⁻¹ : GL d ℤ).val)) x = x
    rw [← matrixEndomorphism_mul, show A.val * (A⁻¹ : GL d ℤ).val = 1 from A.mul_inv,
      matrixEndomorphism_one, AddMonoidHom.id_apply]
  map_add' := map_add (matrixEndomorphism A.val)
  continuous_toFun := continuous_matrixEndomorphism A.val
  continuous_invFun := continuous_matrixEndomorphism (A⁻¹ : GL d ℤ).val

/-- Definitional formula for the forward map of `UnitAddTorus.matrixAutomorphism`. -/
lemma matrixAutomorphism_def [DecidableEq d] (A : GL d ℤ) :
    (matrixAutomorphism A : UnitAddTorus d → UnitAddTorus d) = matrixEndomorphism A.val := by rfl

/-- Evaluation of `UnitAddTorus.matrixAutomorphism` agrees with
`UnitAddTorus.matrixEndomorphism`. -/
@[simp, grind =]
lemma matrixAutomorphism_apply [DecidableEq d] (A : GL d ℤ) (x : UnitAddTorus d) :
    matrixAutomorphism A x = matrixEndomorphism A.val x := by rfl

/-- Evaluation of the inverse of `UnitAddTorus.matrixAutomorphism`. -/
@[simp, grind =]
lemma matrixAutomorphism_symm_apply [DecidableEq d] (A : GL d ℤ) (x : UnitAddTorus d) :
    (matrixAutomorphism A).symm x = matrixEndomorphism (A⁻¹ : GL d ℤ).val x := by rfl

/-- Iterates of `UnitAddTorus.matrixAutomorphism A` correspond to powers `A.val ^ m`. -/
theorem matrixAutomorphism_iterate [DecidableEq d] (A : GL d ℤ) (m : ℕ) :
    (matrixAutomorphism A)^[m] = matrixEndomorphism (A.val ^ m) :=
  matrixEndomorphism_iterate A.val m

/-- Every toral automorphism `matrixAutomorphism A` (`A : GL d ℤ`) preserves `volume`. -/
theorem measurePreserving_matrixAutomorphism [DecidableEq d] (A : GL d ℤ) :
    MeasurePreserving (matrixAutomorphism A)
      (volume : Measure (UnitAddTorus d)) (volume : Measure (UnitAddTorus d)) :=
  (matrixEndomorphism A.val).measurePreserving (continuous_matrixEndomorphism A.val)
    (matrixAutomorphism A).surjective rfl

/-- The inverse of `matrixAutomorphism A` (`A : GL d ℤ`) preserves `volume`. -/
theorem measurePreserving_matrixAutomorphism_symm [DecidableEq d] (A : GL d ℤ) :
    MeasurePreserving (matrixAutomorphism A).symm
      (volume : Measure (UnitAddTorus d)) (volume : Measure (UnitAddTorus d)) :=
  (matrixEndomorphism (A⁻¹ : GL d ℤ).val).measurePreserving
    (continuous_matrixEndomorphism (A⁻¹ : GL d ℤ).val)
    (matrixAutomorphism A).symm.surjective rfl

private lemma fourier_apply_sum {ι : Type*} (n : ℤ) (s : Finset ι) (f : ι → UnitAddCircle) :
    AddCircle.fourier n (∑ i ∈ s, f i) = ∏ i ∈ s, AddCircle.fourier n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma fourier_sum_index {ι : Type*} (s : Finset ι) (c : ι → ℤ) (x : UnitAddCircle) :
    AddCircle.fourier (∑ i ∈ s, c i) x = ∏ i ∈ s, AddCircle.fourier (c i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.fourier_add, ih]

private lemma fourier_zsmul (m c : ℤ) (x : UnitAddCircle) :
    AddCircle.fourier m (c • x) = AddCircle.fourier (m * c) x := by
  simp only [AddCircle.fourier_apply, mul_zsmul]

/-- **Dual character action.** Composing the multivariate Fourier character `mFourier k` with
`matrixEndomorphism A` yields `mFourier (Aᵀ *ᵥ k)`. -/
theorem mFourier_matrixEndomorphism (A : Matrix d d ℤ) (k : d → ℤ) (x : UnitAddTorus d) :
    mFourier k (matrixEndomorphism A x) = mFourier (Aᵀ *ᵥ k) x := by
  simp only [mFourier, ContinuousMap.coe_mk, matrixEndomorphism_apply]
  calc
    ∏ i : d, AddCircle.fourier (k i) (∑ j : d, A i j • x j)
        = ∏ i : d, ∏ j : d, AddCircle.fourier (k i * A i j) (x j) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [fourier_apply_sum]
      refine Finset.prod_congr rfl fun j _ ↦ fourier_zsmul (k i) (A i j) (x j)
    _ = ∏ j : d, ∏ i : d, AddCircle.fourier (A i j * k i) (x j) := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
    _ = ∏ j : d, AddCircle.fourier ((Aᵀ *ᵥ k) j) (x j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← fourier_sum_index]
      rfl

/-- Iterated dual character action of `UnitAddTorus.matrixEndomorphism`. -/
theorem mFourier_matrixEndomorphism_iterate [DecidableEq d] (A : Matrix d d ℤ) (k : d → ℤ)
    (m : ℕ) (x : UnitAddTorus d) :
    mFourier k ((matrixEndomorphism A)^[m] x) = mFourier ((Aᵀ ^ m) *ᵥ k) x := by
  rw [matrixEndomorphism_iterate, mFourier_matrixEndomorphism, Matrix.transpose_pow]

/-- Iterated dual character action of `UnitAddTorus.matrixAutomorphism`. -/
theorem mFourier_matrixAutomorphism_iterate [DecidableEq d] (A : GL d ℤ) (k : d → ℤ)
    (m : ℕ) (x : UnitAddTorus d) :
    mFourier k ((matrixAutomorphism A)^[m] x) = mFourier ((A.valᵀ ^ m) *ᵥ k) x :=
  mFourier_matrixEndomorphism_iterate A.val k m x

end MatrixEndomorphism

/-! ### 3. Halmos's ergodicity and strong mixing theorem for toral automorphisms -/

section HalmosTheorem

variable {d : Type*} [Fintype d]

private lemma isProbabilityMeasure_volume_unitAddTorus :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

private lemma span_toLp_mFourier_closure_eq_top :
    (Submodule.span ℂ
      (Set.range (fun k : d → ℤ ↦
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ
          (mFourier k)))).topologicalClosure = ⊤ := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
    isProbabilityMeasure_volume_unitAddTorus
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) ℂ (volume : Measure (UnitAddTorus d)) ℂ
      ENNReal.ofNat_ne_top).topologicalClosure_map_submodule
      (span_mFourier_closure_eq_top (d := d))

variable [DecidableEq d]

private lemma transpose_inv_pow_mul_transpose_pow (A : GL d ℤ) (r : ℕ) :
    ((A⁻¹ : GL d ℤ).valᵀ ^ r) * (A.valᵀ ^ r) = 1 := by
  have hinv : (A⁻¹ : GL d ℤ).valᵀ * A.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, show A.val * (A⁻¹ : GL d ℤ).val = 1 from A.mul_inv,
      Matrix.transpose_one]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (A⁻¹ : GL d ℤ).valᵀ, hinv,
      Matrix.one_mul, ih]

private lemma transpose_pow_mulVec_ne_zero (A : GL d ℤ) {k : d → ℤ} (hk : k ≠ 0) (r : ℕ) :
    (A.valᵀ ^ r) *ᵥ k ≠ 0 := by
  intro h0
  apply hk
  have h1 := congrArg (fun v ↦ ((A⁻¹ : GL d ℤ).valᵀ ^ r) *ᵥ v) h0
  rw [Matrix.mulVec_mulVec, transpose_inv_pow_mul_transpose_pow A r, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1
  exact h1

private lemma compMeasurePreserving_iterate_toLp_mFourier (A : GL d ℤ) (k : d → ℤ) (m : ℕ) :
    (Lp.compMeasurePreserving (matrixAutomorphism A) (measurePreserving_matrixAutomorphism A))^[m]
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier k)) =
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ
        (mFourier ((A.valᵀ ^ m) *ᵥ k)) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
    isProbabilityMeasure_volume_unitAddTorus
  let hT := measurePreserving_matrixAutomorphism A
  let φ : C(UnitAddTorus d, UnitAddTorus d) :=
    ⟨matrixAutomorphism A, continuous_matrixEndomorphism A.val⟩
  have hstep (l : d → ℤ) :
      Lp.compMeasurePreserving (matrixAutomorphism A) hT
        (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier l)) =
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ
          (mFourier (A.valᵀ *ᵥ l)) := by
    have hcomp : (mFourier l).comp φ = mFourier (A.valᵀ *ᵥ l) := by
      ext x
      exact mFourier_matrixEndomorphism A.val l x
    exact (Lp.compMeasurePreserving_toLp ℂ (mFourier l) φ hT).trans (hcomp ▸ rfl)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, hstep, Matrix.mulVec_mulVec, ← pow_succ']

private lemma no_periodic_dual_of_ergodic {A : GL d ℤ}
    (herg : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d))) :
    ∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (A.valᵀ ^ m) *ᵥ k ≠ k := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
    isProbabilityMeasure_volume_unitAddTorus
  intro k hk m hm hper
  let g : ℕ → C(UnitAddTorus d, ℂ) := fun r ↦ mFourier ((A.valᵀ ^ r) *ᵥ k)
  let f : C(UnitAddTorus d, ℂ) := ∑ r ∈ Finset.range m, g r
  have hinv : (f : UnitAddTorus d → ℂ) ∘ matrixAutomorphism A = (f : UnitAddTorus d → ℂ) := by
    ext x
    simp only [Function.comp_apply, f, FunLike.coe_sum, Finset.sum_apply, g]
    have hshift (r : ℕ) :
        mFourier ((A.valᵀ ^ r) *ᵥ k) (matrixAutomorphism A x) =
          mFourier ((A.valᵀ ^ (r + 1)) *ᵥ k) x := by
      rw [matrixAutomorphism_apply, mFourier_matrixEndomorphism, Matrix.mulVec_mulVec, ← pow_succ']
    simp_rw [hshift]
    have h1 := Finset.sum_range_succ (fun r ↦ mFourier ((A.valᵀ ^ r) *ᵥ k) x) m
    have h2 := Finset.sum_range_succ' (fun r ↦ mFourier ((A.valᵀ ^ r) *ᵥ k) x) m
    have hm0 : mFourier ((A.valᵀ ^ m) *ᵥ k) x = mFourier ((A.valᵀ ^ 0) *ᵥ k) x := by
      simp [hper]
    linear_combination h1 - h2 + hm0
  obtain ⟨c, hc⟩ :=
    herg.ae_eq_const_of_ae_eq_comp_ae f.continuous.aestronglyMeasurable
      (EventuallyEq.of_eq hinv)
  have hint_g (r : ℕ) : Integrable (g r) (volume : Measure (UnitAddTorus d)) :=
    (g r).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_f : ∫ x, f x = 0 := by
    have hsum : ∫ x, f x = ∑ r ∈ Finset.range m, ∫ x, g r x := by
      simpa only [f, FunLike.coe_sum, Finset.sum_apply] using
        integral_finsetSum (Finset.range m) fun r _ ↦ hint_g r
    rw [hsum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [g, transpose_pow_mulVec_ne_zero A hk r]
  have hc0 : c = 0 := by
    have hfc : ∫ x, f x = c := by
      rw [integral_congr_ae hc]
      simp [Function.const]
    exact hfc.symm.trans hint_f
  have hf0 : (f : UnitAddTorus d → ℂ) =ᵐ[volume] 0 := hc.trans (Eventually.of_forall fun _ ↦ hc0)
  have hprod_zero : ∫ x, mFourier (-k) x * f x = 0 := by
    have hae : (fun x ↦ mFourier (-k) x * f x) =ᵐ[volume] fun _ ↦ 0 :=
      hf0.mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hae, integral_zero]
  have hprod_sum :
      ∫ x, mFourier (-k) x * f x =
        ∑ r ∈ Finset.range m, if -k + (A.valᵀ ^ r) *ᵥ k = 0 then (1 : ℂ) else 0 := by
    have hpt (x : UnitAddTorus d) :
        mFourier (-k) x * f x =
          ∑ r ∈ Finset.range m, mFourier (-k + (A.valᵀ ^ r) *ᵥ k) x := by
      simp only [f, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum, g, mFourier_add]
    simp_rw [hpt]
    rw [integral_finsetSum (Finset.range m) fun r _ ↦
      (mFourier (-k + (A.valᵀ ^ r) *ᵥ k)).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)]
    refine Finset.sum_congr rfl fun r _ ↦ TauCeti.UnitAddTorus.integral_mFourier _
  have hre_ge : (1 : ℝ) ≤ (∫ x, mFourier (-k) x * f x).re := by
    rw [hprod_sum, Complex.re_sum]
    have hnonneg : ∀ r ∈ Finset.range m,
        0 ≤ (if -k + (A.valᵀ ^ r) *ᵥ k = 0 then (1 : ℂ) else 0).re := fun r _ ↦ by
      split_ifs <;> norm_num
    have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
    have hle := Finset.single_le_sum hnonneg h0_mem
    have h0_eq : (if -k + (A.valᵀ ^ 0) *ᵥ k = 0 then (1 : ℂ) else 0).re = 1 := by
      simp
    linarith
  rw [hprod_zero, Complex.zero_re] at hre_ge
  linarith

private lemma isStronglyMixing_of_no_periodic_dual {A : GL d ℤ}
    (hno : ∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (A.valᵀ ^ m) *ᵥ k ≠ k) :
    IsStronglyMixing (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
    isProbabilityMeasure_volume_unitAddTorus
  let hT := measurePreserving_matrixAutomorphism A
  rw [hT.isStronglyMixing_prob_iff_span_tendsto_inner (𝕜 := ℂ) span_toLp_mFourier_closure_eq_top]
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  have hinner (m : ℕ) :
      ⟪(Lp.compMeasurePreserving (matrixAutomorphism A) hT)^[m]
          (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier k)),
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier l)⟫_ℂ =
        if (A.valᵀ ^ m) *ᵥ k = l then (1 : ℂ) else 0 := by
    rw [compMeasurePreserving_iterate_toLp_mFourier A k m, ContinuousMap.inner_toLp]
    have hfn :
        (fun x : UnitAddTorus d ↦
            mFourier l x * starRingEnd ℂ (mFourier ((A.valᵀ ^ m) *ᵥ k) x)) =
          fun x ↦ mFourier (l - (A.valᵀ ^ m) *ᵥ k) x := by
      ext x
      rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
    rw [hfn, TauCeti.UnitAddTorus.integral_mFourier]
    by_cases heq : (A.valᵀ ^ m) *ᵥ k = l
    · rw [heq, sub_self]; simp
    · have hsub : l - (A.valᵀ ^ m) *ᵥ k ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      rw [ite_eq_right (fun h ↦ absurd h hsub), ite_eq_right (fun h ↦ absurd h heq)]
  have hint_k :
      ∫ x, (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier k)) x =
        if k = 0 then (1 : ℂ) else 0 := by
    rw [integral_congr_ae (ContinuousMap.coeFn_toLp volume (mFourier k)),
      TauCeti.UnitAddTorus.integral_mFourier]
  have hint_l :
      ∫ x, (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier l)) x =
        if l = 0 then (1 : ℂ) else 0 := by
    rw [integral_congr_ae (ContinuousMap.coeFn_toLp volume (mFourier l)),
      TauCeti.UnitAddTorus.integral_mFourier]
  simp_rw [hinner, hint_k, hint_l]
  by_cases hk : k = 0
  · subst hk
    simp only [Matrix.mulVec_zero, ite_true, map_one, one_mul]
    have hconst : (if (0 : d → ℤ) = l then (1 : ℂ) else 0) = if l = 0 then (1 : ℂ) else 0 := by
      by_cases hl : l = 0
      · subst hl; simp
      · have hl' : (0 : d → ℤ) ≠ l := Ne.symm hl
        rw [ite_eq_right (fun h ↦ absurd h hl'), ite_eq_right (fun h ↦ absurd h hl)]
    rw [hconst]
    exact tendsto_const_nhds
  · simp only [hk, ite_false, map_zero, zero_mul]
    have hev : ∀ᶠ m : ℕ in atTop, (if (A.valᵀ ^ m) *ᵥ k = l then (1 : ℂ) else 0) = 0 := by
      by_cases hex : ∃ m₀ : ℕ, (A.valᵀ ^ m₀) *ᵥ k = l
      · rcases hex with ⟨m₀, hm₀⟩
        refine eventually_atTop.mpr ⟨m₀ + 1, fun m hm ↦ ?_⟩
        have hne : (A.valᵀ ^ m) *ᵥ k ≠ l := by
          intro hml
          have hsub_pos : 0 < m - m₀ := by omega
          have hadd : m₀ + (m - m₀) = m := by omega
          have hmul : (A.valᵀ ^ m₀) *ᵥ ((A.valᵀ ^ (m - m₀)) *ᵥ k) = (A.valᵀ ^ m₀) *ᵥ k := by
            rw [Matrix.mulVec_mulVec, ← pow_add, hadd, hml, hm₀]
          have hfix : (A.valᵀ ^ (m - m₀)) *ᵥ k = k := calc
            (A.valᵀ ^ (m - m₀)) *ᵥ k
                = 1 *ᵥ ((A.valᵀ ^ (m - m₀)) *ᵥ k) := (Matrix.one_mulVec _).symm
            _ = (((A⁻¹ : GL d ℤ).valᵀ ^ m₀) * (A.valᵀ ^ m₀)) *ᵥ ((A.valᵀ ^ (m - m₀)) *ᵥ k) := by
                rw [transpose_inv_pow_mul_transpose_pow A m₀]
            _ = ((A⁻¹ : GL d ℤ).valᵀ ^ m₀) *ᵥ ((A.valᵀ ^ m₀) *ᵥ ((A.valᵀ ^ (m - m₀)) *ᵥ k)) := by
                rw [← Matrix.mulVec_mulVec]
            _ = ((A⁻¹ : GL d ℤ).valᵀ ^ m₀) *ᵥ ((A.valᵀ ^ m₀) *ᵥ k) := by rw [hmul]
            _ = (((A⁻¹ : GL d ℤ).valᵀ ^ m₀) * (A.valᵀ ^ m₀)) *ᵥ k := by rw [Matrix.mulVec_mulVec]
            _ = k := by rw [transpose_inv_pow_mul_transpose_pow A m₀, Matrix.one_mulVec]
          exact hno k hk (m - m₀) hsub_pos hfix
        exact ite_eq_right (fun h ↦ absurd h hne)
      · refine Eventually.of_forall fun m ↦ ?_
        have hne : (A.valᵀ ^ m) *ᵥ k ≠ l := fun hml ↦ hex ⟨m, hml⟩
        exact ite_eq_right (fun h ↦ absurd h hne)
    exact tendsto_const_nhds.congr' (hev.mono fun _ hm ↦ hm.symm)

private lemma no_periodic_dual_iff_det_one_sub_pow_ne_zero (A : Matrix d d ℤ) :
    (∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (Aᵀ ^ m) *ᵥ k ≠ k) ↔
      ∀ m : ℕ, 0 < m → (1 - A ^ m).det ≠ 0 := by
  have hstep (m : ℕ) :
      (∃ k : d → ℤ, k ≠ 0 ∧ (Aᵀ ^ m) *ᵥ k = k) ↔ (1 - A ^ m).det = 0 := by
    have hmul : (∃ k : d → ℤ, k ≠ 0 ∧ (1 - Aᵀ ^ m) *ᵥ k = 0) ↔ (1 - Aᵀ ^ m).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff
    have hdet : (1 - Aᵀ ^ m).det = (1 - A ^ m).det := by
      rw [← Matrix.det_transpose (1 - A ^ m), Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_pow]
    rw [← hdet, ← hmul]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  constructor
  · intro hno m hm hdet
    rcases (hstep m).mpr hdet with ⟨k, hk, hfix⟩
    exact hno k hk m hm hfix
  · intro hdet k hk m hm hfix
    exact hdet m hm ((hstep m).mp ⟨k, hk, hfix⟩)

/-- **Halmos's Theorem for Toral Automorphisms.** For every `A : GL d ℤ`, ergodicity, weak mixing,
strong mixing, absence of nontrivial finite dual orbits under `Aᵀ`, and non-vanishing of
`det (1 - A ^ m)` for all `m > 0` are equivalent on `(UnitAddTorus d, volume)`. -/
theorem ergodic_matrixAutomorphism_tfae (A : GL d ℤ) :
    List.TFAE
      [ Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)),
        IsWeaklyMixing (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)),
        IsStronglyMixing (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)),
        ∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (A.valᵀ ^ m) *ᵥ k ≠ k,
        ∀ m : ℕ, 0 < m → (1 - A.val ^ m).det ≠ 0 ] := by
  tfae_have 3 → 2 := fun h ↦ h.isWeaklyMixing
  tfae_have 2 → 1 := fun h ↦ h.ergodic
  tfae_have 1 → 4 := no_periodic_dual_of_ergodic
  tfae_have 4 → 3 := isStronglyMixing_of_no_periodic_dual
  tfae_have 4 ↔ 5 := no_periodic_dual_iff_det_one_sub_pow_ne_zero A.val
  tfae_finish

/-- Every ergodic toral automorphism `matrixAutomorphism A` (`A : GL d ℤ`) is strongly mixing. -/
theorem isStronglyMixing_of_ergodic_matrixAutomorphism {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d))) :
    IsStronglyMixing (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)) :=
  ((ergodic_matrixAutomorphism_tfae A).out 1 3).mp hA

/-- Every ergodic toral automorphism `matrixAutomorphism A` (`A : GL d ℤ`) is weakly mixing. -/
theorem isWeaklyMixing_of_ergodic_matrixAutomorphism {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d))) :
    IsWeaklyMixing (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)) :=
  ((ergodic_matrixAutomorphism_tfae A).out 1 2).mp hA

/-- Spectral/dual-orbit criterion for ergodicity of `UnitAddTorus.matrixAutomorphism A`. -/
theorem ergodic_matrixAutomorphism_iff_no_periodic_dual (A : GL d ℤ) :
    Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)) ↔
      ∀ k : d → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (A.valᵀ ^ m) *ᵥ k ≠ k :=
  (ergodic_matrixAutomorphism_tfae A).out 1 4

/-- Determinant criterion for ergodicity of `UnitAddTorus.matrixAutomorphism A`. -/
theorem ergodic_matrixAutomorphism_iff_det_one_sub_pow_ne_zero (A : GL d ℤ) :
    Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)) ↔
      ∀ m : ℕ, 0 < m → (1 - A.val ^ m).det ≠ 0 :=
  (ergodic_matrixAutomorphism_tfae A).out 1 5

/-- Determinant criterion for strong mixing of `UnitAddTorus.matrixAutomorphism A`. -/
theorem isStronglyMixing_matrixAutomorphism_iff_det_one_sub_pow_ne_zero (A : GL d ℤ) :
    IsStronglyMixing (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)) ↔
      ∀ m : ℕ, 0 < m → (1 - A.val ^ m).det ≠ 0 :=
  (ergodic_matrixAutomorphism_tfae A).out 3 5

end HalmosTheorem

/-! ### 4. Concrete witnesses: Arnold's cat map and 1D / identity obstructions -/

section ConcreteWitnesses

/-- Arnold's cat matrix `TauCeti.catMap` as an element of `GL (Fin 2) ℤ`. -/
def catMapGL : GL (Fin 2) ℤ :=
  ⟨TauCeti.catMap,
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : ℤ) else -1) else (if j = 0 then -1 else 2),
    by rw [TauCeti.catMap_def]; decide,
    by rw [TauCeti.catMap_def]; decide⟩

/-- Definitional unfolding of `UnitAddTorus.catMapGL`. -/
theorem catMapGL_def :
    catMapGL =
      ⟨TauCeti.catMap,
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (1 : ℤ) else -1) else (if j = 0 then -1 else 2),
        by rw [TauCeti.catMap_def]; decide,
        by rw [TauCeti.catMap_def]; decide⟩ := by rfl

/-- The underlying integer matrix of `UnitAddTorus.catMapGL` is `TauCeti.catMap`. -/
@[simp, grind =]
lemma catMapGL_val : (catMapGL : Matrix (Fin 2) (Fin 2) ℤ) = TauCeti.catMap := by rfl

/-- Arnold's cat map `matrixAutomorphism catMapGL` is strongly mixing on `UnitAddTorus (Fin 2)`. -/
theorem isStronglyMixing_catMap :
    IsStronglyMixing (matrixAutomorphism catMapGL)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
  (isStronglyMixing_matrixAutomorphism_iff_det_one_sub_pow_ne_zero catMapGL).mpr fun _ hm ↦
    (TauCeti.det_one_sub_catMap_pow_neg hm.ne').ne

/-- Arnold's cat map `matrixAutomorphism catMapGL` is weakly mixing on `UnitAddTorus (Fin 2)`. -/
theorem isWeaklyMixing_catMap :
    IsWeaklyMixing (matrixAutomorphism catMapGL)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
  isStronglyMixing_catMap.isWeaklyMixing

/-- Arnold's cat map `matrixAutomorphism catMapGL` is ergodic on `UnitAddTorus (Fin 2)`. -/
theorem ergodic_catMap :
    Ergodic (matrixAutomorphism catMapGL)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
  isWeaklyMixing_catMap.ergodic

/-- No `1 × 1` integer toral automorphism (`GL (Fin 1) ℤ`) is ergodic on `UnitAddTorus (Fin 1)`. -/
theorem not_ergodic_matrixAutomorphism_fin_one (A : GL (Fin 1) ℤ) :
    ¬ Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus (Fin 1))) := by
  rw [ergodic_matrixAutomorphism_iff_det_one_sub_pow_ne_zero]
  intro hdet
  have h1 : A.val 0 0 * (A⁻¹ : GL (Fin 1) ℤ).val 0 0 = 1 := by
    have hmul := congrFun (congrFun (show A.val * (A⁻¹ : GL (Fin 1) ℤ).val = 1 from A.mul_inv) 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hsq : A.val ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with hpos | hneg
    · ext i j
      fin_cases i; fin_cases j
      simp [pow_two, Matrix.mul_apply, hpos]
    · ext i j
      fin_cases i; fin_cases j
      simp [pow_two, Matrix.mul_apply, hneg]
  exact hdet 2 (by norm_num) (by simp [hsq])

/-- For every nonempty finite index type `d`, the identity toral automorphism on
`UnitAddTorus d` is not ergodic. -/
theorem not_ergodic_matrixAutomorphism_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    ¬ Ergodic (matrixAutomorphism (1 : GL d ℤ))
      (volume : Measure (UnitAddTorus d)) := by
  rw [ergodic_matrixAutomorphism_iff_det_one_sub_pow_ne_zero]
  intro hdet
  exact hdet 1 zero_lt_one (by simp)

end ConcreteWitnesses

/-! ### 5. Genuine measure-theoretic non-factor and non-isomorphism with circle rotations -/

section NonIsomorphism

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Almost-everywhere factor obstruction (left rotation, `haarAddCircle`).** No circle rotation
`(α + ·)` on `(AddCircle p, haarAddCircle)` is a measure-theoretic factor of an ergodic toral
automorphism `matrixAutomorphism A`. -/
theorem not_exists_ae_semiconj_add_left {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ ∃ φ : UnitAddTorus d → AddCircle p,
      MeasurePreserving φ (volume : Measure (UnitAddTorus d)) (@AddCircle.haarAddCircle p hp) ∧
        φ ∘ matrixAutomorphism A =ᵐ[volume] (α + ·) ∘ φ := by
  rintro ⟨φ, hφ, hsemi⟩
  have hsm_A := isStronglyMixing_of_ergodic_matrixAutomorphism hA
  have hsm_rot : IsStronglyMixing (α + ·) (@AddCircle.haarAddCircle p hp) :=
    hφ.isStronglyMixing_of_ae_semiconj hsm_A
      (measurePreserving_add_left AddCircle.haarAddCircle α) hsemi
  exact AddCircle.not_isStronglyMixing_add_left α hsm_rot

/-- **Almost-everywhere factor obstruction (right rotation, `haarAddCircle`).** No circle rotation
`(· + α)` on `(AddCircle p, haarAddCircle)` is a measure-theoretic factor of an ergodic toral
automorphism `matrixAutomorphism A`. -/
theorem not_exists_ae_semiconj_add_right {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ ∃ φ : UnitAddTorus d → AddCircle p,
      MeasurePreserving φ (volume : Measure (UnitAddTorus d)) (@AddCircle.haarAddCircle p hp) ∧
        φ ∘ matrixAutomorphism A =ᵐ[volume] (· + α) ∘ φ := by
  have heq : (· + α) = (α + ·) := funext fun x ↦ add_comm x α
  rw [heq]
  exact not_exists_ae_semiconj_add_left hA α

/-- **Almost-everywhere factor obstruction (left rotation, `volume` on `AddCircle p`).** No circle
rotation `(α + ·)` on `(AddCircle p, volume)` is a measure-theoretic factor of an ergodic toral
automorphism `matrixAutomorphism A`. -/
theorem not_exists_ae_semiconj_add_left_volume {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ ∃ φ : UnitAddTorus d → AddCircle p,
      MeasurePreserving φ (volume : Measure (UnitAddTorus d)) (volume : Measure (AddCircle p)) ∧
        φ ∘ matrixAutomorphism A =ᵐ[volume] (α + ·) ∘ φ := by
  rintro ⟨φ, hφ, hsemi⟩
  have hsm_A := isStronglyMixing_of_ergodic_matrixAutomorphism hA
  have hsm_rot : IsStronglyMixing (α + ·) (volume : Measure (AddCircle p)) :=
    hφ.isStronglyMixing_of_ae_semiconj hsm_A
      (measurePreserving_add_left (volume : Measure (AddCircle p)) α) hsemi
  exact AddCircle.not_isStronglyMixing_add_left_volume α hsm_rot

/-- **Almost-everywhere factor obstruction (right rotation, `volume` on `AddCircle p`).** No circle
rotation `(· + α)` on `(AddCircle p, volume)` is a measure-theoretic factor of an ergodic toral
automorphism `matrixAutomorphism A`. -/
theorem not_exists_ae_semiconj_add_right_volume {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ ∃ φ : UnitAddTorus d → AddCircle p,
      MeasurePreserving φ (volume : Measure (UnitAddTorus d)) (volume : Measure (AddCircle p)) ∧
        φ ∘ matrixAutomorphism A =ᵐ[volume] (· + α) ∘ φ := by
  have heq : (· + α) = (α + ·) := funext fun x ↦ add_comm x α
  rw [heq]
  exact not_exists_ae_semiconj_add_left_volume hA α

/-- **Genuine mod-0 non-isomorphism (`haarAddCircle`, left rotation).** No ergodic toral
automorphism `matrixAutomorphism A` on `(UnitAddTorus d, volume)` is measurably isomorphic (mod 0)
to any circle rotation `(α + ·)` on `(AddCircle p, haarAddCircle)`. -/
theorem not_isMeasurablyIsomorphic_add_left {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ IsMeasurablyIsomorphic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d))
      (α + ·) (@AddCircle.haarAddCircle p hp) := fun hiso ↦
  AddCircle.not_isStronglyMixing_add_left α
    ((hiso.isStronglyMixing_iff (measurePreserving_matrixAutomorphism A)
      (measurePreserving_add_left AddCircle.haarAddCircle α)).mp
      (isStronglyMixing_of_ergodic_matrixAutomorphism hA))

/-- **Genuine mod-0 non-isomorphism (`haarAddCircle`, right rotation).** No ergodic toral
automorphism `matrixAutomorphism A` on `(UnitAddTorus d, volume)` is measurably isomorphic (mod 0)
to any circle rotation `(· + α)` on `(AddCircle p, haarAddCircle)`. -/
theorem not_isMeasurablyIsomorphic_add_right {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ IsMeasurablyIsomorphic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d))
      (· + α) (@AddCircle.haarAddCircle p hp) := by
  have heq : (· + α) = (α + ·) := funext fun x ↦ add_comm x α
  rw [heq]
  exact not_isMeasurablyIsomorphic_add_left hA α

/-- **Genuine mod-0 non-isomorphism (left rotation, `volume` on `AddCircle p`).** No ergodic toral
automorphism `matrixAutomorphism A` on `(UnitAddTorus d, volume)` is measurably isomorphic (mod 0)
to any circle rotation `(α + ·)` on `(AddCircle p, volume)`. -/
theorem not_isMeasurablyIsomorphic_add_left_volume {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ IsMeasurablyIsomorphic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d))
      (α + ·) (volume : Measure (AddCircle p)) := fun hiso ↦
  AddCircle.not_isStronglyMixing_add_left_volume α
    ((hiso.isStronglyMixing_iff (measurePreserving_matrixAutomorphism A)
      (measurePreserving_add_left (volume : Measure (AddCircle p)) α)).mp
      (isStronglyMixing_of_ergodic_matrixAutomorphism hA))

/-- **Genuine mod-0 non-isomorphism (right rotation, `volume` on `AddCircle p`).** No ergodic toral
automorphism `matrixAutomorphism A` on `(UnitAddTorus d, volume)` is measurably isomorphic (mod 0)
to any circle rotation `(· + α)` on `(AddCircle p, volume)`. -/
theorem not_isMeasurablyIsomorphic_add_right_volume {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ IsMeasurablyIsomorphic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d))
      (· + α) (volume : Measure (AddCircle p)) := by
  have heq : (· + α) = (α + ·) := funext fun x ↦ add_comm x α
  rw [heq]
  exact not_isMeasurablyIsomorphic_add_left_volume hA α

/-- **Full-measure invariant-subset isomorphism obstruction.** No ergodic toral automorphism
`matrixAutomorphism A` admits full-measure invariant measurable subsets
`X' ⊆ UnitAddTorus d`, `Y' ⊆ AddCircle p` and a measure-preserving measurable equivalence
`e : X' ≃ᵐ Y'` conjugating `matrixAutomorphism A` to `(α + ·)`. -/
theorem not_exists_measurableEquiv_fullMeasure_add_left {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ ∃ (X' : Set (UnitAddTorus d)) (Y' : Set (AddCircle p))
      (_ : MeasurableSet X') (_ : MeasurableSet Y')
      (_ : (volume : Measure (UnitAddTorus d)) X'ᶜ = 0)
      (_ : (@AddCircle.haarAddCircle p hp) Y'ᶜ = 0)
      (hTX' : MapsTo (matrixAutomorphism A) X' X')
      (e : X' ≃ᵐ Y'),
      MeasurePreserving e ((volume : Measure (UnitAddTorus d)).comap Subtype.val)
        ((@AddCircle.haarAddCircle p hp).comap Subtype.val) ∧
        ∀ x : X', (e ⟨matrixAutomorphism A x, hTX' x.property⟩ : AddCircle p) = α + e x := by
  rintro ⟨X', Y', hX', hY', hX'_full, hY'_full, hTX', e, he, hconj⟩
  have hsm_A := isStronglyMixing_of_ergodic_matrixAutomorphism hA
  exact AddCircle.not_isStronglyMixing_add_left α
    (hsm_A.of_measurableEquiv_fullMeasure
      (measurePreserving_add_left AddCircle.haarAddCircle α)
      hX' hY' hX'_full hY'_full hTX' e he hconj)

/-- **Global almost-everywhere measurable-equivalence obstruction.** No ergodic toral automorphism
`matrixAutomorphism A` admits a global measure-preserving measurable equivalence
`e : UnitAddTorus d ≃ᵐ AddCircle p` satisfying `e ∘ matrixAutomorphism A =ᵐ (α + ·) ∘ e`. -/
theorem not_exists_measurableEquiv_ae_semiconj_add_left {A : GL d ℤ}
    (hA : Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus d)))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ ∃ e : UnitAddTorus d ≃ᵐ AddCircle p,
      MeasurePreserving e (volume : Measure (UnitAddTorus d)) (@AddCircle.haarAddCircle p hp) ∧
        (e : UnitAddTorus d → AddCircle p) ∘ matrixAutomorphism A =ᵐ[volume] (α + ·) ∘ e := by
  rintro ⟨e, he, hsemi⟩
  exact not_exists_ae_semiconj_add_left hA α ⟨e, he, hsemi⟩

/-- **Non-vacuous simultaneous ergodic witness.** Arnold's cat map on `UnitAddTorus (Fin 2)` and
irrational rotation by `√2` on `UnitAddCircle` are both ergodic probability-preserving
transformations on nontrivial spaces, yet are not measurably isomorphic (mod 0) and admit no
almost-everywhere measure-preserving factor map from the toral automorphism to the rotation. -/
theorem exists_ergodic_automorphism_not_isMeasurablyIsomorphic_rotation :
    ∃ (A : GL (Fin 2) ℤ) (α : UnitAddCircle),
      Nontrivial (UnitAddTorus (Fin 2)) ∧ Nontrivial UnitAddCircle ∧
        Ergodic (matrixAutomorphism A) (volume : Measure (UnitAddTorus (Fin 2))) ∧
        Ergodic (α + ·) (AddCircle.haarAddCircle : Measure UnitAddCircle) ∧
        ¬ IsMeasurablyIsomorphic (matrixAutomorphism A) (volume : Measure (UnitAddTorus (Fin 2)))
          (α + ·) (AddCircle.haarAddCircle : Measure UnitAddCircle) ∧
        ¬ ∃ φ : UnitAddTorus (Fin 2) → UnitAddCircle,
          MeasurePreserving φ (volume : Measure (UnitAddTorus (Fin 2)))
            (AddCircle.haarAddCircle : Measure UnitAddCircle) ∧
            φ ∘ matrixAutomorphism A =ᵐ[volume] (α + ·) ∘ φ := by
  let α : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  have hord : addOrderOf α = 0 := by
    rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
    intro q hq
    rw [div_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hord
  have hnt_circle : Nontrivial UnitAddCircle := ⟨0, α, hα_ne.symm⟩
  have hnt_torus : Nontrivial (UnitAddTorus (Fin 2)) :=
    ⟨0, fun _ ↦ α, fun h ↦ hα_ne (congrFun h 0).symm⟩
  have herg_rot : Ergodic (α + ·) (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol]
    exact AddCircle.ergodic_add_left.mpr hord
  exact ⟨catMapGL, α, hnt_torus, hnt_circle, ergodic_catMap, herg_rot,
    not_isMeasurablyIsomorphic_add_left ergodic_catMap α,
    not_exists_ae_semiconj_add_left ergodic_catMap α⟩

end NonIsomorphism

end UnitAddTorus

/-! ### 6. Transfer to `Dynamics.FlatTorus n` and `Dynamics.toralEndomorphism` -/

namespace Dynamics

section FlatTorusAutomorphism

/-- The canonical topological group isomorphism `flatTorusContinuousAddEquivUnitAddTorus n`
intertwines `Dynamics.toralEndomorphism A` with `UnitAddTorus.matrixEndomorphism A`. -/
@[simp]
theorem flatTorusContinuousAddEquivUnitAddTorus_toralEndomorphism {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (z : FlatTorus n) :
    flatTorusContinuousAddEquivUnitAddTorus n (toralEndomorphism A z) =
      UnitAddTorus.matrixEndomorphism A (flatTorusContinuousAddEquivUnitAddTorus n z) := by
  obtain ⟨x, rfl⟩ := flatTorusQuotient_surjective n z
  rw [toralEndomorphism_flatTorusQuotient,
    flatTorusContinuousAddEquivUnitAddTorus_flatTorusQuotient,
    flatTorusContinuousAddEquivUnitAddTorus_flatTorusQuotient]
  have hto : toUnitAddTorusHom n x = fun j ↦ (x.ofLp j : UnitAddCircle) :=
    funext fun j ↦ toUnitAddTorusHom_apply n x j
  rw [hto]
  ext i
  have hcoe := congrFun (UnitAddTorus.matrixEndomorphism_coe A x.ofLp) i
  simpa only [toUnitAddTorusHom_apply, ofLp_matrixRealLin] using hcoe.symm

/-- Every nonsingular integer matrix (`A.det ≠ 0`) induces a Haar-measure-preserving endomorphism
of `(FlatTorus n, flatTorusHaarMeasure n)`. -/
theorem measurePreserving_toralEndomorphism {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0) :
    MeasurePreserving (toralEndomorphism A) (flatTorusHaarMeasure n) (flatTorusHaarMeasure n) := by
  let e := (flatTorusContinuousAddEquivUnitAddTorus n).toHomeomorph.toMeasurableEquiv
  have he :
      MeasurePreserving e (flatTorusHaarMeasure n) (volume : Measure (UnitAddTorus (Fin n))) :=
    measurePreserving_flatTorusContinuousAddEquivUnitAddTorus n
  have hconj : (toralEndomorphism A : FlatTorus n → FlatTorus n) =
      e.symm ∘ UnitAddTorus.matrixEndomorphism A ∘ e := by
    ext z
    change toralEndomorphism A z =
      (flatTorusContinuousAddEquivUnitAddTorus n).symm
        (UnitAddTorus.matrixEndomorphism A (flatTorusContinuousAddEquivUnitAddTorus n z))
    rw [← flatTorusContinuousAddEquivUnitAddTorus_toralEndomorphism]
    exact ((flatTorusContinuousAddEquivUnitAddTorus n).symm_apply_apply _).symm
  rw [hconj]
  exact (he.symm e).comp ((UnitAddTorus.measurePreserving_matrixEndomorphism hA).comp he)

/-- For every `A : Matrix (Fin n) (Fin n) ℤ`, `(FlatTorus n, flatTorusHaarMeasure n,
toralEndomorphism A)` and `(UnitAddTorus (Fin n), volume, UnitAddTorus.matrixEndomorphism A)` are
measurably isomorphic via `flatTorusContinuousAddEquivUnitAddTorus n`. -/
theorem isMeasurablyIsomorphic_toralEndomorphism_matrixEndomorphism {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) :
    IsMeasurablyIsomorphic (toralEndomorphism A) (flatTorusHaarMeasure n)
      (UnitAddTorus.matrixEndomorphism A) (volume : Measure (UnitAddTorus (Fin n))) := by
  let e := (flatTorusContinuousAddEquivUnitAddTorus n).toHomeomorph.toMeasurableEquiv
  have he :
      MeasurePreserving e (flatTorusHaarMeasure n) (volume : Measure (UnitAddTorus (Fin n))) :=
    measurePreserving_flatTorusContinuousAddEquivUnitAddTorus n
  refine isMeasurablyIsomorphic_iff.mpr ⟨e, e.symm, he, he.symm e, Eventually.of_forall e.left_inv,
    Eventually.of_forall e.right_inv, ?_, ?_⟩
  · exact Eventually.of_forall fun z ↦
      flatTorusContinuousAddEquivUnitAddTorus_toralEndomorphism A z
  · refine Eventually.of_forall fun y ↦ ?_
    change (flatTorusContinuousAddEquivUnitAddTorus n).symm (UnitAddTorus.matrixEndomorphism A y) =
      toralEndomorphism A ((flatTorusContinuousAddEquivUnitAddTorus n).symm y)
    apply (flatTorusContinuousAddEquivUnitAddTorus n).injective
    rw [ContinuousAddEquiv.apply_symm_apply,
      flatTorusContinuousAddEquivUnitAddTorus_toralEndomorphism,
      ContinuousAddEquiv.apply_symm_apply]

/-- **Halmos's Theorem on `Dynamics.FlatTorus n`.** For every `A : GL (Fin n) ℤ`, ergodicity, weak
mixing, strong mixing, absence of nontrivial finite dual orbits under `Aᵀ`, and non-vanishing of
`det (1 - A ^ m)` for all `m > 0` are equivalent for `toralEndomorphism A.val` on
`(FlatTorus n, flatTorusHaarMeasure n)`. -/
theorem ergodic_toralEndomorphism_tfae {n : ℕ} (A : GL (Fin n) ℤ) :
    List.TFAE
      [ Ergodic (toralEndomorphism A.val) (flatTorusHaarMeasure n),
        IsWeaklyMixing (toralEndomorphism A.val) (flatTorusHaarMeasure n),
        IsStronglyMixing (toralEndomorphism A.val) (flatTorusHaarMeasure n),
        ∀ k : Fin n → ℤ, k ≠ 0 → ∀ m : ℕ, 0 < m → (A.valᵀ ^ m) *ᵥ k ≠ k,
        ∀ m : ℕ, 0 < m → (1 - A.val ^ m).det ≠ 0 ] := by
  have hdet_ne : A.val.det ≠ 0 := by
    have hmul : A.val.det * (A⁻¹ : GL (Fin n) ℤ).val.det = 1 := by
      rw [← Matrix.det_mul, show A.val * (A⁻¹ : GL (Fin n) ℤ).val = 1 from A.mul_inv,
        Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hmul
  have hmp_flat : MeasurePreserving (toralEndomorphism A.val)
      (flatTorusHaarMeasure n) (flatTorusHaarMeasure n) :=
    measurePreserving_toralEndomorphism hdet_ne
  have hmp_unit : MeasurePreserving (UnitAddTorus.matrixAutomorphism A)
      (volume : Measure (UnitAddTorus (Fin n))) (volume : Measure (UnitAddTorus (Fin n))) :=
    UnitAddTorus.measurePreserving_matrixAutomorphism A
  have hiso : IsMeasurablyIsomorphic (toralEndomorphism A.val) (flatTorusHaarMeasure n)
      (UnitAddTorus.matrixAutomorphism A) (volume : Measure (UnitAddTorus (Fin n))) :=
    isMeasurablyIsomorphic_toralEndomorphism_matrixEndomorphism A.val
  have htfae := UnitAddTorus.ergodic_matrixAutomorphism_tfae A
  tfae_have 1 ↔ 4 := (hiso.ergodic_iff hmp_flat hmp_unit).trans (htfae.out 1 4)
  tfae_have 2 ↔ 4 := (hiso.isWeaklyMixing_iff hmp_flat hmp_unit).trans (htfae.out 2 4)
  tfae_have 3 ↔ 4 := (hiso.isStronglyMixing_iff hmp_flat hmp_unit).trans (htfae.out 3 4)
  tfae_have 4 ↔ 5 := htfae.out 4 5
  tfae_finish

/-- Every ergodic toral automorphism `toralEndomorphism A.val` (`A : GL (Fin n) ℤ`) on
`(FlatTorus n, flatTorusHaarMeasure n)` is strongly mixing. -/
theorem isStronglyMixing_of_ergodic_toralEndomorphism {n : ℕ} {A : GL (Fin n) ℤ}
    (hA : Ergodic (toralEndomorphism A.val) (flatTorusHaarMeasure n)) :
    IsStronglyMixing (toralEndomorphism A.val) (flatTorusHaarMeasure n) :=
  ((ergodic_toralEndomorphism_tfae A).out 1 3).mp hA

/-- Arnold's cat map `toralEndomorphism TauCeti.catMap` is strongly mixing on
`(FlatTorus 2, flatTorusHaarMeasure 2)`. -/
theorem isStronglyMixing_toralEndomorphism_catMap :
    IsStronglyMixing (toralEndomorphism TauCeti.catMap) (flatTorusHaarMeasure 2) := by
  have h : IsStronglyMixing (toralEndomorphism UnitAddTorus.catMapGL.val)
      (flatTorusHaarMeasure 2) :=
    ((ergodic_toralEndomorphism_tfae UnitAddTorus.catMapGL).out 3 5).mpr fun m hm ↦ by
      rw [UnitAddTorus.catMapGL_val]
      exact (TauCeti.det_one_sub_catMap_pow_neg hm.ne').ne
  simpa only [UnitAddTorus.catMapGL_val] using h

/-- Arnold's cat map `toralEndomorphism TauCeti.catMap` is ergodic on
`(FlatTorus 2, flatTorusHaarMeasure 2)`. -/
theorem ergodic_toralEndomorphism_catMap :
    Ergodic (toralEndomorphism TauCeti.catMap) (flatTorusHaarMeasure 2) :=
  isStronglyMixing_toralEndomorphism_catMap.isWeaklyMixing.ergodic

/-- **Almost-everywhere factor obstruction on `FlatTorus n`.** No circle rotation `(α + ·)` on
`(AddCircle p, haarAddCircle)` is a measure-theoretic factor of an ergodic toral automorphism
`toralEndomorphism A.val` on `(FlatTorus n, flatTorusHaarMeasure n)`. -/
theorem not_exists_ae_semiconj_toralEndomorphism_add_left {n : ℕ} {A : GL (Fin n) ℤ}
    (hA : Ergodic (toralEndomorphism A.val) (flatTorusHaarMeasure n))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ ∃ φ : FlatTorus n → AddCircle p,
      MeasurePreserving φ (flatTorusHaarMeasure n) (@AddCircle.haarAddCircle p hp) ∧
        φ ∘ toralEndomorphism A.val =ᵐ[flatTorusHaarMeasure n] (α + ·) ∘ φ := by
  rintro ⟨φ, hφ, hsemi⟩
  have hsm := isStronglyMixing_of_ergodic_toralEndomorphism hA
  exact AddCircle.not_isStronglyMixing_add_left α
    (hφ.isStronglyMixing_of_ae_semiconj hsm
      (measurePreserving_add_left AddCircle.haarAddCircle α) hsemi)

/-- **Genuine mod-0 non-isomorphism on `FlatTorus n`.** No ergodic toral automorphism
`toralEndomorphism A.val` on `(FlatTorus n, flatTorusHaarMeasure n)` is measurably isomorphic
(mod 0) to any circle rotation `(α + ·)` on `(AddCircle p, haarAddCircle)`. -/
theorem not_isMeasurablyIsomorphic_toralEndomorphism_add_left {n : ℕ} {A : GL (Fin n) ℤ}
    (hA : Ergodic (toralEndomorphism A.val) (flatTorusHaarMeasure n))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ IsMeasurablyIsomorphic (toralEndomorphism A.val) (flatTorusHaarMeasure n)
      (α + ·) (@AddCircle.haarAddCircle p hp) := fun hiso ↦ by
  have hsm := isStronglyMixing_of_ergodic_toralEndomorphism hA
  exact AddCircle.not_isStronglyMixing_add_left α
    ((hiso.isStronglyMixing_iff hsm.measurePreserving
      (measurePreserving_add_left AddCircle.haarAddCircle α)).mp hsm)

/-- **Full-measure invariant-subset isomorphism obstruction on `FlatTorus n`.** No ergodic toral
automorphism `toralEndomorphism A.val` on `(FlatTorus n, flatTorusHaarMeasure n)` admits
full-measure invariant measurable subsets `X' ⊆ FlatTorus n`, `Y' ⊆ AddCircle p` and a
measure-preserving measurable equivalence `e : X' ≃ᵐ Y'` conjugating `toralEndomorphism A.val` to
`(α + ·)`. -/
theorem not_exists_measurableEquiv_fullMeasure_toralEndomorphism_add_left {n : ℕ} {A : GL (Fin n) ℤ}
    (hA : Ergodic (toralEndomorphism A.val) (flatTorusHaarMeasure n))
    {p : ℝ} [hp : Fact (0 < p)] (α : AddCircle p) :
    ¬ ∃ (X' : Set (FlatTorus n)) (Y' : Set (AddCircle p))
      (_ : MeasurableSet X') (_ : MeasurableSet Y')
      (_ : flatTorusHaarMeasure n X'ᶜ = 0)
      (_ : (@AddCircle.haarAddCircle p hp) Y'ᶜ = 0)
      (hTX' : MapsTo (toralEndomorphism A.val) X' X')
      (e : X' ≃ᵐ Y'),
      MeasurePreserving e ((flatTorusHaarMeasure n).comap Subtype.val)
        ((@AddCircle.haarAddCircle p hp).comap Subtype.val) ∧
        ∀ x : X', (e ⟨toralEndomorphism A.val x, hTX' x.property⟩ : AddCircle p) = α + e x := by
  rintro ⟨X', Y', hX', hY', hX'_full, hY'_full, hTX', e, he, hconj⟩
  have hsm := isStronglyMixing_of_ergodic_toralEndomorphism hA
  exact AddCircle.not_isStronglyMixing_add_left α
    (hsm.of_measurableEquiv_fullMeasure
      (measurePreserving_add_left AddCircle.haarAddCircle α)
      hX' hY' hX'_full hY'_full hTX' e he hconj)

end FlatTorusAutomorphism

end Dynamics
