module

public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupCrossed
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.OfRepresentation
import TauCeti.MeasureTheory.Function.BoundedBorel.Exponential

/-!
# Haagerup Reduction Tower: Borel Branch Log, Weak Averaging, and Perturbed Subalgebras `M_n`

Constructs the Borel branch logarithm `unitaryLog` of a unitary operator on $S^1$, the Riesz weak
integral averaging operator `weakAvgOp`, Haagerup's perturbed 1-parameter unitary groups
$V_n(t) = e^{-i t a_n} \tilde{U}(t)$, the increasing von Neumann tower $M_n \le M_{n+1}$ inside
the dyadic crossed product `crossedVNA`, and the faithful positive conditional expectations
$E_n : \tilde{N} \to M_n$.

## Main declarations
- `VonNeumannAlgebra.UnitCircle`, `VonNeumannAlgebra.circleArgSym`, `VonNeumannAlgebra.unitaryRep`,
  `VonNeumannAlgebra.unitaryBorel`, `VonNeumannAlgebra.unitaryLog`,
  `VonNeumannAlgebra.exp_I_unitaryLog`, `VonNeumannAlgebra.unitaryLog_sq`
- `VonNeumannAlgebra.weakAvgOp`, `VonNeumannAlgebra.weakAvgOp_inner`,
  `VonNeumannAlgebra.weakAvgOp_mem`, `VonNeumannAlgebra.weakAvgOp_nonneg`
- `VonNeumannAlgebra.haagerupB`, `VonNeumannAlgebra.haagerupA`, `VonNeumannAlgebra.haagerupH`,
  `VonNeumannAlgebra.haagerupV`, `VonNeumannAlgebra.haagerupSubalg`,
  `VonNeumannAlgebra.haagerupSubalg_step`, `VonNeumannAlgebra.haagerupSubalg_mono`,
  `VonNeumannAlgebra.haagerupExp`, `VonNeumannAlgebra.haagerupExp_mem_haagerupSubalg`,
  `VonNeumannAlgebra.haagerupExp_faithful`
- `VonNeumannAlgebra.circleHaar`, `VonNeumannAlgebra.dense_span_zpowCircle`,
  `VonNeumannAlgebra.projValMeasure_diag_lpShift_single`, `VonNeumannAlgebra.approxExpCircle`,
  `VonNeumannAlgebra.tendsto_l2_approxExpCircle`
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace ENNReal Topology
open Filter MeasureTheory TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Borel Branch Logarithm on the Unit Circle -/

section UnitaryLog

/-- The unit circle $S^1 = \{z \in \mathbb{C} \mid \|z\| = 1\}$. -/
abbrev UnitCircle : Type := Metric.sphere (0 : ℂ) 1

/-- Every point on `UnitCircle` has norm `1`. -/
theorem unitCircle_norm (z : UnitCircle) : ‖z.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using z.property

/-- Bounded Borel branch argument $\theta(z) = \pi + \arg(-z) \in (0, 2\pi]$ on $S^1$. -/
noncomputable def circleArgSym : BoundedBorelFunction UnitCircle :=
  BoundedBorelFunction.ofFunction (fun z : UnitCircle ↦ ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_const.add
      (Complex.measurable_arg.comp
        (continuous_neg.measurable.comp continuous_subtypeVal.measurable))))
    ⟨2 * Real.pi, by positivity, fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [Complex.neg_pi_lt_arg (-z.val)])]
      linarith [Complex.arg_le_pi (-z.val)]⟩

/-- Pointwise evaluation of `circleArgSym`. -/
@[simp] theorem circleArgSym_apply (z : UnitCircle) :
    circleArgSym z = ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ) := by simp [circleArgSym]

/-- Squaring map $z \mapsto z^2$ on $S^1$. -/
def sqCircle : C(UnitCircle, UnitCircle) :=
  ⟨fun z ↦ ⟨z.val ^ 2, by simp [unitCircle_norm z]⟩,
    (continuous_subtypeVal.pow 2).subtype_mk fun z ↦ by simp [unitCircle_norm z]⟩

/-- Inclusion $S^1 \hookrightarrow \mathbb{C}$ as a continuous map. -/
def idCircle : C(UnitCircle, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- Exponential law $\exp(x + y) = \exp(x)\exp(y)$ for commuting elements in a complex Banach
algebra. -/
theorem exp_add_comm_C {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    {x y : 𝔸} (h : Commute x y) : NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)

/-- The branch argument satisfies $\exp(i\,\theta(z)) = z$ in `BoundedBorelFunction UnitCircle`. -/
theorem exp_I_circleArgSym :
    NormedSpace.exp (Complex.I • circleArgSym) = BoundedBorelFunction.ofContinuousMap idCircle := by
  apply BoundedBorelFunction.coe_injective; ext z
  rw [BoundedBorelFunction.exp_apply, smul_apply, smul_eq_mul, circleArgSym_apply,
    BoundedBorelFunction.ofContinuousMap_apply, idCircle,
    ContinuousMap.coe_mk, Complex.ofReal_add, mul_add, Complex.exp_add,
    mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  have hp := Complex.norm_mul_exp_arg_mul_I (-z.val)
  rw [norm_neg, unitCircle_norm z, Complex.ofReal_one, one_mul,
    mul_comm (Complex.arg (-z.val) : ℂ) Complex.I] at hp
  rw [hp]; ring

/-- Doubling identity relating $2\theta(z)$ and $\theta(z^2)$ on $S^1$. -/
theorem circleArgSym_doubling :
    (2 : ℂ) • circleArgSym -
        BoundedBorelFunction.compStarAlgHom' sqCircle sqCircle.continuous.measurable circleArgSym =
      (Real.pi : ℂ) • (1 - NormedSpace.exp ((-Complex.I / (2 : ℂ)) •
        BoundedBorelFunction.compStarAlgHom' sqCircle sqCircle.continuous.measurable circleArgSym) *
        BoundedBorelFunction.ofContinuousMap idCircle) := by
  apply BoundedBorelFunction.coe_injective; ext z
  simp only [sub_apply, smul_apply, one_apply, mul_apply,
    BoundedBorelFunction.compStarAlgHom'_apply,
    BoundedBorelFunction.ofContinuousMap_apply, BoundedBorelFunction.exp_apply,
    circleArgSym_apply, smul_eq_mul]
  dsimp only [sqCircle, idCircle, ContinuousMap.coe_mk]
  set φ : ℝ := Complex.arg (-z.val)
  have hφ_lo : -Real.pi < φ := Complex.neg_pi_lt_arg (-z.val)
  have hφ_hi : φ ≤ Real.pi := Complex.arg_le_pi (-z.val)
  have hnz : -z.val = Complex.exp ((φ : ℂ) * Complex.I) := by
    have hp := Complex.norm_mul_exp_arg_mul_I (-z.val)
    rw [norm_neg, unitCircle_norm z, Complex.ofReal_one, one_mul] at hp; exact hp.symm
  have hz_exp : z.val = Complex.exp (Complex.I * ((Real.pi + φ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I, mul_comm Complex.I (φ : ℂ), ← hnz]; ring
  have hsq : -(z.val ^ 2) = Complex.exp (((2 * φ + Real.pi : ℝ) : ℂ) * Complex.I) := by
    calc -(z.val ^ 2) = Complex.exp ((Real.pi : ℂ) * Complex.I) *
          Complex.exp ((2 * (φ : ℂ)) * Complex.I) := by
          rw [show -(z.val ^ 2) = -((-z.val) ^ 2) by ring, hnz, Complex.exp_pi_mul_I,
            ← Complex.exp_natCast_mul]; push_cast; ring_nf
      _ = _ := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpm (h : (z.val = -1 ∧ φ = 0) ∨ (z.val = 1 ∧ φ = Real.pi)) :
      (2 : ℂ) * ↑(Real.pi + φ) - ↑(Real.pi + Complex.arg (-(z.val ^ 2))) =
        ↑Real.pi * (1 - Complex.exp (-Complex.I / 2 *
          ↑(Real.pi + Complex.arg (-(z.val ^ 2)))) * z.val) := by
    rcases h with ⟨hz1, hφ1⟩ | ⟨hz1, hφ1⟩ <;>
    · rw [hz1, hφ1]; norm_num [Complex.arg_neg_one]
      rw [show (-Complex.I / (2 : ℂ)) * ((Real.pi : ℂ) + Real.pi) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  rcases lt_trichotomy φ 0 with hlt | h0 | hgt
  · have harg : Complex.arg (-(z.val ^ 2)) = 2 * φ + Real.pi := by
      rw [hsq, Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
    rw [harg, show (2 : ℂ) * ↑(Real.pi + φ) - ↑(Real.pi + (2 * φ + Real.pi)) = 0 by
      push_cast; ring, hz_exp, ← Complex.exp_add, show (-Complex.I / 2) *
      ↑(Real.pi + (2 * φ + Real.pi)) + Complex.I * ↑(Real.pi + φ) = 0 by push_cast; ring,
      Complex.exp_zero]; ring
  · exact hpm (Or.inl ⟨neg_eq_iff_eq_neg.mp (by rw [hnz, h0]; simp), h0⟩)
  · by_cases hpi : φ = Real.pi
    · exact hpm (Or.inr ⟨neg_inj.mp (by rw [hnz, hpi, Complex.exp_pi_mul_I]), hpi⟩)
    · have hφ_lt : φ < Real.pi := lt_of_le_of_ne hφ_hi hpi
      have harg : Complex.arg (-(z.val ^ 2)) = 2 * φ - Real.pi := by
        rw [hsq, show (((2 * φ + Real.pi : ℝ) : ℂ) * Complex.I) =
          (((2 * φ - Real.pi : ℝ) : ℂ) * Complex.I) + (2 * Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
      rw [harg, show (2 : ℂ) * ↑(Real.pi + φ) - ↑(Real.pi + (2 * φ - Real.pi)) =
        2 * (Real.pi : ℂ) by push_cast; ring, hz_exp, ← Complex.exp_add, show (-Complex.I / 2) *
        ↑(Real.pi + (2 * φ - Real.pi)) + Complex.I * ↑(Real.pi + φ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]; ring

section UnitaryLogOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous functional calculus representation $C(S^1, \mathbb{C}) \to \mathcal{B}(H)$. -/
noncomputable def unitaryRep (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    C(UnitCircle, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  cfcHomSuperset (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hu).1
    (spectrum.subset_circle_of_unitary hu)

/-- `unitaryRep u hu` sends the identity function on $S^1$ to `u`. -/
theorem unitaryRep_idCircle (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    unitaryRep u hu idCircle = u :=
  cfcHomSuperset_id (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hu).1
    (spectrum.subset_circle_of_unitary hu)

/-- Bounded Borel functional calculus $B(S^1) \to \mathcal{B}(H)$ attached to a unitary $u$. -/
noncomputable def unitaryBorel (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    BoundedBorelFunction UnitCircle →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (unitaryRep u hu).representationBorelOperator

/-- `unitaryBorel` commutes with the Banach-algebra exponential map. -/
theorem unitaryBorel_exp (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H))
    (f : BoundedBorelFunction UnitCircle) :
    unitaryBorel u hu (NormedSpace.exp f) = NormedSpace.exp (unitaryBorel u hu f) := by
  let +nondep : NormedAlgebra ℚ (BoundedBorelFunction UnitCircle) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (unitaryBorel u hu) (AddMonoidHomClass.continuous_of_bound
    (unitaryBorel u hu) 1 fun g ↦ by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le _ g) f

/-- Composition law for the Borel functional calculus of `u ^ 2`. -/
theorem unitaryBorel_sq (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H))
    (f : BoundedBorelFunction UnitCircle) :
    unitaryBorel (u ^ 2) (pow_mem hu 2) f =
      unitaryBorel u hu (BoundedBorelFunction.compStarAlgHom' sqCircle
        sqCircle.continuous.measurable f) := by
  have hP : (ProjValMeasure.ofRepresentation (unitaryRep u hu)).map sqCircle
      sqCircle.continuous.measurable =
      ProjValMeasure.ofRepresentation (unitaryRep (u ^ 2) (pow_mem hu 2)) := by
    refine (ProjValMeasure.eq_ofRepresentation_iff (unitaryRep (u ^ 2) (pow_mem hu 2)) _
      (fun _ ↦ inferInstance)).mpr fun g ↦ ?_
    rw [ProjValMeasure.integral_map, ProjValMeasure.integral_ofRepresentation,
      show BoundedBorelFunction.compStarAlgHom' sqCircle sqCircle.continuous.measurable
          (BoundedBorelFunction.ofContinuousMap g) =
          BoundedBorelFunction.ofContinuousMap (g.comp sqCircle) by
        apply BoundedBorelFunction.coe_injective; ext z
        simp only [BoundedBorelFunction.compStarAlgHom'_apply,
          BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.comp_apply],
      StarAlgHom.representationBorelOperator_ofContinuousMap]
    have _ := (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hu).1
    have _ := (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp (pow_mem hu 2)).1
    have h1 (h : C(UnitCircle, ℂ)) (v : H →L[ℂ] H) (hv : v ∈ unitary (H →L[ℂ] H)) :
        unitaryRep v hv h = cfc (Function.extend Subtype.val h (0 : ℂ → ℂ)) v := by
      have _ := (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hv).1
      rw [unitaryRep, cfcHomSuperset, StarAlgHom.comp_apply,
        cfcHom_eq_cfc_extend (g := (0 : ℂ → ℂ))]
      refine cfc_congr fun z hz ↦ ?_
      rw [Subtype.val_injective.extend_apply _ (0 : ℂ → ℂ) ⟨z, hz⟩,
        Subtype.val_injective.extend_apply h (0 : ℂ → ℂ)
          ⟨z, spectrum.subset_circle_of_unitary hv hz⟩]; rfl
    have him : (fun z : ℂ ↦ z ^ 2) '' spectrum ℂ u ⊆ Metric.sphere (0 : ℂ) 1 := by
      rintro _ ⟨z, hz, rfl⟩; simp [spectrum.norm_eq_one_of_unitary hu hz]
    rw [h1 (g.comp sqCircle) u hu, h1 g (u ^ 2) (pow_mem hu 2),
      show u ^ 2 = cfc (fun z : ℂ ↦ z ^ 2) u by
        rw [cfc_pow (fun z : ℂ ↦ z) 2 u continuousOn_id, cfc_id' ℂ u],
      ← cfc_comp (g := Function.extend Subtype.val g 0) (f := fun z : ℂ ↦ z ^ 2) u
        (hg := by
          rw [continuousOn_iff_continuous_domRestrict,
            show ((fun z : ℂ ↦ z ^ 2) '' spectrum ℂ u).domRestrict
                (Function.extend Subtype.val g 0) =
                g ∘ fun z : ((fun z : ℂ ↦ z ^ 2) '' spectrum ℂ u) ↦ ⟨z.val, him z.property⟩ by
              ext z; exact Subtype.val_injective.extend_apply g 0 ⟨z.val, him z.property⟩]
          exact g.continuous.comp (continuous_subtypeVal.subtype_mk fun z ↦ him z.property))
        (hf := continuousOn_pow 2)]
    refine cfc_congr fun z hz ↦ ?_
    rw [Subtype.val_injective.extend_apply (g.comp sqCircle) 0
        ⟨z, spectrum.subset_circle_of_unitary hu hz⟩, Function.comp_apply,
      Subtype.val_injective.extend_apply g 0 ⟨z ^ 2, him ⟨z, hz, rfl⟩⟩]; rfl
  simpa only [ProjValMeasure.integral_map, ProjValMeasure.integral_ofRepresentation, unitaryBorel]
    using (congrArg (fun P : ProjValMeasure UnitCircle H ↦ P.integral f) hP).symm

/-- Borel branch logarithm `unitaryLog u` in `(0, 2π]` of a unitary operator `u`. -/
noncomputable def unitaryLog (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) : H →L[ℂ] H :=
  unitaryBorel u hu circleArgSym

/-- Definitional unfolding of `unitaryLog`. -/
theorem unitaryLog_def (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    unitaryLog u hu = unitaryBorel u hu circleArgSym := rfl

/-- `unitaryLog u hu` is self-adjoint. -/
theorem unitaryLog_isSelfAdjoint (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    IsSelfAdjoint (unitaryLog u hu) := by
  rw [IsSelfAdjoint, unitaryLog, ← map_star]
  congr 1; apply BoundedBorelFunction.coe_injective; ext z; simp [circleArgSym]

/-- `unitaryLog u hu` lies in the von Neumann algebra generated by `u`. -/
theorem unitaryLog_mem_adjoin (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    unitaryLog u hu ∈ VonNeumannAlgebra.adjoin ({u} : Set (H →L[ℂ] H)) := by
  have _ := (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hu).1
  rw [← (VonNeumannAlgebra.adjoin {u}).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  exact fun B hB ↦ (StarAlgHom.commute_representationBorelOperator (unitaryRep u hu) (fun f ↦
    ((VonNeumannAlgebra.mem_commutant_iff.mp hB) _ (by
      rw [unitaryRep, cfcHomSuperset, StarAlgHom.comp_apply,
        cfcHom_eq_cfc_extend (g := (0 : ℂ → ℂ))]
      exact VonNeumannAlgebra.cfc_mem _ (VonNeumannAlgebra.subset_adjoin _ rfl))).symm)
    circleArgSym).eq

/-- Any operator commuting with `u` and `star u` commutes with `unitaryLog u hu`. -/
theorem unitaryLog_commute {u B : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (hcomm : Commute B u) (hcomm_star : Commute B (star u)) : Commute B (unitaryLog u hu) := by
  have hB : B ∈ (VonNeumannAlgebra.adjoin ({u} : Set (H →L[ℂ] H))).commutant := by
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
    rintro S (rfl | hS)
    · exact hcomm.eq.symm
    · rw [Set.mem_star, Set.mem_singleton_iff] at hS
      rw [show S = star u by rw [← star_star S, hS]]; exact hcomm_star.eq.symm
  exact ((VonNeumannAlgebra.mem_commutant_iff.mp hB) _ (unitaryLog_mem_adjoin u hu)).symm

/-- Exponentiating `i • unitaryLog u hu` recovers the unitary operator `u`. -/
theorem exp_I_unitaryLog (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    NormedSpace.exp (Complex.I • unitaryLog u hu) = u := by
  rw [unitaryLog, ← map_smul, ← unitaryBorel_exp, exp_I_circleArgSym, unitaryBorel,
    StarAlgHom.representationBorelOperator_ofContinuousMap, unitaryRep_idCircle]

/-- Doubling identity relating `2 • unitaryLog u hu` and `unitaryLog (u ^ 2)`. -/
theorem unitaryLog_sq (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H)) :
    (2 : ℂ) • unitaryLog u hu - unitaryLog (u ^ 2) (pow_mem hu 2) =
      (Real.pi : ℂ) • (1 - NormedSpace.exp
        ((-Complex.I / (2 : ℂ)) • unitaryLog (u ^ 2) (pow_mem hu 2)) * u) := by
  have h := congrArg (unitaryBorel u hu) circleArgSym_doubling
  simp only [map_sub, map_smul, map_one, map_mul, unitaryBorel_exp,
    ← unitaryBorel_sq u hu circleArgSym] at h
  rwa [show unitaryBorel u hu (BoundedBorelFunction.ofContinuousMap idCircle) = u by
    rw [unitaryBorel, StarAlgHom.representationBorelOperator_ofContinuousMap,
      unitaryRep_idCircle]] at h

/-- Adjoint of `exp (z • A)` for a self-adjoint operator `A` is `exp (star z • A)`. -/
theorem star_exp_smul_sa {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (z : ℂ) :
    star (NormedSpace.exp (z • A)) = NormedSpace.exp (star z • A) := by
  rw [NormedSpace.star_exp, star_smul, hA.star_eq]

/-- An operator commuting with `A` commutes with `exp (z • A)`. -/
theorem exp_smul_comm {A B : H →L[ℂ] H} (h : Commute B A) (z : ℂ) :
    Commute B (NormedSpace.exp (z • A)) :=
  (h.smul_right z).exp_right

/-- A von Neumann algebra `M` is closed under taking `exp (z • A)` for `A ∈ M`. -/
theorem exp_smul_mem_vna {M : VonNeumannAlgebra H} {A : H →L[ℂ] H} (hA : A ∈ M) (z : ℂ) :
    NormedSpace.exp (z • A) ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  exact fun B hB ↦ (exp_smul_comm ((VonNeumannAlgebra.mem_commutant_iff.mp hB) A hA).symm z).eq

end UnitaryLogOp

end UnitaryLog

/-! ### Section 2: Weak Integral Averaging Operator `weakAvgOp` -/

section WeakAvg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem star_intervalIntegral (f : ℝ → ℂ) (a b : ℝ) :
    (starRingEnd ℂ) (∫ t in a..b, f t) = ∫ t in a..b, (starRingEnd ℂ) (f t) :=
  ((RCLike.conjLIE (K := ℂ)).toLinearIsometry.intervalIntegral_comp_comm
    (a := a) (b := b) (μ := volume) (f := f)).symm

/-- Weak Bochner average $T^{-1} \int_0^T f(t)\,dt \in \mathcal{B}(H)$ via Riesz representation. -/
noncomputable def weakAvgOp (f : ℝ → (H →L[ℂ] H)) (T : ℝ) (hT : 0 < T) (M_bd : ℝ) (hM : 0 ≤ M_bd)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖f t‖ ≤ M_bd)
    (hcont : ∀ ξ η : H, Continuous (fun t : ℝ ↦ ⟪ξ, f t η⟫_ℂ)) : H →L[ℂ] H :=
  have hi (ξ η : H) : IntervalIntegrable (fun t ↦ ⟪f t η, ξ⟫_ℂ) volume 0 T :=
    ((continuous_star.comp (hcont ξ η)).congr fun t ↦ inner_conj_symm _ _).intervalIntegrable 0 T
  let toOp (η : H) : H := (InnerProductSpace.toDual ℂ H).symm <| LinearMap.mkContinuous
    { toFun := fun ξ ↦ (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, ⟪f t η, ξ⟫_ℂ
      map_add' := fun ξ₁ ξ₂ ↦ by
        simp_rw [inner_add_right]; rw [intervalIntegral.integral_add (hi ξ₁ η) (hi ξ₂ η), mul_add]
      map_smul' := fun c ξ ↦ by
        simp_rw [inner_smul_right]
        rw [intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
    (M_bd * ‖η‖) fun ξ ↦ by
      change ‖(T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, ⟪f t η, ξ⟫_ℂ‖ ≤ M_bd * ‖η‖ * ‖ξ‖
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
        (f := fun t ↦ ⟪f t η, ξ⟫_ℂ) (C := M_bd * ‖η‖ * ‖ξ‖) fun t ht ↦ by
          rw [Set.uIoc_of_le hT.le] at ht
          exact (norm_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_right
            (((f t).le_opNorm η).trans
              (mul_le_mul_of_nonneg_right (hbd t ⟨ht.1.le, ht.2⟩) (norm_nonneg η))) (norm_nonneg ξ)
      rw [sub_zero, abs_of_pos hT] at hint
      calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, ⟪f t η, ξ⟫_ℂ‖
          ≤ T⁻¹ * (M_bd * ‖η‖ * ‖ξ‖ * T) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)
        _ = M_bd * ‖η‖ * ‖ξ‖ := by field_simp
  have hinner (η ξ : H) : ⟪toOp η, ξ⟫_ℂ = (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, ⟪f t η, ξ⟫_ℂ := by
    change (InnerProductSpace.toDual ℂ H (toOp η)) ξ = _
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  LinearMap.mkContinuous
    { toFun := toOp
      map_add' := fun η₁ η₂ ↦ by
        apply ext_inner_right ℂ; intro ξ
        rw [inner_add_left, hinner, hinner, hinner]; simp_rw [map_add, inner_add_left]
        rw [intervalIntegral.integral_add (hi ξ η₁) (hi ξ η₂), mul_add]
      map_smul' := fun c η ↦ by
        apply ext_inner_right ℂ; intro ξ
        rw [RingHom.id_apply, inner_smul_left, hinner, hinner]; simp_rw [map_smul, inner_smul_left]
        rw [intervalIntegral.integral_const_mul]; ring }
    M_bd fun η ↦ by
      change ‖toOp η‖ ≤ M_bd * ‖η‖; rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hM (norm_nonneg η)) _

/-- Matrix-coefficient formula for the weak integral average `weakAvgOp`. -/
theorem weakAvgOp_inner (f : ℝ → (H →L[ℂ] H)) (T : ℝ) (hT : 0 < T) (M_bd : ℝ) (hM : 0 ≤ M_bd)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖f t‖ ≤ M_bd)
    (hcont : ∀ ξ η : H, Continuous (fun t : ℝ ↦ ⟪ξ, f t η⟫_ℂ)) (ξ η : H) :
    ⟪ξ, weakAvgOp f T hT M_bd hM hbd hcont η⟫_ℂ = (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, ⟪ξ, f t η⟫_ℂ := by
  have h1 : ⟪weakAvgOp f T hT M_bd hM hbd hcont η, ξ⟫_ℂ =
      (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, ⟪f t η, ξ⟫_ℂ := by
    change (InnerProductSpace.toDual ℂ H ((InnerProductSpace.toDual ℂ H).symm _)) ξ = _
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [← inner_conj_symm, h1, map_mul, map_inv₀, Complex.conj_ofReal, star_intervalIntegral]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ inner_conj_symm _ _

/-- Operator norm bound `‖weakAvgOp ...‖ ≤ M_bd`. -/
theorem norm_weakAvgOp_le (f : ℝ → (H →L[ℂ] H)) (T : ℝ) (hT : 0 < T) (M_bd : ℝ) (hM : 0 ≤ M_bd)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖f t‖ ≤ M_bd)
    (hcont : ∀ ξ η : H, Continuous (fun t : ℝ ↦ ⟪ξ, f t η⟫_ℂ)) :
    ‖weakAvgOp f T hT M_bd hM hbd hcont‖ ≤ M_bd := by
  unfold weakAvgOp; exact LinearMap.mkContinuous_norm_le _ hM _

/-- `weakAvgOp` stays inside a von Neumann algebra `M` when `f t ∈ M` on `[0, T]`. -/
theorem weakAvgOp_mem {f : ℝ → (H →L[ℂ] H)} {T : ℝ} {hT : 0 < T} {M_bd : ℝ} {hM : 0 ≤ M_bd}
    {hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖f t‖ ≤ M_bd}
    {hcont : ∀ ξ η : H, Continuous (fun t : ℝ ↦ ⟪ξ, f t η⟫_ℂ)}
    {M : VonNeumannAlgebra H} (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, f t ∈ M) :
    weakAvgOp f T hT M_bd hM hbd hcont ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro B hB; ext1 η; apply ext_inner_left ℂ; intro ξ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    weakAvgOp_inner, weakAvgOp_inner]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT.le] at ht
  rw [ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    (VonNeumannAlgebra.mem_commutant_iff.mp hB) _ (hf t ht)]

/-- `weakAvgOp` preserves operator positivity when `0 ≤ f t` on `[0, T]`. -/
theorem weakAvgOp_nonneg {f : ℝ → (H →L[ℂ] H)} {T : ℝ} {hT : 0 < T} {M_bd : ℝ} {hM : 0 ≤ M_bd}
    {hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖f t‖ ≤ M_bd}
    {hcont : ∀ ξ η : H, Continuous (fun t : ℝ ↦ ⟪ξ, f t η⟫_ℂ)}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ f t) : 0 ≤ weakAvgOp f T hT M_bd hM hbd hcont := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun ξ η ↦ ?_, fun ξ ↦ ?_⟩
  · change ⟪weakAvgOp f T hT M_bd hM hbd hcont ξ, η⟫_ℂ =
      ⟪ξ, weakAvgOp f T hT M_bd hM hbd hcont η⟫_ℂ
    rw [← inner_conj_symm, weakAvgOp_inner, weakAvgOp_inner, map_mul, map_inv₀, Complex.conj_ofReal,
      star_intervalIntegral]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht; rw [inner_conj_symm]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hf t ht)).1 ξ η
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.re_eq_complex_re,
      Complex.conj_re, weakAvgOp_inner, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    refine mul_nonneg (inv_nonneg.mpr hT.le) ?_
    change 0 ≤ Complex.reCLM (∫ t in (0 : ℝ)..T, ⟪ξ, f t ξ⟫_ℂ)
    rw [← Complex.reCLM.intervalIntegral_comp_comm ((hcont ξ ξ).intervalIntegrable 0 T)]
    refine intervalIntegral.integral_nonneg hT.le fun t ht ↦ ?_
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp (hf t ht)).2 ξ
    rwa [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.re_eq_complex_re,
      Complex.conj_re] at hp

end WeakAvg

/-! ### Section 3: Haagerup Perturbed Group, Monotonicity `M_n ≤ M_{n+1}`, and `E_n` -/

section HaagerupPerturbation

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Branch logarithm $b_n = \mathrm{unitaryLog}(\lambda(2^{-n})) \in (0, 2\pi]$. -/
noncomputable def haagerupB (n : ℕ) : HaagerupSpace K →L[ℂ] HaagerupSpace K :=
  unitaryLog (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _)

/-- Definitional unfolding of `haagerupB n`. -/
theorem haagerupB_def (n : ℕ) :
    haagerupB (K := K) n =
      unitaryLog (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) := rfl

/-- Scaled generator $a_n = 2^n b_n$. -/
noncomputable def haagerupA (n : ℕ) : HaagerupSpace K →L[ℂ] HaagerupSpace K :=
  (((2 : ℝ) ^ n : ℝ) : ℂ) • haagerupB (K := K) n

/-- Definitional unfolding of `haagerupA n`. -/
theorem haagerupA_def (n : ℕ) :
    haagerupA (K := K) n = (((2 : ℝ) ^ n : ℝ) : ℂ) • haagerupB (K := K) n := rfl

/-- Perturbing weight $h_n = \exp(-\tfrac{1}{2} a_n)$. -/
noncomputable def haagerupH (n : ℕ) : HaagerupSpace K →L[ℂ] HaagerupSpace K :=
  NormedSpace.exp (((-(2⁻¹ : ℝ) : ℝ) : ℂ) • haagerupA (K := K) n)

/-- Definitional unfolding of `haagerupH n`. -/
theorem haagerupH_def (n : ℕ) :
    haagerupH (K := K) n = NormedSpace.exp (((-(2⁻¹ : ℝ) : ℝ) : ℂ) • haagerupA (K := K) n) := rfl

/-- `haagerupB n` is self-adjoint. -/
theorem haagerupB_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (haagerupB (K := K) n) :=
  unitaryLog_isSelfAdjoint _ _

/-- `haagerupA n` is self-adjoint. -/
theorem haagerupA_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (haagerupA (K := K) n) := by
  rw [haagerupA, IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
    (haagerupB_isSelfAdjoint (K := K) n).star_eq]

/-- `haagerupH n` is self-adjoint. -/
theorem haagerupH_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (haagerupH (K := K) n) := by
  rw [haagerupH, IsSelfAdjoint, star_exp_smul_sa (haagerupA_isSelfAdjoint (K := K) n)]; simp

/-- `haagerupB n` commutes with every constant diagonal ampliation `lp.ampliation DyadicG 2 T`. -/
theorem haagerupB_comm_ampliation (n : ℕ) (T : K →L[ℂ] K) :
    Commute (lp.ampliation DyadicG 2 T) (haagerupB (K := K) n) :=
  unitaryLog_commute _ (lpShift_commute_ampliation _ T).symm
    (by rw [star_lpShift]; exact (lpShift_commute_ampliation _ T).symm)

/-- `haagerupA n` commutes with every constant diagonal ampliation `lp.ampliation DyadicG 2 T`. -/
theorem haagerupA_comm_ampliation (n : ℕ) (T : K →L[ℂ] K) :
    Commute (lp.ampliation DyadicG 2 T) (haagerupA (K := K) n) :=
  (haagerupB_comm_ampliation n T).smul_right _

/-- `haagerupB n` commutes with every dyadic shift `lpShift g`. -/
theorem haagerupB_comm_lpShift (n : ℕ) (g : DyadicG) :
    Commute (lpShift (K := K) g) (haagerupB (K := K) n) :=
  unitaryLog_commute _
    (by rw [Commute, SemiconjBy, ← lpShift_add, ← lpShift_add, add_comm])
    (by rw [star_lpShift, Commute, SemiconjBy, ← lpShift_add, ← lpShift_add, add_comm])

/-- `haagerupA n` commutes with every dyadic shift `lpShift g`. -/
theorem haagerupA_comm_lpShift (n : ℕ) (g : DyadicG) :
    Commute (lpShift (K := K) g) (haagerupA (K := K) n) := (haagerupB_comm_lpShift n g).smul_right _

/-- The generators `haagerupA m` and `haagerupA n` commute pairwise. -/
theorem haagerupA_comm_haagerupA (m n : ℕ) :
    Commute (haagerupA (K := K) m) (haagerupA (K := K) n) :=
  ((unitaryLog_commute _ (haagerupB_comm_lpShift m _).symm
    (by rw [star_lpShift]; exact (haagerupB_comm_lpShift m _).symm)).smul_left _).smul_right _

/-- Periodicity identity $\exp(-i 2^{-n} a_n) = \lambda(-2^{-n})$. -/
theorem exp_neg_I_haagerupA_period (n : ℕ) :
    NormedSpace.exp ((-Complex.I * (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)) • haagerupA (K := K) n) =
      lpShift (-dyadicUnit n) := by
  have h1 : (-Complex.I * (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)) • haagerupA (K := K) n =
      (-Complex.I) • haagerupB (K := K) n := by
    rw [haagerupA, smul_smul]; congr 1
    calc (-Complex.I * (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)) * (((2 : ℝ) ^ n : ℝ) : ℂ)
        = -Complex.I * ((((2 : ℝ)⁻¹ ^ n : ℝ) * ((2 : ℝ) ^ n : ℝ) : ℝ) : ℂ) := by push_cast; ring
      _ = -Complex.I := by
          rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, Complex.ofReal_one, mul_one]
  rw [h1, show (-Complex.I) • haagerupB (K := K) n =
      (star Complex.I) • haagerupB (K := K) n by simp,
    ← star_exp_smul_sa (haagerupB_isSelfAdjoint (K := K) n) Complex.I]
  dsimp only [haagerupB]; rw [exp_I_unitaryLog, star_lpShift]

/-- Haagerup perturbed 1-parameter unitary group $V_n(t) = e^{-i t a_n} \tilde{U}(t)$. -/
noncomputable def haagerupV (U_mod : ℝ → (K →L[ℂ] K)) (n : ℕ) (t : ℝ) :
    HaagerupSpace K →L[ℂ] HaagerupSpace K :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • haagerupA (K := K) n) *
    lp.ampliation DyadicG 2 (U_mod t)

/-- Definitional unfolding of `haagerupV U_mod n t`. -/
theorem haagerupV_def (U_mod : ℝ → (K →L[ℂ] K)) (n : ℕ) (t : ℝ) :
    haagerupV U_mod n t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • haagerupA (K := K) n) *
        lp.ampliation DyadicG 2 (U_mod t) := rfl

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- Every vector in `HaagerupSpace K` is approximated in norm by finite coordinate sums. -/
theorem exists_finset_sum_single_norm_lt (ξ : HaagerupSpace K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset DyadicG,
      ‖ξ - ∑ g ∈ F, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)‖ < ε := by
  have hhas := lp.hasSum_single (E := fun _ : DyadicG ↦ K) (p := 2) (by norm_num) ξ
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (hhas ε hε)
  exact ⟨F, by rw [norm_sub_rev, ← dist_eq_norm]; exact hF F Finset.Subset.rfl⟩

section HaagerupTowerSec

variable {N : VonNeumannAlgebra K} {U_mod : ℝ → (K →L[ℂ] K)}
  {hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1}
  {hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)}

/-- The scaled generator `haagerupA n` belongs to `crossedVNA`. -/
theorem haagerupA_mem_crossedVNA (n : ℕ) :
    haagerupA (K := K) n ∈ crossedVNA N U_mod hU_unitary hU_star := by
  have hb : haagerupB (K := K) n ∈ crossedVNA N U_mod hU_unitary hU_star := by
    rw [← (crossedVNA N U_mod hU_unitary hU_star).commutant_commutant,
      VonNeumannAlgebra.mem_commutant_iff]
    intro B hB
    have hB' : B ∈ (VonNeumannAlgebra.adjoin
        ({lpShift (K := K) (dyadicUnit n)} : Set _)).commutant := by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
      rintro S (rfl | hS)
      · exact (VonNeumannAlgebra.mem_commutant_iff.mp hB) _
          (lpShift_mem_crossedVNA N U_mod hU_unitary hU_star _)
      · rw [Set.mem_star, Set.mem_singleton_iff] at hS
        rw [show S = star (lpShift (K := K) (dyadicUnit n)) by rw [← star_star S, hS]]
        exact (VonNeumannAlgebra.mem_commutant_iff.mp hB) _
          (star_mem (lpShift_mem_crossedVNA N U_mod hU_unitary hU_star _))
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp hB') _ (unitaryLog_mem_adjoin _ _)).symm
  exact (crossedVNA N U_mod hU_unitary hU_star).smul_mem hb _

/-- `haagerupV U_mod n 0 = 1`. -/
theorem haagerupV_zero (hU_zero : U_mod 0 = 1) (n : ℕ) : haagerupV U_mod n 0 = 1 := by
  simp [haagerupV, hU_zero, NormedSpace.exp_zero, lp.ampliation_one]

/-- `haagerupV U_mod n` is a 1-parameter group homomorphism from `ℝ`. -/
theorem haagerupV_add (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t) (n : ℕ) (s t : ℝ) :
    haagerupV U_mod n (s + t) = haagerupV U_mod n s * haagerupV U_mod n t := by
  set Es := NormedSpace.exp ((-Complex.I * (s : ℂ)) • haagerupA (K := K) n)
  set Et := NormedSpace.exp ((-Complex.I * (t : ℂ)) • haagerupA (K := K) n)
  set Ds := lp.ampliation DyadicG 2 (U_mod s); set Dt := lp.ampliation DyadicG 2 (U_mod t)
  have hcomm : Ds * Et = Et * Ds :=
    (exp_smul_comm (haagerupA_comm_ampliation n (U_mod s)) (-Complex.I * (t : ℂ))).eq
  change NormedSpace.exp ((-Complex.I * ((s + t : ℝ) : ℂ)) • haagerupA (K := K) n) *
    lp.ampliation DyadicG 2 (U_mod (s + t)) = (Es * Ds) * (Et * Dt)
  rw [show NormedSpace.exp ((-Complex.I * ((s + t : ℝ) : ℂ)) • haagerupA (K := K) n) = Es * Et by
      rw [← exp_add_comm_C (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
      congr 2; push_cast; ring,
    show lp.ampliation DyadicG 2 (U_mod (s + t)) = Ds * Dt by rw [hU_add, lp.ampliation_mul],
    mul_assoc Es Et (Ds * Dt), ← mul_assoc Et Ds Dt, ← hcomm, mul_assoc Ds Et Dt,
    ← mul_assoc Es Ds (Et * Dt)]

/-- Adjoint of `haagerupV U_mod n t` is `haagerupV U_mod n (-t)`. -/
theorem haagerupV_star (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (n : ℕ) (t : ℝ) :
    star (haagerupV U_mod n t) = haagerupV U_mod n (-t) := by
  dsimp only [haagerupV]
  rw [star_mul, star_exp_smul_sa (haagerupA_isSelfAdjoint (K := K) n),
    lp.star_ampliation, hU_star,
    show star (-Complex.I * (t : ℂ)) = -Complex.I * ((-t : ℝ) : ℂ) by simp]
  exact (exp_smul_comm (haagerupA_comm_ampliation n (U_mod (-t))) _).eq

/-- Every operator `haagerupV U_mod n t` is unitary. -/
theorem haagerupV_unitary (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_zero : U_mod 0 = 1) (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (n : ℕ) (t : ℝ) : haagerupV U_mod n t ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := by
  rw [Unitary.mem_iff, haagerupV_star hU_star, ← haagerupV_add hU_add,
    ← haagerupV_add hU_add, neg_add_cancel, add_neg_cancel, haagerupV_zero hU_zero]
  exact ⟨rfl, rfl⟩

/-- Strong continuity of the diagonal unitary family `t ↦ lp.ampliation DyadicG 2 (U_mod t)`. -/
theorem ampliation_U_cont
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v)) (ξ : HaagerupSpace K) :
    Continuous (fun t : ℝ ↦ lp.ampliation DyadicG 2 (U_mod t) ξ) := by
  have hdiag_norm (t : ℝ) : ‖lp.ampliation DyadicG 2 (U_mod t)‖ ≤ 1 :=
    (lp.norm_ampliation_le (U_mod t)).trans <| ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun v ↦ by rw [one_mul, norm_eq_of_unitary_apply (hU_unitary t).2]
  have hsingle (g : DyadicG) (v : K) :
      Continuous (fun t : ℝ ↦
        lp.ampliation DyadicG 2 (U_mod t) (lp.single (E := fun _ : DyadicG ↦ K) 2 g v)) := by
    simp_rw [lp.ampliation_single,
      show ∀ w : K, lp.single (E := fun _ : DyadicG ↦ K) 2 g w =
        lp.singleContinuousLinearMap ℂ (fun _ : DyadicG ↦ K) 2 g w from fun _ ↦ rfl]
    exact (lp.singleContinuousLinearMap ℂ (fun _ : DyadicG ↦ K) 2 g).continuous.comp (hU_cont v)
  rw [Metric.continuous_iff]; intro t₀ ε hε
  obtain ⟨F, hF⟩ := exists_finset_sum_single_norm_lt ξ (by positivity : 0 < ε / 3)
  set η : HaagerupSpace K := ∑ g ∈ F, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)
  have hη_cont : Continuous (fun t : ℝ ↦ lp.ampliation DyadicG 2 (U_mod t) η) := by
    have heq (t : ℝ) : lp.ampliation DyadicG 2 (U_mod t) η =
        ∑ g ∈ F, lp.ampliation DyadicG 2 (U_mod t)
          (lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)) :=
      map_sum (lp.ampliation DyadicG 2 (U_mod t)) _ _
    simp_rw [heq]; classical
    refine Finset.induction_on F (by simp [continuous_const]) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]; exact (hsingle a (ξ a)).add ih
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuous_iff.mp hη_cont t₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [dist_eq_norm, show lp.ampliation DyadicG 2 (U_mod t) ξ -
      lp.ampliation DyadicG 2 (U_mod t₀) ξ =
      lp.ampliation DyadicG 2 (U_mod t) (ξ - η) +
        (lp.ampliation DyadicG 2 (U_mod t) η - lp.ampliation DyadicG 2 (U_mod t₀) η) -
        lp.ampliation DyadicG 2 (U_mod t₀) (ξ - η) by simp only [map_sub]; abel]
  have hbd (s : ℝ) : ‖lp.ampliation DyadicG 2 (U_mod s) (ξ - η)‖ ≤ ‖ξ - η‖ := by
    simpa using ((lp.ampliation DyadicG 2 (U_mod s)).le_opNorm (ξ - η)).trans
      (mul_le_mul_of_nonneg_right (hdiag_norm s) (norm_nonneg _))
  linarith [hbd t, hbd t₀,
    show ‖lp.ampliation DyadicG 2 (U_mod t) η - lp.ampliation DyadicG 2 (U_mod t₀) η‖ < ε / 3 from
      by simpa [dist_eq_norm] using hδ_lt t ht,
    norm_sub_le (lp.ampliation DyadicG 2 (U_mod t) (ξ - η) +
      (lp.ampliation DyadicG 2 (U_mod t) η - lp.ampliation DyadicG 2 (U_mod t₀) η))
      (lp.ampliation DyadicG 2 (U_mod t₀) (ξ - η)),
    norm_add_le (lp.ampliation DyadicG 2 (U_mod t) (ξ - η))
      (lp.ampliation DyadicG 2 (U_mod t) η - lp.ampliation DyadicG 2 (U_mod t₀) η)]

/-- Strong continuity of Haagerup's perturbed 1-parameter group `haagerupV U_mod n`. -/
theorem haagerupV_cont
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v)) (n : ℕ) (ξ : HaagerupSpace K) :
    Continuous (fun t : ℝ ↦ haagerupV U_mod n t ξ) := by
  unfold haagerupV; simp_rw [mul_apply_eq_comp]
  let +nondep : NormedAlgebra ℚ (HaagerupSpace K →L[ℂ] HaagerupSpace K) := .restrictScalars ℚ ℂ _
  exact (NormedSpace.exp_continuous.comp
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)).clm_apply
    (ampliation_U_cont hU_unitary hU_cont ξ)

/-- On `crossedVNA`, conjugation by `lp.ampliation DyadicG 2 (U_mod h)` equals conjugation by
`lpShift h`. -/
theorem ampliation_U_conj_eq_lpShift_conj
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t) (h : DyadicG)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    lp.ampliation DyadicG 2 (U_mod (dyadicToReal h)) * y *
        lp.ampliation DyadicG 2 (U_mod (-dyadicToReal h)) =
      lpShift h * y * lpShift (-h) := by
  let W := lpShift (K := K) (-h) * lp.ampliation DyadicG 2 (U_mod (dyadicToReal h))
  have hU1 : lp.ampliation DyadicG 2 (U_mod (dyadicToReal h)) *
      lp.ampliation DyadicG 2 (U_mod (-dyadicToReal h)) = 1 := by
    rw [← lp.ampliation_mul, ← hU_star, (hU_unitary _).1, lp.ampliation_one]
  have hU2 : lp.ampliation DyadicG 2 (U_mod (-dyadicToReal h)) *
      lp.ampliation DyadicG 2 (U_mod (dyadicToReal h)) = 1 := by
    rw [← lp.ampliation_mul, ← hU_star, (hU_unitary _).2, lp.ampliation_one]
  have hS1 : lpShift (K := K) (-h) * lpShift h = 1 := by
    rw [← lpShift_add, neg_add_cancel, lpShift_zero]
  have hS2 : lpShift (K := K) h * lpShift (-h) = 1 := by
    rw [← lpShift_add, add_neg_cancel, lpShift_zero]
  have hW_comm : W ∈ (crossedVNA N U_mod hU_unitary hU_star).commutant := by
    rw [crossedVNA_def, ← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
    have hgen : ∀ S ∈ crossedGenSet N U_mod hU_unitary hU_star, W * S = S * W := by
      rintro S (⟨x, _, rfl⟩ | ⟨g, rfl⟩)
      · have hmul := congrArg
          (fun z ↦ lpShift (-h) * z * lp.ampliation DyadicG 2 (U_mod (dyadicToReal h)))
          ((ampliation_U_mul_crossedRep U_mod hU_unitary hU_star hU_add (dyadicToReal h) x).trans
            (lpShift_mul_crossedRep_mul_lpShift U_mod hU_unitary hU_star hU_add h x).symm)
        simpa only [W, mul_assoc, hU2, mul_one, ← mul_assoc (lpShift (-h)) (lpShift h), hS1,
          one_mul] using hmul
      · dsimp only [W]
        rw [mul_assoc, ← (lpShift_commute_ampliation g (U_mod (dyadicToReal h))).eq, ← mul_assoc,
          show lpShift (K := K) (-h) * lpShift g = lpShift g * lpShift (-h) by
            rw [← lpShift_add, ← lpShift_add, add_comm], mul_assoc]
    rintro S (hS | hS)
    · exact (hgen S hS).symm
    · rw [Set.mem_star] at hS
      have hW_star : star W =
          lpShift h * lp.ampliation DyadicG 2 (U_mod (-dyadicToReal h)) := by
        dsimp only [W]
        rw [star_mul, star_lpShift, neg_neg, lp.star_ampliation, hU_star]
        exact (lpShift_commute_ampliation h (U_mod (-dyadicToReal h))).eq.symm
      have hWinv1 : W * star W = 1 := by
        rw [hW_star]; dsimp only [W]
        rw [mul_assoc, ← mul_assoc (lp.ampliation DyadicG 2 _),
          (lpShift_commute_ampliation h _).eq.symm,
          ← mul_assoc (lpShift (-h)), ← mul_assoc (lpShift (-h)), hS1, one_mul, hU1]
      have hWinv2 : star W * W = 1 := by
        rw [hW_star]; dsimp only [W]
        rw [mul_assoc, ← mul_assoc (lp.ampliation DyadicG 2 _),
          (lpShift_commute_ampliation (-h) _).eq.symm,
          ← mul_assoc (lpShift h), ← mul_assoc (lpShift h), hS2, one_mul, hU2]
      have hst := congrArg star (hgen (star S) hS); simp only [star_mul, star_star] at hst
      calc S * W = (W * star W) * S * W := by rw [hWinv1, one_mul]
        _ = W * (S * star W) * W := by rw [mul_assoc W (star W) S, ← hst]
        _ = W * S := by rw [← mul_assoc W S (star W), mul_assoc (W * S), hWinv2, mul_one]
  have hcomm_y : y * W = W * y := (VonNeumannAlgebra.mem_commutant_iff.mp hW_comm) y hy
  calc lp.ampliation DyadicG 2 (U_mod (dyadicToReal h)) * y *
        lp.ampliation DyadicG 2 (U_mod (-dyadicToReal h))
      = lpShift h * (W * y) * lp.ampliation DyadicG 2 (U_mod (-dyadicToReal h)) := by
        dsimp only [W]; simp only [← mul_assoc, hS2, one_mul]
    _ = lpShift h * y * (lpShift (-h) * (lp.ampliation DyadicG 2 (U_mod (dyadicToReal h)) *
          lp.ampliation DyadicG 2 (U_mod (-dyadicToReal h)))) := by
        rw [← hcomm_y]; dsimp only [W]; simp only [mul_assoc]
    _ = lpShift h * y * lpShift (-h) := by rw [hU1, mul_one]

/-- Conjugation by `haagerupV U_mod n` is $2^{-n}$-periodic on `crossedVNA`. -/
theorem haagerupV_period_conj (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t) (n : ℕ)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    haagerupV U_mod n ((2 : ℝ)⁻¹ ^ n) * y * haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n)) = y := by
  have hper := exp_neg_I_haagerupA_period (K := K) n
  have hper_neg :
      NormedSpace.exp ((-Complex.I * ((-((2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ)) • haagerupA (K := K) n) =
        lpShift (dyadicUnit n) := by
    have hs := congrArg star hper
    rw [star_exp_smul_sa (haagerupA_isSelfAdjoint (K := K) n), star_lpShift, neg_neg] at hs
    simpa [Complex.star_def] using hs
  have hS1 : lpShift (K := K) (-dyadicUnit n) * lpShift (dyadicUnit n) = 1 := by
    rw [← lpShift_add, neg_add_cancel, lpShift_zero]
  have hconj := ampliation_U_conj_eq_lpShift_conj hU_add (dyadicUnit n) hy
  rw [dyadicToReal_dyadicUnit] at hconj
  dsimp only [haagerupV]
  rw [hper, hper_neg, (lpShift_commute_ampliation (dyadicUnit n) (U_mod (-((2 : ℝ)⁻¹ ^ n)))).eq]
  calc lpShift (-dyadicUnit n) * lp.ampliation DyadicG 2 (U_mod ((2 : ℝ)⁻¹ ^ n)) * y *
        (lp.ampliation DyadicG 2 (U_mod (-((2 : ℝ)⁻¹ ^ n))) * lpShift (dyadicUnit n))
      = lpShift (-dyadicUnit n) *
          (lp.ampliation DyadicG 2 (U_mod ((2 : ℝ)⁻¹ ^ n)) * y *
            lp.ampliation DyadicG 2 (U_mod (-((2 : ℝ)⁻¹ ^ n)))) *
          lpShift (dyadicUnit n) := by simp only [mul_assoc]
    _ = (lpShift (-dyadicUnit n) * lpShift (dyadicUnit n)) * y *
          (lpShift (-dyadicUnit n) * lpShift (dyadicUnit n)) := by rw [hconj]; simp only [mul_assoc]
    _ = y := by rw [hS1, one_mul, mul_one]

/-- Fixed-point subalgebra $M_n = \{ y \in \tilde{N} \mid \forall t,\; V_n(t) y V_n(-t) = y \}$. -/
noncomputable def haagerupSubalg (N : VonNeumannAlgebra K) (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t)) (n : ℕ) :
    VonNeumannAlgebra (HaagerupSpace K) :=
  crossedVNA N U_mod hU_unitary hU_star ⊓
    (VonNeumannAlgebra.adjoin (Set.range (haagerupV U_mod n))).commutant

/-- Every stage `haagerupSubalg ... n` is contained in `crossedVNA`. -/
theorem haagerupSubalg_le_crossedVNA (n : ℕ) :
    haagerupSubalg N U_mod hU_unitary hU_star n ≤ crossedVNA N U_mod hU_unitary hU_star :=
  inf_le_left

/-- Membership characterization of `haagerupSubalg ... n` as fixed points of `haagerupV U_mod n`. -/
theorem mem_haagerupSubalg_iff (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t) (n : ℕ)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K} :
    y ∈ haagerupSubalg N U_mod hU_unitary hU_star n ↔
      y ∈ crossedVNA N U_mod hU_unitary hU_star ∧
        ∀ t : ℝ, haagerupV U_mod n t * y * haagerupV U_mod n (-t) = y := by
  have hinv (t : ℝ) : haagerupV U_mod n t * haagerupV U_mod n (-t) = 1 := by
    rw [← haagerupV_add hU_add, add_neg_cancel, haagerupV_zero hU_zero]
  rw [haagerupSubalg, VonNeumannAlgebra.mem_inf]
  refine and_congr_right fun _ ↦ ?_
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
  constructor
  · intro h t; rw [h _ (Or.inl ⟨t, rfl⟩), mul_assoc, hinv, mul_one]
  · rintro h S (⟨t, rfl⟩ | hS)
    · simpa only [mul_assoc, ← haagerupV_add hU_add, neg_add_cancel, haagerupV_zero hU_zero,
        mul_one] using congrArg (· * haagerupV U_mod n t) (h t)
    · rw [Set.mem_star] at hS; rcases hS with ⟨t, ht⟩
      rw [show S = haagerupV U_mod n (-t) by rw [← star_star S, ← ht, haagerupV_star hU_star]]
      simpa only [neg_neg, mul_assoc, hinv t, mul_one] using
        congrArg (· * haagerupV U_mod n (-t)) (h (-t))

/-- Monotonicity of the Haagerup tower: $M_n \le M_{n+1}$. -/
theorem haagerupSubalg_step (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t) (n : ℕ) :
    haagerupSubalg N U_mod hU_unitary hU_star n ≤
      haagerupSubalg N U_mod hU_unitary hU_star (n + 1) := by
  intro y hy; rw [mem_haagerupSubalg_iff hU_zero hU_add] at hy ⊢
  rcases hy with ⟨hyM, hyV⟩; refine ⟨hyM, fun t ↦ ?_⟩
  have hu_sq : (lpShift (K := K) (dyadicUnit (n + 1))) ^ 2 = lpShift (dyadicUnit n) := by
    rw [sq, ← lpShift_add]; congr 1
    apply dyadicToRat_injective; simp only [map_add, dyadicToRat_dyadicUnit, pow_succ]; ring
  set Bn := haagerupB (K := K) n; set Bn1 := haagerupB (K := K) (n + 1)
  set An := haagerupA (K := K) n; set An1 := haagerupA (K := K) (n + 1)
  set w := NormedSpace.exp ((-Complex.I / (2 : ℂ)) • Bn) * lpShift (dyadicUnit (n + 1))
  have ha_diff : An1 - An = (((2 : ℝ) ^ n * Real.pi : ℝ) : ℂ) • (1 - w) := by
    have hlog_sq : (2 : ℂ) • Bn1 - Bn = (Real.pi : ℂ) • (1 - w) := by
      have h0 := unitaryLog_sq (lpShift (K := K) (dyadicUnit (n + 1))) (lpShift_mem_unitary _)
      have hsq : unitaryLog ((lpShift (K := K) (dyadicUnit (n + 1))) ^ 2)
          (pow_mem (lpShift_mem_unitary _) 2) = Bn := by simp only [Bn, haagerupB, hu_sq]
      simpa only [Bn1, haagerupB, hsq, w] using h0
    rw [show An1 - An = (((2 : ℝ) ^ n : ℝ) : ℂ) • ((2 : ℂ) • Bn1 - Bn) by
        simp only [An1, An, haagerupA, Bn1, Bn, smul_sub, smul_smul, pow_succ]
        rw [show ((((2 : ℝ) ^ n * 2 : ℝ) : ℂ)) = (((2 : ℝ) ^ n : ℝ) : ℂ) * (2 : ℂ) by
          push_cast; ring],
      hlog_sq, smul_smul]; congr 1; push_cast; ring
  have hw_comm_y : Commute w y := by
    have hcoeff : (-Complex.I * (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ)) • An =
        (-Complex.I / (2 : ℂ)) • Bn := by
      rw [show An = (((2 : ℝ) ^ n : ℝ) : ℂ) • Bn from rfl, smul_smul]; congr 1
      have hp : ((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) * ((2 : ℝ) ^ n : ℝ) = 2⁻¹ := by
        rw [pow_succ, mul_assoc, mul_comm (2 : ℝ)⁻¹, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      calc (-Complex.I * (((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) : ℂ)) * (((2 : ℝ) ^ n : ℝ) : ℂ)
          = -Complex.I * ((((2 : ℝ)⁻¹ ^ (n + 1) : ℝ) * ((2 : ℝ) ^ n : ℝ) : ℝ) : ℂ) := by
            push_cast; ring
        _ = -Complex.I / 2 := by rw [hp]; push_cast; ring
    have hcoeff_neg : (-Complex.I * ((-((2 : ℝ)⁻¹ ^ (n + 1)) : ℝ) : ℂ)) • An =
        (Complex.I / (2 : ℂ)) • Bn := by simpa [← neg_smul, neg_div] using congrArg Neg.neg hcoeff
    have hconj := ampliation_U_conj_eq_lpShift_conj hU_add (dyadicUnit (n + 1)) hyM
    rw [dyadicToReal_dyadicUnit] at hconj
    set Eneg := NormedSpace.exp ((-Complex.I / (2 : ℂ)) • Bn)
    set Epos := NormedSpace.exp ((Complex.I / (2 : ℂ)) • Bn)
    set S1 := lpShift (K := K) (dyadicUnit (n + 1))
    set S1' := lpShift (K := K) (-dyadicUnit (n + 1))
    set D1 := lp.ampliation DyadicG 2 (U_mod ((2 : ℝ)⁻¹ ^ (n + 1)))
    set D1' := lp.ampliation DyadicG 2 (U_mod (-((2 : ℝ)⁻¹ ^ (n + 1))))
    have hc : D1' * Epos = Epos * D1' :=
      (exp_smul_comm (haagerupB_comm_ampliation n (U_mod (-((2 : ℝ)⁻¹ ^ (n + 1))))) _).eq
    have hwyw : w * y * (S1' * Epos) = y := by
      have hVn : haagerupV U_mod n ((2 : ℝ)⁻¹ ^ (n + 1)) = Eneg * D1 := by
        dsimp only [haagerupV, Eneg, D1]; rw [hcoeff]
      have hVn' : haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ (n + 1))) = Epos * D1' := by
        dsimp only [haagerupV, Epos, D1']; rw [hcoeff_neg]
      calc w * y * (S1' * Epos) = Eneg * (S1 * y * S1') * Epos := by
            change (Eneg * S1) * y * (S1' * Epos) = _; simp only [mul_assoc]
        _ = (Eneg * D1) * y * (Epos * D1') := by rw [← hconj, ← hc]; simp only [mul_assoc]
        _ = y := by rw [← hVn, ← hVn', hyV ((2 : ℝ)⁻¹ ^ (n + 1))]
    have hwinv : (S1' * Epos) * w = 1 := by
      have he : Epos * Eneg = 1 := by
        rw [← exp_add_comm_C (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
          show Complex.I / (2 : ℂ) + -Complex.I / 2 = 0 by ring, zero_smul, NormedSpace.exp_zero]
      change (S1' * Epos) * (Eneg * S1) = 1
      rw [mul_assoc S1' Epos (Eneg * S1), ← mul_assoc Epos Eneg S1, he, one_mul,
        ← lpShift_add, neg_add_cancel, lpShift_zero]
    have hmul := congrArg (· * w) hwyw; rwa [mul_assoc, hwinv, mul_one] at hmul
  have hdiff_comm_y : Commute (An1 - An) y := by
    rw [ha_diff]; exact ((Commute.one_left y).sub_left hw_comm_y).smul_left _
  set E1 := NormedSpace.exp ((-Complex.I * (t : ℂ)) • (An1 - An))
  set E2 := NormedSpace.exp ((-Complex.I * ((-t : ℝ) : ℂ)) • (An1 - An))
  set Vt := haagerupV U_mod n t; set Vt' := haagerupV U_mod n (-t)
  have hV_split (s : ℝ) : haagerupV U_mod (n + 1) s =
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • (An1 - An)) * haagerupV U_mod n s := by
    have hcomm : Commute ((-Complex.I * (s : ℂ)) • (An1 - An)) ((-Complex.I * (s : ℂ)) • An) :=
      (((haagerupA_comm_haagerupA (K := K) (n + 1) n).sub_left (Commute.refl An)).smul_left
        (-Complex.I * (s : ℂ))).smul_right (-Complex.I * (s : ℂ))
    dsimp only [haagerupV]
    rw [← mul_assoc, ← exp_add_comm_C hcomm, ← smul_add, sub_add_cancel]
  have hexp_inv : E1 * E2 = 1 := by
    have hcomm : Commute ((-Complex.I * (t : ℂ)) • (An1 - An))
        ((-Complex.I * ((-t : ℝ) : ℂ)) • (An1 - An)) :=
      ((Commute.refl (An1 - An)).smul_left _).smul_right _
    rw [← exp_add_comm_C hcomm, ← add_smul,
      show -Complex.I * (t : ℂ) + -Complex.I * ((-t : ℝ) : ℂ) = 0 by push_cast; ring,
      zero_smul, NormedSpace.exp_zero]
  have hV_comm_exp : Vt * E2 = E2 * Vt := by
    have hc1 : Commute An (An1 - An) :=
      (haagerupA_comm_haagerupA (K := K) n (n + 1)).sub_right (Commute.refl An)
    have hc2 : Commute (lp.ampliation DyadicG 2 (U_mod t)) (An1 - An) :=
      (haagerupA_comm_ampliation (K := K) (n + 1) (U_mod t)).sub_right
        (haagerupA_comm_ampliation (K := K) n (U_mod t))
    exact (Commute.mul_left
      (exp_smul_comm (exp_smul_comm hc1 (-Complex.I * ((-t : ℝ) : ℂ))).symm
        (-Complex.I * (t : ℂ))).symm
      (exp_smul_comm hc2 (-Complex.I * ((-t : ℝ) : ℂ)))).eq
  rw [hV_split t, hV_split (-t)]
  calc E1 * Vt * y * (E2 * Vt') = E1 * (Vt * (y * E2)) * Vt' := by simp only [mul_assoc]
    _ = (E1 * E2) * (Vt * y * Vt') := by
        rw [(exp_smul_comm hdiff_comm_y.symm (-Complex.I * ((-t : ℝ) : ℂ))).eq, ← mul_assoc Vt E2,
          hV_comm_exp]; simp only [mul_assoc]
    _ = y := by rw [hexp_inv, one_mul, hyV t]

/-- The tower `n ↦ haagerupSubalg ... n` is monotone in `n`. -/
theorem haagerupSubalg_mono (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t) :
    Monotone (haagerupSubalg N U_mod hU_unitary hU_star) :=
  monotone_nat_of_le_succ (haagerupSubalg_step hU_zero hU_add)

/-- The perturbing weight `haagerupH n` lies in `haagerupSubalg ... n`. -/
theorem haagerupH_mem_haagerupSubalg (hU_zero : U_mod 0 = 1)
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t) (n : ℕ) :
    haagerupH (K := K) n ∈ haagerupSubalg N U_mod hU_unitary hU_star n := by
  rw [mem_haagerupSubalg_iff hU_zero hU_add]
  refine ⟨exp_smul_mem_vna (haagerupA_mem_crossedVNA (N := N) n) _, fun t ↦ ?_⟩
  have hcomm : Commute (haagerupV U_mod n t) (haagerupH (K := K) n) :=
    Commute.mul_left (exp_smul_comm (exp_smul_comm (Commute.refl _) _).symm _)
      (exp_smul_comm (haagerupA_comm_ampliation n _) _)
  rw [hcomm.eq, mul_assoc, ← haagerupV_add hU_add, add_neg_cancel, haagerupV_zero hU_zero, mul_one]

/-- Conjugation by `haagerupV U_mod n t` preserves `crossedVNA`. -/
theorem haagerupV_conj_mem_crossedVNA
    (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    (n : ℕ) (t : ℝ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    haagerupV U_mod n t * y * haagerupV U_mod n (-t) ∈ crossedVNA N U_mod hU_unitary hU_star := by
  have hc := (exp_smul_comm (haagerupA_comm_ampliation n (U_mod (-t)))
    (-Complex.I * ((-t : ℝ) : ℂ))).eq
  rw [show haagerupV U_mod n t * y * haagerupV U_mod n (-t) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • haagerupA (K := K) n) *
        (lp.ampliation DyadicG 2 (U_mod t) * y * lp.ampliation DyadicG 2 (U_mod (-t))) *
        NormedSpace.exp ((-Complex.I * ((-t : ℝ) : ℂ)) • haagerupA (K := K) n) by
    dsimp only [haagerupV]; rw [← hc]; simp only [mul_assoc]]
  exact (crossedVNA N U_mod hU_unitary hU_star).mul_mem
    ((crossedVNA N U_mod hU_unitary hU_star).mul_mem
      (exp_smul_mem_vna (haagerupA_mem_crossedVNA (N := N) n) _)
      (ampliation_U_conj_mem_crossedVNA N U_mod hU_unitary hU_star hU_add hU_N t hy))
    (exp_smul_mem_vna (haagerupA_mem_crossedVNA (N := N) n) _)

/-- Haagerup's conditional expectation $E_n(y) = 2^n \int_0^{2^{-n}} V_n(t) y V_n(-t)\,dt$. -/
noncomputable def haagerupExp (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_zero : U_mod 0 = 1) (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (n : ℕ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
    HaagerupSpace K →L[ℂ] HaagerupSpace K :=
  weakAvgOp (fun t ↦ haagerupV U_mod n t * y * haagerupV U_mod n (-t))
    ((2 : ℝ)⁻¹ ^ n) (by positivity) ‖y‖ (norm_nonneg y)
    (fun t _ ↦ by
      have hn (s : ℝ) : ‖haagerupV U_mod n s‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
          rw [one_mul]; exact (norm_eq_of_unitary_apply (Unitary.mem_iff.mp
            (haagerupV_unitary hU_star hU_zero hU_add n s)).1 ξ).le
      calc ‖haagerupV U_mod n t * y * haagerupV U_mod n (-t)‖
          ≤ (‖haagerupV U_mod n t‖ * ‖y‖) * ‖haagerupV U_mod n (-t)‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ (1 * ‖y‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hn t) (norm_nonneg y))
            (hn (-t)) (norm_nonneg _) (by positivity)
        _ = ‖y‖ := by ring)
    (fun ξ η ↦ by
      simp_rw [show ∀ t, ⟪ξ, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) η⟫_ℂ =
          ⟪haagerupV U_mod n (-t) ξ, y (haagerupV U_mod n (-t) η)⟫_ℂ from fun t ↦ by
        simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, haagerupV_star hU_star]]
      exact ((haagerupV_cont hU_unitary hU_cont n ξ).comp continuous_neg).inner
        (y.continuous.comp ((haagerupV_cont hU_unitary hU_cont n η).comp continuous_neg)))

variable {hU_zero : U_mod 0 = 1} {hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t}
  {hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v)}

/-- Matrix-coefficient integral formula for `haagerupExp`. -/
theorem haagerupExp_inner (n : ℕ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (ξ η : HaagerupSpace K) :
    ⟪ξ, haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y η⟫_ℂ =
      (((2 : ℝ)⁻¹ ^ n : ℝ)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n),
        ⟪ξ, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) η⟫_ℂ :=
  weakAvgOp_inner _ _ _ _ _ _ _ ξ η

/-- `haagerupExp` is contractive in operator norm. -/
theorem norm_haagerupExp_le (n : ℕ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
    ‖haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y‖ ≤ ‖y‖ :=
  norm_weakAvgOp_le _ _ _ _ _ _ _

/-- `haagerupExp ... n` maps `crossedVNA` into `haagerupSubalg ... n`. -/
theorem haagerupExp_mem_haagerupSubalg
    (hU_N : ∀ (t : ℝ) (x : K →L[ℂ] K), x ∈ N → U_mod t * x * U_mod (-t) ∈ N)
    (n : ℕ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N U_mod hU_unitary hU_star) :
    haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y ∈
      haagerupSubalg N U_mod hU_unitary hU_star n := by
  rw [mem_haagerupSubalg_iff hU_zero hU_add]
  refine ⟨weakAvgOp_mem fun t _ ↦ haagerupV_conj_mem_crossedVNA hU_add hU_N n t hy, fun s ↦ ?_⟩
  ext1 η; apply ext_inner_left ℂ; intro ξ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, haagerupV_star hU_star,
    haagerupExp_inner, haagerupExp_inner]; congr 1
  set g : ℝ → ℂ := fun t ↦ ⟪ξ, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) η⟫_ℂ
  simp_rw [show ∀ t, ⟪haagerupV U_mod n (-s) ξ,
      (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) (haagerupV U_mod n (-s) η)⟫_ℂ =
      g (t + s) from fun t ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      haagerupV_star hU_star, neg_neg]
    change ⟪ξ, (haagerupV U_mod n s * haagerupV U_mod n t * y *
      (haagerupV U_mod n (-t) * haagerupV U_mod n (-s))) η⟫_ℂ = _
    rw [← haagerupV_add hU_add, ← haagerupV_add hU_add, add_comm s t, ← neg_add]]
  have hper : Function.Periodic g ((2 : ℝ)⁻¹ ^ n) := fun t ↦ by
    dsimp only [g]; rw [haagerupV_add hU_add, neg_add, haagerupV_add hU_add,
      show haagerupV U_mod n t * haagerupV U_mod n ((2 : ℝ)⁻¹ ^ n) * y *
        (haagerupV U_mod n (-t) * haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n))) =
        haagerupV U_mod n t * (haagerupV U_mod n ((2 : ℝ)⁻¹ ^ n) * y *
          haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n))) * haagerupV U_mod n (-t) by
        rw [show haagerupV U_mod n (-t) * haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n)) =
          haagerupV U_mod n (-((2 : ℝ)⁻¹ ^ n)) * haagerupV U_mod n (-t) by
          rw [← haagerupV_add hU_add, ← haagerupV_add hU_add, add_comm]]; simp only [mul_assoc],
      haagerupV_period_conj hU_add n hy]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm ((2 : ℝ)⁻¹ ^ n) s]
  simpa [zero_add] using hper.intervalIntegral_add_eq s 0

/-- `haagerupExp ... n` fixes every element of `haagerupSubalg ... n`. -/
theorem haagerupExp_id_of_mem (n : ℕ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ haagerupSubalg N U_mod hU_unitary hU_star n) :
    haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y = y := by
  have hyV := ((mem_haagerupSubalg_iff hU_zero hU_add n).mp hy).2
  ext1 η; apply ext_inner_left ℂ; intro ξ; rw [haagerupExp_inner]; simp_rw [hyV]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
    Complex.ofReal_one, one_mul]

/-- `haagerupExp ... n` is unital. -/
theorem haagerupExp_one (n : ℕ) :
    haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n 1 = 1 :=
  haagerupExp_id_of_mem (N := (⊤ : VonNeumannAlgebra K)) n
    ((haagerupSubalg (⊤ : VonNeumannAlgebra K) U_mod hU_unitary hU_star n).one_mem)

/-- `haagerupExp ... n` satisfies the bimodule property over `haagerupSubalg ... n`. -/
theorem haagerupExp_bimodule (n : ℕ) {a b : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (ha : a ∈ haagerupSubalg N U_mod hU_unitary hU_star n)
    (hb : b ∈ haagerupSubalg N U_mod hU_unitary hU_star n)
    (y : HaagerupSpace K →L[ℂ] HaagerupSpace K) :
    haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n (a * y * b) =
      a * haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y * b := by
  have haV := ((mem_haagerupSubalg_iff hU_zero hU_add n).mp ha).2
  have hbV := ((mem_haagerupSubalg_iff hU_zero hU_add n).mp hb).2
  have hinv (t : ℝ) : haagerupV U_mod n (-t) * haagerupV U_mod n t = 1 := by
    rw [← haagerupV_add hU_add, neg_add_cancel, haagerupV_zero hU_zero]
  ext1 η; apply ext_inner_left ℂ; intro ξ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, haagerupExp_inner,
    ← ContinuousLinearMap.adjoint_inner_left a, haagerupExp_inner]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left a, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
  have ha_c : haagerupV U_mod n t * a = a * haagerupV U_mod n t := by
    simpa only [mul_assoc, hinv t, mul_one] using congrArg (· * haagerupV U_mod n t) (haV t)
  have hb_c : b * haagerupV U_mod n (-t) = haagerupV U_mod n (-t) * b := by
    simpa only [← mul_assoc, hinv t, one_mul] using congrArg (haagerupV U_mod n (-t) * ·) (hbV t)
  rw [show haagerupV U_mod n t * (a * y * b) * haagerupV U_mod n (-t) =
    a * (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) * b by
    calc haagerupV U_mod n t * (a * y * b) * haagerupV U_mod n (-t)
        = (haagerupV U_mod n t * a) * y * (b * haagerupV U_mod n (-t)) := by simp only [mul_assoc]
      _ = _ := by rw [ha_c, hb_c]; simp only [mul_assoc]]

/-- `haagerupExp ... n` preserves operator positivity. -/
theorem haagerupExp_nonneg (n : ℕ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K} (hy : 0 ≤ y) :
    0 ≤ haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y := by
  refine weakAvgOp_nonneg fun t _ ↦ ?_
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hy ⊢; rw [← haagerupV_star hU_star]
  have hci (ξ η : HaagerupSpace K) :
      ⟪(haagerupV U_mod n t * y * star (haagerupV U_mod n t)) ξ, η⟫_ℂ =
        ⟪y (star (haagerupV U_mod n t) ξ), star (haagerupV U_mod n t) η⟫_ℂ := by
    simp only [mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  refine ⟨fun ξ η ↦ ?_, fun ξ ↦ by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hci]; exact hy.2 _⟩
  change ⟪(haagerupV U_mod n t * y * star (haagerupV U_mod n t)) ξ, η⟫_ℂ =
    ⟪ξ, (haagerupV U_mod n t * y * star (haagerupV U_mod n t)) η⟫_ℂ
  have hsym : ⟪y (star (haagerupV U_mod n t) ξ), star (haagerupV U_mod n t) η⟫_ℂ =
      ⟪star (haagerupV U_mod n t) ξ, y (star (haagerupV U_mod n t) η)⟫_ℂ := hy.1 _ _
  rw [hci, hsym, ← inner_conj_symm, ← hci, inner_conj_symm]

/-- `haagerupExp ... n` is faithful on positive operators. -/
theorem haagerupExp_faithful (n : ℕ) {y : HaagerupSpace K →L[ℂ] HaagerupSpace K} (hy : 0 ≤ y)
    (h0 : haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y = 0) : y = 0 := by
  have hy_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hy
  refine ContinuousLinearMap.coe_injective ((inner_map_self_eq_zero y.toLinearMap).mp fun ξ ↦ ?_)
  let g : ℝ → ℝ := fun t ↦ (⟪ξ, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) ξ⟫_ℂ).re
  have hg_eq (t : ℝ) : ⟪ξ, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) ξ⟫_ℂ =
      ⟪haagerupV U_mod n (-t) ξ, y (haagerupV U_mod n (-t) ξ)⟫_ℂ := by
    simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, haagerupV_star hU_star]
  have hc_inner : Continuous (fun t ↦
      ⟪ξ, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) ξ⟫_ℂ) := by
    simp_rw [hg_eq]
    exact ((haagerupV_cont hU_unitary hU_cont n ξ).comp continuous_neg).inner
      (y.continuous.comp ((haagerupV_cont hU_unitary hU_cont n ξ).comp continuous_neg))
  have hg_cont : Continuous g := Complex.continuous_re.comp hc_inner
  have hg_nn (t : ℝ) : 0 ≤ g t := by
    dsimp only [g]; rw [hg_eq]; have hp := hy_pos.2 (haagerupV U_mod n (-t) ξ)
    rwa [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm,
      RCLike.re_eq_complex_re, Complex.conj_re] at hp
  have hint0 : ∫ t in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), g t = 0 := by
    have hE0 := congrArg (fun T : HaagerupSpace K →L[ℂ] HaagerupSpace K ↦ (⟪ξ, T ξ⟫_ℂ).re) h0
    rw [haagerupExp_inner, zero_apply, inner_zero_right, Complex.zero_re,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul] at hE0
    exact (Complex.reCLM.intervalIntegral_comp_comm (hc_inner.intervalIntegrable _ _)).trans
      ((mul_eq_zero.mp hE0).resolve_left (inv_ne_zero (by positivity)))
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hpos : 0 < g 0 := lt_of_le_of_ne (hg_nn 0) (Ne.symm hne)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuous_iff.mp hg_cont 0 (g 0 / 2) (by positivity)
    let c : ℝ := min ((2 : ℝ)⁻¹ ^ n) (δ / 2)
    have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
    have h1 : ∫ t in (0 : ℝ)..c, g t ≤ ∫ t in (0 : ℝ)..((2 : ℝ)⁻¹ ^ n), g t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 c) (hg_cont.intervalIntegrable c ((2 : ℝ)⁻¹ ^ n))]
      have hc_le : c ≤ (2 : ℝ)⁻¹ ^ n := min_le_left _ _
      linarith [intervalIntegral.integral_nonneg (μ := volume) hc_le fun t _ ↦ hg_nn t]
    have h2 : c * g 0 / 2 ≤ ∫ t in (0 : ℝ)..c, g t := by
      have hle := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := c)
        (f := fun _ ↦ g 0 / 2) (g := g) hc_pos.le
        (continuous_const.intervalIntegrable (μ := volume) 0 c)
        (hg_cont.intervalIntegrable (μ := volume) 0 c) fun t ht ↦ by
          have hdt : dist t 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith)
          linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ_lt t hdt)).1]
      simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
    linarith [mul_pos hc_pos hpos]
  refine Complex.ext ?_ ?_
  · have hsym : ⟪y ξ, ξ⟫_ℂ = ⟪ξ, y ξ⟫_ℂ := hy_pos.1 ξ ξ
    change (⟪y ξ, ξ⟫_ℂ).re = 0; rw [hsym]
    simpa [g, neg_zero, haagerupV_zero hU_zero] using hg0
  · change (⟪y ξ, ξ⟫_ℂ).im = 0
    have him := congrArg Complex.im (by rw [inner_conj_symm]; exact (hy_pos.1 ξ ξ).symm :
      (starRingEnd ℂ) ⟪y ξ, ξ⟫_ℂ = ⟪y ξ, ξ⟫_ℂ)
    simp only [Complex.conj_im] at him; linarith

end HaagerupTowerSec

end HaagerupPerturbation

/-! ### Section 4: Haar Measure on $S^1$, Spectral Measure of $\lambda(2^{-n})$, and $L^2$ Cutoff -/

section UnitCircleHaar

/-- Parametrization $\theta \mapsto e^{i \theta}$ of the unit circle $S^1$. -/
noncomputable def circleParam (θ : ℝ) : UnitCircle :=
  ⟨Complex.exp ((θ : ℂ) * Complex.I), by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩

/-- Continuity of `circleParam`. -/
theorem continuous_circleParam : Continuous circleParam :=
  (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).subtype_mk _

/-- Normalized Haar probability measure on $S^1$. -/
noncomputable def circleHaar : Measure UnitCircle :=
  ((ENNReal.ofReal (2 * Real.pi)⁻¹) •
    (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))).map circleParam

/-- Total mass of `circleHaar` equals `1`. -/
theorem circleHaar_univ : circleHaar Set.univ = 1 := by
  rw [circleHaar, Measure.map_apply continuous_circleParam.measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- `circleHaar` is a probability measure on $S^1$. -/
instance : IsProbabilityMeasure circleHaar := ⟨circleHaar_univ⟩

/-- Integration against `circleHaar` as a normalized interval integral on $[0, 2\pi]$. -/
theorem integral_circleHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitCircle → E} (hf : AEStronglyMeasurable f circleHaar) :
    ∫ z, f z ∂circleHaar = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleParam θ) := by
  rw [circleHaar, integral_map continuous_circleParam.aemeasurable hf, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-- Integer power $z \mapsto z^k$ as a continuous map on $S^1$. -/
noncomputable def zpowCircle (k : ℤ) : C(UnitCircle, ℂ) :=
  ⟨fun z ↦ z.val ^ k, continuous_subtypeVal.zpow₀ k fun z ↦ Or.inl fun h0 ↦ by
    have h := unitCircle_norm z; simp [h0] at h⟩

/-- Pointwise evaluation of `zpowCircle k`. -/
@[simp] theorem zpowCircle_apply (k : ℤ) (z : UnitCircle) : zpowCircle k z = z.val ^ k := rfl

/-- Multiplicative law `zpowCircle (k + l) = zpowCircle k * zpowCircle l`. -/
theorem zpowCircle_add (k l : ℤ) : zpowCircle (k + l) = zpowCircle k * zpowCircle l := by
  ext z; exact zpow_add₀ (fun h0 ↦ by have h := unitCircle_norm z; simp [h0] at h) k l

/-- Laurent polynomials $\mathrm{span}_{\mathbb{C}}\{z^k : k \in \mathbb{Z}\}$ are dense in
$C(S^1, \mathbb{C})$. -/
theorem dense_span_zpowCircle :
    Dense ((Submodule.span ℂ (Set.range zpowCircle) : Submodule ℂ C(UnitCircle, ℂ)) :
      Set C(UnitCircle, ℂ)) := by
  let S : Submodule ℂ C(UnitCircle, ℂ) := Submodule.span ℂ (Set.range zpowCircle)
  have hS_mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun a₁ a₂ _ _ h1 h2 ↦ by rw [add_mul]; exact S.add_mem h1 h2)
      (fun c a₁ _ h1 ↦ by rw [smul_mul_assoc]; exact S.smul_mem c h1) ha
    rintro _ ⟨k, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun b₁ b₂ _ _ h1 h2 ↦ by rw [mul_add]; exact S.add_mem h1 h2)
      (fun c b₁ _ h1 ↦ by rw [mul_smul_comm]; exact S.smul_mem c h1) hb
    rintro _ ⟨l, rfl⟩; rw [← zpowCircle_add]; exact Submodule.subset_span ⟨k + l, rfl⟩
  intro f
  refine ContinuousMap.induction_on (s := Metric.sphere (0 : ℂ) 1)
    (p := fun h ↦ h ∈ closure (S : Set C(UnitCircle, ℂ)))
    (const := fun r ↦ subset_closure <| by
      rw [show ContinuousMap.const (Metric.sphere (0 : ℂ) 1) r = r • zpowCircle 0 by
        ext z; simp [zpowCircle]]
      exact S.smul_mem r (Submodule.subset_span ⟨0, rfl⟩))
    (id := subset_closure (Submodule.subset_span ⟨1, by ext z; simp [zpowCircle]⟩))
    (star_id := subset_closure (Submodule.subset_span ⟨-1, by
      ext z; simp only [ContinuousMap.star_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply, zpowCircle, ContinuousMap.coe_mk, zpow_neg_one, RCLike.star_def]
      exact (eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul', unitCircle_norm z]; simp)).symm⟩))
    (add := fun a b ha hb ↦ S.topologicalClosure.add_mem ha hb)
    (mul := fun a b ha hb ↦ map_mem_closure₂ continuous_mul ha hb fun x hx y hy ↦ hS_mul x hx y hy)
    (closure := fun hcl g ↦ by
      have hm : g ∈
          (polynomialFunctions (Metric.sphere (0 : ℂ) 1)).starClosure.topologicalClosure :=
        (polynomialFunctions.starClosure_topologicalClosure (𝕜 := ℂ) (Metric.sphere (0 : ℂ) 1)) ▸
          StarSubalgebra.mem_top
      exact closure_minimal hcl isClosed_closure hm) f

/-- Orthogonality of characters: $\int_{S^1} z^k \, d\mu_{\mathrm{Haar}} = \delta_{k,0}$. -/
theorem integral_circleHaar_zpow (k : ℤ) :
    ∫ z, zpowCircle k z ∂circleHaar = if k = 0 then (1 : ℂ) else 0 := by
  rw [integral_circleHaar (zpowCircle k).continuous.aestronglyMeasurable, Complex.real_smul]
  by_cases hk : k = 0
  · subst hk
    simp only [zpowCircle, ContinuousMap.coe_mk, zpow_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one, ↓reduceIte, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one]
  · simp only [hk, ↓reduceIte]
    have hfun (θ : ℝ) : zpowCircle k (circleParam θ) =
        Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) := by
      simp only [zpowCircle, circleParam, ContinuousMap.coe_mk, ← Complex.exp_intCast_mul]
      congr 1; ring
    simp_rw [hfun]
    have hne : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, sub_self,
      zero_div, mul_zero]

section ShiftSpectral

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `unitaryRep (lpShift (dyadicUnit n))` maps `zpowCircle k` to `lpShift (k • dyadicUnit n)`. -/
theorem unitaryRep_lpShift_zpow (n : ℕ) (k : ℤ) :
    unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) (zpowCircle k) =
      lpShift (k • dyadicUnit n) := by
  have hpow (m : ℕ) : (lpShift (K := K) (dyadicUnit n)) ^ m = lpShift (m • dyadicUnit n) := by
    induction m with
    | zero => simp [lpShift_zero]
    | succ m ih => rw [pow_succ, ih, ← lpShift_add, succ_nsmul]
  have hstar_id : star idCircle = zpowCircle (-1) := by
    ext z; simp only [ContinuousMap.star_apply, idCircle, zpowCircle, ContinuousMap.coe_mk,
      zpow_neg_one, RCLike.star_def]
    exact eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul', unitCircle_norm z]; simp)
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [show zpowCircle (m : ℤ) = idCircle ^ m by ext z; simp [zpowCircle, idCircle],
      map_pow, unitaryRep_idCircle, hpow, natCast_zsmul]
  · rw [show zpowCircle (-(m : ℤ)) = (star idCircle) ^ m by
        ext z; rw [hstar_id]; simp [zpowCircle, zpow_neg, zpow_natCast],
      map_pow, map_star, unitaryRep_idCircle, star_lpShift, neg_smul, natCast_zsmul]
    induction m with
    | zero => simp [lpShift_zero]
    | succ m ih => rw [pow_succ, ih, ← lpShift_add, succ_nsmul, neg_add]

/-- Diagonal spectral measure of $\lambda(2^{-n})$ on a single-site vector $\delta_g \otimes v$
is $\|v\|^2 \cdot \mu_{\mathrm{Haar}}$ on $S^1$. -/
theorem projValMeasure_diag_lpShift_single (n : ℕ) (g : DyadicG) (v : K) :
    (ProjValMeasure.ofRepresentation
        (unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _))).diag
        (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) =
      ENNReal.ofReal (‖v‖ ^ 2) • circleHaar := by
  set u := lpShift (K := K) (dyadicUnit n)
  have hu : u ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := lpShift_mem_unitary _
  set ξ : HaagerupSpace K := lp.single (E := fun _ : DyadicG ↦ K) 2 g v
  set P := ProjValMeasure.ofRepresentation (unitaryRep u hu)
  have hS_eq (f : C(UnitCircle, ℂ)) :
      ⟪ξ, unitaryRep u hu f ξ⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) * ∫ z, f z ∂circleHaar := by
    let S : Submodule ℂ C(UnitCircle, ℂ) := Submodule.span ℂ (Set.range zpowCircle)
    have hagree_zpow (k : ℤ) :
        ⟪ξ, unitaryRep u hu (zpowCircle k) ξ⟫_ℂ =
          ((‖v‖ ^ 2 : ℝ) : ℂ) * ∫ z, zpowCircle k z ∂circleHaar := by
      rw [unitaryRep_lpShift_zpow, integral_circleHaar_zpow]
      have hne0 (hk : k ≠ 0) : k • dyadicUnit n ≠ 0 := fun h0 ↦ by
        have hq := congrArg dyadicToRat h0
        simp only [map_zsmul, dyadicToRat_dyadicUnit, map_zero, zsmul_eq_mul, mul_eq_zero,
          Int.cast_eq_zero] at hq
        exact hk (hq.resolve_right (by positivity))
      dsimp only [ξ]; rw [lpShift_single, lp.inner_single_left, lp.single_apply, Pi.single_apply]
      by_cases hk : k = 0
      · subst hk; simp [inner_self_eq_norm_sq_to_K]
      · have hne : g ≠ g + k • dyadicUnit n := fun heq ↦ hne0 hk (by simpa using heq.symm)
        simp [hk, hne]
    have hagree_S (h : C(UnitCircle, ℂ)) (hh : h ∈ S) :
        ⟪ξ, unitaryRep u hu h ξ⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) * ∫ z, h z ∂circleHaar := by
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ ?_)
        (fun c a _ ha ↦ ?_) hh
      · rintro _ ⟨k, rfl⟩; exact hagree_zpow k
      · simp only [map_add, add_apply, inner_add_right]
        rw [integral_add (a.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          mul_add, ha, hb]
      · simp only [map_smul, smul_apply, inner_smul_right,
          smul_eq_mul, integral_const_mul, ha]; ring
    have hL1 : Continuous (fun h : C(UnitCircle, ℂ) ↦ ⟪ξ, unitaryRep u hu h ξ⟫_ℂ) :=
      continuous_const.inner ((AddMonoidHomClass.continuous_of_bound (unitaryRep u hu) 1 fun h ↦ by
        rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le _ h).clm_apply continuous_const)
    have hL2 : Continuous (fun h : C(UnitCircle, ℂ) ↦
        ((‖v‖ ^ 2 : ℝ) : ℂ) * ∫ z, h z ∂circleHaar) :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun h₀ ↦ by
        rw [Metric.continuousAt_iff]; intro ε hε
        refine ⟨ε, hε, fun h hh ↦ ?_⟩
        rw [dist_eq_norm, ← integral_sub
          (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (h₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        calc ‖∫ z, (h z - h₀ z) ∂circleHaar‖
            ≤ ∫ z, ‖h z - h₀ z‖ ∂circleHaar := norm_integral_le_integral_norm _
          _ ≤ ∫ _, ‖h - h₀‖ ∂circleHaar := integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun z ↦ ContinuousMap.norm_coe_le_norm (h - h₀) z)
          _ = ‖h - h₀‖ := by simp
          _ < ε := by simpa [dist_eq_norm] using hh)
    exact congrFun (hL1.ext_on dense_span_zpowCircle hL2 fun h hh ↦ hagree_S h hh) f
  have _ : IsFiniteMeasure (ENNReal.ofReal (‖v‖ ^ 2) • circleHaar) := ⟨by simp⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fC : C(UnitCircle, ℂ) := ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h1 := hS_eq fC
  rw [← StarAlgHom.representationBorelOperator_ofContinuousMap,
    ← ProjValMeasure.integral_ofRepresentation,
    ← ProjValMeasure.integral_diag_eq_inner_integral] at h1
  have hre := congrArg Complex.re h1
  simp only [BoundedBorelFunction.ofContinuousMap_apply, fC, ContinuousMap.coe_mk] at hre
  have hL : (∫ z, (f z : ℂ) ∂(P.diag ξ)).re = ∫ z, f z ∂(P.diag ξ) := by
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hR : (((‖v‖ ^ 2 : ℝ) : ℂ) * ∫ z, (f z : ℂ) ∂circleHaar).re =
      ∫ z, f z ∂(ENNReal.ofReal (‖v‖ ^ 2) • circleHaar) := by
    rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  rw [← hL, ← hR]; exact hre

end ShiftSpectral

/-- Continuous cutoff $\chi_{s, m}(z) = \min(1, (m+1)\|z - 1\|)\, e^{-i s \theta(z)}$ on $S^1$. -/
noncomputable def approxExpCircle (s : ℝ) (m : ℕ) : C(UnitCircle, ℂ) :=
  ⟨fun z ↦ ((min (1 : ℝ) (((m : ℝ) + 1) * ‖z.val - 1‖) : ℝ) : ℂ) *
      Complex.exp ((-Complex.I * (s : ℂ)) * ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ)), by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z.val = 1
    · rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε / ((m : ℝ) + 1), by positivity, fun w hw ↦ ?_⟩
      rw [hz, sub_self, norm_zero, mul_zero, min_eq_right zero_le_one, Complex.ofReal_zero,
        zero_mul, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (le_min zero_le_one (by positivity)),
        show (-Complex.I * (s : ℂ)) * ((Real.pi + Complex.arg (-w.val) : ℝ) : ℂ) =
          ((-(s * (Real.pi + Complex.arg (-w.val))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have hdw : ‖w.val - 1‖ < ε / ((m : ℝ) + 1) := by
        simpa [Subtype.dist_eq, dist_eq_norm, hz] using hw
      calc min 1 (((m : ℝ) + 1) * ‖w.val - 1‖) ≤ ((m : ℝ) + 1) * ‖w.val - 1‖ := min_le_right _ _
        _ < ((m : ℝ) + 1) * (ε / ((m : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hdw (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · have hslit : -z.val ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases him : (-z.val).im = 0
        · left
          have hre_sq : (-z.val).re ^ 2 = 1 := by
            have hn := unitCircle_norm z
            rw [← norm_neg, Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _)
              zero_le_one, one_pow, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hn
            exact hn
          have hre_ne : (-z.val).re ≠ -1 := fun h1 ↦ hz <| by
            apply neg_inj.mp; apply Complex.ext <;> simp [h1, him]
          rcases sq_eq_one_iff.mp hre_sq with h1 | h1
          · linarith
          · exact absurd h1 hre_ne
        · right; exact him
      have harg : ContinuousAt (fun w : UnitCircle ↦ Complex.arg (-w.val)) z :=
        (Complex.continuousAt_arg hslit).comp (f := fun w : UnitCircle ↦ -w.val)
          (continuous_neg.comp continuous_subtypeVal).continuousAt
      have hamp : Continuous (fun w : UnitCircle ↦
          ((min (1 : ℝ) (((m : ℝ) + 1) * ‖w.val - 1‖) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.min
            (continuous_const.mul (continuous_subtypeVal.sub continuous_const).norm))
      exact hamp.continuousAt.mul (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.add harg))))⟩

/-- The continuous cutoffs `approxExpCircle s m` converge in $L^2(\mu_{\mathrm{Haar}})$ to
$e^{-i s \theta(z)}$. -/
theorem tendsto_l2_approxExpCircle (s : ℝ) :
    Tendsto (fun m : ℕ ↦ ∫ z, ‖Complex.exp ((-Complex.I * (s : ℂ)) *
        ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ)) - approxExpCircle s m z‖ ^ 2 ∂circleHaar)
      atTop (𝓝 0) := by
  have h1_zero : circleHaar ({⟨(1 : ℂ), by simp⟩} : Set UnitCircle) = 0 := by
    rw [circleHaar, Measure.map_apply continuous_circleParam.measurable (measurableSet_singleton _),
      smul_apply, smul_eq_mul, Measure.restrict_apply
        (continuous_circleParam.measurable (measurableSet_singleton _))]
    have hsub : circleParam ⁻¹' {⟨(1 : ℂ), by simp⟩} ∩ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
        {2 * Real.pi} := by
      rintro θ ⟨hθ, hlo, hhi⟩
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := congrArg Subtype.val hθ
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨k, hk⟩
      have hreal : θ = k * (2 * Real.pi) := by
        have := congrArg (fun c : ℂ ↦ (c / Complex.I).re) hk
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        simp only [mul_div_cancel_right₀ _ hI, Complex.ofReal_re] at this
        have hR : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / Complex.I).re =
            (k : ℝ) * (2 * Real.pi) := by
          rw [mul_div_assoc, mul_div_cancel_right₀ _ hI]; norm_cast
        linarith
      have hk1 : k = 1 := by
        have hpi : 0 < 2 * Real.pi := by positivity
        have hk_gt : (0 : ℤ) < k := by exact_mod_cast (by nlinarith : (0 : ℝ) < k)
        have hk_le : k ≤ 1 := by exact_mod_cast (by nlinarith : (k : ℝ) ≤ 1)
        omega
      simp [hreal, hk1]
    rw [measure_mono_null hsub Real.volume_singleton, mul_zero]
  have hae : ∀ᵐ z ∂circleHaar, z ≠ (⟨(1 : ℂ), by simp⟩ : UnitCircle) := by
    rw [ae_iff]; simpa [Set.ofPred_eq_eq_singleton] using h1_zero
  have hconv := tendsto_integral_of_dominated_convergence (μ := circleHaar)
    (bound := fun _ ↦ (4 : ℝ))
    (F := fun m z ↦ ‖Complex.exp ((-Complex.I * (s : ℂ)) *
      ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ)) - approxExpCircle s m z‖ ^ 2)
    (f := fun _ ↦ (0 : ℝ))
    (fun m ↦ (((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_const.add
          (Complex.measurable_arg.comp (continuous_neg.measurable.comp
            continuous_subtypeVal.measurable)))))).sub
        (approxExpCircle s m).continuous.measurable).norm.pow_const 2).aestronglyMeasurable)
    (integrable_const (4 : ℝ))
    (fun m ↦ ae_of_all _ fun z ↦ by
      have h1 : ‖Complex.exp ((-Complex.I * (s : ℂ)) *
          ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ))‖ = 1 := by
        rw [show (-Complex.I * (s : ℂ)) * ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ) =
          ((-(s * (Real.pi + Complex.arg (-z.val))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖approxExpCircle s m z‖ ≤ 1 := by
        dsimp only [approxExpCircle, ContinuousMap.coe_mk]
        rw [norm_mul, h1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
        exact min_le_left _ _
      have h3 : ‖Complex.exp ((-Complex.I * (s : ℂ)) *
          ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ)) - approxExpCircle s m z‖ ≤ 2 := by
        linarith [norm_sub_le (Complex.exp ((-Complex.I * (s : ℂ)) *
          ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ))) (approxExpCircle s m z)]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (Complex.exp ((-Complex.I * (s : ℂ)) *
        ((Real.pi + Complex.arg (-z.val) : ℝ) : ℂ)) - approxExpCircle s m z)])
    (hae.mono fun z hz ↦ by
      have hpos : 0 < ‖z.val - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h1 ↦ hz (Subtype.ext h1))
      obtain ⟨N, hN⟩ := exists_nat_gt (‖z.val - 1‖⁻¹)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
      have hge : 1 ≤ ((m : ℝ) + 1) * ‖z.val - 1‖ := by
        have h1 : ‖z.val - 1‖⁻¹ ≤ (m : ℝ) + 1 := by
          have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
        simpa [inv_mul_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_right h1 hpos.le
      simp [approxExpCircle, min_eq_left hge])
  simpa using hconv

end UnitCircleHaar

end VonNeumannAlgebra
