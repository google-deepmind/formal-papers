module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.Geometry.Symplectic.Cotangent.Fiberwise
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cotangent Rabinowitz Action Functional and Variational Equivalence

This module develops paper-independent foundations for the Lagrangian Rabinowitz action functional
on continuous-dual cotangent spaces `V × StrongDual ℝ V`, together with the planar magnetic
Coriolis Hamiltonian `H₀(q, p) = ‖p‖² / 2 + p₁ q₂ - p₂ q₁` and its compactly supported magnetic
perturbation class `ℋ`:

1. **Sobolev chord space `CotangentW12Path V` and `CotangentPathSpace V q₀ q₁`**: continuous
   representatives of `W^{1,2}([0, 1], V × StrongDual ℝ V)` paths extended constantly outside
   `[0, 1]` via `Set.projIcc`, vector-space operations, smooth and constant constructors, weak
   derivatives, absolute continuity, and integration by parts against variations fixing endpoints in
   the base `V`.
2. **Rabinowitz action functional and Reeb chords (`[FiniteDimensional ℝ V]`)**: definition of
   `cotangentRabinowitzAction`, critical-point predicates `IsCotangentRabinowitzCrit`,
   `cotangentRabinowitzCrit`, `cotangentRabinowitzPosCrit`, Hamiltonian vector field
   `cotangentHamVecField`, Poisson bracket `cotangentPoissonBracket` (sign convention
   `{F, G} = dG(X_F)`), Reeb chords `IsCotangentReebChord`, and full variational equivalence
   `isCotangentRabinowitzCrit_iff_isCotangentReebChord` for `C¹` Hamiltonians.
3. **Planar magnetic Coriolis Hamiltonian**: `planarMomVec`, `planarRotVec`, `planarAngMom`,
   `planarRadialMom`, `planarCoriolisHam`, the perturbation class `planarMagneticPerturbations`,
   and the exact action identity along `H₀ - h = 0` chords.

## Main declarations

* `RabinowitzFloer.CotangentW12Path`, `RabinowitzFloer.CotangentPathSpace`: `W^{1,2}` cotangent
  paths and fixed-fiber endpoint chord space.
* `RabinowitzFloer.cotangentRabinowitzAction`, `RabinowitzFloer.IsCotangentRabinowitzCrit`,
  `RabinowitzFloer.cotangentRabinowitzCrit`, `RabinowitzFloer.cotangentRabinowitzPosCrit`:
  the Rabinowitz action functional and its critical-point sets.
* `RabinowitzFloer.cotangentHamVecField`, `RabinowitzFloer.cotangentPoissonBracket`,
  `RabinowitzFloer.IsCotangentReebChord`: cotangent Hamiltonian vector fields, Poisson brackets,
  and Hamiltonian Reeb chords.
* `RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit`,
  `RabinowitzFloer.isCotangentRabinowitzCrit_of_isCotangentReebChord`,
  `RabinowitzFloer.isCotangentRabinowitzCrit_iff_isCotangentReebChord`,
  `RabinowitzFloer.hasDerivWithinAt_of_isCotangentReebChord`,
  `RabinowitzFloer.isCotangentReebChord_const_zero`: variational equivalence and chord regularity.
* `RabinowitzFloer.planarMomVec`, `RabinowitzFloer.planarRotVec`,
  `RabinowitzFloer.planarAngMom`, `RabinowitzFloer.planarRadialMom`,
  `RabinowitzFloer.planarCoriolisHam`, `RabinowitzFloer.planarMagneticPerturbations`,
  `RabinowitzFloer.cotangentHamVecField_planarCoriolisHam`,
  `RabinowitzFloer.cotangentRabinowitzAction_planarCoriolis_sub_eq`: planar Coriolis Hamiltonian
  and magnetic perturbation class.

## References

* Jagna Wiśniewska, *Two-boost problem for the Newtonian potential at the infinity*,
  arXiv:2512.13373 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval

namespace RabinowitzFloer

/-! ### 1. Sobolev Cotangent Paths `W^{1,2}([0, 1], V × V*)` and Rabinowitz Action -/

section CotangentSobolev

/-- A Sobolev `W^{1,2}([0, 1], V × StrongDual ℝ V)` cotangent path represented by its continuous
representative on `[0, 1]`, extended constantly outside `[0, 1]` via `Set.projIcc`. -/
@[ext]
structure CotangentW12Path (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] where
  /-- The continuous representative on `[0, 1]`. -/
  toContinuousMap : C(Set.Icc (0 : ℝ) 1, V × StrongDual ℝ V)
  /-- Existence of an `L²` weak derivative on `(0, 1)`. -/
  hasWeakDeriv : ∃ v' : ℝ → V × StrongDual ℝ V,
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
      (fun t ↦ toContinuousMap (Set.projIcc 0 1 zero_le_one t)) v' 1 ∧
    MemLp v' 2 (volume.restrict (Set.Ioo 0 1))

namespace CotangentW12Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Coercion of a `CotangentW12Path V` to a continuous path `ℝ → V × StrongDual ℝ V` extended
constantly outside `[0, 1]` via `Set.projIcc`. -/
instance instCoeFun : CoeFun (CotangentW12Path V) (fun _ ↦ ℝ → V × StrongDual ℝ V) where
  coe v t := v.toContinuousMap (Set.projIcc 0 1 zero_le_one t)

/-- Definitional formula for evaluating a `CotangentW12Path` at `t : ℝ`. -/
theorem apply_def (v : CotangentW12Path V) (t : ℝ) :
    v t = v.toContinuousMap (Set.projIcc 0 1 zero_le_one t) :=
  rfl

/-- Evaluation of a `CotangentW12Path` on `[0, 1]` agrees with its continuous map. -/
@[simp]
theorem apply_of_mem_Icc (v : CotangentW12Path V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    v t = v.toContinuousMap ⟨t, ht⟩ := by
  rw [apply_def, Set.projIcc_of_mem zero_le_one ht]

/-- Every `CotangentW12Path` is continuous on `[0, 1]`. -/
theorem continuousOn (v : CotangentW12Path V) : ContinuousOn v (Set.Icc (0 : ℝ) 1) :=
  (v.toContinuousMap.continuous.comp continuous_projIcc).continuousOn

/-- Every `CotangentW12Path` is continuous on `ℝ` (constant outside `[0, 1]`). -/
theorem continuous (v : CotangentW12Path V) : Continuous (v : ℝ → V × StrongDual ℝ V) :=
  v.toContinuousMap.continuous.comp continuous_projIcc

/-- Two `CotangentW12Path`s agreeing on `[0, 1]` are equal. -/
theorem ext_Icc {v₁ v₂ : CotangentW12Path V} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, v₁ t = v₂ t) :
    v₁ = v₂ := by
  apply CotangentW12Path.ext
  apply ContinuousMap.ext
  rintro ⟨t, ht⟩
  simpa only [apply_of_mem_Icc _ ht] using h t ht

/-- Pointwise addition of `CotangentW12Path` paths. -/
def add (v w : CotangentW12Path V) : CotangentW12Path V where
  toContinuousMap :=
    ⟨fun t ↦ v.toContinuousMap t + w.toContinuousMap t,
      v.toContinuousMap.continuous.add w.toContinuousMap.continuous⟩
  hasWeakDeriv := by
    obtain ⟨v', hv, hv2⟩ := v.hasWeakDeriv
    obtain ⟨w', hw, hw2⟩ := w.hasWeakDeriv
    exact ⟨fun t ↦ v' t + w' t, hv.add hw, hv2.add hw2⟩

/-- Pointwise scalar multiplication of `CotangentW12Path` paths. -/
def smul (c : ℝ) (v : CotangentW12Path V) : CotangentW12Path V where
  toContinuousMap :=
    ⟨fun t ↦ c • v.toContinuousMap t, v.toContinuousMap.continuous.const_smul c⟩
  hasWeakDeriv := by
    obtain ⟨v', hv, hv2⟩ := v.hasWeakDeriv
    exact ⟨fun t ↦ c • v' t, hv.const_smul c, hv2.const_smul c⟩

/-- Pointwise evaluation of `CotangentW12Path.add`. -/
@[simp]
theorem add_apply (v w : CotangentW12Path V) (t : ℝ) : v.add w t = v t + w t := by
  rw [apply_def, apply_def, apply_def, add]
  rfl

/-- Pointwise evaluation of `CotangentW12Path.smul`. -/
@[simp]
theorem smul_apply (c : ℝ) (v : CotangentW12Path V) (t : ℝ) : v.smul c t = c • v t := by
  rw [apply_def, apply_def, smul]
  rfl

/-- Constant cotangent path `t ↦ x` in `CotangentW12Path V`. -/
def const (x : V × StrongDual ℝ V) : CotangentW12Path V where
  toContinuousMap := ⟨fun _ ↦ x, continuous_const⟩
  hasWeakDeriv := ⟨0, TauCeti.hasWeakLineDerivOn_const x, memLp_const (0 : V × StrongDual ℝ V)⟩

/-- Constant path evaluation. -/
@[simp]
theorem const_apply (x : V × StrongDual ℝ V) (t : ℝ) : const x t = x := by
  rw [apply_def, const]
  rfl

/-- Construct a `CotangentW12Path V` from any `C¹` curve `γ : ℝ → V × StrongDual ℝ V`. -/
def ofSmooth (γ : ℝ → V × StrongDual ℝ V) (hγ : ContDiff ℝ 1 γ) : CotangentW12Path V where
  toContinuousMap := ⟨fun t ↦ γ t, hγ.continuous.comp continuous_subtypeVal⟩
  hasWeakDeriv := by
    let γ' : ℝ → V × StrongDual ℝ V := fun t ↦ fderiv ℝ γ t 1
    have hγ'_cont : Continuous γ' :=
      (hγ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdiff : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦
      ((hγ.differentiable one_ne_zero t).hasFDerivAt.hasDerivAt)
    have hftc : (fun t : ℝ ↦ γ t) = fun t : ℝ ↦ γ 0 + ∫ s in (0 : ℝ)..t, γ' s := by
      funext t
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hdiff s) (hγ'_cont.intervalIntegrable 0 t)
      simp only [hi, add_sub_cancel]
    have hweak_int : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
        (fun t ↦ ∫ s in (0 : ℝ)..t, γ' s) γ' 1 :=
      TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (hγ'_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) (a := (0 : ℝ)) (b := (1 : ℝ))
    have hweak_γ : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ γ γ' 1 := by
      have hsum := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Set.Ioo 0 1, isOpen_Ioo⟩)
        (v := (1 : ℝ)) (γ 0)).add hweak_int
      refine hsum.congr_ae ?_ |>.congr_ae_deriv ?_
      · filter_upwards with t
        exact (congrFun hftc t).symm
      · filter_upwards with t
        simp
    have hweak_proj : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
        (fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)) γ' 1 := by
      refine hweak_γ.congr_ae ?_
      have hmem : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          γ t = γ (Set.projIcc 0 1 zero_le_one t) := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun t ht ↦ by
          rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht)]
      exact hmem
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_cont.continuousOn
    refine ⟨γ', hweak_proj, MemLp.of_bound hγ'_cont.aestronglyMeasurable C ?_⟩
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hC t (Set.Ioo_subset_Icc_self ht)

/-- Evaluation of `CotangentW12Path.ofSmooth` on `[0, 1]`. -/
theorem ofSmooth_apply (γ : ℝ → V × StrongDual ℝ V) (hγ : ContDiff ℝ 1 γ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ofSmooth γ hγ t = γ t := by
  rw [apply_def, ofSmooth]
  dsimp only [ContinuousMap.coe_mk]
  rw [Set.projIcc_of_mem zero_le_one ht]

/-- Chosen `L²` weak derivative representative for a `CotangentW12Path`. -/
def weakDeriv (v : CotangentW12Path V) : ℝ → V × StrongDual ℝ V :=
  Classical.choose v.hasWeakDeriv

/-- Weak derivative property of `CotangentW12Path.weakDeriv` on `(0, 1)`. -/
theorem hasWeakLineDerivOn_weakDeriv (v : CotangentW12Path V) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ v v.weakDeriv 1 :=
  (Classical.choose_spec v.hasWeakDeriv).1

/-- `L²((0, 1))` regularity of `CotangentW12Path.weakDeriv`. -/
theorem memLp_weakDeriv (v : CotangentW12Path V) :
    MemLp v.weakDeriv 2 (volume.restrict (Set.Ioo 0 1)) :=
  (Classical.choose_spec v.hasWeakDeriv).2

/-- Interval integrability of `CotangentW12Path.weakDeriv` on `[0, 1]`. -/
theorem intervalIntegrable_weakDeriv (v : CotangentW12Path V) :
    IntervalIntegrable v.weakDeriv volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := 1) zero_le_one]
  exact v.memLp_weakDeriv.integrable one_le_two

/-- Every `CotangentW12Path` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval (v : CotangentW12Path V) :
    AbsolutelyContinuousOnInterval v 0 1 :=
  v.hasWeakLineDerivOn_weakDeriv.absolutelyContinuousOnInterval
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      v.intervalIntegrable_weakDeriv)
    v.continuousOn EventuallyEq.rfl zero_le_one

/-- Almost-everywhere classical differentiability of a `CotangentW12Path` on `(0, 1]`. -/
theorem ae_hasDerivAt (v : CotangentW12Path V) :
    ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt v (v.weakDeriv t) t :=
  v.hasWeakLineDerivOn_weakDeriv.ae_hasDerivAt
    (v.continuousOn.mono Ioo_subset_Icc_self) EventuallyEq.rfl zero_le_one

/-- Weak derivative of `v.add (w.smul s)` agrees a.e. with `v.weakDeriv + s • w.weakDeriv`. -/
theorem weakDeriv_add_smul_ae_eq (v w : CotangentW12Path V) (s : ℝ) :
    (v.add (w.smul s)).weakDeriv =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun t ↦ v.weakDeriv t + s • w.weakDeriv t := by
  have h1 := (v.add (w.smul s)).hasWeakLineDerivOn_weakDeriv
  have h2 := v.hasWeakLineDerivOn_weakDeriv.add (w.hasWeakLineDerivOn_weakDeriv.const_smul s)
  exact h1.ae_eq h2

end CotangentW12Path

/-- The chord path space `ℋ_{q₀, q₁}` of `W^{1,2}([0, 1], V × StrongDual ℝ V)` paths starting
in the cotangent fiber `T*_{q₀}V` and ending in `T*_{q₁}V`. -/
def CotangentPathSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (q₀ q₁ : V) : Set (CotangentW12Path V) :=
  {v | (v 0).1 = q₀ ∧ (v 1).1 = q₁}

section PathSpaceAPI

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Definitional expansion of `CotangentPathSpace`. -/
theorem cotangentPathSpace_def (q₀ q₁ : V) :
    CotangentPathSpace V q₀ q₁ = {v | (v 0).1 = q₀ ∧ (v 1).1 = q₁} := by
  rw [CotangentPathSpace]

/-- Membership characterization for `CotangentPathSpace`. -/
@[simp]
theorem mem_cotangentPathSpace_iff (q₀ q₁ : V) (v : CotangentW12Path V) :
    v ∈ CotangentPathSpace V q₀ q₁ ↔ (v 0).1 = q₀ ∧ (v 1).1 = q₁ := by
  rw [cotangentPathSpace_def, Set.mem_ofPred_eq]

/-- Adding a variation `w` vanishing in the base at `t = 0, 1` preserves `CotangentPathSpace`. -/
theorem mem_cotangentPathSpace_add_smul {q₀ q₁ : V} {v : CotangentW12Path V}
    (hv : v ∈ CotangentPathSpace V q₀ q₁) {w : CotangentW12Path V}
    (hw₀ : (w 0).1 = 0) (hw₁ : (w 1).1 = 0) (s : ℝ) :
    v.add (w.smul s) ∈ CotangentPathSpace V q₀ q₁ := by
  rw [mem_cotangentPathSpace_iff] at hv ⊢
  rw [CotangentW12Path.add_apply, CotangentW12Path.smul_apply, Prod.fst_add, Prod.smul_fst,
    hw₀, smul_zero, add_zero, CotangentW12Path.add_apply, CotangentW12Path.smul_apply,
    Prod.fst_add, Prod.smul_fst, hw₁, smul_zero, add_zero]
  exact hv

/-- The Rabinowitz action functional
`𝒜^{H-c}_{q₀, q₁}(v, η) = ∫₀¹ λ(∂_t v) dt - η ∫₀¹ (H - c)(v(t)) dt` on
`CotangentPathSpace V q₀ q₁ × ℝ`. -/
def cotangentRabinowitzAction (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V)
    (x : CotangentPathSpace V q₀ q₁ × ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1,
    TauCeti.cotangentLiouvilleForm (x.1.val t) (fun _ ↦ x.1.val.weakDeriv t)) -
    x.2 * ∫ t in (0 : ℝ)..1, (H (x.1.val t) - c)

/-- Definitional expansion of `cotangentRabinowitzAction`. -/
theorem cotangentRabinowitzAction_def (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V)
    (x : CotangentPathSpace V q₀ q₁ × ℝ) :
    cotangentRabinowitzAction H c q₀ q₁ x =
      (∫ t in (0 : ℝ)..1, (x.1.val t).2 (x.1.val.weakDeriv t).1) -
        x.2 * ∫ t in (0 : ℝ)..1, (H (x.1.val t) - c) := by
  simp [cotangentRabinowitzAction]

/-- A pair `(v, η) ∈ CotangentPathSpace V q₀ q₁ × ℝ` is a critical point of `𝒜^{H-c}_{q₀, q₁}`
when every directional derivative along tangent variations `(w, δ)` with `w(0).1 = 0`,
`w(1).1 = 0` vanishes. -/
def IsCotangentRabinowitzCrit (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V)
    (x : CotangentPathSpace V q₀ q₁ × ℝ) : Prop :=
  ∀ (w : CotangentW12Path V) (δ : ℝ) (hw₀ : (w 0).1 = 0) (hw₁ : (w 1).1 = 0),
    HasDerivAt (fun s : ℝ ↦
      cotangentRabinowitzAction H c q₀ q₁
        (⟨x.1.val.add (w.smul s),
          mem_cotangentPathSpace_add_smul x.1.property hw₀ hw₁ s⟩, x.2 + s * δ)) 0 0

/-- Characterization of `IsCotangentRabinowitzCrit`. -/
theorem isCotangentRabinowitzCrit_iff (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V)
    (x : CotangentPathSpace V q₀ q₁ × ℝ) :
    IsCotangentRabinowitzCrit H c q₀ q₁ x ↔
      ∀ (w : CotangentW12Path V) (δ : ℝ) (hw₀ : (w 0).1 = 0) (hw₁ : (w 1).1 = 0),
        HasDerivAt (fun s : ℝ ↦
          cotangentRabinowitzAction H c q₀ q₁
            (⟨x.1.val.add (w.smul s),
              mem_cotangentPathSpace_add_smul x.1.property hw₀ hw₁ s⟩, x.2 + s * δ)) 0 0 := by
  rw [IsCotangentRabinowitzCrit]

/-- The set `Crit(𝒜^{H-c}_{q₀, q₁})` of critical points of `cotangentRabinowitzAction`. -/
def cotangentRabinowitzCrit (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V) :
    Set (CotangentPathSpace V q₀ q₁ × ℝ) :=
  {x | IsCotangentRabinowitzCrit H c q₀ q₁ x}

/-- Membership characterization for `cotangentRabinowitzCrit`. -/
@[simp]
theorem mem_cotangentRabinowitzCrit_iff (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V)
    (x : CotangentPathSpace V q₀ q₁ × ℝ) :
    x ∈ cotangentRabinowitzCrit H c q₀ q₁ ↔ IsCotangentRabinowitzCrit H c q₀ q₁ x := by
  rw [cotangentRabinowitzCrit, Set.mem_ofPred_eq]

/-- The set `Crit⁺(𝒜^{H-c}_{q₀, q₁})` of positive-action critical points. -/
def cotangentRabinowitzPosCrit (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V) :
    Set (CotangentPathSpace V q₀ q₁ × ℝ) :=
  {x ∈ cotangentRabinowitzCrit H c q₀ q₁ | 0 < cotangentRabinowitzAction H c q₀ q₁ x}

/-- Membership characterization for `cotangentRabinowitzPosCrit`. -/
@[simp]
theorem mem_cotangentRabinowitzPosCrit_iff (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V)
    (x : CotangentPathSpace V q₀ q₁ × ℝ) :
    x ∈ cotangentRabinowitzPosCrit H c q₀ q₁ ↔
      IsCotangentRabinowitzCrit H c q₀ q₁ x ∧ 0 < cotangentRabinowitzAction H c q₀ q₁ x := by
  rw [cotangentRabinowitzPosCrit, Set.mem_ofPred_eq, mem_cotangentRabinowitzCrit_iff]

end PathSpaceAPI

end CotangentSobolev

/-! ### 2. Cotangent Hamiltonian Flows, Reeb Chords, and Variational Equivalence -/

section CotangentHamiltonian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Hamiltonian vector field `X_H` on `V × StrongDual ℝ V` defined by `ι_{X_H} ω = dH` for
`TauCeti.strongDualCotangentSymplecticForm`. -/
def cotangentHamVecField (H : V × StrongDual ℝ V → ℝ) (x : V × StrongDual ℝ V) :
    V × StrongDual ℝ V :=
  TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField H x

/-- Definitional expansion of `cotangentHamVecField`. -/
theorem cotangentHamVecField_def (H : V × StrongDual ℝ V → ℝ) (x : V × StrongDual ℝ V) :
    cotangentHamVecField H x =
      TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField H x := by
  rw [cotangentHamVecField]

/-- Explicit component formula for `cotangentHamVecField` from `HasFDerivAt`. -/
theorem cotangentHamVecField_eq_of_hasFDerivAt {H : V × StrongDual ℝ V → ℝ}
    {x : V × StrongDual ℝ V} {vq : V} {vp : StrongDual ℝ V}
    (hH : HasFDerivAt H
      (((-vp).comp (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V))) +
       ((ContinuousLinearMap.apply ℝ ℝ vq).comp
         (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V)))) x) :
    cotangentHamVecField H x = (vq, vp) := by
  rw [cotangentHamVecField_def, eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff,
    hH.fderiv]
  intro δ
  simp only [TauCeti.strongDualCotangentSymplecticForm_apply, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_snd']
  ring

/-- Canonical Liouville pairing along `cotangentHamVecField H`:
`λ(X_H(x)) = x.2 (cotangentHamVecField H x).1 = dH_x(p ∂_p)`. -/
theorem dual_apply_cotangentHamVecField_fst (H : V × StrongDual ℝ V → ℝ)
    (x : V × StrongDual ℝ V) :
    x.2 (cotangentHamVecField H x).1 = fderiv ℝ H x (TauCeti.cotangentLiouvilleField x) := by
  rw [cotangentHamVecField_def]
  have hω := TauCeti.SymplecticForm.apply_hamiltonianVectorField
    TauCeti.strongDualCotangentSymplecticForm H x (TauCeti.cotangentLiouvilleField x)
  rw [← hω, TauCeti.strongDualCotangentSymplecticForm_apply, TauCeti.cotangentLiouvilleField_apply]
  simp

/-- The Poisson bracket `{F, G} = dG(X_F)` on `V × StrongDual ℝ V` (sign convention matching
`{H, r} = dr(X_H)`). -/
def cotangentPoissonBracket (F G : V × StrongDual ℝ V → ℝ) (x : V × StrongDual ℝ V) : ℝ :=
  TauCeti.strongDualCotangentSymplecticForm.poissonBracket G F x

/-- Definitional expansion of `cotangentPoissonBracket`. -/
theorem cotangentPoissonBracket_def (F G : V × StrongDual ℝ V → ℝ) (x : V × StrongDual ℝ V) :
    cotangentPoissonBracket F G x =
      TauCeti.strongDualCotangentSymplecticForm.poissonBracket G F x := by
  rw [cotangentPoissonBracket]

/-- Evaluation of `cotangentPoissonBracket F G` as `dG(X_F)`. -/
theorem cotangentPoissonBracket_eq_fderiv (F G : V × StrongDual ℝ V → ℝ)
    (x : V × StrongDual ℝ V) :
    cotangentPoissonBracket F G x = fderiv ℝ G x (cotangentHamVecField F x) :=
  TauCeti.SymplecticForm.poissonBracket_eq_fderiv _ G F x

/-- A Hamiltonian Reeb chord `(v, η) ∈ CotangentW12Path V × ℝ` connecting the fibers `T*_{q₀}V`
and `T*_{q₁}V` on `H⁻¹(c)` satisfies `∂_t v = η X_H(v)`, `v([0, 1]) ⊆ H⁻¹(c)`, `(v 0).1 = q₀`,
and `(v 1).1 = q₁`. -/
def IsCotangentReebChord (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V)
    (v : CotangentW12Path V) (η : ℝ) : Prop :=
  (v 0).1 = q₀ ∧ (v 1).1 = q₁ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, H (v t) = c) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ v
      (fun t ↦ η • cotangentHamVecField H (v t)) 1

/-- Characterization of `IsCotangentReebChord`. -/
theorem isCotangentReebChord_iff (H : V × StrongDual ℝ V → ℝ) (c : ℝ) (q₀ q₁ : V)
    (v : CotangentW12Path V) (η : ℝ) :
    IsCotangentReebChord H c q₀ q₁ v η ↔
      (v 0).1 = q₀ ∧ (v 1).1 = q₁ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, H (v t) = c) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ v
          (fun t ↦ η • cotangentHamVecField H (v t)) 1 := by
  rw [IsCotangentReebChord]

/-- Left base endpoint of a cotangent Reeb chord. -/
theorem IsCotangentReebChord.left_eq {H : V × StrongDual ℝ V → ℝ} {c : ℝ} {q₀ q₁ : V}
    {v : CotangentW12Path V} {η : ℝ} (hv : IsCotangentReebChord H c q₀ q₁ v η) :
    (v 0).1 = q₀ :=
  ((isCotangentReebChord_iff H c q₀ q₁ v η).mp hv).1

/-- Right base endpoint of a cotangent Reeb chord. -/
theorem IsCotangentReebChord.right_eq {H : V × StrongDual ℝ V → ℝ} {c : ℝ} {q₀ q₁ : V}
    {v : CotangentW12Path V} {η : ℝ} (hv : IsCotangentReebChord H c q₀ q₁ v η) :
    (v 1).1 = q₁ :=
  ((isCotangentReebChord_iff H c q₀ q₁ v η).mp hv).2.1

/-- Energy-level condition `H(v(t)) = c` along a cotangent Reeb chord. -/
theorem IsCotangentReebChord.level_eq {H : V × StrongDual ℝ V → ℝ} {c : ℝ} {q₀ q₁ : V}
    {v : CotangentW12Path V} {η : ℝ} (hv : IsCotangentReebChord H c q₀ q₁ v η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    H (v t) = c :=
  ((isCotangentReebChord_iff H c q₀ q₁ v η).mp hv).2.2.1 t ht

/-- Weak Hamiltonian ODE along a cotangent Reeb chord. -/
theorem IsCotangentReebChord.hasWeakLineDerivOn {H : V × StrongDual ℝ V → ℝ} {c : ℝ}
    {q₀ q₁ : V} {v : CotangentW12Path V} {η : ℝ}
    (hv : IsCotangentReebChord H c q₀ q₁ v η) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ v
      (fun t ↦ η • cotangentHamVecField H (v t)) 1 :=
  ((isCotangentReebChord_iff H c q₀ q₁ v η).mp hv).2.2.2

/-- Membership of the underlying path of a cotangent Reeb chord in `CotangentPathSpace`. -/
theorem IsCotangentReebChord.mem_cotangentPathSpace {H : V × StrongDual ℝ V → ℝ} {c : ℝ}
    {q₀ q₁ : V} {v : CotangentW12Path V} {η : ℝ}
    (hv : IsCotangentReebChord H c q₀ q₁ v η) :
    v ∈ CotangentPathSpace V q₀ q₁ :=
  (mem_cotangentPathSpace_iff q₀ q₁ v).mpr ⟨hv.left_eq, hv.right_eq⟩

/-- Every constant pair `(CotangentW12Path.const (q₀, p₀), 0)` on `H⁻¹(c)` is a Reeb chord
connecting `q₀` to `q₀`. -/
theorem isCotangentReebChord_const_zero {H : V × StrongDual ℝ V → ℝ} {c : ℝ} {q₀ : V}
    {p₀ : StrongDual ℝ V} (hH : H (q₀, p₀) = c) :
    IsCotangentReebChord H c q₀ q₀ (CotangentW12Path.const (q₀, p₀)) 0 := by
  refine (isCotangentReebChord_iff _ _ _ _ _ _).mpr ⟨rfl, rfl, fun t _ ↦ by simpa using hH, ?_⟩
  simpa using (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Set.Ioo 0 1, isOpen_Ioo⟩)
    (v := (1 : ℝ)) (q₀, p₀))

private lemma continuous_cotangentHamVecField {H : V × StrongDual ℝ V → ℝ}
    (hH : ContDiff ℝ 1 H) : Continuous (cotangentHamVecField H) := by
  rw [show cotangentHamVecField H =
      TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField H from
    funext (cotangentHamVecField_def H)]
  exact (TauCeti.strongDualCotangentSymplecticForm.contDiff_hamiltonianVectorField
    (n := 0) (by simpa using hH)).continuous

private noncomputable def coordQ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (i : Fin (Module.finrank ℝ V)) : V × StrongDual ℝ V →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V))

private noncomputable def coordP (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (i : Fin (Module.finrank ℝ V)) : V × StrongDual ℝ V →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (b i)).comp (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V))

private lemma dual_apply_eq_sum (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (x y : V × StrongDual ℝ V) :
    x.2 y.1 = ∑ i : Fin (Module.finrank ℝ V), coordP b i x * coordQ b i y := by
  have hy : y.1 = ∑ i : Fin (Module.finrank ℝ V), b.coord i y.1 • b i := (b.sum_repr y.1).symm
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma clm_intervalIntegrable_weakDeriv (L : V × StrongDual ℝ V →L[ℝ] ℝ)
    (v : CotangentW12Path V) :
    IntervalIntegrable (fun t ↦ L (v.weakDeriv t)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact L.integrable_comp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      v.intervalIntegrable_weakDeriv)

private lemma intervalIntegrable_coordP_mul_coordQ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (v w : CotangentW12Path V) (i : Fin (Module.finrank ℝ V)) :
    IntervalIntegrable (fun t ↦ coordP b i (v t) * coordQ b i (w.weakDeriv t)) volume 0 1 := by
  have hq := clm_intervalIntegrable_weakDeriv (coordQ b i) w
  have hp : ContinuousOn (fun t ↦ coordP b i (v t)) (uIcc 0 1) := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (coordP b i).continuous.comp_continuousOn v.continuousOn
  exact hq.continuousOn_mul hp

private lemma intervalIntegrable_coordP_weakDeriv_mul_coordQ
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (v w : CotangentW12Path V) (i : Fin (Module.finrank ℝ V)) :
    IntervalIntegrable (fun t ↦ coordP b i (v.weakDeriv t) * coordQ b i (w t)) volume 0 1 := by
  have hp := clm_intervalIntegrable_weakDeriv (coordP b i) v
  have hq : ContinuousOn (fun t ↦ coordQ b i (w t)) (uIcc 0 1) := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (coordQ b i).continuous.comp_continuousOn w.continuousOn
  exact hp.mul_continuousOn hq

private lemma intervalIntegrable_dual_apply_weakDeriv (v w : CotangentW12Path V) :
    IntervalIntegrable (fun t ↦ (v t).2 (w.weakDeriv t).1) volume 0 1 := by
  let b := Module.finBasis ℝ V
  have hsum : (∑ i : Fin (Module.finrank ℝ V),
      fun t ↦ coordP b i (v t) * coordQ b i (w.weakDeriv t)) =
      fun t ↦ (v t).2 (w.weakDeriv t).1 := by
    ext t
    rw [Finset.sum_apply, dual_apply_eq_sum]
  rw [← hsum]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦ intervalIntegrable_coordP_mul_coordQ b v w i

private lemma intervalIntegrable_weakDeriv_dual_apply (v w : CotangentW12Path V) :
    IntervalIntegrable (fun t ↦ (v.weakDeriv t).2 (w t).1) volume 0 1 := by
  let b := Module.finBasis ℝ V
  have hsum : (∑ i : Fin (Module.finrank ℝ V),
      fun t ↦ coordP b i (v.weakDeriv t) * coordQ b i (w t)) =
      fun t ↦ (v.weakDeriv t).2 (w t).1 := by
    ext t
    rw [Finset.sum_apply, dual_apply_eq_sum]
  rw [← hsum]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    intervalIntegrable_coordP_weakDeriv_mul_coordQ b v w i

private lemma w12Path_ibp_pairing (v w : CotangentW12Path V)
    (hw₀ : (w 0).1 = 0) (hw₁ : (w 1).1 = 0) :
    (∫ t in (0 : ℝ)..1, (v t).2 (w.weakDeriv t).1) =
      -∫ t in (0 : ℝ)..1, (v.weakDeriv t).2 (w t).1 := by
  let b := Module.finBasis ℝ V
  have hv_ac := v.absolutelyContinuousOnInterval
  have hw_ac := w.absolutelyContinuousOnInterval
  have hv_ae := v.ae_hasDerivAt
  have hw_ae := w.ae_hasDerivAt
  have hcoord (i : Fin (Module.finrank ℝ V)) :
      (∫ t in (0 : ℝ)..1, coordP b i (v t) * coordQ b i (w.weakDeriv t)) =
        -∫ t in (0 : ℝ)..1, coordP b i (v.weakDeriv t) * coordQ b i (w t) := by
    have hfac1 : AbsolutelyContinuousOnInterval (fun t ↦ coordP b i (v t)) 0 1 :=
      (coordP b i).lipschitzWith.comp_absolutelyContinuousOnInterval hv_ac
    have hfac2 : AbsolutelyContinuousOnInterval (fun t ↦ coordQ b i (w t)) 0 1 :=
      (coordQ b i).lipschitzWith.comp_absolutelyContinuousOnInterval hw_ac
    have hae1 : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (fun t ↦ coordP b i (v t)) (coordP b i (v.weakDeriv t)) t := by
      filter_upwards [hv_ae] with t ht hmem
      exact (coordP b i).hasFDerivAt.comp_hasDerivAt t (ht hmem)
    have hae2 : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (fun t ↦ coordQ b i (w t)) (coordQ b i (w.weakDeriv t)) t := by
      filter_upwards [hw_ae] with t ht hmem
      exact (coordQ b i).hasFDerivAt.comp_hasDerivAt t (ht hmem)
    have hibp := hfac1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hfac2 hae1 hae2
    have h0 : coordQ b i (w 0) = 0 := by
      change (b.coord i).toContinuousLinearMap (w 0).1 = 0
      rw [hw₀, map_zero]
    have h1 : coordQ b i (w 1) = 0 := by
      change (b.coord i).toContinuousLinearMap (w 1).1 = 0
      rw [hw₁, map_zero]
    rw [hibp, h0, h1, mul_zero, mul_zero, sub_self, zero_sub]
  have hexp1 : (fun t ↦ (v t).2 (w.weakDeriv t).1) =
      fun t ↦ ∑ i : Fin (Module.finrank ℝ V), coordP b i (v t) * coordQ b i (w.weakDeriv t) :=
    funext fun t ↦ dual_apply_eq_sum b (v t) (w.weakDeriv t)
  have hexp2 : (fun t ↦ (v.weakDeriv t).2 (w t).1) =
      fun t ↦ ∑ i : Fin (Module.finrank ℝ V), coordP b i (v.weakDeriv t) * coordQ b i (w t) :=
    funext fun t ↦ dual_apply_eq_sum b (v.weakDeriv t) (w t)
  rw [hexp1, hexp2,
    intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_coordP_mul_coordQ b v w i,
    intervalIntegral.integral_finsetSum fun i _ ↦
      intervalIntegrable_coordP_weakDeriv_mul_coordQ b v w i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

private lemma hasDerivAt_rabinowitzAction_variation {H : V × StrongDual ℝ V → ℝ}
    (hH : ContDiff ℝ 1 H) {c : ℝ} {q₀ q₁ : V} (x : CotangentPathSpace V q₀ q₁ × ℝ)
    (w : CotangentW12Path V) (δ : ℝ) (hw₀ : (w 0).1 = 0) (hw₁ : (w 1).1 = 0) :
    HasDerivAt (fun s : ℝ ↦
      cotangentRabinowitzAction H c q₀ q₁
        (⟨x.1.val.add (w.smul s),
          mem_cotangentPathSpace_add_smul x.1.property hw₀ hw₁ s⟩, x.2 + s * δ))
      ((∫ t in (0 : ℝ)..1,
          TauCeti.strongDualCotangentSymplecticForm
            (x.1.val.weakDeriv t - x.2 • cotangentHamVecField H (x.1.val t)) (w t)) -
        δ * ∫ t in (0 : ℝ)..1, (H (x.1.val t) - c)) 0 := by
  obtain ⟨⟨v, hv_mem⟩, η⟩ := x
  obtain ⟨hv₀, hv₁⟩ := (mem_cotangentPathSpace_iff q₀ q₁ v).mp hv_mem
  have hint_vv := intervalIntegrable_dual_apply_weakDeriv v v
  have hint_vw := intervalIntegrable_dual_apply_weakDeriv v w
  have hint_wv := intervalIntegrable_dual_apply_weakDeriv w v
  have hint_v'w := intervalIntegrable_weakDeriv_dual_apply v w
  have hint_ww := intervalIntegrable_dual_apply_weakDeriv w w
  have hliouv_eq : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..1, (v.add (w.smul s) t).2 ((v.add (w.smul s)).weakDeriv t).1) =
        (∫ t in (0 : ℝ)..1, (v t).2 (v.weakDeriv t).1) +
          s * (∫ t in (0 : ℝ)..1, ((v t).2 (w.weakDeriv t).1 + (w t).2 (v.weakDeriv t).1)) +
          s ^ 2 * (∫ t in (0 : ℝ)..1, (w t).2 (w.weakDeriv t).1) := by
    intro s
    have hae : (fun t ↦ (v.add (w.smul s) t).2 ((v.add (w.smul s)).weakDeriv t).1) =ᵐ[
        volume.restrict (uIoc (0 : ℝ) 1)]
        fun t ↦ (v t).2 (v.weakDeriv t).1 +
          s * ((v t).2 (w.weakDeriv t).1 + (w t).2 (v.weakDeriv t).1) +
          s ^ 2 * ((w t).2 (w.weakDeriv t).1) := by
      rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hae_Ioo : (fun t ↦ (v.add (w.smul s) t).2 ((v.add (w.smul s)).weakDeriv t).1) =ᵐ[
          volume.restrict (Set.Ioo 0 1)]
          fun t ↦ (v t).2 (v.weakDeriv t).1 +
            s * ((v t).2 (w.weakDeriv t).1 + (w t).2 (v.weakDeriv t).1) +
            s ^ 2 * ((w t).2 (w.weakDeriv t).1) := by
        filter_upwards [CotangentW12Path.weakDeriv_add_smul_ae_eq v w s] with t ht
        change (v.add (w.smul s) t).2 ((v.add (w.smul s)).weakDeriv t).1 = _
        rw [CotangentW12Path.add_apply, CotangentW12Path.smul_apply, ht,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          add_apply, smul_apply, map_add, map_add, map_smul, map_smul, smul_eq_mul]
        ring
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae_Ioo
    rw [intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mp hae),
      intervalIntegral.integral_add (hint_vv.add ((hint_vw.add hint_wv).const_mul s))
        (hint_ww.const_mul (s ^ 2)),
      intervalIntegral.integral_add hint_vv ((hint_vw.add hint_wv).const_mul s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hliouv_deriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, (v.add (w.smul s) t).2 ((v.add (w.smul s)).weakDeriv t).1)
      (∫ t in (0 : ℝ)..1, ((v t).2 (w.weakDeriv t).1 + (w t).2 (v.weakDeriv t).1)) 0 := by
    have hpoly : HasDerivAt
        (fun s : ℝ ↦ (∫ t in (0 : ℝ)..1, (v t).2 (v.weakDeriv t).1) +
          s * (∫ t in (0 : ℝ)..1, ((v t).2 (w.weakDeriv t).1 + (w t).2 (v.weakDeriv t).1)) +
          s ^ 2 * (∫ t in (0 : ℝ)..1, (w t).2 (w.weakDeriv t).1))
        (0 + 1 * (∫ t in (0 : ℝ)..1, ((v t).2 (w.weakDeriv t).1 + (w t).2 (v.weakDeriv t).1)) +
          ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) *
            (∫ t in (0 : ℝ)..1, (w t).2 (w.weakDeriv t).1)) 0 :=
      (((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _))
    simpa using hpoly.congr_of_eventuallyEq (Eventually.of_forall hliouv_eq)
  have hI₁_eq : (∫ t in (0 : ℝ)..1, ((v t).2 (w.weakDeriv t).1 + (w t).2 (v.weakDeriv t).1)) =
      ∫ t in (0 : ℝ)..1, TauCeti.strongDualCotangentSymplecticForm (v.weakDeriv t) (w t) := by
    rw [intervalIntegral.integral_add hint_vw hint_wv, w12Path_ibp_pairing v w hw₀ hw₁]
    have hsum_int :
        (∫ t in (0 : ℝ)..1, (-(v.weakDeriv t).2 (w t).1 + (w t).2 (v.weakDeriv t).1)) =
        (∫ t in (0 : ℝ)..1, -(v.weakDeriv t).2 (w t).1) +
        (∫ t in (0 : ℝ)..1, (w t).2 (v.weakDeriv t).1) :=
      intervalIntegral.integral_add hint_v'w.neg hint_wv
    rw [← intervalIntegral.integral_neg, ← hsum_int]
    congr 1
    ext t
    simp only [TauCeti.strongDualCotangentSymplecticForm_apply]
    ring
  have hH_cont : Continuous H := hH.continuous
  have hH_diff : Differentiable ℝ H := hH.differentiable one_ne_zero
  have harg_cont : Continuous (fun p : ℝ × ℝ ↦ v p.2 + p.1 • w p.2) :=
    (v.continuous.comp continuous_snd).add (continuous_fst.smul (w.continuous.comp continuous_snd))
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H (v p.2 + p.1 • w p.2) - c)
      (univ ×ˢ uIcc (0 : ℝ) 1) :=
    ((hH_cont.comp harg_cont).sub continuous_const).continuousOn
  have hF_diff : ∀ t ∈ uIcc (0 : ℝ) 1,
      DifferentiableOn ℝ (fun s : ℝ ↦ H (v t + s • w t) - c) univ := fun t _ ↦
    ((hH_diff.comp ((differentiable_const _).add (differentiable_id.smul_const (w t)))).sub
      (differentiable_const c)).differentiableOn
  have hF_fderiv : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s : ℝ ↦ H (v p.2 + s • w p.2) - c) p.1)
      (univ ×ˢ uIcc (0 : ℝ) 1) := by
    have hfd_eq :
        (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s : ℝ ↦ H (v p.2 + s • w p.2) - c) p.1) =
        fun p : ℝ × ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
          (fderiv ℝ H (v p.2 + p.1 • w p.2) (w p.2)) := by
      ext p
      have hline : HasDerivAt (fun s : ℝ ↦ v p.2 + s • w p.2) (w p.2) p.1 := by
        simpa using ((hasDerivAt_id p.1).smul_const (w p.2)).const_add (v p.2)
      have hcomp : HasDerivAt (fun s : ℝ ↦ H (v p.2 + s • w p.2) - c)
          (fderiv ℝ H (v p.2 + p.1 • w p.2) (w p.2)) p.1 :=
        ((hH_diff (v p.2 + p.1 • w p.2)).hasFDerivAt.comp_hasDerivAt p.1 hline).sub_const c
      rw [fderiv_eq_smul_deriv, hcomp.deriv]
      simp
    rw [hfd_eq]
    have hfdH : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ H (v p.2 + p.1 • w p.2)) :=
      (hH.continuous_fderiv one_ne_zero).comp harg_cont
    have heval : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ H (v p.2 + p.1 • w p.2) (w p.2)) :=
      hfdH.clm_apply (w.continuous.comp continuous_snd)
    exact ((StrongDual.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      heval).continuousOn
  have hpot_deriv : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, (H (v t + s • w t) - c))
      (∫ t in (0 : ℝ)..1,
        TauCeti.strongDualCotangentSymplecticForm (cotangentHamVecField H (v t)) (w t)) 0 := by
    have hmain : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, (H (v t + s • w t) - c))
        ((∫ t in (0 : ℝ)..1, fderiv ℝ (fun s : ℝ ↦ H (v t + s • w t) - c) 0) 1) 0 :=
      (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
        (f := fun s t ↦ H (v t + s • w t) - c) (μ := volume)
        (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ)) hF_cont hF_diff hF_fderiv).hasDerivAt
    have hint_fd : IntervalIntegrable
        (fun t ↦ fderiv ℝ (fun s : ℝ ↦ H (v t + s • w t) - c) 0) volume 0 1 := by
      have heq0 : (fun t ↦ fderiv ℝ (fun s : ℝ ↦ H (v t + s • w t) - c) 0) =
          fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ H (v t) (w t)) := by
        ext t
        have hline : HasDerivAt (fun s : ℝ ↦ v t + s • w t) (w t) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w t)).const_add (v t)
        have hcomp : HasDerivAt (fun s : ℝ ↦ H (v t + s • w t) - c)
            (fderiv ℝ H (v t + (0 : ℝ) • w t) (w t)) 0 :=
          ((hH_diff (v t + (0 : ℝ) • w t)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).sub_const c
        rw [fderiv_eq_smul_deriv (𝕜 := ℝ), hcomp.deriv]
        simp
      rw [heq0]
      exact ((StrongDual.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
        (((hH.continuous_fderiv one_ne_zero).comp v.continuous).clm_apply
          w.continuous)).intervalIntegrable 0 1
    have hval : ((∫ t in (0 : ℝ)..1, fderiv ℝ (fun s : ℝ ↦ H (v t + s • w t) - c) 0) 1) =
        ∫ t in (0 : ℝ)..1,
          TauCeti.strongDualCotangentSymplecticForm (cotangentHamVecField H (v t)) (w t) := by
      rw [ContinuousLinearMap.intervalIntegral_apply hint_fd 1]
      congr 1
      ext t
      have hline : HasDerivAt (fun s : ℝ ↦ v t + s • w t) (w t) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w t)).const_add (v t)
      have hcomp : HasDerivAt (fun s : ℝ ↦ H (v t + s • w t) - c)
          (fderiv ℝ H (v t + (0 : ℝ) • w t) (w t)) 0 :=
        ((hH_diff (v t + (0 : ℝ) • w t)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).sub_const c
      rw [fderiv_eq_smul_deriv (𝕜 := ℝ), hcomp.deriv]
      simp [cotangentHamVecField_def]
    rw [hval] at hmain
    exact hmain
  have hη_deriv : HasDerivAt (fun s : ℝ ↦ η + s * δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δ).const_add η
  have hprod_deriv := hη_deriv.mul hpot_deriv
  simp only [zero_smul, add_zero, zero_mul] at hprod_deriv
  have hfull := hliouv_deriv.sub hprod_deriv
  refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [cotangentRabinowitzAction_def]
  · rw [hI₁_eq]
    have hint_symp1 : IntervalIntegrable
        (fun t ↦ TauCeti.strongDualCotangentSymplecticForm (v.weakDeriv t) (w t)) volume 0 1 := by
      have heq : (fun t ↦ TauCeti.strongDualCotangentSymplecticForm (v.weakDeriv t) (w t)) =
          fun t ↦ (w t).2 (v.weakDeriv t).1 - (v.weakDeriv t).2 (w t).1 := by
        ext t
        simp [TauCeti.strongDualCotangentSymplecticForm_apply]
      rw [heq]
      exact hint_wv.sub hint_v'w
    have hint_symp2 : IntervalIntegrable
        (fun t ↦ TauCeti.strongDualCotangentSymplecticForm (cotangentHamVecField H (v t)) (w t))
        volume 0 1 := by
      have hXcont : Continuous (cotangentHamVecField H) := continuous_cotangentHamVecField hH
      have hcont : Continuous
          (fun t ↦
            TauCeti.strongDualCotangentSymplecticForm (cotangentHamVecField H (v t)) (w t)) := by
        have heq :
            (fun t ↦
              TauCeti.strongDualCotangentSymplecticForm (cotangentHamVecField H (v t)) (w t)) =
            fun t ↦ (w t).2 (cotangentHamVecField H (v t)).1 -
              (cotangentHamVecField H (v t)).2 (w t).1 := by
          ext t
          simp [TauCeti.strongDualCotangentSymplecticForm_apply]
        rw [heq]
        exact ((w.continuous.snd.clm_apply
            (continuous_fst.comp (hXcont.comp v.continuous)))).sub
          ((continuous_snd.comp (hXcont.comp v.continuous)).clm_apply w.continuous.fst)
      exact hcont.intervalIntegrable 0 1
    rw [sub_add_eq_sub_sub_swap, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_symp1 (hint_symp2.const_mul η)]
    congr 1
    congr 1
    ext t
    simp [TauCeti.strongDualCotangentSymplecticForm_apply]

private lemma isCriticalPoint_hasWeakLineDerivOn {H : V × StrongDual ℝ V → ℝ}
    (hH1 : ContDiff ℝ 1 H) {c : ℝ} {q₀ q₁ : V} {v : CotangentW12Path V} {η : ℝ}
    (hv_mem : v ∈ CotangentPathSpace V q₀ q₁)
    (hx : IsCotangentRabinowitzCrit H c q₀ q₁ (⟨v, hv_mem⟩, η)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ v
      (fun t ↦ η • cotangentHamVecField H (v t)) 1 := by
  have hae_ω : ∀ u : V × StrongDual ℝ V, ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 →
      TauCeti.strongDualCotangentSymplecticForm
        (v.weakDeriv t - η • cotangentHamVecField H (v t)) u = 0 := by
    intro u
    have hloc : LocallyIntegrableOn
        (fun t ↦ TauCeti.strongDualCotangentSymplecticForm
          (v.weakDeriv t - η • cotangentHamVecField H (v t)) u) (Set.Ioo 0 1) volume := by
      have h1 : IntervalIntegrable
          (v.weakDeriv - fun t ↦ η • cotangentHamVecField H (v t)) volume 0 1 := by
        have hXcont := continuous_cotangentHamVecField hH1
        exact v.intervalIntegrable_weakDeriv.sub
          ((hXcont.comp v.continuous).const_smul η |>.intervalIntegrable 0 1)
      let hlin : V × StrongDual ℝ V →L[ℝ] ℝ :=
        TauCeti.strongDualCotangentSymplecticForm.toBilinForm.toContinuousBilinearMap.flip u
      have h1' : IntegrableOn
          (fun t ↦ hlin (v.weakDeriv t - η • cotangentHamVecField H (v t))) (Set.Ioo 0 1) :=
        hlin.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioo_of_le
          (zero_le_one : (0 : ℝ) ≤ 1)).mp h1)
      exact (h1'.congr_fun (fun t _ ↦ rfl) measurableSet_Ioo).locallyIntegrableOn
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg _ hgs ↦ ?_
    let w := CotangentW12Path.ofSmooth (fun t ↦ g t • u)
      ((hg.of_le (by simp)).smul contDiff_const)
    have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hgs h).1.false
    have hg1 : g 1 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hgs h).2.false
    have hw₀ : (w 0).1 = 0 := by
      rw [CotangentW12Path.ofSmooth_apply _ _ (left_mem_Icc.mpr zero_le_one), hg0, zero_smul,
        Prod.fst_zero]
    have hw₁ : (w 1).1 = 0 := by
      rw [CotangentW12Path.ofSmooth_apply _ _ (right_mem_Icc.mpr zero_le_one), hg1, zero_smul,
        Prod.fst_zero]
    have hd := (hx w 0 hw₀ hw₁).unique
      (hasDerivAt_rabinowitzAction_variation hH1 (⟨v, hv_mem⟩, η) w 0 hw₀ hw₁)
    rw [zero_mul, sub_zero] at hd
    have hsupp_sub : Function.support (fun t ↦ g t •
        TauCeti.strongDualCotangentSymplecticForm
          (v.weakDeriv t - η • cotangentHamVecField H (v t)) u) ⊆ Set.Ioc 0 1 := by
      intro t ht
      exact Ioo_subset_Ioc_self (hgs (subset_tsupport g (left_ne_zero_of_mul ht)))
    rw [← Set.indicator_eq_self.mpr hsupp_sub,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hae_eq : (fun t ↦ g t •
        TauCeti.strongDualCotangentSymplecticForm
          (v.weakDeriv t - η • cotangentHamVecField H (v t)) u) =ᵐ[
          volume.restrict (uIoc (0 : ℝ) 1)]
        fun t ↦ TauCeti.strongDualCotangentSymplecticForm
          (v.weakDeriv t - η • cotangentHamVecField H (v t)) (w t) := by
      rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rcases lt_or_ge t 0 with ht0 | ht0
      · have hgt : g t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ ht0.not_ge (hgs h).1.le
        have hw0' : w t = 0 := by
          rw [CotangentW12Path.apply_def]
          dsimp only [w, CotangentW12Path.ofSmooth, ContinuousMap.coe_mk]
          rw [Set.projIcc_of_le_left zero_le_one ht0.le, hg0, zero_smul]
        simp [hgt, hw0']
      · rcases le_or_gt t 1 with ht1 | ht1
        · have hwt : w t = g t • u := CotangentW12Path.ofSmooth_apply _ _ ⟨ht0, ht1⟩
          change g t • TauCeti.strongDualCotangentSymplecticForm
            (v.weakDeriv t - η • cotangentHamVecField H (v t)) u =
            TauCeti.strongDualCotangentSymplecticForm
              (v.weakDeriv t - η • cotangentHamVecField H (v t)) (w t)
          rw [hwt]
          simp only [TauCeti.strongDualCotangentSymplecticForm_apply, map_smul, smul_eq_mul]
        · have hgt : g t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ ht1.not_ge (hgs h).2.le
          have hw1' : w t = 0 := by
            rw [CotangentW12Path.apply_def]
            dsimp only [w, CotangentW12Path.ofSmooth, ContinuousMap.coe_mk]
            rw [Set.projIcc_of_right_le zero_le_one ht1.le, hg1, zero_smul]
          simp [hgt, hw1']
    rw [intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mp hae_eq)]
    exact hd.symm
  let b := Module.finBasis ℝ V
  have hae_q : ∀ᵐ t, ∀ i : Fin (Module.finrank ℝ V),
      t ∈ Set.Ioo (0 : ℝ) 1 →
        TauCeti.strongDualCotangentSymplecticForm
          (v.weakDeriv t - η • cotangentHamVecField H (v t)) (b i, 0) = 0 :=
    ae_all_iff.mpr fun i ↦ hae_ω (b i, 0)
  have hae_p : ∀ᵐ t, ∀ i : Fin (Module.finrank ℝ V),
      t ∈ Set.Ioo (0 : ℝ) 1 →
        TauCeti.strongDualCotangentSymplecticForm
          (v.weakDeriv t - η • cotangentHamVecField H (v t))
          (0, (b.coord i).toContinuousLinearMap) = 0 :=
    ae_all_iff.mpr fun i ↦ hae_ω (0, (b.coord i).toContinuousLinearMap)
  have hae_all : ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 →
      v.weakDeriv t = η • cotangentHamVecField H (v t) := by
    filter_upwards [hae_q, hae_p] with t hq hp hmem
    rw [← sub_eq_zero]
    refine Prod.ext ?_ ?_
    · have hcoords : ∀ i, b.repr (v.weakDeriv t - η • cotangentHamVecField H (v t)).1 i = 0 :=
        fun i ↦ by
          have hi := hp i hmem
          simp only [TauCeti.strongDualCotangentSymplecticForm_apply, map_zero, sub_zero] at hi
          change (b.coord i) (v.weakDeriv t - η • cotangentHamVecField H (v t)).1 = 0 at hi
          rwa [Module.Basis.coord_apply] at hi
      rw [← b.sum_repr (v.weakDeriv t - η • cotangentHamVecField H (v t)).1]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoords i, zero_smul]
    · refine ContinuousLinearMap.ext fun q ↦ ?_
      rw [← b.sum_repr q, map_sum, Prod.snd_zero, zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := hq i hmem
      simp only [TauCeti.strongDualCotangentSymplecticForm_apply, zero_apply,
        zero_sub, neg_eq_zero] at hi
      rw [map_smul, hi, smul_zero]
  exact v.hasWeakLineDerivOn_weakDeriv.congr_ae_deriv
    ((ae_restrict_iff' measurableSet_Ioo).2 hae_all)

private lemma hasDerivWithinAt_of_continuous_weakLineDeriv {H : V × StrongDual ℝ V → ℝ}
    (hH : ContDiff ℝ 1 H) {v : CotangentW12Path V} {η : ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ v
      (fun t ↦ η • cotangentHamVecField H (v t)) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt v (η • cotangentHamVecField H (v t)) (Set.Icc 0 1) t := by
  have hXcont : Continuous (fun s ↦ η • cotangentHamVecField H (v s)) :=
    ((continuous_cotangentHamVecField hH).comp v.continuous).const_smul η
  have hftc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      v s = v 0 + ∫ r in (0 : ℝ)..s, η • cotangentHamVecField H (v r) := by
    intro s hs
    rw [hweak.integral_eq_sub
      (hXcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) v.continuousOn EventuallyEq.rfl
      (left_mem_Icc.mpr zero_le_one) hs, add_sub_cancel]
  have hint_t : IntervalIntegrable (fun r ↦ η • cotangentHamVecField H (v r)) volume 0 t :=
    hXcont.intervalIntegrable 0 t
  have hright := (intervalIntegral.integral_hasDerivAt_right hint_t
    hXcont.aestronglyMeasurable.stronglyMeasurableAtFilter hXcont.continuousAt).hasDerivWithinAt
    (s := Set.Icc 0 1)
  refine (hright.const_add (v 0)).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hftc s hs

/-- Classical differentiability of a cotangent Reeb chord `v` on `[0, 1]` when `H` is `C¹`. -/
theorem hasDerivWithinAt_of_isCotangentReebChord {H : V × StrongDual ℝ V → ℝ}
    (hH : ContDiff ℝ 1 H) {c : ℝ} {q₀ q₁ : V} {v : CotangentW12Path V} {η : ℝ}
    (hv : IsCotangentReebChord H c q₀ q₁ v η) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt v (η • cotangentHamVecField H (v t)) (Set.Icc 0 1) t :=
  hasDerivWithinAt_of_continuous_weakLineDeriv hH hv.hasWeakLineDerivOn ht

/-- Every critical point of `cotangentRabinowitzAction` for a `C¹` Hamiltonian is a Reeb chord. -/
theorem isCotangentReebChord_of_isCotangentRabinowitzCrit {H : V × StrongDual ℝ V → ℝ}
    (hH : ContDiff ℝ 1 H) {c : ℝ} {q₀ q₁ : V} {x : CotangentPathSpace V q₀ q₁ × ℝ}
    (hx : IsCotangentRabinowitzCrit H c q₀ q₁ x) :
    IsCotangentReebChord H c q₀ q₁ x.1.val x.2 := by
  rcases x with ⟨⟨v, hv_mem⟩, η⟩
  obtain ⟨hv₀, hv₁⟩ := (mem_cotangentPathSpace_iff q₀ q₁ v).mp hv_mem
  let z : CotangentW12Path V := CotangentW12Path.const 0
  have hzero0 : (z 0).1 = 0 := by
    rw [show z 0 = CotangentW12Path.const (0 : V × StrongDual ℝ V) 0 from rfl,
      CotangentW12Path.const_apply]
    rfl
  have hzero1 : (z 1).1 = 0 := by
    rw [show z 1 = CotangentW12Path.const (0 : V × StrongDual ℝ V) 1 from rfl,
      CotangentW12Path.const_apply]
    rfl
  have hint_Hc : (∫ t in (0 : ℝ)..1, (H (v t) - c)) = 0 := by
    have hd := (hx z 1 hzero0 hzero1).unique
      (hasDerivAt_rabinowitzAction_variation hH
        (⟨v, (mem_cotangentPathSpace_iff q₀ q₁ v).mpr ⟨hv₀, hv₁⟩⟩, η) z 1 hzero0 hzero1)
    have hzero_val : (∫ t in (0 : ℝ)..1,
        TauCeti.strongDualCotangentSymplecticForm
          (v.weakDeriv t - η • cotangentHamVecField H (v t)) (z t)) = 0 := by
      simp [z]
    rw [hzero_val, zero_sub, one_mul, eq_comm, neg_eq_zero] at hd
    exact hd
  have hweak := isCriticalPoint_hasWeakLineDerivOn hH hv_mem hx
  have hv_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt v (η • cotangentHamVecField H (v t)) (Set.Icc 0 1) t :=
    fun t ht ↦ hasDerivWithinAt_of_continuous_weakLineDeriv hH hweak ht
  have hH_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (v t) = H (v 0) := by
    intro t ht
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (H ∘ v) 0 (Set.Icc 0 1) s := by
      intro s hs
      have hcomp := (hH.differentiable one_ne_zero (v s)).hasFDerivAt.comp_hasDerivWithinAt
        s (hv_deriv s hs)
      simpa [cotangentHamVecField_def] using hcomp
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := H ∘ v) (f' := fun _ ↦ 0) (C := 0) hd (fun _ _ ↦ by simp)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ht
    simpa [sub_eq_zero] using hmv
  have hHv0 : H (v 0) = c := by
    have heq : (∫ t in (0 : ℝ)..1, (H (v t) - c)) = H (v 0) - c := by
      have hcongr : Set.EqOn (fun t ↦ H (v t) - c) (fun _ ↦ H (v 0) - c) (uIcc 0 1) := by
        intro t ht
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        dsimp only
        rw [hH_const t ht]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp
    linarith
  exact (isCotangentReebChord_iff _ _ _ _ _ _).mpr
    ⟨hv₀, hv₁, fun t ht ↦ (hH_const t ht).trans hHv0, hweak⟩

/-- Every Hamiltonian Reeb chord of a `C¹` Hamiltonian is a critical point of
`cotangentRabinowitzAction`. -/
theorem isCotangentRabinowitzCrit_of_isCotangentReebChord {H : V × StrongDual ℝ V → ℝ}
    (hH : ContDiff ℝ 1 H) {c : ℝ} {q₀ q₁ : V} {v : CotangentW12Path V} {η : ℝ}
    (hv : IsCotangentReebChord H c q₀ q₁ v η) :
    IsCotangentRabinowitzCrit H c q₀ q₁ (⟨v, hv.mem_cotangentPathSpace⟩, η) := by
  intro w δ hw₀ hw₁
  have hae : v.weakDeriv =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun t ↦ η • cotangentHamVecField H (v t) :=
    v.hasWeakLineDerivOn_weakDeriv.ae_eq hv.hasWeakLineDerivOn
  have hae_uIoc :
      (fun t ↦ TauCeti.strongDualCotangentSymplecticForm
        (v.weakDeriv t - η • cotangentHamVecField H (v t)) (w t)) =ᵐ[
        volume.restrict (uIoc 0 1)] 0 := by
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hae] with t ht
    simp [ht]
  have h1 : (∫ t in (0 : ℝ)..1,
      TauCeti.strongDualCotangentSymplecticForm
        (v.weakDeriv t - η • cotangentHamVecField H (v t)) (w t)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mp hae_uIoc)]
    simp
  have h2 : (∫ t in (0 : ℝ)..1, (H (v t) - c)) = 0 := by
    have hcongr : Set.EqOn (fun t ↦ H (v t) - c) (fun _ ↦ 0) (uIcc 0 1) := by
      intro t ht
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      dsimp only
      rw [hv.level_eq ht, sub_self]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  have hd := @hasDerivAt_rabinowitzAction_variation V _ _ _ H hH c q₀ q₁
    (⟨v, hv.mem_cotangentPathSpace⟩, η) w δ hw₀ hw₁
  rw [h1, h2, mul_zero, sub_zero] at hd
  exact hd

/-- Variational equivalence: critical points of `cotangentRabinowitzAction` for a `C¹`
Hamiltonian coincide with Hamiltonian Reeb chords. -/
theorem isCotangentRabinowitzCrit_iff_isCotangentReebChord {H : V × StrongDual ℝ V → ℝ}
    (hH : ContDiff ℝ 1 H) {c : ℝ} {q₀ q₁ : V} {x : CotangentPathSpace V q₀ q₁ × ℝ} :
    IsCotangentRabinowitzCrit H c q₀ q₁ x ↔ IsCotangentReebChord H c q₀ q₁ x.1.val x.2 :=
  ⟨isCotangentReebChord_of_isCotangentRabinowitzCrit hH,
    fun hv ↦ isCotangentRabinowitzCrit_of_isCotangentReebChord hH hv⟩

/-- Action formula along any cotangent Reeb chord:
`𝒜^{H - c}(v, η) = η ∫₀¹ dH_{v(t)}(p ∂_p) dt`. -/
theorem cotangentRabinowitzAction_eq_of_isCotangentReebChord {H : V × StrongDual ℝ V → ℝ}
    {c : ℝ} {q₀ q₁ : V} {x : CotangentPathSpace V q₀ q₁ × ℝ}
    (hx : IsCotangentReebChord H c q₀ q₁ x.1.val x.2) :
    cotangentRabinowitzAction H c q₀ q₁ x =
      x.2 * ∫ t in (0 : ℝ)..1,
        fderiv ℝ H (x.1.val t) (TauCeti.cotangentLiouvilleField (x.1.val t)) := by
  rw [cotangentRabinowitzAction_def]
  have h2 : (∫ t in (0 : ℝ)..1, (H (x.1.val t) - c)) = 0 := by
    have hcongr : Set.EqOn (fun t ↦ H (x.1.val t) - c) (fun _ ↦ 0) (uIcc 0 1) := by
      intro t ht
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      dsimp only
      rw [hx.level_eq ht, sub_self]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  have hae : (fun t ↦ (x.1.val t).2 (x.1.val.weakDeriv t).1) =ᵐ[volume.restrict (uIoc 0 1)]
      fun t ↦ x.2 * fderiv ℝ H (x.1.val t) (TauCeti.cotangentLiouvilleField (x.1.val t)) := by
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hweak := x.1.val.hasWeakLineDerivOn_weakDeriv.ae_eq hx.hasWeakLineDerivOn
    filter_upwards [hweak] with t ht
    rw [ht, Prod.smul_fst, map_smul, smul_eq_mul, dual_apply_cotangentHamVecField_fst]
  rw [h2, mul_zero, sub_zero,
    intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mp hae),
    intervalIntegral.integral_const_mul]

end CotangentHamiltonian

/-! ### 3. The Planar Magnetic Coriolis Hamiltonian and Perturbation Class `ℋ` -/

section PlanarCoriolis

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "T*E₂" => E₂ × StrongDual ℝ E₂

/-- The Riesz representative in `ℝ²` of a covector `p : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))`. -/
def planarMomVec (p : StrongDual ℝ E₂) : E₂ :=
  (InnerProductSpace.toDual ℝ E₂).symm p

/-- Definitional expansion of `planarMomVec`. -/
theorem planarMomVec_def (p : StrongDual ℝ E₂) :
    planarMomVec p = (InnerProductSpace.toDual ℝ E₂).symm p := by
  rw [planarMomVec]

/-- Inner product pairing with `planarMomVec`. -/
@[simp]
theorem planarMomVec_apply (p : StrongDual ℝ E₂) (v : E₂) :
    ⟪planarMomVec p, v⟫_ℝ = p v :=
  InnerProductSpace.toDual_symm_apply

/-- Round-trip of `toDual` and `planarMomVec`. -/
@[simp]
theorem toDual_planarMomVec (p : StrongDual ℝ E₂) :
    InnerProductSpace.toDual ℝ E₂ (planarMomVec p) = p :=
  (InnerProductSpace.toDual ℝ E₂).apply_symm_apply p

/-- Round-trip of `planarMomVec` and `toDual`. -/
@[simp]
theorem planarMomVec_toDual (q : E₂) :
    planarMomVec (InnerProductSpace.toDual ℝ E₂ q) = q :=
  (InnerProductSpace.toDual ℝ E₂).symm_apply_apply q

/-- Smoothness of `planarMomVec`. -/
theorem contDiff_planarMomVec {n : WithTop ℕ∞} : ContDiff ℝ n planarMomVec :=
  (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.contDiff

/-- Norm preservation of `planarMomVec`. -/
theorem norm_planarMomVec (p : StrongDual ℝ E₂) : ‖planarMomVec p‖ = ‖p‖ :=
  LinearIsometryEquiv.norm_map _ p

/-- The infinitesimal counter-clockwise rotation vector field `(-q₂, q₁)` on `ℝ²`. -/
def planarRotVec (q : E₂) : E₂ :=
  (-q 1) • EuclideanSpace.single (0 : Fin 2) 1 + q 0 • EuclideanSpace.single (1 : Fin 2) 1

/-- First coordinate of `planarRotVec`. -/
@[simp]
theorem planarRotVec_apply_zero (q : E₂) : planarRotVec q 0 = -q 1 := by
  simp [planarRotVec]

/-- Second coordinate of `planarRotVec`. -/
@[simp]
theorem planarRotVec_apply_one (q : E₂) : planarRotVec q 1 = q 0 := by
  simp [planarRotVec]

/-- Orthogonality `⟪q, planarRotVec q⟫ = 0`. -/
theorem inner_self_planarRotVec (q : E₂) : ⟪q, planarRotVec q⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    planarRotVec_apply_zero, planarRotVec_apply_one, star_trivial]
  ring

/-- Norm preservation `‖planarRotVec q‖ = ‖q‖`. -/
theorem norm_planarRotVec (q : E₂) : ‖planarRotVec q‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, planarRotVec_apply_zero, planarRotVec_apply_one]
  ring

/-- Angular momentum `p_θ(q, p) = p₁ q₂ - p₂ q₁` on `T*ℝ²`. -/
def planarAngMom (x : T*E₂) : ℝ :=
  planarMomVec x.2 0 * x.1 1 - planarMomVec x.2 1 * x.1 0

/-- Definitional expansion of `planarAngMom`. -/
theorem planarAngMom_def (x : T*E₂) :
    planarAngMom x = planarMomVec x.2 0 * x.1 1 - planarMomVec x.2 1 * x.1 0 := by
  rw [planarAngMom]

/-- Smoothness of `planarAngMom`. -/
theorem contDiff_planarAngMom {n : WithTop ℕ∞} : ContDiff ℝ n planarAngMom := by
  have heq : planarAngMom =
      fun x : T*E₂ ↦ planarMomVec x.2 0 * x.1 1 - planarMomVec x.2 1 * x.1 0 :=
    funext planarAngMom_def
  let projQ : Fin 2 → T*E₂ →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj (ι := Fin 2) i).comp (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂))
  let projP : Fin 2 → T*E₂ →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj (ι := Fin 2) i).comp
      ((InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ E₂ (StrongDual ℝ E₂)))
  rw [heq]
  exact (((projP 0).contDiff (n := n)).mul ((projQ 1).contDiff (n := n))).sub
    (((projP 1).contDiff (n := n)).mul ((projQ 0).contDiff (n := n)))

/-- Radial momentum `p_r(q, p) = p(q) / ‖q‖` on `T*ℝ²` (totalized to `0` at `q = 0`). -/
def planarRadialMom (x : T*E₂) : ℝ :=
  x.2 x.1 / ‖x.1‖

/-- Definitional expansion of `planarRadialMom`. -/
theorem planarRadialMom_def (x : T*E₂) : planarRadialMom x = x.2 x.1 / ‖x.1‖ := by
  rw [planarRadialMom]

/-- Coordinate expansion of `planarRadialMom`. -/
theorem planarRadialMom_eq_coords (x : T*E₂) :
    planarRadialMom x = (planarMomVec x.2 0 * x.1 0 + planarMomVec x.2 1 * x.1 1) / ‖x.1‖ := by
  rw [planarRadialMom_def, ← planarMomVec_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [mul_comm]

/-- Smoothness of `planarRadialMom` away from `q = 0`. -/
theorem contDiffAt_planarRadialMom {x : T*E₂} (hx : x.1 ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n planarRadialMom x := by
  have heval : ContDiff ℝ n (fun y : T*E₂ ↦ y.2 y.1) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ)).contDiff (n := n)).comp
      ((contDiff_snd (E := E₂) (F := StrongDual ℝ E₂)).prodMk
        (contDiff_fst (E := E₂) (F := StrongDual ℝ E₂)))
  have hnorm : ContDiffAt ℝ n (fun y : T*E₂ ↦ ‖y.1‖) x :=
    (contDiff_fst (E := E₂) (F := StrongDual ℝ E₂)).contDiffAt.norm ℝ hx
  exact heval.contDiffAt.div hnorm (norm_ne_zero_iff.mpr hx)

/-- The free planar magnetic Coriolis Hamiltonian `H₀(q, p) = ‖p‖² / 2 + p₁ q₂ - p₂ q₁` on
`T*ℝ²`. -/
def planarCoriolisHam (x : T*E₂) : ℝ :=
  1 / 2 * ‖x.2‖ ^ 2 + planarAngMom x

/-- Definitional expansion of `planarCoriolisHam`. -/
theorem planarCoriolisHam_def (x : T*E₂) :
    planarCoriolisHam x = 1 / 2 * ‖x.2‖ ^ 2 + planarAngMom x := by
  rw [planarCoriolisHam]

/-- Cartesian coordinate formula for `planarCoriolisHam`. -/
theorem planarCoriolisHam_eq_coords (x : T*E₂) :
    planarCoriolisHam x =
      1 / 2 * (planarMomVec x.2 0 ^ 2 + planarMomVec x.2 1 ^ 2) +
        planarMomVec x.2 0 * x.1 1 - planarMomVec x.2 1 * x.1 0 := by
  rw [planarCoriolisHam_def, planarAngMom_def, ← norm_planarMomVec,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Polar coordinate identity `H₀ = p_r² / 2 + p_θ² / (2 r²) + p_θ` for `q ≠ 0`. -/
theorem planarCoriolisHam_eq_polar {x : T*E₂} (hx : x.1 ≠ 0) :
    planarCoriolisHam x =
      planarRadialMom x ^ 2 / 2 + planarAngMom x ^ 2 / (2 * ‖x.1‖ ^ 2) + planarAngMom x := by
  rw [planarCoriolisHam_eq_coords, planarRadialMom_eq_coords, planarAngMom_def]
  have hnorm_sq : ‖x.1‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hr : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hr2 : ‖x.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hr, hr2]
  linear_combination (planarMomVec x.2 0 ^ 2 + planarMomVec x.2 1 ^ 2) * hnorm_sq

/-- Smoothness of `planarCoriolisHam` of arbitrary order. -/
theorem contDiff_planarCoriolisHam {n : WithTop ℕ∞} : ContDiff ℝ n planarCoriolisHam := by
  have heq : planarCoriolisHam = fun x : T*E₂ ↦ 1 / 2 * ‖x.2‖ ^ 2 + planarAngMom x := rfl
  have hnorm : ContDiff ℝ n (fun x : T*E₂ ↦ ‖x.2‖ ^ 2) := by
    have heq2 :
        (fun x : T*E₂ ↦ ‖x.2‖ ^ 2) = fun x : T*E₂ ↦ ⟪planarMomVec x.2, planarMomVec x.2⟫_ℝ := by
      ext x
      rw [← norm_planarMomVec, real_inner_self_eq_norm_sq]
    rw [heq2]
    have hcomp : ContDiff ℝ n (fun x : T*E₂ ↦ planarMomVec x.2) :=
      contDiff_planarMomVec.comp (contDiff_snd (E := E₂) (F := StrongDual ℝ E₂))
    exact ContDiff.inner (𝕜 := ℝ) hcomp hcomp
  rw [heq]
  exact (contDiff_const.mul hnorm).add contDiff_planarAngMom

private lemma inner_planarRotVec_left (u v : E₂) :
    ⟪planarRotVec u, v⟫_ℝ = -⟪u, planarRotVec v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    planarRotVec_apply_zero, planarRotVec_apply_one, star_trivial]
  ring

private lemma inner_planarRotVec_momVec_left (p : StrongDual ℝ E₂) (q : E₂) :
    ⟪planarRotVec (planarMomVec p), q⟫_ℝ = planarMomVec p 0 * q 1 - planarMomVec p 1 * q 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    planarRotVec_apply_zero, planarRotVec_apply_one, star_trivial]
  ring

/-- Fréchet derivative of `planarCoriolisHam`. -/
theorem hasFDerivAt_planarCoriolisHam (x : T*E₂) :
    HasFDerivAt planarCoriolisHam
      (((InnerProductSpace.toDual ℝ E₂ (planarRotVec (planarMomVec x.2))).comp
          (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂))) +
       ((ContinuousLinearMap.apply ℝ ℝ (planarMomVec x.2 - planarRotVec x.1)).comp
          (ContinuousLinearMap.snd ℝ E₂ (StrongDual ℝ E₂)))) x := by
  let projQ0 : T*E₂ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (ι := Fin 2) 0).comp (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂))
  let projQ1 : T*E₂ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (ι := Fin 2) 1).comp (ContinuousLinearMap.fst ℝ E₂ (StrongDual ℝ E₂))
  let hm : T*E₂ →L[ℝ] E₂ :=
    (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ E₂ (StrongDual ℝ E₂))
  let projP0 : T*E₂ →L[ℝ] ℝ := (EuclideanSpace.proj (ι := Fin 2) 0).comp hm
  let projP1 : T*E₂ →L[ℝ] ℝ := (EuclideanSpace.proj (ι := Fin 2) 1).comp hm
  have hkin : HasFDerivAt (fun y : T*E₂ ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2)
      ((InnerProductSpace.toDual ℝ E₂ (planarMomVec x.2)).comp hm) x := by
    have heq : (fun y : T*E₂ ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2) =
        fun y : T*E₂ ↦ (1 / 2 : ℝ) * ⟪hm y, hm y⟫_ℝ := by
      ext y
      dsimp only [hm, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_snd']
      rw [← norm_planarMomVec, real_inner_self_eq_norm_sq]
      rfl
    rw [heq]
    have hinner :=
      ((hm.hasFDerivAt (x := x)).inner ℝ (hm.hasFDerivAt (x := x))).const_mul (1 / 2 : ℝ)
    refine hinner.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun δ ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    have hmx : hm x = planarMomVec x.2 := rfl
    rw [hmx, real_inner_comm (hm δ) (planarMomVec x.2)]
    ring
  have hang : HasFDerivAt planarAngMom
      ((planarMomVec x.2 0 • projQ1 + x.1 1 • projP0) -
       (planarMomVec x.2 1 • projQ0 + x.1 0 • projP1)) x :=
    ((projP0.hasFDerivAt (x := x)).mul (projQ1.hasFDerivAt (x := x))).sub
      ((projP1.hasFDerivAt (x := x)).mul (projQ0.hasFDerivAt (x := x)))
  have hsum : HasFDerivAt (fun y : T*E₂ ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2 + planarAngMom y)
      (((InnerProductSpace.toDual ℝ E₂ (planarMomVec x.2)).comp hm) +
       ((planarMomVec x.2 0 • projQ1 + x.1 1 • projP0) -
        (planarMomVec x.2 1 • projQ0 + x.1 0 • projP1))) x :=
    hkin.add hang
  have hH0_eq : planarCoriolisHam =
      fun y : T*E₂ ↦ (1 / 2 : ℝ) * ‖y.2‖ ^ 2 + planarAngMom y :=
    funext planarCoriolisHam_def
  rw [hH0_eq]
  refine hsum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [inner_planarRotVec_momVec_left, ← planarMomVec_apply]
  have hhm : hm δ = planarMomVec δ.2 := by rw [planarMomVec_def]; rfl
  have hq0 : projQ0 δ = δ.1 0 := rfl
  have hq1 : projQ1 δ = δ.1 1 := rfl
  have hp0 : projP0 δ = planarMomVec δ.2 0 := by rw [planarMomVec_def]; rfl
  have hp1 : projP1 δ = planarMomVec δ.2 1 := by rw [planarMomVec_def]; rfl
  rw [hhm, hq0, hq1, hp0, hp1, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, WithLp.ofLp_sub, Pi.sub_apply,
    planarRotVec_apply_zero, planarRotVec_apply_one]
  ring

/-- Explicit Hamiltonian vector field `X_{H₀}` of `planarCoriolisHam`. -/
theorem cotangentHamVecField_planarCoriolisHam (x : T*E₂) :
    cotangentHamVecField planarCoriolisHam x =
      (planarMomVec x.2 - planarRotVec x.1,
        -InnerProductSpace.toDual ℝ E₂ (planarRotVec (planarMomVec x.2))) := by
  apply cotangentHamVecField_eq_of_hasFDerivAt
  simpa only [neg_neg] using hasFDerivAt_planarCoriolisHam x

/-- Evaluation of `d(planarCoriolisHam)` along the cotangent Liouville field `p ∂_p`. -/
theorem fderiv_planarCoriolisHam_cotangentLiouvilleField (x : T*E₂) :
    fderiv ℝ planarCoriolisHam x (TauCeti.cotangentLiouvilleField x) =
      1 / 2 * ‖x.2‖ ^ 2 + planarCoriolisHam x := by
  rw [(hasFDerivAt_planarCoriolisHam x).fderiv, TauCeti.cotangentLiouvilleField_apply]
  simp only [add_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', map_zero, zero_add, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply, map_sub]
  have hskew : ⟪planarMomVec x.2, planarRotVec x.1⟫_ℝ = -planarAngMom x := by
    have h1 := inner_planarRotVec_left (planarMomVec x.2) x.1
    rw [inner_planarRotVec_momVec_left] at h1
    rw [planarAngMom_def]
    linarith
  rw [← planarMomVec_apply, ← planarMomVec_apply, real_inner_self_eq_norm_sq, norm_planarMomVec,
    hskew, planarCoriolisHam_def]
  ring

/-- The class `ℋ` of smooth perturbations `h ∈ C^∞(T*ℝ²)` with compactly supported differential
satisfying `h > 0` and `h - dh(p ∂_p) > 0`. -/
def planarMagneticPerturbations : Set (T*E₂ → ℝ) :=
  {h | ContDiff ℝ ∞ h ∧ HasCompactSupport (fderiv ℝ h) ∧
    (∀ x : T*E₂, 0 < h x) ∧
    (∀ x : T*E₂, 0 < h x - fderiv ℝ h x (TauCeti.cotangentLiouvilleField x))}

/-- Definitional expansion of `planarMagneticPerturbations`. -/
theorem planarMagneticPerturbations_def :
    planarMagneticPerturbations =
      {h : T*E₂ → ℝ | ContDiff ℝ ∞ h ∧ HasCompactSupport (fderiv ℝ h) ∧
        (∀ x : T*E₂, 0 < h x) ∧
        (∀ x : T*E₂, 0 < h x - fderiv ℝ h x (TauCeti.cotangentLiouvilleField x))} := by
  rw [planarMagneticPerturbations]

/-- Membership characterization for `planarMagneticPerturbations`. -/
@[simp]
theorem mem_planarMagneticPerturbations_iff (h : T*E₂ → ℝ) :
    h ∈ planarMagneticPerturbations ↔
      ContDiff ℝ ∞ h ∧ HasCompactSupport (fderiv ℝ h) ∧
        (∀ x : T*E₂, 0 < h x) ∧
        (∀ x : T*E₂, 0 < h x - fderiv ℝ h x (TauCeti.cotangentLiouvilleField x)) := by
  rw [planarMagneticPerturbations_def, Set.mem_ofPred_eq]

/-- Exact action formula along any Reeb chord `(v, η)` of `H₀ - h = 0` (`h ∈ C^∞`):
`𝒜^{H₀ - h}(v, η) = η ∫₀¹ (‖p(t)‖² / 2 + h(v(t)) - dh_{v(t)}(p ∂_p)) dt`. -/
theorem cotangentRabinowitzAction_planarCoriolis_sub_eq {h : T*E₂ → ℝ} (hh : ContDiff ℝ 1 h)
    {q₀ q₁ : E₂} {x : CotangentPathSpace E₂ q₀ q₁ × ℝ}
    (hx : IsCotangentReebChord (fun y ↦ planarCoriolisHam y - h y) 0 q₀ q₁ x.1.val x.2) :
    cotangentRabinowitzAction (fun y ↦ planarCoriolisHam y - h y) 0 q₀ q₁ x =
      x.2 * ∫ t in (0 : ℝ)..1,
        (1 / 2 * ‖(x.1.val t).2‖ ^ 2 + h (x.1.val t) -
          fderiv ℝ h (x.1.val t) (TauCeti.cotangentLiouvilleField (x.1.val t))) := by
  rw [cotangentRabinowitzAction_eq_of_isCotangentReebChord hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  dsimp only
  have hdiff0 : DifferentiableAt ℝ planarCoriolisHam (x.1.val t) :=
    (contDiff_planarCoriolisHam (n := 1)).differentiable one_ne_zero _
  have hdiffh : DifferentiableAt ℝ h (x.1.val t) := hh.differentiable one_ne_zero _
  have hsub_fd : fderiv ℝ (fun y ↦ planarCoriolisHam y - h y) (x.1.val t) =
      fderiv ℝ planarCoriolisHam (x.1.val t) - fderiv ℝ h (x.1.val t) :=
    fderiv_fun_sub hdiff0 hdiffh
  have hlev : planarCoriolisHam (x.1.val t) = h (x.1.val t) := by
    have := hx.level_eq ht
    linarith
  rw [hsub_fd, sub_apply, fderiv_planarCoriolisHam_cotangentLiouvilleField, hlev]

end PlanarCoriolis

end RabinowitzFloer

end
