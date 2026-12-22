/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Universal
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
public import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
import TauCeti.Analysis.CStarAlgebra.State.Spectrum
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky

/-!
# Enveloping von Neumann Algebra, Non-Unital Kaplansky Density, and Normal Dual Extension

This module constructs the universal representation `CStarAlgebra.envelopingRep` and the
enveloping von Neumann algebra `CStarAlgebra.envelopingVonNeumann A` of a (possibly non-unital)
complex $C^*$-algebra `A`, embeds the multiplier algebra `𝓜(ℂ, A)` isometrically into
`envelopingVonNeumann A`, proves non-unital Kaplansky density and ultraweak density of
`envelopingRep A` in `envelopingVonNeumann A`, establishes vector-state realization and the
Grothendieck–Takeda Jordan decomposition of bounded linear functionals, and constructs the unique
ultraweakly continuous extension `CStarAlgebra.envelopingDualExt f` on `envelopingVonNeumann A`.

The Sherman–Takeda bidual isomorphism, Arens regularity, and enveloping bitranspose are built on top
of this module in `PaperLib.Analysis.CStarAlgebra.BidualMultiplier`.

## Main declarations

* `CStarAlgebra.EnvelopingHilbert`, `CStarAlgebra.envelopingRep`,
  `CStarAlgebra.isometry_envelopingRep`, `CStarAlgebra.injective_envelopingRep`,
  `CStarAlgebra.norm_envelopingRep`, `CStarAlgebra.isNondegenerate_envelopingRep`,
  `CStarAlgebra.envelopingVonNeumann`, `CStarAlgebra.toEnveloping`,
  `CStarAlgebra.envelopingMultiplierRep`, `CStarAlgebra.envelopingMultiplier_mem_range_iff`,
  `CStarAlgebra.envelopingMultiplier_range_eq_toEnveloping`.
* `CStarAlgebra.tendsto_toPointwiseConvergenceCLM_envelopingRep_of_isIncreasingApproximateUnit`,
  `CStarAlgebra.tendsto_ultraweakOfCLM_envelopingRep_of_isIncreasingApproximateUnit`,
  `CStarAlgebra.closure_image_toPointwiseConvergenceCLM_envelopingRep_closedBall`,
  `CStarAlgebra.closure_image_ultraweakOfCLM_envelopingRep_closedBall`,
  `CStarAlgebra.closure_image_ultraweakOfCLM_envelopingRep`.
* `CStarAlgebra.exists_vector_eq_positiveLinearMap`,
  `CStarAlgebra.exists_positiveLinearMap_sub_of_isHermitian`,
  `CStarAlgebra.exists_vector_sum_strongDual`.
* `CStarAlgebra.envelopingDualExt`, `CStarAlgebra.envelopingDualExt_toEnveloping`,
  `CStarAlgebra.continuous_envelopingDualExt_ultraweak`,
  `CStarAlgebra.eq_envelopingDualExt_of_ultraweak_continuous`,
  `CStarAlgebra.envelopingDualExt_eq_sum_of_forall_apply_eq`,
  `CStarAlgebra.norm_envelopingDualExt`.

## References

* Antonio M. Peralta, *A note on 2-local representations of C$^*$-algebras*, arXiv:1312.6850
  (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open Filter Set Topology WeakDual
open scoped ComplexOrder CStarAlgebra InnerProductSpace MultiplierAlgebra Pointwise lp

namespace CStarAlgebra

section UniversalRepresentation

universe u

/-- The universal enveloping Hilbert space $\mathcal{H}_u(A)$ of a (possibly non-unital) complex
$C^*$-algebra `A`, defined as the Hilbert direct sum of the GNS spaces of all states of `A` with
respect to `CStarAlgebra.spectralOrder A`. -/
def EnvelopingHilbert (A : Type u) [NonUnitalCStarAlgebra A] : Type u :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  lp (fun φ : TauCeti.stateSpace A ↦ (TauCeti.StateSpace.toPositiveLinearMap φ).GNS) 2

section EnvelopingHilbertInstances

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- Normed additive commutative group structure on `EnvelopingHilbert A`. -/
noncomputable instance instNormedAddCommGroupEnvelopingHilbert :
    NormedAddCommGroup (EnvelopingHilbert A) :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  inferInstanceAs
    (NormedAddCommGroup
      (lp (fun φ : TauCeti.stateSpace A ↦ (TauCeti.StateSpace.toPositiveLinearMap φ).GNS) 2))

/-- Complex inner-product space structure on `EnvelopingHilbert A`. -/
noncomputable instance instInnerProductSpaceEnvelopingHilbert :
    InnerProductSpace ℂ (EnvelopingHilbert A) :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  inferInstanceAs
    (InnerProductSpace ℂ
      (lp (fun φ : TauCeti.stateSpace A ↦ (TauCeti.StateSpace.toPositiveLinearMap φ).GNS) 2))

/-- Completeness of the universal enveloping Hilbert space `EnvelopingHilbert A`. -/
instance instCompleteSpaceEnvelopingHilbert : CompleteSpace (EnvelopingHilbert A) :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  inferInstanceAs
    (CompleteSpace
      (lp (fun φ : TauCeti.stateSpace A ↦ (TauCeti.StateSpace.toPositiveLinearMap φ).GNS) 2))

end EnvelopingHilbertInstances

section RepAndVNA

variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- The **universal enveloping $\ast$-representation**
$\pi_u : A \to \mathcal{B}(\mathcal{H}_u(A))$ of a (possibly non-unital) complex
$C^*$-algebra `A`. -/
noncomputable def envelopingRep :
    A →⋆ₙₐ[ℂ] (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  TauCeti.gnsUniversalRepresentation A

/-- The universal enveloping representation `envelopingRep A` is injective. -/
theorem injective_envelopingRep : Function.Injective (envelopingRep A) :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  TauCeti.gnsUniversalRepresentation_injective A

/-- The universal enveloping representation `envelopingRep A` is an isometry. -/
theorem isometry_envelopingRep : Isometry (envelopingRep A) :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  TauCeti.isometry_gnsUniversalRepresentation A

/-- The universal enveloping representation `envelopingRep A` preserves norms. -/
@[simp] theorem norm_envelopingRep (a : A) : ‖envelopingRep A a‖ = ‖a‖ :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  TauCeti.norm_gnsUniversalRepresentation_apply A a

/-- The universal enveloping representation `envelopingRep A` is nondegenerate. -/
theorem isNondegenerate_envelopingRep : (envelopingRep A).IsNondegenerate :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  TauCeti.isNondegenerate_gnsUniversalRepresentation A

/-- The **enveloping von Neumann algebra** $A'' \subseteq \mathcal{B}(\mathcal{H}_u(A))$
generated by the universal representation of `A`. -/
noncomputable def envelopingVonNeumann : VonNeumannAlgebra (EnvelopingHilbert A) :=
  VonNeumannAlgebra.adjoin (Set.range (envelopingRep A))

/-- Definitional unfolding of `CStarAlgebra.envelopingVonNeumann`. -/
theorem envelopingVonNeumann_def :
    envelopingVonNeumann A = VonNeumannAlgebra.adjoin (Set.range (envelopingRep A)) := rfl

/-- Canonical isometric $\ast$-monomorphism $A \hookrightarrow A''$ into the enveloping von
Neumann algebra. -/
noncomputable def toEnveloping : A →⋆ₙₐ[ℂ] envelopingVonNeumann A where
  toFun a := ⟨envelopingRep A a, VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' c a := Subtype.ext (map_smul _ c a)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_star' a := Subtype.ext (map_star _ a)

/-- Underlying operator of `toEnveloping A a`. -/
@[simp] theorem coe_toEnveloping (a : A) :
    (toEnveloping A a : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) = envelopingRep A a := rfl

/-- `toEnveloping A` is injective. -/
theorem injective_toEnveloping : Function.Injective (toEnveloping A) :=
  fun _ _ h ↦ injective_envelopingRep A (congrArg Subtype.val h)

/-- `toEnveloping A` is an isometry. -/
theorem isometry_toEnveloping : Isometry (toEnveloping A) :=
  NonUnitalStarAlgHom.isometry (toEnveloping A) (injective_toEnveloping A)

/-- `toEnveloping A` preserves norms. -/
theorem norm_toEnveloping (a : A) : ‖toEnveloping A a‖ = ‖a‖ :=
  norm_envelopingRep A a

/-- For a unital $C^*$-algebra `A`, `toEnveloping A 1 = 1`. -/
@[simp] theorem toEnveloping_one {B : Type u} [CStarAlgebra B] :
    toEnveloping B 1 = 1 :=
  Subtype.ext (isNondegenerate_envelopingRep B).map_one

/-- Canonical unital $\ast$-embedding $\mathcal{M}(A) \hookrightarrow A''$ of the multiplier
algebra of `A` into the enveloping von Neumann algebra, via the multiplier extension of
`envelopingRep A`. -/
noncomputable def envelopingMultiplierRep : 𝓜(ℂ, A) →⋆ₐ[ℂ] envelopingVonNeumann A where
  toFun m :=
    ⟨(envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m, by
      rw [← SetLike.mem_coe, ← (envelopingVonNeumann A).centralizer_centralizer]
      intro T hT
      have hcomm_a : ∀ a : A, envelopingRep A a * T = T * envelopingRep A a := fun a ↦
        hT _ (VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩)
      refine (isNondegenerate_envelopingRep A).ext fun a ↦ ?_
      calc
        (T * (envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m) *
            envelopingRep A a
          = T * ((envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m *
              envelopingRep A a) := mul_assoc _ _ _
        _ = T * envelopingRep A (m.fst a) := by simp
        _ = envelopingRep A (m.fst a) * T := (hcomm_a (m.fst a)).symm
        _ = ((envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m *
              envelopingRep A a) * T := by simp
        _ = (envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m *
              (envelopingRep A a * T) := mul_assoc _ _ _
        _ = (envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m *
              (T * envelopingRep A a) := by rw [hcomm_a a]
        _ = ((envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m * T) *
              envelopingRep A a := (mul_assoc _ _ _).symm⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' m n := Subtype.ext (map_mul _ m n)
  map_zero' := Subtype.ext (map_zero _)
  map_add' m n := Subtype.ext (map_add _ m n)
  commutes' c := Subtype.ext (AlgHom.commutes _ c)
  map_star' m := Subtype.ext (map_star _ m)

/-- Underlying operator of `envelopingMultiplierRep A m`. -/
@[simp] theorem coe_envelopingMultiplierRep (m : 𝓜(ℂ, A)) :
    (envelopingMultiplierRep A m : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) =
      (envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m := rfl

/-- `envelopingMultiplierRep A` extends `toEnveloping A` on `A ⊆ 𝓜(ℂ, A)`. -/
@[simp] theorem envelopingMultiplierRep_coe (a : A) :
    envelopingMultiplierRep A (a : 𝓜(ℂ, A)) = toEnveloping A a :=
  Subtype.ext (NonUnitalStarAlgHom.multiplierExtension_coe (isNondegenerate_envelopingRep A) a)

/-- `envelopingMultiplierRep A` is injective. -/
theorem injective_envelopingMultiplierRep : Function.Injective (envelopingMultiplierRep A) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  refine DoubleCentralizer.ext_fst fun a ↦ injective_envelopingRep A ?_
  have hmul : (envelopingRep A).multiplierExtension (isNondegenerate_envelopingRep A) m *
      envelopingRep A a = 0 := by
    rw [← coe_envelopingMultiplierRep, hm, ZeroMemClass.coe_zero, zero_mul]
  simpa using hmul

/-- `envelopingMultiplierRep A` is an isometry. -/
theorem isometry_envelopingMultiplierRep : Isometry (envelopingMultiplierRep A) :=
  NonUnitalStarAlgHom.isometry (envelopingMultiplierRep A)
    (injective_envelopingMultiplierRep A)

/-- `envelopingMultiplierRep A` preserves norms. -/
theorem norm_envelopingMultiplierRep (m : 𝓜(ℂ, A)) :
    ‖envelopingMultiplierRep A m‖ = ‖m‖ :=
  NonUnitalStarAlgHom.norm_map (envelopingMultiplierRep A)
    (injective_envelopingMultiplierRep A) m

/-- Characterization of the multiplier subalgebra inside the enveloping von Neumann algebra: an
operator `x : envelopingVonNeumann A` lies in the range of `envelopingMultiplierRep A` if and
only if it idealizes `toEnveloping A` on both sides. -/
theorem envelopingMultiplier_mem_range_iff {x : envelopingVonNeumann A} :
    x ∈ Set.range (envelopingMultiplierRep A) ↔
      (∀ a : A, x * toEnveloping A a ∈ Set.range (toEnveloping A)) ∧
      (∀ a : A, toEnveloping A a * x ∈ Set.range (toEnveloping A)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩
    refine ⟨fun a ↦ ⟨m.fst a, ?_⟩, fun a ↦ ⟨m.snd a, ?_⟩⟩
    · rw [← envelopingMultiplierRep_coe, ← DoubleCentralizer.mul_coe_eq_coe_fst, map_mul,
        envelopingMultiplierRep_coe]
    · rw [← envelopingMultiplierRep_coe, ← DoubleCentralizer.coe_mul_eq_coe_snd, map_mul,
        envelopingMultiplierRep_coe]
  · rintro ⟨hL, hR⟩
    choose S hS using hL
    choose T hT using hR
    have hcentral (a b : A) : T a * b = a * S b := by
      refine injective_toEnveloping A ?_
      calc
        toEnveloping A (T a * b) = toEnveloping A (T a) * toEnveloping A b := map_mul _ _ _
        _ = (toEnveloping A a * x) * toEnveloping A b := by rw [hT a]
        _ = toEnveloping A a * (x * toEnveloping A b) := mul_assoc _ _ _
        _ = toEnveloping A a * toEnveloping A (S b) := by rw [hS b]
        _ = toEnveloping A (a * S b) := (map_mul _ _ _).symm
    let m : 𝓜(ℂ, A) := DoubleCentralizer.ofCentral ℂ S T hcentral
    refine ⟨m, Subtype.ext ?_⟩
    refine (isNondegenerate_envelopingRep A).ext fun a ↦ ?_
    calc
      (envelopingMultiplierRep A m : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) *
          envelopingRep A a
        = envelopingRep A (m.fst a) := by
            rw [coe_envelopingMultiplierRep, NonUnitalStarAlgHom.multiplierExtension_mul_eq_fst]
      _ = envelopingRep A (S a) := by simp [m]
      _ = (x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) * envelopingRep A a := by
            simpa using congrArg Subtype.val (hS a)

/-- For a unital $C^*$-algebra `B`, the image of the multiplier algebra `𝓜(ℂ, B)` inside
`envelopingVonNeumann B` coincides with the image of `B` under `toEnveloping B`. -/
theorem envelopingMultiplier_range_eq_toEnveloping {B : Type u} [CStarAlgebra B] :
    Set.range (envelopingMultiplierRep B) = Set.range (toEnveloping B) := by
  ext x
  rw [envelopingMultiplier_mem_range_iff]
  refine ⟨fun ⟨hL, _⟩ ↦ ?_, ?_⟩
  · simpa [toEnveloping_one] using hL 1
  · rintro ⟨b, rfl⟩
    exact ⟨fun a ↦ ⟨b * a, map_mul (toEnveloping B) b a⟩,
      fun a ↦ ⟨a * b, map_mul (toEnveloping B) a b⟩⟩

end RepAndVNA

end UniversalRepresentation

/-! ### Non-Unital Kaplansky Density and Ultraweak Density -/

section KaplanskyAndUltraweakDensity

universe u

section ApproximateUnitConvergence

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] {l : Filter A}

/-- Along any increasing approximate unit `l` of `A`, `envelopingRep A e` converges in the strong
operator topology to the identity operator on `EnvelopingHilbert A`. -/
theorem tendsto_toPointwiseConvergenceCLM_envelopingRep_of_isIncreasingApproximateUnit
    (hl : l.IsIncreasingApproximateUnit) :
    Tendsto
      (fun e : A ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (EnvelopingHilbert A) (EnvelopingHilbert A) (envelopingRep A e))
      l
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (EnvelopingHilbert A) (EnvelopingHilbert A) 1)) := by
  have := hl.neBot
  exact PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
    ((NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
      hl.tendsto_mul_right).mp (isNondegenerate_envelopingRep A))

/-- Along any increasing approximate unit `l` of `A`, `envelopingRep A e` converges in the
ultraweak operator topology to the identity operator on `EnvelopingHilbert A`. -/
theorem tendsto_ultraweakOfCLM_envelopingRep_of_isIncreasingApproximateUnit
    (hl : l.IsIncreasingApproximateUnit) :
    Tendsto
      (fun e : A ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (envelopingRep A e))
      l
      (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (1 : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A))) := by
  have hnorm : ∀ᶠ e in l, ‖envelopingRep A e‖ ≤ 1 :=
    hl.eventually_norm.mono fun e he ↦ by rwa [norm_envelopingRep]
  rw [TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le hnorm]
  exact (ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM.tendsto _).comp
    (tendsto_toPointwiseConvergenceCLM_envelopingRep_of_isIncreasingApproximateUnit hl)

end ApproximateUnitConvergence

section DensityTheorems

variable (A : Type u) [NonUnitalCStarAlgebra A]

private noncomputable def unitalRangeEnveloping :
    StarSubalgebra ℂ (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) where
  carrier := {T | ∃ (c : ℂ) (a : A), T = c • 1 + envelopingRep A a}
  mul_mem' := by
    rintro _ _ ⟨c₁, a₁, rfl⟩ ⟨c₂, a₂, rfl⟩
    refine ⟨c₁ * c₂, c₁ • a₂ + c₂ • a₁ + a₁ * a₂, ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      map_add, map_smul, map_mul, smul_add, smul_smul, mul_comm c₂ c₁]
    abel
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, a₁, rfl⟩ ⟨c₂, a₂, rfl⟩
    refine ⟨c₁ + c₂, a₁ + a₂, ?_⟩
    simp only [add_smul, map_add]
    abel
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' c := ⟨c, 0, by simp; rfl⟩
  star_mem' := by
    rintro _ ⟨c, a, rfl⟩
    exact ⟨star c, star a, by simp [star_add, star_smul, map_star]⟩

private lemma coe_envelopingVonNeumann_eq_centralizer_unitalRangeEnveloping :
    (envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) =
      (unitalRangeEnveloping A :
        Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)).centralizer.centralizer := by
  have hstar : star (Set.range (envelopingRep A)) ⊆ Set.range (envelopingRep A) := by
    intro x hx
    rcases Set.mem_star.mp hx with ⟨a, ha⟩
    exact ⟨star a, by rw [map_star, ha, star_star]⟩
  have hcent : (unitalRangeEnveloping A :
      Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)).centralizer =
      (Set.range (envelopingRep A)).centralizer := by
    ext y
    simp only [Set.mem_centralizer_iff]
    refine ⟨fun hy x hx ↦ ?_, fun hy x hx ↦ ?_⟩
    · rcases hx with ⟨a, rfl⟩
      exact hy (envelopingRep A a) ⟨0, a, by simp⟩
    · rcases hx with ⟨c, a, rfl⟩
      rw [add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
        hy (envelopingRep A a) ⟨a, rfl⟩]
  rw [envelopingVonNeumann_def, VonNeumannAlgebra.coe_adjoin_of_star_subset hstar, hcent]

private lemma isClosed_sot_envelopingVonNeumann_inter_closedBall (R : ℝ) :
    IsClosed (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (EnvelopingHilbert A) (EnvelopingHilbert A) ''
      ((envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) ∩
        Metric.closedBall 0 R)) := by
  have hwot : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) ∩
        Metric.closedBall 0 R)) :=
    ((envelopingVonNeumann A).isCompact_image_ofCLM_inter_closedBall 0 R).isClosed
  convert hwot.preimage ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM using 1
  ext T
  obtain ⟨x, rfl⟩ : ∃ x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A,
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (EnvelopingHilbert A) (EnvelopingHilbert A) x = T := ⟨T, rfl⟩
  rw [ContinuousLinearMap.toPointwiseConvergenceCLM_injective.mem_set_image, Set.mem_preimage,
    ContinuousLinearMap.toPointwiseConvergenceCLM_apply,
    ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]

private lemma closure_sot_envelopingRep_unitBall :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (EnvelopingHilbert A) (EnvelopingHilbert A) ''
      (envelopingRep A '' Metric.closedBall 0 1)) =
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (EnvelopingHilbert A) (EnvelopingHilbert A) ''
      ((envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) ∩
        Metric.closedBall 0 1) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (EnvelopingHilbert A) (EnvelopingHilbert A)
  refine Set.Subset.antisymm (closure_minimal (Set.image_mono ?_)
    (isClosed_sot_envelopingVonNeumann_inter_closedBall A 1)) ?_
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨(toEnveloping A a).property, ?_⟩
    rwa [Metric.mem_closedBall, dist_zero_right, norm_envelopingRep,
      ← dist_zero_right, ← Metric.mem_closedBall]
  · rintro _ ⟨x, ⟨hx_vna, hx_ball⟩, rfl⟩
    have hx_cl : q x ∈ closure (q '' ((unitalRangeEnveloping A : Set _) ∩
        Metric.closedBall 0 1)) := by
      rw [(unitalRangeEnveloping A).closure_image_toPointwiseConvergenceCLM_inter_closedBall,
        ← coe_envelopingVonNeumann_eq_centralizer_unitalRangeEnveloping A]
      exact ⟨x, ⟨hx_vna, hx_ball⟩, rfl⟩
    refine closure_minimal ?_ isClosed_closure hx_cl
    rintro _ ⟨s, ⟨⟨c, a, rfl⟩, hs_ball⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hs_ball
    have hl := CStarAlgebra.increasingApproximateUnit A
    have := hl.neBot
    have hsot_e := (NonUnitalStarAlgHom.isNondegenerate_iff_tendsto hl.eventually_norm
      hl.tendsto_mul_right).mp (isNondegenerate_envelopingRep A)
    have htend : Tendsto (fun e : A ↦ q (envelopingRep A (c • e + a * e)))
        (CStarAlgebra.approximateUnit A) (𝓝 (q (c • 1 + envelopingRep A a))) := by
      refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun ξ ↦ ?_
      have h1 := ((c • (1 : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) +
          envelopingRep A a).continuous.tendsto ξ).comp (hsot_e ξ)
      refine h1.congr fun e ↦ ?_
      change (c • (1 : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) +
          envelopingRep A a) (envelopingRep A e ξ) =
        envelopingRep A (c • e + a * e) ξ
      simp [map_add, map_smul, map_mul]
    refine mem_closure_of_tendsto htend (hl.eventually_norm.mono fun e he ↦ ?_)
    refine ⟨envelopingRep A (c • e + a * e), ⟨c • e + a * e, ?_, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_envelopingRep A]
    have hmul : envelopingRep A (c • e + a * e) =
        (c • 1 + envelopingRep A a) * envelopingRep A e := by
      simp [add_mul, one_mul, map_add, map_smul, map_mul]
    rw [hmul]
    exact (norm_mul_le _ _).trans (by rw [norm_envelopingRep]; nlinarith [norm_nonneg e])

/-- **Non-unital Kaplansky density theorem (SOT).** For `0 ≤ R`, the strong-operator closure of the
image of the radius-`R` ball of `A` under `envelopingRep A` equals the radius-`R` ball of the
enveloping von Neumann algebra `envelopingVonNeumann A`. -/
theorem closure_image_toPointwiseConvergenceCLM_envelopingRep_closedBall {R : ℝ} (hR : 0 ≤ R) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (EnvelopingHilbert A) (EnvelopingHilbert A) ''
      (envelopingRep A '' Metric.closedBall 0 R)) =
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (EnvelopingHilbert A) (EnvelopingHilbert A) ''
      ((envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) ∩
        Metric.closedBall 0 R) := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (EnvelopingHilbert A) (EnvelopingHilbert A)
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hL : q '' (envelopingRep A '' Metric.closedBall 0 0) = {0} := by
      simp [Metric.closedBall_zero]
    have hR0 :
        ((envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) ∩
          Metric.closedBall 0 0) = {0} := by
      ext T
      simp [Metric.closedBall_zero, zero_mem]
    rw [hL, hR0, Set.image_singleton, map_zero, closure_singleton]
  · refine Set.Subset.antisymm (closure_minimal (Set.image_mono ?_)
      (isClosed_sot_envelopingVonNeumann_inter_closedBall A R)) ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨(toEnveloping A a).property, ?_⟩
      rwa [Metric.mem_closedBall, dist_zero_right, norm_envelopingRep,
        ← dist_zero_right, ← Metric.mem_closedBall]
    · rintro _ ⟨x, ⟨hx_vna, hx_ball⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
      let y : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A := ((R⁻¹ : ℝ) : ℂ) • x
      have hy_vna : y ∈ envelopingVonNeumann A := SMulMemClass.smul_mem _ hx_vna
      have hy_ball : y ∈ Metric.closedBall 0 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        exact inv_mul_le_one_of_le₀ hx_ball hR_pos.le
      have hy_cl : q y ∈ closure (q '' (envelopingRep A '' Metric.closedBall 0 1)) := by
        rw [closure_sot_envelopingRep_unitBall A]
        exact ⟨y, ⟨hy_vna, hy_ball⟩, rfl⟩
      have hRx : (R : ℂ) • q y = q x := by
        have hsmul : (R : ℂ) • y = x := by
          dsimp [y]
          rw [smul_smul]
          have hRR' : R * R⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'
          rw [hRR', one_smul]
        rw [← q.map_smul, hsmul]
      rw [← hRx]
      refine map_mem_closure (f := fun T ↦ (R : ℂ) • T) (continuous_const_smul (R : ℂ)) hy_cl ?_
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨envelopingRep A ((R : ℂ) • a), ⟨(R : ℂ) • a, ?_, rfl⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at ha ⊢
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
        exact mul_le_of_le_one_right hR_pos.le ha
      · rw [map_smul, q.map_smul]

private lemma isCompact_image_ultraweakOfCLM_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R : ℝ) :
    IsCompact (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      Metric.closedBall (0 : H →L[ℂ] H) R) := by
  let B_uw : Set (TauCeti.ContinuousLinearMapUltraweak ℂ H H) :=
    TauCeti.ContinuousLinearMapUltraweak.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) R
  have hind : IsInducing (B_uw.domRestrict fun A ↦ ContinuousLinearMapWOT.ofCLM A.toCLM) :=
    TauCeti.ContinuousLinearMapUltraweak.isInducing_restrict_toWOT (C := R)
      (by rintro _ ⟨T, hT, rfl⟩; rwa [Metric.mem_closedBall, dist_zero_right] at hT)
  have himg : (B_uw.domRestrict fun A ↦ ContinuousLinearMapWOT.ofCLM A.toCLM) '' Set.univ =
      ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) R := by
    ext W
    constructor
    · rintro ⟨⟨_, ⟨T, hT, rfl⟩⟩, -, rfl⟩; exact ⟨T, hT, rfl⟩
    · rintro ⟨T, hT, rfl⟩; exact ⟨⟨_, ⟨T, hT, rfl⟩⟩, Set.mem_univ _, rfl⟩
  rw [isCompact_iff_isCompact_univ, hind.isCompact_iff, himg]
  exact ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (0 : H →L[ℂ] H) R

private lemma isClosed_image_ultraweakOfCLM_envelopingVonNeumann :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      (envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A))) := by
  convert (envelopingVonNeumann A).isClosed_image_ofCLM.preimage
    TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT using 1
  ext T
  obtain ⟨x, rfl⟩ : ∃ x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A,
      TauCeti.ContinuousLinearMapUltraweak.ofCLM x = T := ⟨T.toCLM, rfl⟩
  have hinj : Function.Injective
      (TauCeti.ContinuousLinearMapUltraweak.ofCLM (𝕜 := ℂ)
        (E := EnvelopingHilbert A) (F := EnvelopingHilbert A)) :=
    fun _ _ h ↦ congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM h
  rw [hinj.mem_set_image, Set.mem_preimage]
  exact ContinuousLinearMapWOT.ofCLM_injective.mem_set_image.symm

/-- Every closed norm ball of `envelopingVonNeumann A` is compact in the ultraweak operator
topology. -/
theorem isCompact_image_ultraweakOfCLM_envelopingVonNeumann_inter_closedBall (R : ℝ) :
    IsCompact (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) ∩
        Metric.closedBall 0 R)) := by
  have hinj : Function.Injective
      (TauCeti.ContinuousLinearMapUltraweak.ofCLM (𝕜 := ℂ)
        (E := EnvelopingHilbert A) (F := EnvelopingHilbert A)) :=
    fun _ _ h ↦ congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM h
  rw [Set.image_inter hinj]
  exact (isCompact_image_ultraweakOfCLM_closedBall R).inter_left
    (isClosed_image_ultraweakOfCLM_envelopingVonNeumann A)

/-- **Non-unital Kaplansky density theorem (ultraweak).** For `0 ≤ R`, the ultraweak closure of the
image of the radius-`R` ball of `A` under `envelopingRep A` equals the radius-`R` ball of the
enveloping von Neumann algebra `envelopingVonNeumann A`. -/
theorem closure_image_ultraweakOfCLM_envelopingRep_closedBall {R : ℝ} (hR : 0 ≤ R) :
    closure (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      (envelopingRep A '' Metric.closedBall 0 R)) =
    TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      ((envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) ∩
        Metric.closedBall 0 R) := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (EnvelopingHilbert A) (EnvelopingHilbert A)
  let us := TauCeti.ContinuousLinearMapUltrastrong.ofCLM
    (𝕜 := ℂ) (E := EnvelopingHilbert A) (F := EnvelopingHilbert A)
  let uw := TauCeti.ContinuousLinearMapUltraweak.ofCLM
    (𝕜 := ℂ) (E := EnvelopingHilbert A) (F := EnvelopingHilbert A)
  refine Set.Subset.antisymm (closure_minimal (Set.image_mono ?_)
    (isCompact_image_ultraweakOfCLM_envelopingVonNeumann_inter_closedBall A R).isClosed) ?_
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨(toEnveloping A a).property, ?_⟩
    rwa [Metric.mem_closedBall, dist_zero_right, norm_envelopingRep,
      ← dist_zero_right, ← Metric.mem_closedBall]
  · rintro _ ⟨x, ⟨hx_vna, hx_ball⟩, rfl⟩
    have hx_sot : q x ∈ closure (q '' (envelopingRep A '' Metric.closedBall 0 R)) := by
      rw [closure_image_toPointwiseConvergenceCLM_envelopingRep_closedBall A hR]
      exact ⟨x, ⟨hx_vna, hx_ball⟩, rfl⟩
    let B_us : Set (TauCeti.ContinuousLinearMapUltrastrong ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A)) :=
      us '' Metric.closedBall 0 R
    have hind : IsInducing (B_us.domRestrict fun T ↦ q T.toCLM) :=
      TauCeti.ContinuousLinearMapUltrastrong.isInducing_restrict_toPointwiseConvergenceCLM (C := R)
        (by rintro _ ⟨T, hT, rfl⟩; rwa [Metric.mem_closedBall, dist_zero_right] at hT)
    let K : Set B_us := {T : B_us | T.val.toCLM ∈ envelopingRep A '' Metric.closedBall 0 R}
    have hfK : (B_us.domRestrict fun T ↦ q T.toCLM) '' K =
        q '' (envelopingRep A '' Metric.closedBall 0 R) := by
      ext S
      constructor
      · rintro ⟨⟨⟨T⟩, _⟩, hTK, rfl⟩; exact ⟨T, hTK, rfl⟩
      · rintro ⟨T, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨⟨us (envelopingRep A a), ⟨envelopingRep A a, ?_, rfl⟩⟩, ⟨a, ha, rfl⟩, rfl⟩
        rwa [Metric.mem_closedBall, dist_zero_right, norm_envelopingRep,
          ← dist_zero_right, ← Metric.mem_closedBall]
    have hx_sub : (⟨us x, ⟨x, hx_ball, rfl⟩⟩ : B_us) ∈ closure K := by
      rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage, hfK]
      exact hx_sot
    have hx_us : us x ∈ closure (us '' (envelopingRep A '' Metric.closedBall 0 R)) :=
      map_mem_closure (f := (Subtype.val : B_us → _)) continuous_subtypeVal hx_sub
        fun T (hT : T ∈ K) ↦ ⟨T.val.toCLM, hT, rfl⟩
    exact map_mem_closure (f := fun T : TauCeti.ContinuousLinearMapUltrastrong ℂ _ _ ↦ uw T.toCLM)
      TauCeti.ContinuousLinearMapUltraweak.continuous_ofUltrastrong hx_us
      (by rintro _ ⟨T, hT, rfl⟩; exact ⟨T, hT, rfl⟩)

/-- The ultraweak closure of `Set.range (envelopingRep A)` equals the enveloping von Neumann
algebra `envelopingVonNeumann A`. -/
theorem closure_image_ultraweakOfCLM_envelopingRep :
    closure (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' Set.range (envelopingRep A)) =
    TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      (envelopingVonNeumann A : Set (EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)) := by
  refine Set.Subset.antisymm (closure_minimal (Set.image_mono ?_)
    (isClosed_image_ultraweakOfCLM_envelopingVonNeumann A)) ?_
  · rintro _ ⟨a, rfl⟩
    exact (toEnveloping A a).property
  · rintro _ ⟨x, hx_vna, rfl⟩
    have hx_ball : x ∈ Metric.closedBall 0 ‖x‖ := by simp
    have hcl := closure_image_ultraweakOfCLM_envelopingRep_closedBall A (norm_nonneg x)
    have hmem : TauCeti.ContinuousLinearMapUltraweak.ofCLM x ∈
        closure (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
          (envelopingRep A '' Metric.closedBall 0 ‖x‖)) := by
      rw [hcl]
      exact ⟨x, ⟨hx_vna, hx_ball⟩, rfl⟩
    exact closure_mono (Set.image_mono (Set.image_subset_range _ _)) hmem

end DensityTheorems

end KaplanskyAndUltraweakDensity

/-! ### Vector-State Realization, Jordan Decomposition, and Normal Dual Extension -/

section FunctionalRealization

universe u

private lemma exists_vector_eq_of_positiveLinearMap_aux {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ψ : A →ₚ[ℂ] ℂ)
    (hψ_norm : ‖(PositiveContinuousLinearMap.ofClass ψ : A →L[ℂ] ℂ)‖ = 1) (r : ℝ)
    (hr : 0 < r) :
    ∃ ξ : lp (fun φ : TauCeti.stateSpace A ↦ (TauCeti.StateSpace.toPositiveLinearMap φ).GNS) 2,
      (∀ a : A, (r : ℂ) * ψ a = ⟪ξ, TauCeti.gnsUniversalRepresentation A a ξ⟫_ℂ) ∧
        ‖ξ‖ ^ 2 = r := by
  let idx : TauCeti.stateSpace A :=
    ⟨StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass ψ : A →L[ℂ] ℂ),
      (PositiveContinuousLinearMap.ofClass ψ).toWeakDual_mem_stateSpace_iff.mpr hψ_norm⟩
  let P : A →P[ℂ] ℂ :=
    { toPositiveLinearMap := TauCeti.StateSpace.toPositiveLinearMap idx
      cont := map_continuous (TauCeti.StateSpace.toPositiveLinearMap idx) }
  have hP_clm : (P : A →L[ℂ] ℂ) = (PositiveContinuousLinearMap.ofClass ψ : A →L[ℂ] ℂ) := by
    ext a
    exact TauCeti.StateSpace.toPositiveLinearMap_apply idx a
  let v : (TauCeti.StateSpace.toPositiveLinearMap idx).GNS := P.gnsNonUnitalVector
  have hv_act (a : A) :
      ⟪v, (TauCeti.StateSpace.toPositiveLinearMap idx).gnsNonUnitalStarAlgHom a v⟫_ℂ = ψ a := by
    change ⟪P.gnsNonUnitalVector, P.gnsNonUnitalStarAlgHom a P.gnsNonUnitalVector⟫_ℂ = ψ a
    rw [P.gnsNonUnitalStarAlgHom_apply_gnsNonUnitalVector, P.inner_gnsNonUnitalVector_coe]
    exact TauCeti.StateSpace.toPositiveLinearMap_apply idx a
  have hv_norm : ‖v‖ ^ 2 = 1 :=
    P.norm_gnsNonUnitalVector_sq.trans (by rw [hP_clm, hψ_norm])
  classical
  let w : (TauCeti.StateSpace.toPositiveLinearMap idx).GNS := (Real.sqrt r : ℂ) • v
  let ξ : lp (fun φ : TauCeti.stateSpace A ↦ (TauCeti.StateSpace.toPositiveLinearMap φ).GNS) 2 :=
    lp.single 2 idx w
  refine ⟨ξ, fun a ↦ ?_, ?_⟩
  · have hin :
        ⟪ξ, TauCeti.gnsUniversalRepresentation A a ξ⟫_ℂ =
          ⟪w, (TauCeti.StateSpace.toPositiveLinearMap idx).gnsNonUnitalStarAlgHom a w⟫_ℂ := by
      have hsingle_idx : ξ idx = w := by simp [ξ]
      have hsingle_ne : ∀ ω : TauCeti.stateSpace A, ω ≠ idx → ξ ω = 0 := fun ω hω ↦ by
        simp [ξ, hω]
      rw [lp.inner_eq_tsum]
      have hterm (ω : TauCeti.stateSpace A) :
          ⟪ξ ω, (TauCeti.gnsUniversalRepresentation A a ξ) ω⟫_ℂ =
            if ω = idx then
              ⟪w, (TauCeti.StateSpace.toPositiveLinearMap idx).gnsNonUnitalStarAlgHom a w⟫_ℂ
            else 0 := by
        rw [TauCeti.gnsUniversalRepresentation_apply_apply]
        by_cases hω : ω = idx
        · subst hω; simp only [ite_true, hsingle_idx]
        · simp [hω, hsingle_ne ω hω]
      simp_rw [hterm]
      simp
    rw [hin]
    simp only [w, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hv_act a]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  · have hnorm_C : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ⟪ξ, ξ⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have h2 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h1, h2]
      have hsingle_idx : ξ idx = w := by simp [ξ]
      have hsingle_ne : ∀ ω : TauCeti.stateSpace A, ω ≠ idx → ξ ω = 0 := fun ω hω ↦ by
        simp [ξ, hω]
      rw [lp.inner_eq_tsum]
      have hterm (ω : TauCeti.stateSpace A) : ⟪ξ ω, ξ ω⟫_ℂ = if ω = idx then ⟪w, w⟫_ℂ else 0 := by
        by_cases hω : ω = idx
        · subst hω; simp only [ite_true, hsingle_idx]
        · simp [hω, hsingle_ne ω hω]
      simp_rw [hterm]
      simp
    have hnorm_sq : ‖ξ‖ ^ 2 = ‖w‖ ^ 2 := Complex.ofReal_injective hnorm_C
    rw [hnorm_sq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r),
      mul_pow, Real.sq_sqrt hr.le, hv_norm, mul_one]

private lemma exists_vector_eq_of_map_star_mul_self_nonneg {A : Type u} [NonUnitalCStarAlgebra A]
    (f : StrongDual ℂ A) (hf : ∀ s : A, 0 ≤ f (star s * s)) :
    ∃ ξ : EnvelopingHilbert A,
      (∀ a : A, f a = ⟪ξ, envelopingRep A a ξ⟫_ℂ) ∧ ‖ξ‖ ^ 2 = ‖f‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hf_nn : ∀ a : A, 0 ≤ a → 0 ≤ f a := fun a ha ↦ by
    have ha' : a ∈ AddSubmonoid.closure (Set.range fun s : A ↦ star s * s) :=
      StarOrderedRing.nonneg_iff.mp ha
    refine AddSubmonoid.closure_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_nonneg hx hy) ha'
    rintro _ ⟨s, rfl⟩
    exact hf s
  rcases eq_or_lt_of_le (norm_nonneg f) with hr0 | hr_pos
  · have hf0 : f = 0 := norm_eq_zero.mp hr0.symm
    exact ⟨0, fun a ↦ by simp [hf0], by simp [hf0]⟩
  · let r : ℝ := ‖f‖
    let ψ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ((r⁻¹ : ℝ) • f.toLinearMap) fun a ha ↦ by
      change 0 ≤ (r⁻¹ : ℝ) • f a
      rw [Complex.real_smul]
      exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hr_pos.le)) (hf_nn a ha)
    have hψ_clm : (PositiveContinuousLinearMap.ofClass ψ : A →L[ℂ] ℂ) = (r⁻¹ : ℝ) • f := by
      ext a; rfl
    have hψ_norm : ‖(PositiveContinuousLinearMap.ofClass ψ : A →L[ℂ] ℂ)‖ = 1 := by
      rw [hψ_clm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    obtain ⟨ξ, hξ_act, hξ_norm⟩ := exists_vector_eq_of_positiveLinearMap_aux ψ hψ_norm r hr_pos
    refine ⟨ξ, fun a ↦ ?_, hξ_norm⟩
    have hfa : (r : ℂ) * ψ a = f a := by
      have hψa : ψ a = ((r⁻¹ : ℝ) : ℂ) * f a := by
        change (r⁻¹ : ℝ) • f a = _
        rw [Complex.real_smul]
      rw [hψa, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
        Complex.ofReal_one, one_mul]
    exact hfa.symm.trans (hξ_act a)

/-- **Vector-state realization of positive linear functionals.** Every positive linear functional
`ω : A →ₚ[ℂ] ℂ` on a (possibly non-unital) complex $C^*$-algebra `A` is implemented by a single
vector `ξ : EnvelopingHilbert A` in the universal representation with `‖ξ‖ ^ 2 = ‖ω‖`. -/
theorem exists_vector_eq_positiveLinearMap {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ) :
    ∃ ξ : EnvelopingHilbert A,
      (∀ a : A, ω a = ⟪ξ, envelopingRep A a ξ⟫_ℂ) ∧
      ‖ξ‖ ^ 2 = ‖(PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ)‖ :=
  exists_vector_eq_of_map_star_mul_self_nonneg
    (PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ)
    fun s ↦ ω.map_nonneg (star_mul_self_nonneg s)

section JordanDecomposition

private lemma mem_jordanSet_of_isHermitian_norm_le_one {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [Nontrivial B] {g : StrongDual ℂ B}
    (hg : ∀ b : B, g (star b) = star (g b)) (hgn : ‖g‖ ≤ 1) :
    ∃ (t : ℝ) (φ₁ φ₂ : WeakDual ℂ B),
      t ∈ Set.Icc (0 : ℝ) 1 ∧ φ₁ ∈ TauCeti.stateSpace B ∧ φ₂ ∈ TauCeti.stateSpace B ∧
      StrongDual.toWeakDual g = t • φ₁ - (1 - t) • φ₂ := by
  let F : ℝ × WeakDual ℂ B × WeakDual ℂ B → WeakDual ℂ B :=
    fun p ↦ p.1 • p.2.1 - (1 - p.1) • p.2.2
  have hF_eq : F = fun p ↦ (p.1 : ℂ) • p.2.1 - ((1 - p.1 : ℝ) : ℂ) • p.2.2 := by
    ext p
    refine DFunLike.ext _ _ fun b ↦ ?_
    change (p.1 • p.2.1) b - ((1 - p.1) • p.2.2) b =
      ((p.1 : ℂ) • p.2.1) b - (((1 - p.1 : ℝ) : ℂ) • p.2.2) b
    rw [WeakDual.real_smul_apply, WeakDual.real_smul_apply]
    rfl
  have hF_cont : Continuous F := by
    rw [hF_eq]
    have hc1 : Continuous fun p : ℝ × WeakDual ℂ B × WeakDual ℂ B ↦ (p.1 : ℂ) :=
      Complex.continuous_ofReal.comp continuous_fst
    have hc2 : Continuous fun p : ℝ × WeakDual ℂ B × WeakDual ℂ B ↦ ((1 - p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
    exact (hc1.smul (continuous_fst.comp continuous_snd)).sub
      (hc2.smul (continuous_snd.comp continuous_snd))
  let K : Set (WeakDual ℂ B) :=
    F '' (Set.Icc (0 : ℝ) 1 ×ˢ (TauCeti.stateSpace B ×ˢ TauCeti.stateSpace B))
  have hK_cpt : IsCompact K :=
    (isCompact_Icc.prod
      (TauCeti.isCompact_stateSpace.prod TauCeti.isCompact_stateSpace)).image hF_cont
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨⟨t, φ₁, φ₂⟩, ⟨⟨ht0, ht1⟩, hφ₁, hφ₂⟩, rfl⟩
      _ ⟨⟨s, ψ₁, ψ₂⟩, ⟨⟨hs0, hs1⟩, hψ₁, hψ₂⟩, rfl⟩ a b ha hb hab
    let u : ℝ := a * t + b * s
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := by nlinarith
    have h1u : 1 - u = a * (1 - t) + b * (1 - s) := by dsimp [u]; linarith
    have hpos_comb : ∃ ω₁ ∈ TauCeti.stateSpace B, (a * t) • φ₁ + (b * s) • ψ₁ = u • ω₁ := by
      rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
      · have hat : a * t = 0 := by nlinarith [mul_nonneg ha ht0, mul_nonneg hb hs0]
        have hbs : b * s = 0 := by nlinarith [mul_nonneg ha ht0, mul_nonneg hb hs0]
        exact ⟨φ₁, hφ₁, by simp [hat, hbs, ← hu_zero]⟩
      · refine ⟨(a * t / u) • φ₁ + (b * s / u) • ψ₁,
          TauCeti.convex_stateSpace hφ₁ hψ₁ (div_nonneg (mul_nonneg ha ht0) hu_pos.le)
            (div_nonneg (mul_nonneg hb hs0) hu_pos.le)
            (by rw [← add_div, show a * t + b * s = u from rfl, div_self hu_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hu_pos.ne',
          mul_div_cancel₀ _ hu_pos.ne']
    have hneg_comb : ∃ ω₂ ∈ TauCeti.stateSpace B,
        (a * (1 - t)) • φ₂ + (b * (1 - s)) • ψ₂ = (1 - u) • ω₂ := by
      have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      rcases eq_or_lt_of_le h1u_nn with h1u_zero | h1u_pos
      · have hat : a * (1 - t) = 0 := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr ht1), mul_nonneg hb (sub_nonneg.mpr hs1)]
        have hbs : b * (1 - s) = 0 := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr ht1), mul_nonneg hb (sub_nonneg.mpr hs1)]
        exact ⟨φ₂, hφ₂, by simp [hat, hbs, ← h1u_zero]⟩
      · refine ⟨(a * (1 - t) / (1 - u)) • φ₂ + (b * (1 - s) / (1 - u)) • ψ₂,
          TauCeti.convex_stateSpace hφ₂ hψ₂
            (div_nonneg (mul_nonneg ha (sub_nonneg.mpr ht1)) h1u_pos.le)
            (div_nonneg (mul_nonneg hb (sub_nonneg.mpr hs1)) h1u_pos.le)
            (by rw [← add_div, ← h1u, div_self h1u_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1u_pos.ne',
          mul_div_cancel₀ _ h1u_pos.ne']
    obtain ⟨ω₁, hω₁, hω₁_eq⟩ := hpos_comb
    obtain ⟨ω₂, hω₂, hω₂_eq⟩ := hneg_comb
    refine ⟨(u, ω₁, ω₂), ⟨⟨hu0, hu1⟩, hω₁, hω₂⟩, ?_⟩
    dsimp only [F]
    rw [← hω₁_eq, ← hω₂_eq]
    refine DFunLike.ext _ _ fun x ↦ ?_
    have had (u v : WeakDual ℂ B) : (u + v) x = u x + v x := rfl
    have hsu (u v : WeakDual ℂ B) : (u - v) x = u x - v x := rfl
    have hsm (c : ℝ) (u : WeakDual ℂ B) : (c • u) x = (c : ℂ) * u x :=
      WeakDual.real_smul_apply c u x
    rw [hsu, had, had, had]
    simp only [hsm]
    rw [hsu, hsu]
    simp only [hsm]
    push_cast
    ring
  suffices hmem : StrongDual.toWeakDual g ∈ K by
    rcases hmem with ⟨⟨t, φ₁, φ₂⟩, ⟨ht, hφ₁, hφ₂⟩, heq⟩
    exact ⟨t, φ₁, φ₂, ht, hφ₁, hφ₂, heq.symm⟩
  by_contra hnot
  obtain ⟨l, u, hlK, hlg⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hK_conv hK_cpt.isClosed hnot
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply l
  let h : B := (2⁻¹ : ℂ) • (x + star x)
  have hh_sa : IsSelfAdjoint h :=
    (by simp [IsSelfAdjoint] : IsSelfAdjoint (2⁻¹ : ℂ)).smul (.add_star_self x)
  have : IsStarNormal h := hh_sa.isStarNormal
  obtain ⟨φ, hφ, hφ_norm⟩ :=
    TauCeti.exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal h
  have hφ_star (b : B) : φ (star b) = star (φ b) := by
    obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
    exact map_star ω b
  have hφ_h : φ h = ((φ x).re : ℂ) := by
    change (toStrongDual φ) ((2⁻¹ : ℂ) • (x + star x)) = ((φ x).re : ℂ)
    rw [map_smul, map_add, toStrongDual_apply, toStrongDual_apply, hφ_star x, smul_eq_mul]
    apply Complex.ext
    · simp; ring
    · simp
  have hg_h : g h = ((g x).re : ℂ) := by
    dsimp [h]
    rw [map_smul, map_add, hg x, smul_eq_mul]
    apply Complex.ext
    · simp; ring
    · simp
  have hu_pos : (φ x).re < u := by
    simpa [hx φ] using hlK φ ⟨(1, φ, φ), ⟨⟨zero_le_one, le_rfl⟩, hφ, hφ⟩, by simp [F]⟩
  have hu_neg : -(φ x).re < u := by
    have hneg_apply : (-φ) x = -(φ x) := rfl
    simpa [hx (-φ), hneg_apply] using
      hlK (-φ) ⟨(0, φ, φ), ⟨⟨le_rfl, zero_le_one⟩, hφ, hφ⟩, by simp [F]⟩
  have hnorm_lt_u : ‖h‖ < u := by
    rw [← hφ_norm, hφ_h, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith, hu_pos⟩
  have hu_lt_gx : u < (g x).re := by simpa [hx (StrongDual.toWeakDual g)] using hlg
  have hgx_le : (g x).re ≤ ‖h‖ := by
    have h1 : |(g x).re| = ‖g h‖ := by rw [hg_h, Complex.norm_real, Real.norm_eq_abs]
    calc (g x).re ≤ |(g x).re| := le_abs_self _
      _ = ‖g h‖ := h1
      _ ≤ ‖g‖ * ‖h‖ := g.le_opNorm h
      _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hgn (norm_nonneg h)
      _ = ‖h‖ := one_mul _
  linarith

private lemma exists_positiveLinearMap_sub_unital {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (g : StrongDual ℂ B)
    (hg : ∀ b : B, g (star b) = star (g b)) :
    ∃ ω₁ ω₂ : B →ₚ[ℂ] ℂ,
      (∀ b : B, g b = ω₁ b - ω₂ b) ∧
      ‖(PositiveContinuousLinearMap.ofClass ω₁ : B →L[ℂ] ℂ)‖ +
        ‖(PositiveContinuousLinearMap.ofClass ω₂ : B →L[ℂ] ℂ)‖ = ‖g‖ := by
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · have hg0 : g = 0 := ContinuousLinearMap.ext fun b ↦ by rw [Subsingleton.elim b 0, map_zero]; rfl
    have h0 : (PositiveContinuousLinearMap.ofClass (0 : B →ₚ[ℂ] ℂ) : B →L[ℂ] ℂ) = 0 := by
      ext b; rfl
    exact ⟨0, 0, fun b ↦ by simp [hg0], by simp [hg0, h0]⟩
  · rcases eq_or_lt_of_le (norm_nonneg g) with hgn0 | hgn_pos
    · have hg0 : g = 0 := norm_eq_zero.mp hgn0.symm
      have h0 : (PositiveContinuousLinearMap.ofClass (0 : B →ₚ[ℂ] ℂ) : B →L[ℂ] ℂ) = 0 := by
        ext b; rfl
      exact ⟨0, 0, fun b ↦ by simp [hg0], by simp [hg0, h0]⟩
    · let g₁ : StrongDual ℂ B := (‖g‖⁻¹ : ℝ) • g
      have hg₁_herm (b : B) : g₁ (star b) = star (g₁ b) := by simp [g₁, Complex.real_smul, hg b]
      have hg₁_norm : ‖g₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn_pos.le),
          inv_mul_cancel₀ hgn_pos.ne']
      obtain ⟨t, φ₁, φ₂, ⟨ht0, ht1⟩, hφ₁, hφ₂, hdecomp⟩ :=
        mem_jordanSet_of_isHermitian_norm_le_one hg₁_herm hg₁_norm
      obtain ⟨ψ₁, hψ₁_norm, hψ₁_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ₁
      obtain ⟨ψ₂, hψ₂_norm, hψ₂_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ₂
      let c₁ : ℝ := ‖g‖ * t
      let c₂ : ℝ := ‖g‖ * (1 - t)
      have hc₁ : 0 ≤ c₁ := mul_nonneg hgn_pos.le ht0
      have hc₂ : 0 ≤ c₂ := mul_nonneg hgn_pos.le (sub_nonneg.mpr ht1)
      let ω₁ : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (c₁ • ψ₁.toLinearMap) fun b hb ↦ by
        change 0 ≤ c₁ • ψ₁ b
        rw [Complex.real_smul]
        exact mul_nonneg (Complex.zero_le_real.mpr hc₁) (ψ₁.map_nonneg hb)
      let ω₂ : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (c₂ • ψ₂.toLinearMap) fun b hb ↦ by
        change 0 ≤ c₂ • ψ₂ b
        rw [Complex.real_smul]
        exact mul_nonneg (Complex.zero_le_real.mpr hc₂) (ψ₂.map_nonneg hb)
      have hω₁_clm : (PositiveContinuousLinearMap.ofClass ω₁ : B →L[ℂ] ℂ) =
          c₁ • (PositiveContinuousLinearMap.ofClass ψ₁ : B →L[ℂ] ℂ) := by ext b; rfl
      have hω₂_clm : (PositiveContinuousLinearMap.ofClass ω₂ : B →L[ℂ] ℂ) =
          c₂ • (PositiveContinuousLinearMap.ofClass ψ₂ : B →L[ℂ] ℂ) := by ext b; rfl
      refine ⟨ω₁, ω₂, fun b ↦ ?_, ?_⟩
      · have hb := DFunLike.congr_fun hdecomp b
        change (‖g‖⁻¹ : ℝ) • g b = t • φ₁ b - (1 - t) • φ₂ b at hb
        rw [← hψ₁_eq, ← hψ₂_eq] at hb
        change (‖g‖⁻¹ : ℝ) • g b = t • ψ₁ b - (1 - t) • ψ₂ b at hb
        have hb' := congrArg (‖g‖ • ·) hb
        rw [smul_smul, mul_inv_cancel₀ hgn_pos.ne', one_smul, smul_sub, smul_smul, smul_smul] at hb'
        exact hb'
      · rw [hω₁_clm, hω₂_clm, norm_smul, norm_smul, Real.norm_of_nonneg hc₁,
          Real.norm_of_nonneg hc₂, hψ₁_norm, hψ₂_norm, mul_one, mul_one]
        dsimp [c₁, c₂]; ring

private noncomputable def starDual {X : Type*} [NonUnitalSeminormedRing X] [StarRing X]
    [NormedStarGroup X] [NormedSpace ℂ X] [StarModule ℂ X] (f : StrongDual ℂ X) :
    StrongDual ℂ X :=
  LinearMap.mkContinuous
    { toFun x := star (f (star x))
      map_add' x y := by simp [star_add]
      map_smul' c x := by simp [star_smul] }
    ‖f‖ fun x ↦ by
      change ‖star (f (star x))‖ ≤ ‖f‖ * ‖x‖
      rw [norm_star]; exact (f.le_opNorm (star x)).trans_eq (by rw [norm_star])

@[simp] private lemma starDual_apply {X : Type*} [NonUnitalSeminormedRing X] [StarRing X]
    [NormedStarGroup X] [NormedSpace ℂ X] [StarModule ℂ X] (f : StrongDual ℂ X) (x : X) :
    starDual f x = star (f (star x)) := rfl

private lemma norm_starDual_le {X : Type*} [NonUnitalSeminormedRing X] [StarRing X]
    [NormedStarGroup X] [NormedSpace ℂ X] [StarModule ℂ X] (f : StrongDual ℂ X) :
    ‖starDual f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- **Grothendieck–Takeda Jordan decomposition of Hermitian bounded functionals.** Every Hermitian
continuous linear functional `g : StrongDual ℂ A` (`∀ a, g (star a) = star (g a)`) on a (possibly
non-unital) complex $C^*$-algebra `A` decomposes as `g = ω₁ - ω₂` for positive linear functionals
`ω₁, ω₂ : A →ₚ[ℂ] ℂ` satisfying `‖ω₁‖ + ‖ω₂‖ = ‖g‖`. -/
theorem exists_positiveLinearMap_sub_of_isHermitian {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (g : StrongDual ℂ A)
    (hg : ∀ a : A, g (star a) = star (g a)) :
    ∃ ω₁ ω₂ : A →ₚ[ℂ] ℂ,
      (∀ a : A, g a = ω₁ a - ω₂ a) ∧
      ‖(PositiveContinuousLinearMap.ofClass ω₁ : A →L[ℂ] ℂ)‖ +
        ‖(PositiveContinuousLinearMap.ofClass ω₂ : A →L[ℂ] ℂ)‖ = ‖g‖ := by
  let inrLi : A →ₗᵢ[ℂ] A⁺¹ :=
    { toFun := Unitization.inr
      map_add' := Unitization.inr_add ℂ
      map_smul' := fun c x ↦ Unitization.inr_smul ℂ c x
      norm_map' := Unitization.norm_inr }
  obtain ⟨G₀, hG₀_ext, hG₀_norm⟩ := LinearIsometry.exists_extension_norm_eq inrLi g
  let G : StrongDual ℂ A⁺¹ := (2⁻¹ : ℂ) • (G₀ + starDual G₀)
  have hG_herm (x : A⁺¹) : G (star x) = star (G x) := by
    simp only [G, smul_apply, add_apply, starDual_apply, star_star, star_smul, star_add,
      star_inv₀, star_ofNat]
    rw [add_comm]
  have hG_inr (a : A) : G (a : A⁺¹) = g a := by
    have ha1 : G₀ (a : A⁺¹) = g a := DFunLike.congr_fun hG₀_ext a
    have ha2 : G₀ (star (a : A⁺¹)) = g (star a) := by
      rw [← Unitization.inr_star]; exact DFunLike.congr_fun hG₀_ext (star a)
    simp only [G, smul_apply, add_apply, starDual_apply, ha1, ha2, hg a, star_star, smul_eq_mul]
    ring
  have hG_norm_le : ‖G‖ ≤ ‖g‖ := by
    calc ‖G‖ = ‖(2⁻¹ : ℂ)‖ * ‖G₀ + starDual G₀‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖G₀‖ + ‖starDual G₀‖) := by
          rw [(by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹)]; gcongr; exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖g‖ + ‖g‖) := by
          gcongr
          · exact hG₀_norm.le
          · exact (norm_starDual_le G₀).trans hG₀_norm.le
      _ = ‖g‖ := by ring
  obtain ⟨Ω₁, Ω₂, hΩ_sub, hΩ_norm⟩ := exists_positiveLinearMap_sub_unital G hG_herm
  let ω₁ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (Ω₁.toLinearMap.comp inrLi.toLinearMap)
    fun a ha ↦ Ω₁.map_nonneg ((Unitization.inr_nonneg_iff ℂ).mpr ha)
  let ω₂ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (Ω₂.toLinearMap.comp inrLi.toLinearMap)
    fun a ha ↦ Ω₂.map_nonneg ((Unitization.inr_nonneg_iff ℂ).mpr ha)
  have hω₁_le : ‖(PositiveContinuousLinearMap.ofClass ω₁ : A →L[ℂ] ℂ)‖ ≤
      ‖(PositiveContinuousLinearMap.ofClass Ω₁ : A⁺¹ →L[ℂ] ℂ)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ by
      change ‖Ω₁ (a : A⁺¹)‖ ≤ _
      simpa [Unitization.norm_inr] using
        (PositiveContinuousLinearMap.ofClass Ω₁ : A⁺¹ →L[ℂ] ℂ).le_opNorm (a : A⁺¹)
  have hω₂_le : ‖(PositiveContinuousLinearMap.ofClass ω₂ : A →L[ℂ] ℂ)‖ ≤
      ‖(PositiveContinuousLinearMap.ofClass Ω₂ : A⁺¹ →L[ℂ] ℂ)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ by
      change ‖Ω₂ (a : A⁺¹)‖ ≤ _
      simpa [Unitization.norm_inr] using
        (PositiveContinuousLinearMap.ofClass Ω₂ : A⁺¹ →L[ℂ] ℂ).le_opNorm (a : A⁺¹)
  have hsub (a : A) : g a = ω₁ a - ω₂ a := (hG_inr a).symm.trans (hΩ_sub (a : A⁺¹))
  have hg_eq : g = (PositiveContinuousLinearMap.ofClass ω₁ : A →L[ℂ] ℂ) -
      (PositiveContinuousLinearMap.ofClass ω₂ : A →L[ℂ] ℂ) :=
    ContinuousLinearMap.ext hsub
  refine ⟨ω₁, ω₂, hsub, le_antisymm (by linarith [hω₁_le, hω₂_le, hΩ_norm, hG_norm_le]) ?_⟩
  rw [hg_eq]
  exact norm_sub_le _ _

/-- **Finite vector-functional representation of bounded functionals.** Every continuous linear
functional `f : StrongDual ℂ A` on a (possibly non-unital) complex $C^*$-algebra `A` is a finite
sum of matrix coefficients of `envelopingRep A`. -/
theorem exists_vector_sum_strongDual {A : Type u} [NonUnitalCStarAlgebra A]
    (f : StrongDual ℂ A) :
    ∃ (N : ℕ) (ξ η : Fin N → EnvelopingHilbert A),
      ∀ a : A, f a = ∑ i, ⟪η i, envelopingRep A a (ξ i)⟫_ℂ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let f₁ : StrongDual ℂ A := (2⁻¹ : ℂ) • (f + starDual f)
  let f₂ : StrongDual ℂ A := (-(2⁻¹ : ℂ) * Complex.I) • (f - starDual f)
  have hf₁_herm (a : A) : f₁ (star a) = star (f₁ a) := by
    simp only [f₁, smul_apply, add_apply, starDual_apply, star_star, star_smul, star_add,
      star_inv₀, star_ofNat]
    rw [add_comm]
  have hf₂_herm (a : A) : f₂ (star a) = star (f₂ a) := by
    change (-(2⁻¹ : ℂ) * Complex.I) * (f (star a) - star (f (star (star a)))) =
      star ((-(2⁻¹ : ℂ) * Complex.I) * (f a - star (f (star a))))
    rw [star_star, star_mul', star_sub, star_star]
    simp only [star_mul', star_neg, star_inv₀, star_ofNat, Complex.star_def, Complex.conj_I]
    ring
  obtain ⟨ω₁, ω₂, h₁, -⟩ := exists_positiveLinearMap_sub_of_isHermitian f₁ hf₁_herm
  obtain ⟨ω₃, ω₄, h₂, -⟩ := exists_positiveLinearMap_sub_of_isHermitian f₂ hf₂_herm
  obtain ⟨ξ₁, hξ₁, -⟩ := exists_vector_eq_positiveLinearMap ω₁
  obtain ⟨ξ₂, hξ₂, -⟩ := exists_vector_eq_positiveLinearMap ω₂
  obtain ⟨ξ₃, hξ₃, -⟩ := exists_vector_eq_positiveLinearMap ω₃
  obtain ⟨ξ₄, hξ₄, -⟩ := exists_vector_eq_positiveLinearMap ω₄
  refine ⟨4, ![ξ₁, ξ₂, ξ₃, ξ₄], ![ξ₁, -ξ₂, (-Complex.I) • ξ₃, Complex.I • ξ₄], fun a ↦ ?_⟩
  have hf_eq : f a = f₁ a + Complex.I * f₂ a := by
    simp only [f₁, f₂, smul_apply, add_apply, sub_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hf_eq, h₁ a, h₂ a, hξ₁ a, hξ₂ a, hξ₃ a, hξ₄ a, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_neg_left, inner_smul_left, map_neg, Complex.conj_I, neg_neg]
  ring

end JordanDecomposition

section EnvelopingDualExt

private lemma dense_range_toEnveloping_ultraweak (A : Type u) [NonUnitalCStarAlgebra A] :
    Dense (Set.range fun a : A ↦
      (⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (envelopingRep A a),
        VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩ :
        {T : TauCeti.ContinuousLinearMapUltraweak ℂ
          (EnvelopingHilbert A) (EnvelopingHilbert A) //
          T.toCLM ∈ envelopingVonNeumann A})) := by
  intro x
  let U := {T : TauCeti.ContinuousLinearMapUltraweak ℂ
      (EnvelopingHilbert A) (EnvelopingHilbert A) //
      T.toCLM ∈ envelopingVonNeumann A}
  have hind : IsInducing (Subtype.val : U → _) := ⟨rfl⟩
  rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage]
  have himg : (Subtype.val : U → _) '' (Set.range fun a : A ↦
      (⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (envelopingRep A a),
        VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩ : U)) =
      TauCeti.ContinuousLinearMapUltraweak.ofCLM '' Set.range (envelopingRep A) := by
    ext T
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨envelopingRep A a, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩
  rw [himg, closure_image_ultraweakOfCLM_envelopingRep A]
  exact ⟨x.val.toCLM, x.property, rfl⟩

/-- Any two ultraweakly continuous maps on `envelopingVonNeumann A` into a Hausdorff space that
agree on `toEnveloping A` coincide on all of `envelopingVonNeumann A`. -/
theorem eq_of_ultraweak_continuous_of_toEnveloping_eq (A : Type u) [NonUnitalCStarAlgebra A]
    {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {g₁ g₂ : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} → Z}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq : ∀ a : A,
      g₁ ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (envelopingRep A a),
        VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩ =
      g₂ ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (envelopingRep A a),
        VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩)
    (x : envelopingVonNeumann A) :
    g₁ ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : _ →L[ℂ] _), x.property⟩ =
      g₂ ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : _ →L[ℂ] _), x.property⟩ := by
  exact closure_minimal
    (by rintro _ ⟨a, rfl⟩; exact heq a)
    (isClosed_eq hg₁ hg₂)
    (dense_range_toEnveloping_ultraweak A
      ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : _ →L[ℂ] _), x.property⟩)

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- Finite-rank vector matrix-coefficient functional
$x \mapsto \sum_{i=0}^{N-1} \langle \eta_i, x \xi_i \rangle$ on `envelopingVonNeumann A`. -/
noncomputable def vectorMatrixCoeff {N : ℕ} (ξ η : Fin N → EnvelopingHilbert A) :
    StrongDual ℂ (envelopingVonNeumann A) :=
  ∑ i : Fin N,
    LinearMap.mkContinuous
      { toFun x := ⟪η i, (x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) (ξ i)⟫_ℂ
        map_add' x y := by simp [inner_add_right]
        map_smul' c x := by simp [inner_smul_right] }
      (‖η i‖ * ‖ξ i‖) fun x ↦ by
        calc ‖⟪η i, (x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) (ξ i)⟫_ℂ‖
          _ ≤ ‖η i‖ * ‖(x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) (ξ i)‖ :=
              norm_inner_le_norm _ _
          _ ≤ ‖η i‖ * (‖x‖ * ‖ξ i‖) := by
              gcongr; exact (x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A).le_opNorm (ξ i)
          _ = ‖η i‖ * ‖ξ i‖ * ‖x‖ := by ring

/-- Definitional evaluation of `vectorMatrixCoeff` on `envelopingVonNeumann A`. -/
theorem vectorMatrixCoeff_def {N : ℕ} (ξ η : Fin N → EnvelopingHilbert A)
    (x : envelopingVonNeumann A) :
    vectorMatrixCoeff ξ η x =
      ∑ i : Fin N, ⟪η i, (x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) (ξ i)⟫_ℂ := by
  simp [vectorMatrixCoeff]

@[simp, grind =]
theorem vectorMatrixCoeff_apply {N : ℕ} (ξ η : Fin N → EnvelopingHilbert A)
    (x : envelopingVonNeumann A) :
    vectorMatrixCoeff ξ η x =
      ∑ i : Fin N, ⟪η i, (x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) (ξ i)⟫_ℂ := by
  simp [vectorMatrixCoeff]

private lemma continuous_vectorMatrixCoeff_ultraweak {N : ℕ}
    (ξ η : Fin N → EnvelopingHilbert A) :
    Continuous fun x : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      vectorMatrixCoeff ξ η ⟨x.val.toCLM, x.property⟩ := by
  simp only [vectorMatrixCoeff_apply]
  have hterm (i : Fin N) :
      Continuous fun x : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
          (EnvelopingHilbert A) (EnvelopingHilbert A) //
          T.toCLM ∈ envelopingVonNeumann A} ↦
        ⟪η i, x.val.toCLM (ξ i)⟫_ℂ :=
    (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (ξ i) (η i)).comp
      (TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT.comp continuous_subtypeVal)
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin N))
    (by simpa using continuous_const) fun i s hi hs ↦ ?_
  refine (Continuous.add (hterm i) hs).congr fun x ↦ ?_
  exact (Finset.sum_insert hi (f := fun j : Fin N ↦ ⟪η j, x.val.toCLM (ξ j)⟫_ℂ)).symm

/-- Unique ultraweakly continuous extension
`envelopingDualExt f : StrongDual ℂ (envelopingVonNeumann A)` of a bounded linear functional
`f : StrongDual ℂ A` along `toEnveloping A`. -/
noncomputable def envelopingDualExt (f : StrongDual ℂ A) :
    StrongDual ℂ (envelopingVonNeumann A) :=
  vectorMatrixCoeff (exists_vector_sum_strongDual f).choose_spec.choose
    (exists_vector_sum_strongDual f).choose_spec.choose_spec.choose

/-- `envelopingDualExt f` extends `f` along `toEnveloping A`. -/
@[simp] theorem envelopingDualExt_toEnveloping (f : StrongDual ℂ A) (a : A) :
    envelopingDualExt f (toEnveloping A a) = f a := by
  rw [envelopingDualExt, vectorMatrixCoeff_apply]
  exact ((exists_vector_sum_strongDual f).choose_spec.choose_spec.choose_spec a).symm

/-- `envelopingDualExt f` is continuous on `envelopingVonNeumann A` in the ultraweak topology. -/
theorem continuous_envelopingDualExt_ultraweak (f : StrongDual ℂ A) :
    Continuous fun x : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      envelopingDualExt f ⟨x.val.toCLM, x.property⟩ := by
  dsimp only [envelopingDualExt]
  exact continuous_vectorMatrixCoeff_ultraweak _ _

/-- Uniqueness of `envelopingDualExt f`: any ultraweakly continuous map
`g : envelopingVonNeumann A → ℂ` extending `f` along `toEnveloping A` equals
`envelopingDualExt f`. -/
theorem eq_envelopingDualExt_of_ultraweak_continuous (f : StrongDual ℂ A)
    {g : envelopingVonNeumann A → ℂ}
    (hg_cont : Continuous fun x : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦ g ⟨x.val.toCLM, x.property⟩)
    (hg_ext : ∀ a : A, g (toEnveloping A a) = f a) (x : envelopingVonNeumann A) :
    g x = envelopingDualExt f x :=
  eq_of_ultraweak_continuous_of_toEnveloping_eq A hg_cont
    (continuous_envelopingDualExt_ultraweak f)
    (fun a ↦ (hg_ext a).trans (envelopingDualExt_toEnveloping f a).symm) x

/-- Whenever `f` is represented on `A` by a finite vector sum `∑ i, ⟪η i, π_u(a) (ξ i)⟫`, its
extension `envelopingDualExt f` is given by the same vector sum on all of
`envelopingVonNeumann A`. -/
theorem envelopingDualExt_eq_sum_of_forall_apply_eq {f : StrongDual ℂ A} {N : ℕ}
    {ξ η : Fin N → EnvelopingHilbert A}
    (hf : ∀ a : A, f a = ∑ i, ⟪η i, envelopingRep A a (ξ i)⟫_ℂ)
    (x : envelopingVonNeumann A) :
    envelopingDualExt f x =
      ∑ i, ⟪η i, (x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) (ξ i)⟫_ℂ :=
  (eq_envelopingDualExt_of_ultraweak_continuous f
    (continuous_vectorMatrixCoeff_ultraweak ξ η)
    (fun a ↦ by simpa using (hf a).symm) x).symm.trans (vectorMatrixCoeff_apply ξ η x)

@[simp] theorem envelopingDualExt_zero :
    envelopingDualExt (0 : StrongDual ℂ A) = 0 :=
  ContinuousLinearMap.ext fun x ↦
    (eq_envelopingDualExt_of_ultraweak_continuous (0 : StrongDual ℂ A)
      continuous_const (fun _ ↦ rfl) x).symm

@[simp] theorem envelopingDualExt_add (f₁ f₂ : StrongDual ℂ A) :
    envelopingDualExt (f₁ + f₂) = envelopingDualExt f₁ + envelopingDualExt f₂ :=
  ContinuousLinearMap.ext fun x ↦
    (eq_envelopingDualExt_of_ultraweak_continuous (f₁ + f₂)
      ((continuous_envelopingDualExt_ultraweak f₁).add
        (continuous_envelopingDualExt_ultraweak f₂))
      (fun a ↦ by simp) x).symm

@[simp] theorem envelopingDualExt_smul (c : ℂ) (f : StrongDual ℂ A) :
    envelopingDualExt (c • f) = c • envelopingDualExt f :=
  ContinuousLinearMap.ext fun x ↦
    (eq_envelopingDualExt_of_ultraweak_continuous (c • f)
      (continuous_const.mul (continuous_envelopingDualExt_ultraweak f))
      (fun a ↦ by simp) x).symm

/-- `envelopingDualExt` preserves operator norms: `‖envelopingDualExt f‖ = ‖f‖`. -/
@[simp] theorem norm_envelopingDualExt (f : StrongDual ℂ A) :
    ‖envelopingDualExt f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · have hx : x = 0 := norm_eq_zero.mp hx0.symm
      rw [hx, map_zero, norm_zero]
      positivity
    · let y : envelopingVonNeumann A := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hy_ball : (y : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) ∈
          (envelopingVonNeumann A : Set _) ∩ Metric.closedBall 0 1 := by
        refine ⟨y.property, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖y‖ ≤ 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      let U := {T : TauCeti.ContinuousLinearMapUltraweak ℂ
          (EnvelopingHilbert A) (EnvelopingHilbert A) //
          T.toCLM ∈ envelopingVonNeumann A}
      let S₀ : Set U := {T : U | T.val.toCLM ∈ envelopingRep A '' Metric.closedBall 0 1}
      have hind : IsInducing (Subtype.val : U → _) := ⟨rfl⟩
      have hy_cl : (⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM
          (y : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A), y.property⟩ : U) ∈ closure S₀ := by
        rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage]
        have himg : (Subtype.val : U → _) '' S₀ =
            TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
              (envelopingRep A '' Metric.closedBall 0 1) := by
          ext W
          constructor
          · rintro ⟨⟨⟨T⟩, _⟩, hTS, rfl⟩; exact ⟨T, hTS, rfl⟩
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨⟨_, VonNeumannAlgebra.subset_adjoin _ ⟨a, rfl⟩⟩, ⟨a, ha, rfl⟩, rfl⟩
        rw [himg, closure_image_ultraweakOfCLM_envelopingRep_closedBall A zero_le_one]
        exact ⟨(y : _ →L[ℂ] _), hy_ball, rfl⟩
      have hy_le : ‖envelopingDualExt f y‖ ≤ ‖f‖ := by
        refine closure_minimal ?_
          (isClosed_le (continuous_norm.comp (continuous_envelopingDualExt_ultraweak f))
            continuous_const) hy_cl
        rintro T ⟨a, ha, haT⟩
        have hTeq : (⟨T.val.toCLM, T.property⟩ : envelopingVonNeumann A) = toEnveloping A a :=
          Subtype.ext haT.symm
        change ‖envelopingDualExt f ⟨T.val.toCLM, T.property⟩‖ ≤ ‖f‖
        rw [hTeq, envelopingDualExt_toEnveloping]
        rw [Metric.mem_closedBall, dist_zero_right] at ha
        exact (f.le_opNorm a).trans (mul_le_of_le_one_right (norm_nonneg f) ha)
      have hx_eq : x = (‖x‖ : ℂ) • y := by
        have hsm : (‖x‖ : ℂ) • y = x := by
          dsimp [y]
          rw [smul_smul]
          have hxx : (‖x‖ : ℝ) * (‖x‖ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
          change ((‖(x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)‖ : ℝ) *
              (‖(x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)‖ : ℝ)⁻¹) • x = x
          rw [show ‖(x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)‖ = ‖x‖ from rfl,
            hxx, one_smul]
        exact hsm.symm
      calc ‖envelopingDualExt f x‖ = ‖(‖x‖ : ℂ) • envelopingDualExt f y‖ := by
            conv_lhs => rw [hx_eq, map_smul]
        _ = ‖x‖ * ‖envelopingDualExt f y‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
        _ ≤ ‖f‖ * ‖x‖ := by nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (envelopingDualExt f)) fun a ↦ ?_
    calc ‖f a‖ = ‖envelopingDualExt f (toEnveloping A a)‖ := by rw [envelopingDualExt_toEnveloping]
      _ ≤ ‖envelopingDualExt f‖ * ‖toEnveloping A a‖ := (envelopingDualExt f).le_opNorm _
      _ = ‖envelopingDualExt f‖ * ‖a‖ := by rw [norm_toEnveloping]

end EnvelopingDualExt

end FunctionalRealization

end CStarAlgebra
