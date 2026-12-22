module

public import Mathlib.FieldTheory.TranscendentalSeparable
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint
public import TauCeti.FieldTheory.FunctionField.Elliptic.Basic
public import TauCeti.FieldTheory.FunctionField.Gonality.Basic
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Basic

import TauCeti.FieldTheory.FunctionField.Consequences.Conic
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Consequences.SeparatingElement
import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RegularDifferential
import TauCeti.FieldTheory.FunctionField.PlaneCurve.KleinQuartic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.RatFunc.Map

/-!
# Gonality, Separating Gonality, and Low-Genus Classification of Function Fields

Gonality and separable gonality for field extensions and one-variable algebraic function fields over
`TauCeti`: bounded-gonality predicates, minimal extension-degree invariants (`0` iff not a
(separably generated) function field), semilinear invariance, tower and constant-extension bounds,
divisorial `TFAE` characterizations, Riemann--Roch and Frobenius--Clifford bounds, low-gonality
classifications, Max Noether's quadratic canonical rank `dim_k(L(W)^2) = 2 g - 1`, and curve
witnesses over `ℚ` at `(g, γ) = (0, 1)`, `(0, 2)`, `(3, 2)`, and `(3, 3)`.

## Main declarations

* `TauCeti.HasGonalityAtMost`, `TauCeti.HasSeparableGonalityAtMost`, `TauCeti.separableGonality`,
  `TauCeti.gonality_le_tfae`, `TauCeti.gonality_eq_one_tfae`,
  `TauCeti.isHyperellipticFunctionField_iff_separableGonality_eq_two`,
  `TauCeti.linearlyEquivalent_and_finrank_mul_self_canonical_of_finrank_eq_two`,
  `TauCeti.PointlessConicModel.rat_witness`, `TauCeti.SepticHyperelliptic.rat_witness`,
  `TauCeti.KleinQuarticModel.rat_witness`.
-/

public section
noncomputable section
open _root_.Polynomial
open scoped _root_.IntermediateField

namespace TauCeti
open AlgebraicGeometry

section Definitions
variable (k F : Type*) [Field k] [Field F] [Algebra k F]
/-- `F / k` is *at most `d`-gonal* if some transcendental `x : F` has finite `[F : k(x)] ≤ d`. -/
def HasGonalityAtMost (d : ℕ) : Prop :=
  ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧ Module.finrank k⟮x⟯ F ≤ d

/-- `F / k` is *separably at most `d`-gonal* if some separating `x : F` has `[F : k(x)] ≤ d`. -/
def HasSeparableGonalityAtMost (d : ℕ) : Prop := ∃ x : F, Transcendental k x ∧
  FiniteDimensional k⟮x⟯ F ∧ Algebra.IsSeparable k⟮x⟯ F ∧ Module.finrank k⟮x⟯ F ≤ d

/-- The *separable gonality* `γ_sep(F / k)` of `F / k`, `0` when not separably generated. -/
def separableGonality : ℕ := sInf {n : ℕ | ∃ x : F, Transcendental k x ∧
  FiniteDimensional k⟮x⟯ F ∧ Algebra.IsSeparable k⟮x⟯ F ∧ Module.finrank k⟮x⟯ F = n}

/-- Definitional unfolding of `separableGonality`. -/
theorem separableGonality_def : separableGonality k F = sInf {n : ℕ | ∃ x : F, Transcendental k x ∧
    FiniteDimensional k⟮x⟯ F ∧ Algebra.IsSeparable k⟮x⟯ F ∧ Module.finrank k⟮x⟯ F = n} := (rfl)
variable {k F}
/-- Simp characterization of `HasGonalityAtMost k F d`. -/
@[simp, grind =] theorem hasGonalityAtMost_iff {d : ℕ} : HasGonalityAtMost k F d ↔
    ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧ Module.finrank k⟮x⟯ F ≤ d := (Iff.rfl)

/-- Simp characterization of `HasSeparableGonalityAtMost k F d`. -/
@[simp, grind =] theorem hasSeparableGonalityAtMost_iff {d : ℕ} :
    HasSeparableGonalityAtMost k F d ↔ ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧
      Algebra.IsSeparable k⟮x⟯ F ∧ Module.finrank k⟮x⟯ F ≤ d := (Iff.rfl)
end Definitions

section BasicProperties
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-- Every `d` satisfying `HasGonalityAtMost k F d` satisfies `1 ≤ d`. -/
theorem HasGonalityAtMost.one_le {d : ℕ} (hd : HasGonalityAtMost k F d) : 1 ≤ d := by
  obtain ⟨_, -, hfin, hle⟩ := hd; let _ := hfin; exact Module.finrank_pos.trans_le hle

/-- Every separating parameter is a transcendental parameter. -/
theorem HasSeparableGonalityAtMost.hasGonalityAtMost {d : ℕ}
    (hd : HasSeparableGonalityAtMost k F d) : HasGonalityAtMost k F d :=
  let ⟨x, hx, hfin, _, hle⟩ := hd; ⟨x, hx, hfin, hle⟩

/-- Monotonicity of `HasGonalityAtMost` in the degree bound. -/
theorem HasGonalityAtMost.mono {d₁ d₂ : ℕ} (hd : HasGonalityAtMost k F d₁) (h : d₁ ≤ d₂) :
    HasGonalityAtMost k F d₂ := let ⟨x, hx, hfin, hle⟩ := hd; ⟨x, hx, hfin, hle.trans h⟩

/-- Monotonicity of `HasSeparableGonalityAtMost` in the degree bound. -/
theorem HasSeparableGonalityAtMost.mono {d₁ d₂ : ℕ} (hd : HasSeparableGonalityAtMost k F d₁)
    (h : d₁ ≤ d₂) : HasSeparableGonalityAtMost k F d₂ :=
  let ⟨x, hx, hfin, hsep, hle⟩ := hd; ⟨x, hx, hfin, hsep, hle.trans h⟩

/-- The defining degree set of `gonality k F` is nonempty iff `IsFunctionField k F`. -/
theorem nonempty_gonalityDegreeSet_iff :
    {n : ℕ | ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧
      Module.finrank k⟮x⟯ F = n}.Nonempty ↔ IsFunctionField k F :=
  ⟨fun ⟨_, x, hx, hfin, _⟩ ↦ by let _ := hfin; exact .of_finiteDimensional_adjoin hx, fun hF ↦
    let ⟨x, hx⟩ := hF.exists_transcendental; ⟨_, x, hx, hF.finiteDimensional_adjoin hx, rfl⟩⟩

/-- Definitional characterization of `TauCeti.gonality` via finite-degree transcendental
parameters. -/
theorem gonality_def (k F : Type*) [Field k] [Field F] [Algebra k F] :
    gonality k F = sInf {n : ℕ | ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧
      Module.finrank k⟮x⟯ F = n} := by
  by_cases hF : IsFunctionField k F
  · obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF
    refine le_antisymm ?_ (Nat.sInf_le ⟨x, hx, hF.finiteDimensional_adjoin hx, hrank⟩)
    exact le_csInf (nonempty_gonalityDegreeSet_iff.mpr hF) fun n ⟨y, hy, _, hyr⟩ ↦
      hyr ▸ gonality_le_finrank_adjoin hy
  · have h0 : gonality k F = 0 := by have := mt gonality_pos_iff.mp hF; omega
    rw [h0, Set.not_nonempty_iff_eq_empty.mp (mt nonempty_gonalityDegreeSet_iff.mp hF),
      Nat.sInf_empty]

/-- For an algebraic function field `F / k`, `HasGonalityAtMost k F d ↔ gonality k F ≤ d`. -/
theorem hasGonalityAtMost_iff_gonality_le (hF : IsFunctionField k F) {d : ℕ} :
    HasGonalityAtMost k F d ↔ gonality k F ≤ d :=
  ⟨fun ⟨_, hx, _, hle⟩ ↦ (gonality_le_finrank_adjoin hx).trans hle, fun hle ↦
    let ⟨x, hx, heq⟩ := exists_finrank_adjoin_eq_gonality hF
    ⟨x, hx, hF.finiteDimensional_adjoin hx, heq ▸ hle⟩⟩

/-- `F / k` is a separably generated function field iff it has a finite separating parameter. -/
theorem isFunctionField_and_isSeparablyGenerated_iff :
    (IsFunctionField k F ∧ Algebra.IsSeparablyGenerated k F) ↔
      ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧ Algebra.IsSeparable k⟮x⟯ F := by
  refine ⟨fun ⟨hF, ⟨s, hs, hsep⟩⟩ ↦ ?_, fun ⟨x, hx, hfin, hsep⟩ ↦ ?_⟩
  · have hcard : Cardinal.mk s = 1 := hs.cardinalMk_eq_trdeg.trans hF.trdeg_eq_one
    obtain ⟨⟨x, hxs⟩⟩ := Cardinal.mk_ne_zero_iff.mp (hcard.symm ▸ one_ne_zero)
    have hsub : Subsingleton s := Cardinal.le_one_iff_subsingleton.mp hcard.le
    have hs_eq : s = {x} := Set.ext fun y ↦
      ⟨fun hy ↦ congrArg Subtype.val (hsub.elim ⟨y, hy⟩ ⟨x, hxs⟩), fun hy ↦ hy ▸ hxs⟩
    subst hs_eq; have hx : Transcendental k x := hs.1.transcendental ⟨x, rfl⟩
    exact ⟨x, hx, hF.finiteDimensional_adjoin hx, hsep⟩
  · let _ := hfin; refine ⟨.of_finiteDimensional_adjoin hx, ⟨{x}, ?_, hsep⟩⟩
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
      algebraicIndependent_singleton_iff ⟨x, rfl⟩, Subtype.range_val,
      ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨hx, Algebra.IsAlgebraic.of_finite k⟮x⟯ F⟩

/-- Nonemptiness of the separating degree set iff `IsFunctionField k F` and separably generated. -/
theorem nonempty_separableGonalityDegreeSet_iff :
    {n : ℕ | ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧
      Algebra.IsSeparable k⟮x⟯ F ∧ Module.finrank k⟮x⟯ F = n}.Nonempty ↔
      IsFunctionField k F ∧ Algebra.IsSeparablyGenerated k F := by
  rw [isFunctionField_and_isSeparablyGenerated_iff]
  exact ⟨fun ⟨_, x, hx, hf, hs, _⟩ ↦ ⟨x, hx, hf, hs⟩, fun ⟨x, hx, hf, hs⟩ ↦ ⟨_, x, hx, hf, hs, rfl⟩⟩

/-- Attainment of `separableGonality k F` by a separating transcendental parameter. -/
theorem exists_transcendental_isSeparable_finrank_eq_separableGonality (hF : IsFunctionField k F)
    [Algebra.IsSeparablyGenerated k F] : ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F ∧
      Algebra.IsSeparable k⟮x⟯ F ∧ Module.finrank k⟮x⟯ F = separableGonality k F :=
  Nat.sInf_mem (nonempty_separableGonalityDegreeSet_iff.mpr ⟨hF, inferInstance⟩)

/-- `1 ≤ separableGonality k F` iff `F / k` is a separably generated function field. -/
@[simp, grind =] theorem one_le_separableGonality_iff :
    1 ≤ separableGonality k F ↔ IsFunctionField k F ∧ Algebra.IsSeparablyGenerated k F :=
  ⟨fun h1 ↦ by_contra fun h ↦ by
    rw [separableGonality_def,
      Set.not_nonempty_iff_eq_empty.mp (mt nonempty_separableGonalityDegreeSet_iff.mp h),
      Nat.sInf_empty] at h1; omega,
  fun ⟨hF, _⟩ ↦ by
    obtain ⟨_, -, hf, -, heq⟩ := exists_transcendental_isSeparable_finrank_eq_separableGonality hF
    let _ := hf; exact heq ▸ Module.finrank_pos⟩

/-- `separableGonality k F = 0` iff `F / k` is not a separably generated function field. -/
@[simp, grind =] theorem separableGonality_eq_zero_iff :
    separableGonality k F = 0 ↔ ¬ (IsFunctionField k F ∧ Algebra.IsSeparablyGenerated k F) := by
  rw [← one_le_separableGonality_iff]; omega

/-- In a function field `F / k`, `separableGonality k F ≤ [F : k(y)]` for separating `y : F`. -/
theorem separableGonality_le_finrank (hF : IsFunctionField k F) {y : F} (hy : Transcendental k y)
    [Algebra.IsSeparable k⟮y⟯ F] : separableGonality k F ≤ Module.finrank k⟮y⟯ F :=
  Nat.sInf_le ⟨y, hy, hF.finiteDimensional_adjoin hy, inferInstance, rfl⟩

/-- For a separably generated function field, `HasSeparableGonalityAtMost k F d ↔ γ_sep ≤ d`. -/
theorem hasSeparableGonalityAtMost_iff_separableGonality_le (hF : IsFunctionField k F)
    [Algebra.IsSeparablyGenerated k F] {d : ℕ} :
    HasSeparableGonalityAtMost k F d ↔ separableGonality k F ≤ d :=
  ⟨fun ⟨_, hx, _, hs, hle⟩ ↦ by let _ := hs; exact (separableGonality_le_finrank hF hx).trans hle,
    fun hle ↦ let ⟨x, hx, hf, hs, heq⟩ :=
      exists_transcendental_isSeparable_finrank_eq_separableGonality hF; ⟨x, hx, hf, hs, heq ▸ hle⟩⟩

/-- Whenever `F / k` is separably generated, `gonality k F ≤ separableGonality k F`. -/
theorem gonality_le_separableGonality [Algebra.IsSeparablyGenerated k F] :
    gonality k F ≤ separableGonality k F := by
  by_cases hF : IsFunctionField k F
  · obtain ⟨x, hx, _, _, heq⟩ := exists_transcendental_isSeparable_finrank_eq_separableGonality hF
    exact (gonality_le_finrank_adjoin hx).trans heq.le
  · have h0 : gonality k F = 0 := by have := mt gonality_pos_iff.mp hF; omega
    simp [h0]

/-- In characteristic zero, `separableGonality k F = gonality k F` unconditionally. -/
@[simp] theorem separableGonality_eq_gonality [CharZero k] :
    separableGonality k F = gonality k F := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  rw [separableGonality_def, gonality_def]; congr 1; ext n
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨fun ⟨hf, _, hr⟩ ↦ ⟨hf, hr⟩, ?_⟩
  rintro ⟨hfin, hr⟩; let _ := hfin; exact ⟨hfin, inferInstance, hr⟩
end BasicProperties

section SemilinearAndSubextension
private lemma semilinear_adjoin_transfer {k k' F F' : Type*} [Field k] [Field k'] [Field F]
    [Field F'] [Algebra k F] [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) {x : F} (hx : Transcendental k x) :
    Transcendental k' (τ x) ∧ (FiniteDimensional k⟮x⟯ F ↔ FiniteDimensional k'⟮τ x⟯ F') ∧
      Module.finrank k'⟮τ x⟯ F' = Module.finrank k⟮x⟯ F ∧
      (Algebra.IsSeparable k⟮x⟯ F ↔ Algebra.IsSeparable k'⟮τ x⟯ F') := by
  have hx' : Transcendental k' (τ x) := fun ⟨p, hp0, hp⟩ ↦ hx ⟨p.map (σ.symm : k' →+* k),
    (Polynomial.map_ne_zero_iff σ.symm.injective).mpr hp0, τ.injective <| by
      rw [map_zero, ← hp, aeval_def, aeval_def, eval₂_map]
      have hf : (τ : F →+* F').comp ((algebraMap k F).comp (σ.symm : k' →+* k)) =
          algebraMap k' F' := RingHom.ext fun c ↦ by simp [h]
      exact (hom_eval₂ p _ _ x).trans (by rw [hf])⟩
  let φ := _root_.RatFunc.algEquivOfTranscendental x hx
  let φ' := _root_.RatFunc.algEquivOfTranscendental (τ x) hx'
  let e : k⟮x⟯ ≃+* k'⟮τ x⟯ := φ.symm.toRingEquiv.trans
    ((TauCeti.RatFunc.mapRingEquiv σ).trans φ'.toRingEquiv)
  let f₁ := ((algebraMap k'⟮τ x⟯ F').comp (e : k⟮x⟯ →+* k'⟮τ x⟯)).comp φ.toRingEquiv.toRingHom
  let f₂ := ((τ : F →+* F').comp (algebraMap k⟮x⟯ F)).comp φ.toRingEquiv.toRingHom
  have he : (algebraMap k'⟮τ x⟯ F').comp (e : k⟮x⟯ →+* k'⟮τ x⟯) =
      (τ : F →+* F').comp (algebraMap k⟮x⟯ F) := by
    have h1 : f₁ = f₂ := IsFractionRing.ringHom_ext (A := k[X]) fun p ↦ RingHom.congr_fun
      (ringHom_ext (f := f₁.comp (algebraMap k[X] (_root_.RatFunc k)))
        (g := f₂.comp (algebraMap k[X] (_root_.RatFunc k))) (fun c ↦ by
          change (φ' (TauCeti.RatFunc.mapRingEquiv σ
              (φ.symm (φ (algebraMap k[X] (_root_.RatFunc k) (C c))))) : F') =
            τ ((φ (algebraMap k[X] (_root_.RatFunc k) (C c)) : k⟮x⟯) : F)
          rw [AlgEquiv.symm_apply_apply, TauCeti.RatFunc.mapRingEquiv_algebraMap, map_C,
            _root_.RatFunc.algEquivOfTranscendental_algebraMap,
            _root_.RatFunc.algEquivOfTranscendental_algebraMap, aeval_C, aeval_C]
          exact (h c).symm) (by simp [f₁, f₂, e, φ, φ'])) p
    exact RingHom.ext fun z ↦ by simpa [f₁, f₂] using RingHom.congr_fun h1 (φ.symm z)
  have he' : (algebraMap k⟮x⟯ F).comp (e.symm : k'⟮τ x⟯ →+* k⟮x⟯) =
      (τ.symm : F' →+* F).comp (algebraMap k'⟮τ x⟯ F') :=
    RingHom.ext fun z ↦ τ.injective (by
      simpa [RingHom.comp_apply] using (RingHom.congr_fun he (e.symm z)).symm)
  exact ⟨hx', ⟨fun _ ↦ Module.Finite.of_equiv_equiv e τ he,
      fun _ ↦ Module.Finite.of_equiv_equiv e.symm τ.symm he'⟩,
    (Algebra.finrank_eq_of_equiv_equiv e τ he).symm, Algebra.IsSeparable.iff_of_equiv_equiv e τ he⟩

/-- Semilinear field isomorphisms `(σ, τ)` preserve separable gonality. -/
theorem separableGonality_eq_of_ringEquiv {k k' F F' : Type*} [Field k] [Field k'] [Field F]
    [Field F'] [Algebra k F] [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) :
    separableGonality k' F' = separableGonality k F := by
  have hsymm (c') : τ.symm (algebraMap k' F' c') = algebraMap k F (σ.symm c') :=
    τ.injective (by simp [h])
  rw [separableGonality_def, separableGonality_def]; congr 1; ext n
  exact ⟨fun ⟨y, hy, hf, hs, hr⟩ ↦ by
      obtain ⟨hx, hd, hk, hsp⟩ := semilinear_adjoin_transfer σ.symm τ.symm hsymm hy
      exact ⟨τ.symm y, hx, hd.mp hf, hsp.mp hs, hk.trans hr⟩,
    fun ⟨x, hx, hf, hs, hr⟩ ↦ by
      obtain ⟨hx', hd, hk, hsp⟩ := semilinear_adjoin_transfer σ τ h hx
      exact ⟨τ x, hx', hd.mp hf, hsp.mp hs, hk.trans hr⟩⟩

/-- Any `k`-algebra isomorphism `e : F ≃ₐ[k] F'` preserves separable gonality. -/
theorem separableGonality_eq_of_algEquiv {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') :
    separableGonality k F' = separableGonality k F :=
  separableGonality_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv fun c ↦ e.commutes c

private lemma tower_adjoin_transfer {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F] [FiniteDimensional E F]
    {x : E} (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ E] :
    Transcendental k (algebraMap E F x) ∧
      Module.finrank k⟮algebraMap E F x⟯ F = Module.finrank E F * Module.finrank k⟮x⟯ E ∧
      (Algebra.IsSeparable E F → Algebra.IsSeparable k⟮x⟯ E →
        Algebra.IsSeparable k⟮algebraMap E F x⟯ F) := by
  let f : k⟮x⟯ →ₐ[k] F := (IsScalarTower.toAlgHom k E F).comp k⟮x⟯.val
  have hrange : f.fieldRange = k⟮algebraMap E F x⟯ :=
    SetLike.coe_injective (IntermediateField.range_algebraMap_adjoin_simple x)
  let e : k⟮x⟯ ≃+* k⟮algebraMap E F x⟯ :=
    (f.equivFieldRange.trans (IntermediateField.equivOfEq hrange)).toRingEquiv
  have he : (algebraMap k⟮algebraMap E F x⟯ F).comp (e : k⟮x⟯ →+* k⟮algebraMap E F x⟯) =
      (RingEquiv.refl F : F →+* F).comp (algebraMap k⟮x⟯ F) :=
    RingHom.ext fun z ↦ by simpa [e, f] using (IsScalarTower.algebraMap_apply k⟮x⟯ E F z).symm
  refine ⟨(transcendental_algebraMap_iff (algebraMap E F).injective).mpr hx, ?_, fun hEF hkxE ↦ ?_⟩
  · rw [← Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl F) he,
      ← Module.finrank_mul_finrank k⟮x⟯ E F, Nat.mul_comm]
  · let _ := hEF; let _ := hkxE; have _ := Algebra.IsSeparable.trans k⟮x⟯ E F
    exact Algebra.IsSeparable.of_equiv_equiv e (RingEquiv.refl F) he

/-- **Tower subextension bound for separable gonality**: for finite separable `F / E` over
separably generated `E / k` with `IsFunctionField k F`, `γ_sep(F / k) ≤ [F : E] * γ_sep(E / k)`. -/
theorem separableGonality_le_finrank_mul_separableGonality {k E F : Type*} [Field k] [Field E]
    [Field F] [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [FiniteDimensional E F] [Algebra.IsSeparable E F] [Algebra.IsSeparablyGenerated k E]
    (hF : IsFunctionField k F) :
    separableGonality k F ≤ Module.finrank E F * separableGonality k E := by
  have hE : IsFunctionField k E := hF.of_isAlgebraic_top
  obtain ⟨x, hx, hfinE, hsepE, hrankE⟩ :=
    exists_transcendental_isSeparable_finrank_eq_separableGonality hE
  let _ := hfinE; obtain ⟨hxF, hdegF, hsepF⟩ := tower_adjoin_transfer (F := F) hx
  let _ := hsepF inferInstance hsepE
  exact (separableGonality_le_finrank hF hxF).trans (by rw [hdegF, hrankE])
end SemilinearAndSubextension

section DivisorialRiemannRoch
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-- Over an exact constant field, every divisor `D` with `2 ≤ D.dim` satisfies `1 ≤ D.degree`. -/
theorem one_le_degree_of_two_le_dim (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {D : Divisor k F} (hD : 2 ≤ D.dim) : 1 ≤ D.degree := by
  have hle := Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
  rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex] at hle; omega

/-- **Divisorial `TFAE` for bounded gonality**: over an exact constant field, for `1 ≤ d`,
`(1) gonality k F ≤ d`, `(2) ∃ D, D.degree ≤ d ∧ 2 ≤ D.dim`, and
`(3) ∃ D ≥ 0, 1 ≤ D.degree ≤ d ∧ 2 ≤ D.dim` are equivalent. -/
theorem gonality_le_tfae (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {d : ℕ}
    (hd : 1 ≤ d) : List.TFAE [gonality k F ≤ d, ∃ D : Divisor k F, D.degree ≤ d ∧ 2 ≤ D.dim,
      ∃ D : Divisor k F, 0 ≤ D ∧ 1 ≤ D.degree ∧ D.degree ≤ d ∧ 2 ≤ D.dim] := by
  tfae_have 1 → 3 := fun hgon ↦ by
    obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF
    let _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
    let u : Fˣ := Units.mk0 x hx.ne_zero
    have hdeg : (Divisor.poles hF u).degree = (Module.finrank k⟮x⟯ F : ℤ) :=
      Divisor.degree_poles hF u hx
    refine ⟨Divisor.poles hF u, Divisor.poles_nonneg hF u, ?_, ?_,
      by simpa using le_dim_zsmul_poles hF u hx (n := 2) (m := 1) (by omega)⟩
    · rw [hdeg]; exact_mod_cast (le_min Module.finrank_pos hd).trans (min_le_left _ _)
    · rw [hdeg, hrank]; exact_mod_cast hgon
  tfae_have 3 → 2 := fun ⟨D, _, _, hle, hdim⟩ ↦ ⟨D, hle, hdim⟩
  tfae_have 2 → 1 := fun ⟨D, hdeg, hdim⟩ ↦ by
    obtain ⟨B, hBeff, hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp
      ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
    have hBdeg : B.degree ≤ d := by rwa [← Divisor.degree_eq_of_linearlyEquivalent hF hlin]
    have hBdim : 2 ≤ B.dim := by rwa [← Divisor.dim_eq_of_linearlyEquivalent hF hlin]
    obtain ⟨x, hxB, hx⟩ := Divisor.exists_mem_riemannRochSpace_transcendental hF hex hBdim
    have hrank_le : (Module.finrank k⟮x⟯ F : ℤ) ≤ d :=
      (Divisor.finrank_adjoin_le_degree_of_mem_riemannRochSpace hF hBeff hxB).trans hBdeg
    exact (gonality_le_finrank_adjoin hx).trans (by exact_mod_cast hrank_le)
  tfae_finish

/-- Over an exact constant field and `1 ≤ d`, `γ ≤ d ↔ ∃ D, D.degree ≤ d ∧ 2 ≤ D.dim`. -/
theorem gonality_le_iff_exists_divisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {d : ℕ} (hd : 1 ≤ d) : gonality k F ≤ d ↔ ∃ D : Divisor k F, D.degree ≤ d ∧ 2 ≤ D.dim :=
  (gonality_le_tfae hF hex hd).out 1 2

/-- Over an exact constant field and `1 ≤ d`, `γ ≤ d ↔ ∃ D ≥ 0, 1 ≤ D.degree ≤ d ∧ 2 ≤ D.dim`. -/
theorem gonality_le_iff_exists_effective_divisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {d : ℕ} (hd : 1 ≤ d) : gonality k F ≤ d ↔
      ∃ D : Divisor k F, 0 ≤ D ∧ 1 ≤ D.degree ∧ D.degree ≤ d ∧ 2 ≤ D.dim :=
  (gonality_le_tfae hF hex hd).out 1 3

/-- Over an exact constant field, `gonality k F` is attained by `D ≥ 0` with `2 ≤ D.dim`. -/
theorem exists_divisor_two_le_dim_and_degree_eq_gonality (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ D : Divisor k F, 0 ≤ D ∧ 2 ≤ D.dim ∧ D.degree = gonality k F := by
  obtain ⟨D, hDeff, hpos, hle, hdim⟩ :=
    (gonality_le_iff_exists_effective_divisor hF hex (gonality_pos hF)).mp le_rfl
  have hgon := (gonality_le_iff_exists_divisor hF hex (d := D.degree.toNat) (by omega)).mpr
    ⟨D, by omega, hdim⟩
  exact ⟨D, hDeff, hdim, by omega⟩

/-- **Place Riemann--Roch gonality bound**: `gonality k F ≤ (genus k F + 1) * P.degree`. -/
theorem gonality_le_genus_add_one_mul_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) :
    gonality k F ≤ (genus k F + 1) * P.degree := by
  have hP : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
  let D : Divisor k F := (genus k F + 1) • WeilDivisor.ofPoint P
  have hdeg : D.degree = ((genus k F + 1) * P.degree : ℕ) := by
    rw [map_nsmul, Divisor.degree_ofPoint, nsmul_eq_mul, Nat.cast_mul]
  have hR := Divisor.degree_add_one_sub_genus_le_dim hF D
  have hle : (genus k F + 1 : ℤ) ≤ (genus k F + 1 : ℤ) * P.degree :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hP)
  rw [hdeg] at hR; push_cast at hR
  exact (gonality_le_iff_exists_divisor hF hex (Nat.mul_pos (by omega) hP)).mpr
    ⟨D, hdeg.le, by omega⟩

/-- Specialization of `gonality_le_genus_add_one` at a rational place `P.degree = 1`. -/
theorem gonality_le_genus_add_one_of_place_degree_eq_one (hF : IsFunctionField k F)
    {P : Place k F} (hP : P.degree = 1) : gonality k F ≤ genus k F + 1 :=
  have hdeg : Divisor.degree (WeilDivisor.ofPoint P : Divisor k F) = 1 := by
    rw [Divisor.degree_ofPoint, hP]; rfl
  gonality_le_genus_add_one hF (isIntegrallyClosedIn_of_exists_divisor_degree_eq_one ⟨_, hdeg⟩) hdeg

/-- Over an exact perfect constant field, `2 ≤ g` gives `γ(F / k) ≤ γ_sep(F / k) ≤ 2 g - 2`. -/
theorem separableGonality_le_two_mul_genus_sub_two [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) :
    gonality k F ≤ separableGonality k F ∧ separableGonality k F ≤ 2 * genus k F - 2 := by
  let _ := hF.essFiniteType
  obtain ⟨x, hx, hsep, hle⟩ := hF.exists_transcendental_and_isSeparable_adjoin_and_finrank_le hex hg
  let _ := hsep
  exact ⟨gonality_le_separableGonality, (separableGonality_le_finrank hF hx).trans hle⟩

/-- **Constant-extension comparison bound for separable gonality**:
`separableGonality k' F' ≤ separableGonality k F`. -/
theorem separableGonality_le_of_linearDisjoint {k' F' : Type*} [Field k'] [Field F'] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : IsFunctionField k F) [Algebra.IsSeparablyGenerated k F]
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F k' F' = ⊤) :
    Algebra.IsSeparablyGenerated k' F' ∧ separableGonality k' F' ≤ separableGonality k F := by
  have hF' := hF.of_constantCompositum_eq_top_of_linearDisjoint H h
  obtain ⟨x, hx, hf, hs, hrank⟩ := exists_transcendental_isSeparable_finrank_eq_separableGonality hF
  let _ := hf; let _ := hs; have hx' := H.transcendental_algebraMap hx
  have hsep_img := isSeparable_adjoin_image_of_constantCompositum_eq_top (k := k) (S := {x}) h
  rw [Set.image_singleton] at hsep_img; let _ := hsep_img
  exact ⟨(isFunctionField_and_isSeparablyGenerated_iff.mpr
      ⟨algebraMap F F' x, hx', hF'.finiteDimensional_adjoin hx', hsep_img⟩).2,
    (separableGonality_le_finrank hF' hx').trans
      (by rw [finrank_over_adjoin_simple_eq_of_linearDisjoint H h x, hrank])⟩
end DivisorialRiemannRoch

section LowGonality
/-- The rational function field `RatFunc k` has separable gonality `1` over every field `k`. -/
@[simp] theorem separableGonality_ratFunc (k : Type*) [Field k] :
    separableGonality k (_root_.RatFunc k) = 1 := by
  have hF := IsFunctionField.ratFunc k; have hX := _root_.RatFunc.transcendental_X (K := k)
  have hsepX : Algebra.IsSeparable k⟮(_root_.RatFunc.X : _root_.RatFunc k)⟯ (_root_.RatFunc k) := by
    rw [_root_.RatFunc.adjoin_X]
    exact Algebra.IsSeparable.of_equiv_equiv (IntermediateField.topEquiv (F := k)).symm.toRingEquiv
      (RingEquiv.refl _) (RingHom.ext fun _ ↦ rfl)
  have hle := separableGonality_le_finrank hF hX
  rw [_root_.RatFunc.adjoin_X, IntermediateField.finrank_top] at hle
  have hge := one_le_separableGonality_iff.mpr ⟨hF,
    (isFunctionField_and_isSeparablyGenerated_iff.mpr
      ⟨_, hX, hF.finiteDimensional_adjoin hX, hsepX⟩).2⟩
  omega

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-- **4-way `TFAE` for gonality one and rationality**: in a function field `F / k`,
`(1) gonality k F = 1`, `(2) separableGonality k F = 1`, `(3) Nonempty (F ≃ₐ[k] RatFunc k)`, and
`(4) genus k F = 0 ∧ ∃ D : Divisor k F, D.degree = 1` are equivalent. -/
theorem gonality_eq_one_tfae (hF : IsFunctionField k F) :
    List.TFAE [gonality k F = 1, separableGonality k F = 1, Nonempty (F ≃ₐ[k] _root_.RatFunc k),
      genus k F = 0 ∧ ∃ D : Divisor k F, D.degree = 1] := by
  tfae_have 1 → 3 := fun hgon ↦ by
    obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF
    let _ := hF.finiteDimensional_adjoin hx
    exact ⟨((_root_.RatFunc.algEquivOfTranscendental x hx).trans ((IntermediateField.equivOfEq
      (IntermediateField.finrank_eq_one_iff_eq_top.mp (hrank.trans hgon))).trans
        IntermediateField.topEquiv)).symm⟩
  tfae_have 3 → 2 := fun ⟨e⟩ ↦ by
    rw [separableGonality_eq_of_algEquiv e.symm, separableGonality_ratFunc]
  tfae_have 2 → 1 := fun hsep ↦ by
    have _ : Algebra.IsSeparablyGenerated k F := (one_le_separableGonality_iff.mp (by omega)).2
    have hle := gonality_le_separableGonality (k := k) (F := F)
    have hge := gonality_pos hF; omega
  tfae_have 3 → 4 := fun ⟨e⟩ ↦ by
    have hc (c : k) : e.symm.toRingEquiv (algebraMap k (_root_.RatFunc k) c) =
        algebraMap k F (RingEquiv.refl k c) := e.symm.commutes c
    refine ⟨(genus_eq_of_ringEquiv (RingEquiv.refl k) e.symm.toRingEquiv hc).trans
        (genus_ratFunc k),
      Finsupp.domCongr (Place.equivOfRingEquiv (RingEquiv.refl k) e.symm.toRingEquiv hc)
        (WeilDivisor.ofPoint (Place.infty k)), ?_⟩
    rw [Divisor.degree_domCongr_equivOfRingEquiv, Divisor.degree_ofPoint, Place.degree_infty]; rfl
  tfae_have 4 → 3 := fun ⟨hg, hD⟩ ↦
    nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one hF hg hD
  tfae_finish

/-- In an algebraic function field `F / k`, `gonality k F = 1 ↔ separableGonality k F = 1`. -/
theorem gonality_eq_one_iff_separableGonality_eq_one (hF : IsFunctionField k F) :
    gonality k F = 1 ↔ separableGonality k F = 1 := (gonality_eq_one_tfae hF).out 1 2

/-- In a function field `F / k`, `gonality k F = 1 ↔ genus k F = 0 ∧ ∃ D, D.degree = 1`. -/
theorem gonality_eq_one_iff_genus_eq_zero_and_exists_divisor_degree_eq_one
    (hF : IsFunctionField k F) :
    gonality k F = 1 ↔ genus k F = 0 ∧ ∃ D : Divisor k F, D.degree = 1 :=
  (gonality_eq_one_tfae hF).out 1 4

/-- Every genus-zero function field over an exact constant field `k` with no rational place has
exact gonality `gonality k F = 2`. -/
theorem gonality_eq_two_of_genus_eq_zero_of_forall_degree_ne_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    (hno : ∀ P : Place k F, P.degree ≠ 1) : gonality k F = 2 := by
  have hle : gonality k F ≤ 2 := by
    obtain ⟨B, -, hB, hBdim⟩ := exists_degree_eq_two_and_three_le_dim_of_genus_eq_zero hF hex hg
    have := gonality_le_degree hF hex (D := B) (by omega)
    omega
  have h1 := gonality_pos hF
  have hne1 : gonality k F ≠ 1 := fun heq ↦ by
    obtain ⟨_, hD⟩ := (gonality_eq_one_iff_genus_eq_zero_and_exists_divisor_degree_eq_one hF).mp heq
    obtain ⟨P, hP⟩ := exists_place_degree_eq_one_of_genus_eq_zero_of_divisor_degree_eq_one hF hg hD
    exact hno P hP
  omega

private lemma separableGonality_eq_two_of_gonality_eq_two (hF : IsFunctionField k F)
    (hgon : gonality k F = 2) (hsep : ∀ {x : F}, Transcendental k x → Module.finrank k⟮x⟯ F = 2 →
      Algebra.IsSeparable k⟮x⟯ F) : separableGonality k F = 2 := by
  obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF; rw [hgon] at hrank
  have hfin := hF.finiteDimensional_adjoin hx
  let _ := hsep hx hrank
  let _ := (isFunctionField_and_isSeparablyGenerated_iff.mpr ⟨x, hx, hfin, inferInstance⟩).2
  exact le_antisymm ((separableGonality_le_finrank hF hx).trans hrank.le)
    (hgon ▸ gonality_le_separableGonality)

/-- Away from characteristic `2`, every genus-zero function field over an exact constant field `k`
with no rational place has `separableGonality k F = 2`. -/
theorem separableGonality_eq_two_of_genus_eq_zero_of_forall_degree_ne_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hchar : ringChar k ≠ 2) (hg : genus k F = 0)
    (hno : ∀ P : Place k F, P.degree ≠ 1) : separableGonality k F = 2 :=
  separableGonality_eq_two_of_gonality_eq_two hF
    (gonality_eq_two_of_genus_eq_zero_of_forall_degree_ne_one hF hex hg hno) fun {x} _ hrank ↦
      Algebra.isSeparable_of_finrank_eq_two (fun h0 ↦ Ring.two_ne_zero hchar
        ((algebraMap k k⟮x⟯).injective (by rw [map_ofNat, h0, map_zero]))) hrank

/-- Any pointless conic `x^2 + y^2 + 1 = 0` over `k` with `∀ a b : k, a^2 + b^2 + 1 ≠ 0` has
`separableGonality k F = 2`. -/
theorem separableGonality_eq_two_of_sq_add_sq_add_one_eq_zero [Algebra (_root_.RatFunc k) F]
    [IsScalarTower k (_root_.RatFunc k) F] (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0) {y : F}
    (hgen : (_root_.RatFunc k)⟮y⟯ = ⊤)
    (hy : algebraMap (_root_.RatFunc k) F _root_.RatFunc.X ^ 2 + y ^ 2 + 1 = 0) :
    separableGonality k F = 2 := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hk 1 0 (by linear_combination h0)
  exact separableGonality_eq_two_of_genus_eq_zero_of_forall_degree_ne_one
    (isFunctionField_of_sq_add_sq_add_one_eq_zero hgen hy)
    (isIntegrallyClosedIn_of_sq_add_sq_add_one_eq_zero h2 hgen hy)
    (fun hc ↦ h2 (by simpa [hc] using ringChar.Nat.cast_ringChar (R := k)))
    (genus_eq_zero_of_sq_add_sq_add_one_eq_zero h2 hgen hy)
    (Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero hk hy)

private lemma isSeparable_of_finrank_eq_two_of_ringChar_or_perfectField
    (h : ringChar k ≠ 2 ∨ PerfectField k) (hg : genus k F ≠ 0) {x : F} (_hx : Transcendental k x)
    (hrank : Module.finrank k⟮x⟯ F = 2) : Algebra.IsSeparable k⟮x⟯ F :=
  h.elim (fun hchar ↦ Algebra.isSeparable_of_finrank_eq_two
      (fun h0 ↦ Ring.two_ne_zero hchar
        ((algebraMap k k⟮x⟯).injective (by rw [map_ofNat, h0, map_zero]))) hrank)
    fun _ ↦ isSeparable_adjoin_of_finrank_prime hg (hrank ▸ Nat.prime_two)

/-- **Elliptic separable gonality**: when `ringChar k ≠ 2 ∨ PerfectField k`, every elliptic
function field `F / k` has `separableGonality k F = 2`. -/
theorem IsEllipticFunctionField.separableGonality_eq_two (hF : IsFunctionField k F)
    (he : IsEllipticFunctionField k F) (h : ringChar k ≠ 2 ∨ PerfectField k) :
    separableGonality k F = 2 := by
  have hgon : gonality k F = 2 := by
    obtain ⟨D, hD⟩ := he.exists_divisor_degree_eq_one
    have hex := isIntegrallyClosedIn_of_exists_divisor_degree_eq_one ⟨D, hD⟩
    have hdeg : ((2 : ℤ) • D).degree = 2 := by rw [Divisor.degree_zsmul, hD]; norm_num
    have hdim := Divisor.dim_eq_degree_of_genus_eq_one hF hex he.genus_eq_one (D := (2 : ℤ) • D)
      (by omega)
    have hle := gonality_le_degree hF hex (D := (2 : ℤ) • D) (by omega)
    have hge := two_le_gonality_of_genus_ne_zero hF (by rw [he.genus_eq_one]; omega)
    omega
  exact separableGonality_eq_two_of_gonality_eq_two hF hgon
    (isSeparable_of_finrank_eq_two_of_ringChar_or_perfectField h (by rw [he.genus_eq_one]; omega))

/-- **Hyperelliptic characterization via separable gonality**: in a function field `F / k` of genus
`2 ≤ genus k F`, `IsHyperellipticFunctionField k F ↔ separableGonality k F = 2`. -/
theorem isHyperellipticFunctionField_iff_separableGonality_eq_two (hF : IsFunctionField k F)
    (hg : 2 ≤ genus k F) : IsHyperellipticFunctionField k F ↔ separableGonality k F = 2 := by
  refine ⟨fun hhyp ↦ ?_, fun hsep2 ↦ ?_⟩
  · obtain ⟨x, hx, hrank, hsep⟩ := hhyp.exists_separable_finrank_adjoin_eq_two; let _ := hsep
    let _ := (isFunctionField_and_isSeparablyGenerated_iff.mpr
      ⟨x, hx, hF.finiteDimensional_adjoin hx, hsep⟩).2
    exact le_antisymm ((separableGonality_le_finrank hF hx).trans hrank.le)
      ((two_le_gonality_of_genus_ne_zero hF (by omega)).trans gonality_le_separableGonality)
  · have _ : Algebra.IsSeparablyGenerated k F := (one_le_separableGonality_iff.mp (by omega)).2
    obtain ⟨x, hx, _, hsep, hrank⟩ :=
      exists_transcendental_isSeparable_finrank_eq_separableGonality hF
    exact ⟨hg, x, hx, hrank.trans hsep2, hsep⟩

/-- **Hyperelliptic characterization via gonality**: in a function field `F / k` of genus `≥ 2`
under `PerfectField k ∨ ringChar k ≠ 2`, `IsHyperellipticFunctionField k F ↔ gonality k F = 2`. -/
theorem isHyperellipticFunctionField_iff_gonality_eq_two (hF : IsFunctionField k F)
    (hg : 2 ≤ genus k F) (h : PerfectField k ∨ ringChar k ≠ 2) :
    IsHyperellipticFunctionField k F ↔ gonality k F = 2 := by
  rw [isHyperellipticFunctionField_iff_separableGonality_eq_two hF hg]
  refine ⟨fun hsep2 ↦ ?_, fun hgon2 ↦ separableGonality_eq_two_of_gonality_eq_two hF hgon2
    (isSeparable_of_finrank_eq_two_of_ringChar_or_perfectField h.symm (by omega))⟩
  have _ : Algebra.IsSeparablyGenerated k F := (one_le_separableGonality_iff.mp (by omega)).2
  have hle := gonality_le_separableGonality (k := k) (F := F)
  have hge := two_le_gonality_of_genus_ne_zero hF (by omega); omega

private lemma finrank_mul_self_eq_of_linearlyEquivalent (hF : IsFunctionField k F)
    {A B : Divisor k F} (hlin : (Place.orderSystem hF).LinearlyEquivalent A B) :
    Module.finrank k ((riemannRochSpace A * riemannRochSpace A : Submodule k F)) =
      Module.finrank k ((riemannRochSpace B * riemannRochSpace B : Submodule k F)) := by
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin
  have hB_eq : B = A - Divisor.principal hF z := by rw [hz]; abel
  have hmap : Submodule.map ((z * z).mulLeftLinearEquiv k F).toLinearMap
      (riemannRochSpace A * riemannRochSpace A) = riemannRochSpace B * riemannRochSpace B := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]; intro a ha b hb
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Units.mulLeftLinearEquiv_apply,
        Units.val_mul,
        show (z : F) * z * (a * b) = ((z : F) * a) * ((z : F) * b) by ring]
      exact Submodule.mul_mem_mul (hB_eq ▸ mul_mem_riemannRochSpace_sub_principal hF z ha)
        (hB_eq ▸ mul_mem_riemannRochSpace_sub_principal hF z hb)
    · rw [Submodule.mul_le]; intro a ha b hb
      have hmem {u : F} (hu : u ∈ riemannRochSpace B) : (z⁻¹ : Fˣ) * u ∈ riemannRochSpace A := by
        rw [hB_eq] at hu; simpa using ((riemannRochSpaceEquivSubPrincipal hF z A).symm ⟨u,
          hu⟩).property
      refine ⟨((z⁻¹ : Fˣ) * a) * ((z⁻¹ : Fˣ) * b), Submodule.mul_mem_mul (hmem ha) (hmem hb), ?_⟩
      simp only [LinearEquiv.coe_toLinearMap, Units.mulLeftLinearEquiv_apply, Units.val_mul,
        Units.val_inv_eq_inv_val]
      have hz0 : (z : F) ≠ 0 := Units.ne_zero z; field_simp
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ ((z * z).mulLeftLinearEquiv k F).injective _).finrank_eq

/-- **Max Noether's quadratic canonical rank**: over an exact constant field, for `2 ≤ genus k F`,
`Transcendental k t`, and `[F : k(t)] = 2`, every canonical `W` satisfies `(g - 1) • (t)_∞ ∼ W` and
`dim_k(L(W) · L(W)) = 2 g - 1`. -/
theorem linearlyEquivalent_and_finrank_mul_self_canonical_of_finrank_eq_two
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    {t : F} (ht : Transcendental k t) (hdeg : Module.finrank k⟮t⟯ F = 2) {W : Divisor k F}
    (hW : (Place.orderSystem hF).divisorClass W = canonicalClass hF hex) :
    (Place.orderSystem hF).LinearlyEquivalent
        (((genus k F : ℤ) - 1) • Divisor.poles hF (Units.mk0 t ht.ne_zero)) W ∧
      Module.finrank k ((riemannRochSpace W * riemannRochSpace W : Submodule k F)) =
        2 * genus k F - 1 := by
  set W₀ : Divisor k F := ((genus k F : ℤ) - 1) • Divisor.poles hF (Units.mk0 t ht.ne_zero)
  have hlin := ((Place.orderSystem hF).divisorClass_eq_iff).mp
    ((divisorClass_sub_one_zsmul_poles_eq_canonicalClass hF hex ht hdeg).trans hW.symm)
  refine ⟨hlin, ?_⟩; rw [← finrank_mul_self_eq_of_linearlyEquivalent hF hlin]
  have hmul₀ : riemannRochSpace W₀ * riemannRochSpace W₀ =
      Submodule.span k (Set.range fun i : Fin (2 * genus k F - 1) ↦ t ^ (i : ℕ)) := by
    rw [riemannRochSpace_sub_one_zsmul_poles_eq_span hF hex ht hdeg, Submodule.span_mul_span]
    congr 1; ext f; simp only [Set.mem_mul, Set.mem_range]; constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨(i : ℕ) + (j : ℕ), by omega⟩, by simp [pow_add]⟩
    · rintro ⟨k_idx, rfl⟩; by_cases hk : (k_idx : ℕ) < genus k F
      · exact ⟨1, ⟨⟨0, by omega⟩, pow_zero t⟩, t ^ (k_idx : ℕ), ⟨⟨k_idx, hk⟩, rfl⟩, one_mul _⟩
      · exact ⟨t ^ (genus k F - 1), ⟨⟨genus k F - 1, by omega⟩, rfl⟩,
          t ^ ((k_idx : ℕ) - (genus k F - 1)), ⟨⟨(k_idx : ℕ) - (genus k F - 1), by omega⟩, rfl⟩,
          (pow_add _ _ _).symm.trans (congrArg (t ^ ·) (by omega))⟩
  rw [hmul₀, ht.finrank_span_range_pow]

/-- Over an exact constant field, when `3 ≤ genus k F` and `[F : k(t)] = 2` for transcendental `t`,
every canonical divisor `W` satisfies `dim_k(L(W)^2) < (2 • W).dim`. -/
theorem finrank_mul_self_canonical_lt_dim_two_nsmul (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 3 ≤ genus k F) {t : F} (ht : Transcendental k t)
    (hdeg : Module.finrank k⟮t⟯ F = 2) {W : Divisor k F}
    (hW : (Place.orderSystem hF).divisorClass W = canonicalClass hF hex) :
    Module.finrank k ((riemannRochSpace W * riemannRochSpace W : Submodule k F)) <
      (2 • W).dim := by
  have hquad := (linearlyEquivalent_and_finrank_mul_self_canonical_of_finrank_eq_two hF hex
    (by omega) ht hdeg hW).2
  have hRR := isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF hex hW
  have hdeg2W : (2 • W).degree = 4 * (genus k F : ℤ) - 4 := by
    rw [map_nsmul, hRR.degree_eq hF hex, nsmul_eq_mul]; push_cast; ring
  have hdim2W := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := 2 • W) (by rw [hdeg2W]; omega)
  omega
end LowGonality

section ConcreteWitnesses
attribute [local instance 2000] _root_.RatFunc.instAlgebraOfPolynomial
/-- Positive and negative gonality witnesses on `RatFunc ℚ` (`γ = γ_sep = 1`) and `ℚ` (`γ = 0`). -/
theorem gonality_ratFunc_rat_and_self :
    gonality ℚ (_root_.RatFunc ℚ) = 1 ∧ separableGonality ℚ (_root_.RatFunc ℚ) = 1 ∧
      HasGonalityAtMost ℚ (_root_.RatFunc ℚ) 1 ∧ HasSeparableGonalityAtMost ℚ (_root_.RatFunc ℚ) 1 ∧
      gonality ℚ ℚ = 0 ∧ ¬ HasGonalityAtMost ℚ ℚ 1 := by
  have hF : IsFunctionField ℚ (_root_.RatFunc ℚ) := IsFunctionField.ratFunc ℚ
  let _ := hF.essFiniteType
  refine ⟨gonality_ratFunc, separableGonality_ratFunc ℚ,
    (hasGonalityAtMost_iff_gonality_le hF).mpr (gonality_ratFunc (k := ℚ)).le,
    (hasSeparableGonalityAtMost_iff_separableGonality_le hF).mpr (separableGonality_ratFunc ℚ).le,
    gonality_eq_zero_of_isAlgebraic,
    fun ⟨x, hx, _⟩ ↦ hx (isAlgebraic_algebraMap x)⟩

private def quadCurvePoly {k : Type*} [Field k] (f : k[X]) : (_root_.RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (_root_.RatFunc k) f)

private lemma root_quadCurvePoly_sq {k : Type*} [Field k] (f : k[X]) :
    (AdjoinRoot.root (quadCurvePoly f)) ^ 2 =
      algebraMap (_root_.RatFunc k) (AdjoinRoot (quadCurvePoly f))
        (algebraMap k[X] (_root_.RatFunc k) f) := by
  have hr : (AdjoinRoot.root (quadCurvePoly f)) ^ 2 =
      AdjoinRoot.of (quadCurvePoly f) (algebraMap k[X] (_root_.RatFunc k) f) :=
    root_X_pow_sub_C_pow 2 (algebraMap k[X] (_root_.RatFunc k) f)
  rwa [← AdjoinRoot.algebraMap_eq] at hr

namespace PointlessConicModel
/-- Defining polynomial `Y^2 + (X^2 + 1)` over `k(X)` for the conic `x^2 + y^2 + 1 = 0`. -/
def poly (k : Type*) [Field k] : (_root_.RatFunc k)[X] := quadCurvePoly (-(X ^ 2 + 1))

private lemma irreducible_poly {k : Type*} [Field k] (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0) :
    Irreducible (poly k) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_two fun r hr ↦ by
    have hxy : (_root_.RatFunc.X : _root_.RatFunc k) ^ 2 + r ^ 2 + 1 = 0 := by
      simp only [map_neg, map_add, map_pow, map_one, _root_.RatFunc.algebraMap_X] at hr
      linear_combination hr
    exact Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero hk hxy (Place.infty k)
      (Place.degree_infty k)

/-- Irreducibility instance for `PointlessConicModel.poly ℚ`. -/
scoped instance instFactIrreduciblePoly : Fact (Irreducible (poly ℚ)) :=
  ⟨irreducible_poly fun _ _ ↦ by positivity⟩

/-- Function field `AdjoinRoot (PointlessConicModel.poly k)` of `x^2 + y^2 + 1 = 0`. -/
abbrev FunctionField (k : Type*) [Field k] : Type _ := AdjoinRoot (poly k)

/-- Pointless conic `x^2 + y^2 + 1 = 0` over `ℚ`: genus `0` and `γ = γ_sep = 2`. -/
theorem rat_witness :
    IsFunctionField ℚ (FunctionField ℚ) ∧ IsIntegrallyClosedIn ℚ (FunctionField ℚ) ∧
      genus ℚ (FunctionField ℚ) = 0 ∧ gonality ℚ (FunctionField ℚ) = 2 ∧
      separableGonality ℚ (FunctionField ℚ) = 2 := by
  have gen : ∀ {k : Type} [Field k] (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0)
      [Fact (Irreducible (poly k))],
      IsFunctionField k (FunctionField k) ∧ IsIntegrallyClosedIn k (FunctionField k) ∧
        genus k (FunctionField k) = 0 ∧ gonality k (FunctionField k) = 2 ∧
        separableGonality k (FunctionField k) = 2 := fun {k} _ hk _ ↦ by
    have h2 : (2 : k) ≠ 0 := fun h0 ↦ hk 1 0 (by linear_combination h0)
    have hgen := IntermediateField.adjoin_root_eq_top (poly k)
    have hroot : algebraMap (_root_.RatFunc k) (FunctionField k) _root_.RatFunc.X ^ 2 +
        (AdjoinRoot.root (poly k)) ^ 2 + 1 = 0 := by
      have hr : (AdjoinRoot.root (poly k)) ^ 2 = algebraMap (_root_.RatFunc k) (FunctionField k)
          (algebraMap k[X] (_root_.RatFunc k) (-(X ^ 2 + 1))) :=
        root_quadCurvePoly_sq (-(X ^ 2 + 1 : k[X]))
      simp only [map_neg, map_add, map_pow, map_one, _root_.RatFunc.algebraMap_X] at hr
      linear_combination hr
    exact ⟨isFunctionField_of_sq_add_sq_add_one_eq_zero hgen hroot,
      isIntegrallyClosedIn_of_sq_add_sq_add_one_eq_zero h2 hgen hroot,
      genus_eq_zero_of_sq_add_sq_add_one_eq_zero h2 hgen hroot,
      gonality_eq_two_of_genus_eq_zero_of_forall_degree_ne_one
        (isFunctionField_of_sq_add_sq_add_one_eq_zero hgen hroot)
        (isIntegrallyClosedIn_of_sq_add_sq_add_one_eq_zero h2 hgen hroot)
        (genus_eq_zero_of_sq_add_sq_add_one_eq_zero h2 hgen hroot)
        (Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero hk hroot),
      separableGonality_eq_two_of_sq_add_sq_add_one_eq_zero hk hgen hroot⟩
  exact gen (k := ℚ) (fun _ _ ↦ by positivity)
end PointlessConicModel

namespace SepticHyperelliptic
/-- Defining polynomial `Y^2 - (X^7 - 1)` over `k(X)` for the septic curve `y^2 = x^7 - 1`. -/
def poly (k : Type*) [Field k] : (_root_.RatFunc k)[X] := quadCurvePoly (X ^ 7 - C 1)

/-- Irreducibility instance for `SepticHyperelliptic.poly k`. -/
scoped instance instFactIrreduciblePoly (k : Type*) [Field k] : Fact (Irreducible (poly k)) :=
  ⟨irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ by
    have hord := congrArg (Place.infty k).ord hb
    simp only [Place.ord_pow, Place.ord_infty, _root_.RatFunc.intDegree_polynomial,
      natDegree_X_pow_sub_C] at hord; omega⟩

/-- Function field `AdjoinRoot (SepticHyperelliptic.poly k)` of `y^2 = x^7 - 1`. -/
abbrev FunctionField (k : Type*) [Field k] : Type _ := AdjoinRoot (poly k)

/-- Hyperelliptic septic `y^2 = x^7 - 1` over `ℚ`: genus `3` and `γ = γ_sep = 2`. -/
theorem rat_witness :
    IsFunctionField ℚ (FunctionField ℚ) ∧ IsIntegrallyClosedIn ℚ (FunctionField ℚ) ∧
      IsHyperellipticFunctionField ℚ (FunctionField ℚ) ∧ genus ℚ (FunctionField ℚ) = 3 ∧
      gonality ℚ (FunctionField ℚ) = 2 ∧ separableGonality ℚ (FunctionField ℚ) = 2 := by
  have gen : ∀ {k : Type} [Field k], (2 : k) ≠ 0 → (7 : k) ≠ 0 →
      IsFunctionField k (FunctionField k) ∧ IsIntegrallyClosedIn k (FunctionField k) ∧
        IsHyperellipticFunctionField k (FunctionField k) ∧ genus k (FunctionField k) = 3 ∧
        gonality k (FunctionField k) = 2 ∧ separableGonality k (FunctionField k) = 2 :=
    fun {k} _ h2 h7 ↦ by
      have hsqfree := (separable_X_pow_sub_C (1 : k) h7 one_ne_zero).squarefree
      have hdeg : (X ^ 7 - C (1 : k)).natDegree = 7 := natDegree_X_pow_sub_C (n := 7) (1 : k)
      have hgen := IntermediateField.adjoin_root_eq_top (poly k)
      have hroot := root_quadCurvePoly_sq (X ^ 7 - C (1 : k))
      obtain ⟨_, _⟩ :=
        finiteDimensional_and_isSeparable_of_sq_eq h2 hsqfree (by rw [hdeg]; omega) hgen hroot
      have hF : IsFunctionField k (FunctionField k) := isFunctionField_iff_functionField.mpr ‹_›
      have hhyp := isHyperellipticFunctionField_of_sq_eq h2 hsqfree (by rw [hdeg]; omega) hgen hroot
      have hg : genus k (FunctionField k) = 3 := by
        rw [genus_eq_of_sq_eq h2 hsqfree (by rw [hdeg]; omega) hgen hroot, hdeg]
      exact ⟨hF, isIntegrallyClosedIn_of_sq_eq h2 hsqfree (by rw [hdeg]; omega) hgen hroot, hhyp,
        hg, (isHyperellipticFunctionField_iff_gonality_eq_two hF (by omega)
          (Or.inr fun hc ↦ h2 (by simpa [hc] using ringChar.Nat.cast_ringChar (R := k)))).mp hhyp,
        (isHyperellipticFunctionField_iff_separableGonality_eq_two hF (by omega)).mp hhyp⟩
  exact gen two_ne_zero (by norm_num : (7 : ℚ) ≠ 0)
end SepticHyperelliptic

namespace KleinQuarticModel
/-- Defining cubic `Y^3 + X^3 Y + X` over `ℚ(X)` for the Klein quartic `x^3 y + y^3 + x = 0`. -/
def poly : (_root_.RatFunc ℚ)[X] := X ^ 3 + C (_root_.RatFunc.X ^ 3) * X + C _root_.RatFunc.X

private lemma irreducible_and_natDegree_poly : Irreducible poly ∧ poly.natDegree = 3 := by
  let p : ℚ[X][X] := X ^ 3 + C (X ^ 3 : ℚ[X]) * X + C (X : ℚ[X])
  have hp_le : p.natDegree ≤ 3 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (by rw [natDegree_X_pow])
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)))) (by rw [natDegree_C]; omega))
  have hc : p.coeff 3 = 1 ∧ p.coeff 2 = 0 ∧ p.coeff 1 = X ^ 3 ∧ p.coeff 0 = X := by
    simp only [p, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, mul_one, mul_zero,
      add_zero, zero_add, ite_true, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ite_false]; decide
  have hmon : p.Monic := monic_of_natDegree_le_of_coeff_eq_one 3 hp_le hc.1
  have hdeg : p.natDegree = 3 :=
    le_antisymm hp_le (le_natDegree_of_ne_zero (hc.1.symm ▸ one_ne_zero))
  have hP : (Ideal.span {(X : ℚ[X])}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have heis : p.IsEisensteinAt (Ideal.span {X}) := by
    refine hmon.isEisensteinAt_of_mem_of_notMem hP.ne_top (fun {n} hn ↦ ?_) ?_
    · rw [hdeg] at hn; rw [Ideal.mem_span_singleton]; rcases n with _ | _ | _ | n
      · rw [hc.2.2.2]
      · rw [hc.2.2.1]; exact dvd_pow_self _ (by omega)
      · rw [hc.2.1]; exact dvd_zero _
      · omega
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hc.2.2.2]; intro hdvd
      have := natDegree_le_of_dvd hdvd X_ne_zero; simp at this
  have hmap : p.map (algebraMap ℚ[X] (_root_.RatFunc ℚ)) = poly := by
    simp [p, poly, _root_.RatFunc.algebraMap_X]
  rw [← hmap]
  exact ⟨(hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := _root_.RatFunc ℚ)).mp (heis.irreducible hP hmon.isPrimitive (by omega)),
    (hmon.natDegree_map (algebraMap ℚ[X] (_root_.RatFunc ℚ))).trans hdeg⟩

/-- Irreducibility instance for `KleinQuarticModel.poly`. -/
scoped instance instFactIrreduciblePoly : Fact (Irreducible poly) :=
  ⟨irreducible_and_natDegree_poly.1⟩

/-- Function field `AdjoinRoot KleinQuarticModel.poly` of `x^3 y + y^3 + x = 0` over `ℚ`. -/
abbrev FunctionField : Type := AdjoinRoot poly

/-- Klein quartic `x^3 y + y^3 + x = 0` over `ℚ`: genus `3`, quadratic canonical rank `6 ≠ 5`,
non-hyperelliptic, and exact `gonality = separableGonality = 3`. -/
theorem rat_witness :
    IsFunctionField ℚ FunctionField ∧ IsIntegrallyClosedIn ℚ FunctionField ∧
      genus ℚ FunctionField = 3 ∧ ¬ IsHyperellipticFunctionField ℚ FunctionField ∧
      gonality ℚ FunctionField = 3 ∧ separableGonality ℚ FunctionField = 3 ∧
      (∀ (hF : IsFunctionField ℚ FunctionField) (hex : IsIntegrallyClosedIn ℚ FunctionField)
          (W : Divisor ℚ FunctionField),
          (Place.orderSystem hF).divisorClass W = canonicalClass hF hex → Module.finrank ℚ
            ((riemannRochSpace W * riemannRochSpace W : Submodule ℚ FunctionField)) = 6) := by
  set x : FunctionField := algebraMap (_root_.RatFunc ℚ) FunctionField _root_.RatFunc.X
  set y : FunctionField := AdjoinRoot.root poly
  have hX : Transcendental ℚ (_root_.RatFunc.X : _root_.RatFunc ℚ) :=
    _root_.RatFunc.transcendental_X
  have hadjX : ℚ⟮(_root_.RatFunc.X : _root_.RatFunc ℚ)⟯ = ⊤ := _root_.RatFunc.adjoin_X
  let ι : _root_.RatFunc ℚ →ₐ[ℚ] FunctionField := IsScalarTower.toAlgHom ℚ (_root_.RatFunc ℚ) _
  have hx : Transcendental ℚ x := (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (_root_.RatFunc ℚ) FunctionField)).mpr hX
  have hrange : ι.fieldRange = ℚ⟮x⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← hadjX, IntermediateField.adjoin_map]; simp [x, ι]
  have hsubR : Set.range (algebraMap (_root_.RatFunc ℚ) FunctionField) ⊆
      (ℚ⟮x, y⟯.toSubfield : Set FunctionField) := by
    rintro _ ⟨r, rfl⟩; have hr : ι r ∈ ι.fieldRange := ⟨r, rfl⟩; rw [hrange] at hr
    exact IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin ℚ {x, y} (by simp)) hr
  have hgen : ℚ⟮x, y⟯ = ⊤ := eq_top_iff.mpr fun z _ ↦ IntermediateField.adjoin_le_subfield _ _
    hsubR (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin ℚ {x, y} (by simp [y])))
    (show z ∈ (_root_.RatFunc ℚ)⟮y⟯ from IntermediateField.adjoin_root_eq_top poly ▸
      IntermediateField.mem_top)
  have heq : x ^ 3 * y + y ^ 3 + x = 0 := by
    let f : (_root_.RatFunc ℚ)[X] →ₐ[_root_.RatFunc ℚ] FunctionField := aeval y
    have hr : f poly = 0 := by change aeval y poly = 0; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change f (X ^ 3 + C (_root_.RatFunc.X ^ 3) * X + C _root_.RatFunc.X) = 0 at hr
    simp only [f, map_add, map_pow, map_mul, aeval_X, aeval_C] at hr; linear_combination hr
  have hfin_deg : Module.finrank (_root_.RatFunc ℚ) FunctionField = 3 := by
    rw [(AdjoinRoot.powerBasis irreducible_and_natDegree_poly.1.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, irreducible_and_natDegree_poly.2]
  have hdegX : Module.finrank ℚ⟮x⟯ FunctionField = 3 := by
    let e : _root_.RatFunc ℚ ≃+* ℚ⟮x⟯ := RingEquiv.ofBijective
      ({ toFun r := ⟨ι r, hrange ▸ ⟨r, rfl⟩⟩
         map_one' := Subtype.ext (map_one ι)
         map_mul' a b := Subtype.ext (map_mul ι a b)
         map_zero' := Subtype.ext (map_zero ι)
         map_add' a b := Subtype.ext (map_add ι a b) } : _root_.RatFunc ℚ →+* ℚ⟮x⟯)
      ⟨fun _ _ h ↦ FaithfulSMul.algebraMap_injective _ _ (congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ let ⟨r, hr⟩ := hrange.symm ▸ hy; ⟨r, Subtype.ext hr⟩⟩
    exact (Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _)
      (RingHom.ext fun _ ↦ rfl)).symm.trans hfin_deg
  let _ : FiniteDimensional ℚ⟮x⟯ FunctionField := Module.finite_of_finrank_pos (by omega)
  have hF : IsFunctionField ℚ FunctionField := .of_finiteDimensional_adjoin hx
  have h7 : (7 : ℚ) ≠ 0 := by norm_num
  have hex := isIntegrallyClosedIn_of_pow_three_mul_add_pow_three_add_eq_zero h7 hx hgen heq
  have hg := genus_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero h7 hx hgen heq
  have hquad (hF' : IsFunctionField ℚ FunctionField) (hex' : IsIntegrallyClosedIn ℚ FunctionField)
      (W : Divisor ℚ FunctionField) (hW : (Place.orderSystem hF').divisorClass W =
        canonicalClass hF' hex') : Module.finrank ℚ
          ((riemannRochSpace W * riemannRochSpace W : Submodule ℚ FunctionField)) = 6 := by
    set x' : FunctionFieldˣ := Units.mk0 x hx.ne_zero
    set y' : FunctionFieldˣ := Units.mk0 y fun hy ↦ hx.ne_zero (by simpa [hy] using heq)
    have haeval : MvPolynomial.aeval ![(x' : FunctionField), y', 1] (kleinQuartic ℚ) = 0 := by
      simpa [x', y'] using heq
    have hsm := forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure ℚ) h7
    set W₀ := ((4 : ℕ) - 3 : ℤ) • (Divisor.poles hF' x' ⊔ Divisor.poles hF' y')
    have hW₀ := divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous hF' hex'
      (isHomogeneous_kleinQuartic ℚ) hsm hx (by simpa [x', y'] using hgen) haeval
    have hspan₀ := riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous hF'
      (isHomogeneous_kleinQuartic ℚ) hsm hx (by simpa [x', y'] using hgen) haeval
    have hmul₀ : riemannRochSpace W₀ * riemannRochSpace W₀ =
        Submodule.span ℚ ((fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' {p | p.1 + p.2 ≤ 2}) := by
      rw [hspan₀, Submodule.span_mul_span]; congr 1; ext f
      simp only [Set.mem_mul, Set.mem_image, Set.mem_ofPred_eq, x', y', Units.val_mk0]; constructor
      · rintro ⟨_, ⟨⟨i₁, j₁⟩, hi₁, rfl⟩, _, ⟨⟨i₂, j₂⟩, hi₂, rfl⟩, rfl⟩
        exact ⟨⟨i₁ + i₂, j₁ + j₂⟩, by omega, by simp only [pow_add]; ring⟩
      · rintro ⟨⟨i, j⟩, hij, rfl⟩; by_cases h1 : i + j ≤ 1
        · exact ⟨1, ⟨⟨0, 0⟩, by omega, by simp⟩, x ^ i * y ^ j, ⟨⟨i, j⟩, by omega, rfl⟩, one_mul _⟩
        · by_cases hi : 1 ≤ i
          · refine ⟨x, ⟨⟨1, 0⟩, by omega, by simp⟩, x ^ (i - 1) * y ^ j,
              ⟨⟨i - 1, j⟩, by omega, rfl⟩, ?_⟩
            rw [show x * (x ^ (i - 1) * y ^ j) = (x * x ^ (i - 1)) * y ^ j by ring,
              ← pow_succ', Nat.sub_add_cancel hi]
          · refine ⟨y, ⟨⟨0, 1⟩, by omega, by simp⟩, x ^ i * y ^ (j - 1),
              ⟨⟨i, j - 1⟩, by omega, rfl⟩, ?_⟩
            rw [show y * (x ^ i * y ^ (j - 1)) = x ^ i * (y * y ^ (j - 1)) by ring,
              ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hli : LinearIndepOn ℚ (fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) {p | p.1 + p.2 ≤ 2} :=
      (linearIndepOn_pow_mul_pow_of_isHomogeneous (isHomogeneous_kleinQuartic ℚ) hsm hx
        (by simpa using heq)).mono fun p hp ↦ by simp only [Set.mem_ofPred_eq] at hp ⊢; omega
    classical
    set S : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)}
    have hS : (S : Set (ℕ × ℕ)) = {p | p.1 + p.2 ≤ 2} := by
      ext ⟨a, b⟩; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]; omega
    have hlin := ((Place.orderSystem hF').divisorClass_eq_iff).mp (hW₀.trans hW.symm)
    rw [← finrank_mul_self_eq_of_linearlyEquivalent hF' hlin, hmul₀]
    rw [← hS] at hli ⊢; rw [Set.image_eq_range, finrank_span_eq_card hli]
    simp [show S.card = 6 by decide]
  have hnhyp : ¬ IsHyperellipticFunctionField ℚ FunctionField := fun hhyp ↦ by
    obtain ⟨t, ht, hdeg, -⟩ := hhyp.exists_separable_finrank_adjoin_eq_two
    obtain ⟨ω, hωmem, hω0⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF)
    have hW := divisorClass_weilDifferentialDivisor hF hex hωmem hω0
    have h5 := (linearlyEquivalent_and_finrank_mul_self_canonical_of_finrank_eq_two hF hex
      (by omega) ht hdeg hW).2
    have h6 := hquad hF hex _ hW; omega
  have hgon_le := (gonality_le_finrank_adjoin hx).trans hdegX.le
  have hgon_ge := two_le_gonality_of_genus_ne_zero hF (by omega)
  have hgon_ne : gonality ℚ FunctionField ≠ 2 := fun h2 ↦ hnhyp
    ((isHyperellipticFunctionField_iff_gonality_eq_two hF (by omega) (Or.inl inferInstance)).mpr h2)
  have hgon : gonality ℚ FunctionField = 3 := by omega
  exact ⟨hF, hex, hg, hnhyp, hgon, separableGonality_eq_gonality.trans hgon, hquad⟩
end KleinQuarticModel
end ConcreteWitnesses
end TauCeti
