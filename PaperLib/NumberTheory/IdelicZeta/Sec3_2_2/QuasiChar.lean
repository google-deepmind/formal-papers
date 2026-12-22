/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Idelic Norm Shells, Norm Sections, and Quasi-Character Components $\Omega(C_K)$

This module develops the idelic shell and quasi-character manifold infrastructure for global
idelic zeta functions of a number field `K`:

1. **Idelic norm shells**: `ideleInterval K a b = {g ∈ 𝕀_K | a ≤ |g|_K ≤ b}` and
   `ideleClassInterval K a b = {x ∈ C_K | a ≤ |x|_K ≤ b}`, with closedness, inversion symmetry,
   and compactness of `ideleClassInterval K a b` for `0 < a`.
2. **Continuous homomorphic norm sections**: `IdeleNormSection K` packaging a continuous
   homomorphism `τ : ℝ≥0ˣ →ₜ* 𝕀_K` with `|τ(t)|_K = t` (instantiated canonically by
   `ideleNormSectionOfPlace K w` at any infinite place `w`), together with the induced topological
   splitting `C_K ≃ₜ* C_K¹ × ℝ≥0ˣ`.
3. **Quasi-character manifold $\Omega(C_K)$**: half-planes
   `quasiCharHalfPlane K σ = {c | σ < Re c}`,
   connected components `quasiCharComponent K ω = {c | c|_{C_K¹} = ω}` for
   `ω ∈ PontryaginDual (IdeleClassGroup.normOne K)`, the canonical complex parametrization
   `quasiCharOfSection τ ω s` (with uniqueness `existsUnique_quasiCharOfSection`), and the dual
   quasi-character `dualQuasiChar c = |·|_K · c⁻¹` satisfying
   `dualQuasiChar (quasiCharOfSection τ ω s) = quasiCharOfSection τ ω⁻¹ (1 - s)`.

## Main declarations

- `NumberField.IdelicZeta.ideleNormReal`, `NumberField.IdelicZeta.ideleClassNormReal`,
  `NumberField.IdelicZeta.ideleInterval`, `NumberField.IdelicZeta.ideleClassInterval`,
  `NumberField.IdelicZeta.isCompact_ideleClassInterval`.
- `NumberField.IdelicZeta.IdeleNormSection`, `NumberField.IdelicZeta.ideleNormSectionOfPlace`,
  `NumberField.IdelicZeta.IdeleNormSection.normOneProdEquiv`.
- `NumberField.IdelicZeta.quasiCharHalfPlane`,
  `NumberField.IdelicZeta.quasiCharNormOneRestriction`,
  `NumberField.IdelicZeta.quasiCharComponent`,
  `NumberField.IdelicZeta.quasiCharOfSection`,
  `NumberField.IdelicZeta.existsUnique_quasiCharOfSection`,
  `NumberField.IdelicZeta.dualQuasiChar`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Set
  TauCeti TauCeti.GlobalNumberFields Topology
open scoped NNReal NumberField Real

namespace NumberField.IdelicZeta

variable (K : Type*) [Field K] [NumberField K]

/-! ### 1. Idelic Norm Shells `GL₁(𝔸_K)[a, b]` and `C_K[a, b]` -/

/-- The idelic norm in `ℝ` of an idele `g : IdeleGroup (𝓞 K) K`. -/
@[expose] def ideleNormReal (g : IdeleGroup (𝓞 K) K) : ℝ :=
  ((ideleNorm g : ℝ≥0) : ℝ)

/-- The idele class norm in `ℝ` of an idele class `x : IdeleClassGroup (𝓞 K) K`. -/
@[expose] def ideleClassNormReal (x : IdeleClassGroup (𝓞 K) K) : ℝ :=
  ((ideleClassNorm x : ℝ≥0) : ℝ)

variable {K}

theorem ideleNormReal_def (g : IdeleGroup (𝓞 K) K) :
    ideleNormReal K g = ((ideleNorm g : ℝ≥0) : ℝ) := rfl

theorem ideleClassNormReal_def (x : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormReal K x = ((ideleClassNorm x : ℝ≥0) : ℝ) := rfl

@[simp, grind =]
theorem ideleNormReal_one : ideleNormReal K 1 = 1 := by
  simp [ideleNormReal]

@[simp, grind =]
theorem ideleNormReal_mul (g h : IdeleGroup (𝓞 K) K) :
    ideleNormReal K (g * h) = ideleNormReal K g * ideleNormReal K h := by
  simp [ideleNormReal]

@[simp, grind =]
theorem ideleNormReal_inv (g : IdeleGroup (𝓞 K) K) :
    ideleNormReal K g⁻¹ = (ideleNormReal K g)⁻¹ := by
  simp [ideleNormReal]

theorem ideleNormReal_pos (g : IdeleGroup (𝓞 K) K) : 0 < ideleNormReal K g :=
  NNReal.coe_pos.mpr (ideleNorm g).ne_zero.bot_lt

theorem ideleNormReal_ne_zero (g : IdeleGroup (𝓞 K) K) : ideleNormReal K g ≠ 0 :=
  (ideleNormReal_pos g).ne'

@[simp, grind =]
theorem ideleNormReal_unitEmbedding (q : Kˣ) :
    ideleNormReal K (IdeleGroup.unitEmbedding (𝓞 K) K q) = 1 := by
  simp [ideleNormReal]

@[simp, grind =]
theorem ideleClassNormReal_mk (g : IdeleGroup (𝓞 K) K) :
    ideleClassNormReal K (g : IdeleClassGroup (𝓞 K) K) = ideleNormReal K g := by
  simp [ideleClassNormReal, ideleNormReal]

@[simp, grind =]
theorem ideleClassNormReal_one : ideleClassNormReal K 1 = 1 := by
  simp [ideleClassNormReal]

@[simp, grind =]
theorem ideleClassNormReal_mul (x y : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormReal K (x * y) = ideleClassNormReal K x * ideleClassNormReal K y := by
  simp [ideleClassNormReal]

@[simp, grind =]
theorem ideleClassNormReal_inv (x : IdeleClassGroup (𝓞 K) K) :
    ideleClassNormReal K x⁻¹ = (ideleClassNormReal K x)⁻¹ := by
  simp [ideleClassNormReal]

theorem ideleClassNormReal_pos (x : IdeleClassGroup (𝓞 K) K) : 0 < ideleClassNormReal K x :=
  coe_ideleClassNorm_pos x

theorem ideleClassNormReal_ne_zero (x : IdeleClassGroup (𝓞 K) K) : ideleClassNormReal K x ≠ 0 :=
  (ideleClassNormReal_pos x).ne'

@[continuity, fun_prop]
theorem continuous_ideleNormReal : Continuous (ideleNormReal K) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleNorm)

@[continuity, fun_prop]
theorem continuous_ideleClassNormReal : Continuous (ideleClassNormReal K) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleClassNorm)

variable (K)

/-- The norm-bounded idelic shell
$\mathrm{GL}_1(\mathbb{A}_K)_{[a, b]} = \{g \in \mathrm{GL}_1(\mathbb{A}_K) :
  |g|_K \in [a, b]\}$. -/
@[expose] def ideleInterval (a b : ℝ) : Set (IdeleGroup (𝓞 K) K) :=
  {g | ideleNormReal K g ∈ Set.Icc a b}

/-- The norm-bounded idele-class shell
$C_K[a, b] = \{x \in C_K : |x|_K \in [a, b]\}$. -/
@[expose] def ideleClassInterval (a b : ℝ) : Set (IdeleClassGroup (𝓞 K) K) :=
  {x | ideleClassNormReal K x ∈ Set.Icc a b}

variable {K}

theorem ideleInterval_def (a b : ℝ) :
    ideleInterval K a b = {g | ideleNormReal K g ∈ Set.Icc a b} := rfl

theorem ideleClassInterval_def (a b : ℝ) :
    ideleClassInterval K a b = {x | ideleClassNormReal K x ∈ Set.Icc a b} := rfl

@[simp, grind =]
theorem mem_ideleInterval_iff {a b : ℝ} {g : IdeleGroup (𝓞 K) K} :
    g ∈ ideleInterval K a b ↔ a ≤ ideleNormReal K g ∧ ideleNormReal K g ≤ b := Iff.rfl

@[simp, grind =]
theorem mem_ideleClassInterval_iff {a b : ℝ} {x : IdeleClassGroup (𝓞 K) K} :
    x ∈ ideleClassInterval K a b ↔
      a ≤ ideleClassNormReal K x ∧ ideleClassNormReal K x ≤ b := Iff.rfl

/-- Every norm-bounded shell `ideleInterval K a b` is closed in `IdeleGroup (𝓞 K) K`. -/
theorem isClosed_ideleInterval (a b : ℝ) : IsClosed (ideleInterval K a b) :=
  isClosed_Icc.preimage continuous_ideleNormReal

/-- Every norm-bounded shell `ideleClassInterval K a b` is closed in
`IdeleClassGroup (𝓞 K) K`. -/
theorem isClosed_ideleClassInterval (a b : ℝ) : IsClosed (ideleClassInterval K a b) :=
  isClosed_Icc.preimage continuous_ideleClassNormReal

/-- Helper turning a positive real `r > 0` into a unit of `ℝ≥0`. -/
private def posToNNRealUnits (r : ℝ) (hr : 0 < r) : ℝ≥0ˣ :=
  Units.mk0 (Real.toNNReal r) (Real.toNNReal_pos.mpr hr).ne'

private theorem coe_posToNNRealUnits (r : ℝ) (hr : 0 < r) :
    ((posToNNRealUnits r hr : ℝ≥0) : ℝ) = r := by
  simp [posToNNRealUnits, Real.coe_toNNReal r hr.le]

private theorem inv_posToNNRealUnits (r : ℝ) (hr : 0 < r) :
    (posToNNRealUnits r hr)⁻¹ = posToNNRealUnits r⁻¹ (inv_pos.mpr hr) :=
  Units.ext (NNReal.eq (by
    rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_posToNNRealUnits, coe_posToNNRealUnits]))

/-- The norm-bounded idele-class shell $C_K[a, b]$ is compact whenever $0 < a$, by the splitting
$C_K \simeq C_K^1 \times \mathbb{R}_{>0}^\times$ and compactness of $C_K^1$. -/
theorem isCompact_ideleClassInterval {a b : ℝ} (ha : 0 < a) :
    IsCompact (ideleClassInterval K a b) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let e := normOneProdEquiv (K := K) w
  let S : Set ℝ≥0ˣ := {t | ((t : ℝ≥0) : ℝ) ∈ Set.Icc a b}
  have hS_compact : IsCompact S := by
    have hIcc_pos : ∀ r : Set.Icc a b, 0 < (r : ℝ) := fun r ↦ lt_of_lt_of_le ha r.property.1
    let g : Set.Icc a b → ℝ≥0ˣ := fun r ↦ posToNNRealUnits r.val (hIcc_pos r)
    have hg_val : Continuous fun r : Set.Icc a b ↦ (g r : ℝ≥0) :=
      continuous_real_toNNReal.comp continuous_subtypeVal
    have hg_inv : Continuous fun r : Set.Icc a b ↦ (((g r)⁻¹ : ℝ≥0ˣ) : ℝ≥0) := by
      have h : (fun r : Set.Icc a b ↦ (((g r)⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
          fun r : Set.Icc a b ↦ Real.toNNReal (r.val)⁻¹ := by
        funext r
        apply NNReal.eq
        rw [show g r = posToNNRealUnits r.val (hIcc_pos r) from rfl, inv_posToNNRealUnits,
          coe_posToNNRealUnits, Real.coe_toNNReal _ (inv_pos.mpr (hIcc_pos r)).le]
      rw [h]
      exact continuous_real_toNNReal.comp
        (continuous_subtypeVal.inv₀ fun r ↦ (hIcc_pos r).ne')
    have hg_cont : Continuous g := Units.continuous_iff.mpr ⟨hg_val, hg_inv⟩
    have hrange : Set.range g = S := by
      ext t
      constructor
      · rintro ⟨⟨r, hr⟩, rfl⟩
        change ((posToNNRealUnits r _ : ℝ≥0) : ℝ) ∈ Set.Icc a b
        rwa [coe_posToNNRealUnits]
      · intro ht
        refine ⟨⟨((t : ℝ≥0) : ℝ), ht⟩, Units.ext (NNReal.eq ?_)⟩
        exact coe_posToNNRealUnits _ _
    rw [← hrange]
    exact isCompact_range hg_cont
  have himg : ideleClassInterval K a b = e.symm '' (Set.univ ×ˢ S) := by
    ext x
    constructor
    · intro hx
      refine ⟨e x, ⟨Set.mem_univ _, ?_⟩, e.symm_apply_apply x⟩
      simpa [S, e, ideleClassNormReal] using hx
    · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      have hnorm : ideleClassNorm (e.symm (u, t)) = t := by
        simpa [e] using (normOneProdEquiv_snd w (e.symm (u, t))).symm.trans
          (congrArg Prod.snd (e.apply_symm_apply (u, t)))
      rw [mem_ideleClassInterval_iff, ideleClassNormReal_def, hnorm]
      exact ht
  rw [himg]
  exact (isCompact_univ.prod hS_compact).image e.symm.continuous

/-- The shell `ideleInterval K a b` is invariant under inversion after swapping `[a, b]` to
`[b⁻¹, a⁻¹]` for `0 < a ≤ b`. -/
theorem inv_mem_ideleInterval_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : IdeleGroup (𝓞 K) K} :
    g⁻¹ ∈ ideleInterval K b⁻¹ a⁻¹ ↔ g ∈ ideleInterval K a b := by
  simp only [mem_ideleInterval_iff, ideleNormReal_inv]
  have hg := ideleNormReal_pos g
  rw [inv_le_inv₀ hb hg, inv_le_inv₀ hg ha, and_comm]

/-- The shell `ideleClassInterval K a b` is invariant under inversion after swapping `[a, b]` to
`[b⁻¹, a⁻¹]` for `0 < a ≤ b`. -/
theorem inv_mem_ideleClassInterval_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : IdeleClassGroup (𝓞 K) K} :
    x⁻¹ ∈ ideleClassInterval K b⁻¹ a⁻¹ ↔ x ∈ ideleClassInterval K a b := by
  simp only [mem_ideleClassInterval_iff, ideleClassNormReal_inv]
  have hx := ideleClassNormReal_pos x
  rw [inv_le_inv₀ hb hx, inv_le_inv₀ hx ha, and_comm]

/-! ### 2. The Quasi-Character Space $\Omega(C_K)$, Connected Components, and Dualization -/

variable (K) in
/-- A continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K` of `ideleNorm`. -/
@[ext]
structure IdeleNormSection where
  /-- The underlying continuous homomorphism `ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K`. -/
  toHom : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K
  /-- The section property `|τ(t)|_K = t`. -/
  norm_apply : ∀ t : ℝ≥0ˣ, ideleNorm (toHom t) = t

instance : FunLike (IdeleNormSection K) ℝ≥0ˣ (IdeleGroup (𝓞 K) K) where
  coe τ := τ.toHom
  coe_injective _ _ h := IdeleNormSection.ext (DFunLike.coe_injective h)

variable (K) in
/-- Canonical `IdeleNormSection` coming from `TauCeti.GlobalNumberFields.ideleNormSection` at any
infinite place `w`. -/
def ideleNormSectionOfPlace (w : InfinitePlace K) :
    IdeleNormSection K where
  toHom := ideleNormSection K w
  norm_apply := ideleNorm_ideleNormSection w

/-- The induced continuous homomorphic section `ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K` of
`ideleClassNorm`. -/
def IdeleNormSection.toClassHom (τ : IdeleNormSection K) :
    ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K where
  toMonoidHom := (QuotientGroup.mk' _).comp τ.toHom.toMonoidHom
  continuous_toFun := continuous_quot_mk.comp τ.toHom.continuous

@[simp, grind =]
theorem IdeleNormSection.ideleNorm_apply (τ : IdeleNormSection K) (t : ℝ≥0ˣ) :
    ideleNorm (τ t) = t :=
  τ.norm_apply t

@[simp, grind =]
theorem IdeleNormSection.ideleNormReal_apply (τ : IdeleNormSection K) (t : ℝ≥0ˣ) :
    ideleNormReal K (τ t) = ((t : ℝ≥0) : ℝ) := by
  simp [ideleNormReal]

@[simp, grind =]
theorem IdeleNormSection.ideleClassNorm_toClassHom (τ : IdeleNormSection K) (t : ℝ≥0ˣ) :
    ideleClassNorm (τ.toClassHom t) = t := by
  change ideleClassNorm ((τ t : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) = t
  rw [ideleClassNorm_mk, IdeleNormSection.ideleNorm_apply]

/-- Splitting `C_K ≃ₜ* C_K¹ × ℝ≥0ˣ` determined by an arbitrary continuous homomorphic section `τ`
of `ideleNorm`. -/
def IdeleNormSection.normOneProdEquiv (τ : IdeleNormSection K) :
    IdeleClassGroup (𝓞 K) K ≃ₜ* IdeleClassGroup.normOne K × ℝ≥0ˣ :=
  let f : IdeleClassGroup (𝓞 K) K →ₜ* ℝ≥0ˣ := .mk ideleClassNorm continuous_ideleClassNorm
  ContinuousMulEquiv.kerProdOfRightInverse (G := IdeleClassGroup (𝓞 K) K) (H := ℝ≥0ˣ) f
    τ.toClassHom τ.ideleClassNorm_toClassHom (fun _ ↦ IdeleClassGroup.mem_normOne_iff)

@[simp, grind =]
theorem IdeleNormSection.coe_normOneProdEquiv_fst (τ : IdeleNormSection K)
    (x : IdeleClassGroup (𝓞 K) K) :
    ((τ.normOneProdEquiv x).1 : IdeleClassGroup (𝓞 K) K) =
      x * (τ.toClassHom (ideleClassNorm x))⁻¹ := by
  rw [IdeleNormSection.normOneProdEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]
  rfl

@[simp, grind =]
theorem IdeleNormSection.normOneProdEquiv_snd (τ : IdeleNormSection K)
    (x : IdeleClassGroup (𝓞 K) K) :
    (τ.normOneProdEquiv x).2 = ideleClassNorm x := by
  rw [IdeleNormSection.normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]
  rfl

@[simp, grind =]
theorem IdeleNormSection.normOneProdEquiv_symm_apply (τ : IdeleNormSection K)
    (p : IdeleClassGroup.normOne K × ℝ≥0ˣ) :
    τ.normOneProdEquiv.symm p = (p.1 : IdeleClassGroup (𝓞 K) K) * τ.toClassHom p.2 := by
  rw [IdeleNormSection.normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

variable (K) in
/-- The open half-space $\Omega(C_K)_{> \sigma} = \{c \in \Omega(C_K) : \mathrm{Re}(c) > \sigma\}$
of Hecke quasi-characters whose real shift strictly exceeds $\sigma$. -/
@[expose] def quasiCharHalfPlane (σ : ℝ) :
    Set (HeckeCharacter K) :=
  {c | σ < c.shift}

@[simp, grind =]
theorem mem_quasiCharHalfPlane_iff {σ : ℝ} {c : HeckeCharacter K} :
    c ∈ quasiCharHalfPlane K σ ↔ σ < c.shift := Iff.rfl

/-- The Pontryagin dual restriction of a Hecke quasi-character `c : HeckeCharacter K` to the
compact norm-one idele class group `C_K¹`. Because `|c(u)| = |u|_K^{c.shift} = 1` on `C_K¹`, the
restriction takes values in `Circle`. -/
def quasiCharNormOneRestriction (c : HeckeCharacter K) :
    PontryaginDual (IdeleClassGroup.normOne K) where
  toFun u := ⟨(c u.val : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [HeckeCharacter.norm_apply_eq_rpow_shift,
      IdeleClassGroup.mem_normOne_iff.mp u.property, Units.val_one, NNReal.coe_one, Real.one_rpow]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp; rfl)
  continuous_toFun :=
    (Units.continuous_val.comp (c.continuous.comp continuous_subtypeVal)).subtype_mk _

@[simp, grind =]
theorem coe_quasiCharNormOneRestriction (c : HeckeCharacter K) (u : IdeleClassGroup.normOne K) :
    ((quasiCharNormOneRestriction c u : Circle) : ℂ) = (c u.val : ℂ) := by rfl

variable (K) in
/-- The connected component $\Omega(C_K)(\omega)$ of a character $\omega \in \widehat{C_K^1}$,
consisting of all Hecke quasi-characters whose restriction to $C_K^1$ equals $\omega$. -/
@[expose] def quasiCharComponent
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) : Set (HeckeCharacter K) :=
  {c | quasiCharNormOneRestriction c = ω}

@[simp, grind =]
theorem mem_quasiCharComponent_iff {ω : PontryaginDual (IdeleClassGroup.normOne K)}
    {c : HeckeCharacter K} :
    c ∈ quasiCharComponent K ω ↔ quasiCharNormOneRestriction c = ω := Iff.rfl

/-- Given a section `τ : IdeleNormSection K`, a character `ω ∈ PontryaginDual (C_K¹)`, and a
complex parameter `s : ℂ`, the unique Hecke quasi-character on the component `Ω(C_K)(ω)` taking
value `t^s` on `τ(t)`. -/
def quasiCharOfSection (τ : IdeleNormSection K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) : HeckeCharacter K :=
  let ωHom : IdeleClassGroup.normOne K →ₜ* ℂˣ :=
    { toMonoidHom := Circle.toUnits.comp ω.toMonoidHom
      continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
        continuous_subtypeVal.comp ω.continuous }
  let splitHom : IdeleClassGroup (𝓞 K) K →ₜ* IdeleClassGroup.normOne K × ℝ≥0ˣ :=
    { toMonoidHom := τ.normOneProdEquiv.toMulEquiv.toMonoidHom
      continuous_toFun := τ.normOneProdEquiv.continuous }
  let proj₁ : IdeleClassGroup (𝓞 K) K →ₜ* IdeleClassGroup.normOne K :=
    (ContinuousMonoidHom.fst _ _).comp splitHom
  (ωHom.comp proj₁) * HeckeCharacter.normPow K s

@[simp, grind =]
theorem coe_quasiCharOfSection_apply (τ : IdeleNormSection K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) (x : IdeleClassGroup (𝓞 K) K) :
    ((quasiCharOfSection τ ω s x : ℂˣ) : ℂ) =
      ((ω (τ.normOneProdEquiv x).1 : Circle) : ℂ) * (ideleClassNormReal K x : ℂ) ^ s := by
  simp [quasiCharOfSection, ideleClassNormReal]; rfl

theorem quasiCharOfSection_apply_normOne (τ : IdeleNormSection K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) (u : IdeleClassGroup.normOne K) :
    ((quasiCharOfSection τ ω s u.val : ℂˣ) : ℂ) = ((ω u : Circle) : ℂ) := by
  rw [coe_quasiCharOfSection_apply]
  have h1 : ideleClassNorm u.val = 1 := IdeleClassGroup.mem_normOne_iff.mp u.property
  have hfst : (τ.normOneProdEquiv u.val).1 = u := by
    apply Subtype.ext
    rw [IdeleNormSection.coe_normOneProdEquiv_fst, h1, map_one, inv_one, mul_one]
  rw [hfst, ideleClassNormReal_def, h1, Units.val_one, NNReal.coe_one, Complex.ofReal_one,
    Complex.one_cpow, mul_one]

theorem quasiCharOfSection_apply_section (τ : IdeleNormSection K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) (t : ℝ≥0ˣ) :
    ((quasiCharOfSection τ ω s (τ.toClassHom t) : ℂˣ) : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ s := by
  rw [coe_quasiCharOfSection_apply]
  have hfst : (τ.normOneProdEquiv (τ.toClassHom t)).1 = 1 := by
    apply Subtype.ext
    rw [IdeleNormSection.coe_normOneProdEquiv_fst, IdeleNormSection.ideleClassNorm_toClassHom,
      mul_inv_cancel]
    rfl
  rw [hfst, map_one, Circle.coe_one, one_mul, ideleClassNormReal_def,
    IdeleNormSection.ideleClassNorm_toClassHom]

@[simp, grind =]
theorem quasiCharNormOneRestriction_quasiCharOfSection (τ : IdeleNormSection K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) :
    quasiCharNormOneRestriction (quasiCharOfSection τ ω s) = ω := by
  ext u
  exact quasiCharOfSection_apply_normOne τ ω s u

@[simp, grind =]
theorem shift_quasiCharOfSection (τ : IdeleNormSection K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) :
    (quasiCharOfSection τ ω s).shift = s.re := by
  refine HeckeCharacter.shift_eq_of_norm_apply_eq_rpow fun x ↦ ?_
  rw [coe_quasiCharOfSection_apply, norm_mul, Circle.norm_coe, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (ideleClassNormReal_pos x)]
  rfl

/-- Exponential map `ℝ → ℝ≥0ˣ`, `u ↦ exp u`. -/
private def expNNRealUnits (u : ℝ) : ℝ≥0ˣ :=
  posToNNRealUnits (Real.exp u) (Real.exp_pos u)

private theorem coe_expNNRealUnits (u : ℝ) :
    ((expNNRealUnits u : ℝ≥0) : ℝ) = Real.exp u :=
  coe_posToNNRealUnits _ _

private theorem expNNRealUnits_zero : expNNRealUnits 0 = 1 :=
  Units.ext (NNReal.eq (by rw [coe_expNNRealUnits, Real.exp_zero]; rfl))

private theorem expNNRealUnits_add (u v : ℝ) :
    expNNRealUnits (u + v) = expNNRealUnits u * expNNRealUnits v :=
  Units.ext (NNReal.eq (by
    rw [coe_expNNRealUnits, Units.val_mul, NNReal.coe_mul, coe_expNNRealUnits, coe_expNNRealUnits,
      Real.exp_add]))

private theorem continuous_expNNRealUnits : Continuous expNNRealUnits := by
  refine Units.continuous_iff.mpr ⟨continuous_real_toNNReal.comp Real.continuous_exp, ?_⟩
  have hinv : (fun u : ℝ ↦ (((expNNRealUnits u)⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
      fun u : ℝ ↦ Real.toNNReal (Real.exp (-u)) := by
    funext u
    apply NNReal.eq
    rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_expNNRealUnits,
      Real.coe_toNNReal _ (Real.exp_pos _).le, Real.exp_neg]
  rw [hinv]
  exact continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_neg)

/-- Every continuous additive-to-circle homomorphism `φ : ℝ → Circle` is of the form
`u ↦ exp (i β u)` for a unique `β : ℝ`. -/
private theorem exists_real_eq_exp_I_mul_of_circle_hom (φ : ℝ → Circle) (hφ_cont : Continuous φ)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ u v : ℝ, φ (u + v) = φ u * φ v) :
    ∃ β : ℝ, ∀ u : ℝ, (φ u : ℂ) = Complex.exp (Complex.I * (β * u : ℝ)) := by
  have hnhds : ∀ᶠ u in 𝓝 (0 : ℝ), φ u ∈ Circle.centeredArc (Real.pi / 2) := by
    have hopen := Circle.isOpen_centeredArc (Real.pi / 2)
    have hmem : φ 0 ∈ Circle.centeredArc (Real.pi / 2) := by
      rw [hφ0, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
    exact hφ_cont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  have hstep : ∀ u : ℝ, |u| < δ → |Complex.arg (φ u : ℂ)| < Real.pi / 2 := fun u hu ↦ by
    have hmem : φ u ∈ Circle.centeredArc (Real.pi / 2) :=
      hball (by simpa [Real.dist_eq] using hu)
    rwa [Circle.mem_centeredArc (by linarith [Real.pi_pos])] at hmem
  have harg_half : ∀ u : ℝ, |u| < δ →
      Complex.arg (φ u : ℂ) = 2 * Complex.arg (φ (u / 2) : ℂ) := fun u hu ↦ by
    have hu2 : |u / 2| < δ := by
      rw [abs_div, abs_of_pos (two_pos (α := ℝ))]
      linarith [abs_nonneg u]
    have h1 := hstep (u / 2) hu2
    have hmul : (φ u : ℂ) = (φ (u / 2) : ℂ) * (φ (u / 2) : ℂ) := by
      have : u = u / 2 + u / 2 := by ring
      conv_lhs => rw [this, hφ_add, Circle.coe_mul]
    rw [hmul, Complex.arg_mul (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)]
    · ring
    · rw [Set.mem_Ioc]
      constructor <;> linarith [abs_lt.mp h1]
  have harg_add : ∀ u v : ℝ, |u| < δ / 2 → |v| < δ / 2 →
      Complex.arg (φ (u + v) : ℂ) = Complex.arg (φ u : ℂ) + Complex.arg (φ v : ℂ) := by
    intro u v hu hv
    have huδ : |u| < δ := by linarith
    have hvδ : |v| < δ := by linarith
    have hadd : (φ (u + v) : ℂ) = (φ u : ℂ) * (φ v : ℂ) := by rw [hφ_add, Circle.coe_mul]
    rw [hadd, Complex.arg_mul (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)]
    rw [Set.mem_Ioc]
    constructor <;> linarith [abs_lt.mp (hstep u huδ), abs_lt.mp (hstep v hvδ)]
  have hex_n : ∀ u : ℝ, ∃ n : ℕ, |u / 2 ^ n| < δ / 2 := fun u ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ |u| / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hδ))).exists
    refine ⟨n, ?_⟩
    rwa [abs_div, abs_of_pos (pow_pos (two_pos (α := ℝ)) n)]
  have hpow2 : ∀ (n : ℕ) (u : ℝ), |u| < δ →
      Complex.arg (φ u : ℂ) = (2 : ℝ) ^ n * Complex.arg (φ (u / 2 ^ n) : ℂ) := by
    intro n
    induction n with
    | zero => intro u _; simp
    | succ n ih =>
      intro u hu
      have hu2 : |u / 2| < δ := by
        rw [abs_div, abs_of_pos (two_pos (α := ℝ))]
        linarith [abs_nonneg u]
      rw [harg_half u hu, ih (u / 2) hu2, pow_succ, div_div, mul_comm ((2 : ℝ) ^ n) 2]
      ring
  let ψfun : ℝ → ℝ := fun u ↦
    let n := (hex_n u).choose
    (2 : ℝ) ^ n * Complex.arg (φ (u / 2 ^ n) : ℂ)
  have hψ_eq_of : ∀ (u : ℝ) (n : ℕ), |u / 2 ^ n| < δ / 2 →
      ψfun u = (2 : ℝ) ^ n * Complex.arg (φ (u / 2 ^ n) : ℂ) := by
    intro u n hn
    dsimp only [ψfun]
    set m := (hex_n u).choose
    have hm : |u / 2 ^ m| < δ / 2 := (hex_n u).choose_spec
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn
      have hmk : |u / 2 ^ m| < δ := lt_trans hm (half_lt_self hδ)
      rw [hk, hpow2 k (u / 2 ^ m) hmk, pow_add, div_div]
      ring
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
      have hnk : |u / 2 ^ n| < δ := lt_trans hn (half_lt_self hδ)
      rw [hk, hpow2 k (u / 2 ^ n) hnk, pow_add, div_div]
      ring
  have hψ_small : ∀ u : ℝ, |u| < δ / 2 → ψfun u = Complex.arg (φ u : ℂ) := fun u hu ↦ by
    simpa using hψ_eq_of u 0 (by simpa using hu)
  have hψ_add : ∀ u v : ℝ, ψfun (u + v) = ψfun u + ψfun v := fun u v ↦ by
    obtain ⟨n₁, hn₁⟩ := hex_n u
    obtain ⟨n₂, hn₂⟩ := hex_n v
    set n := max n₁ n₂ + 1
    have hdiv_le : ∀ x : ℝ, ∀ a b : ℕ, a ≤ b → |x / 2 ^ b| ≤ |x / 2 ^ a| := fun x a b hab ↦ by
      rw [abs_div, abs_div, abs_of_pos (pow_pos (two_pos (α := ℝ)) b),
        abs_of_pos (pow_pos (two_pos (α := ℝ)) a)]
      exact div_le_div_of_nonneg_left (abs_nonneg x) (pow_pos two_pos a)
        (pow_le_pow_right₀ one_le_two hab)
    have hu' : |u / 2 ^ n| < δ / 4 := by
      have h1 : |u / 2 ^ (max n₁ n₂)| < δ / 2 :=
        (hdiv_le u n₁ _ (le_max_left _ _)).trans_lt hn₁
      have h2 : |u / 2 ^ n| = |u / 2 ^ (max n₁ n₂)| / 2 := by
        rw [show n = max n₁ n₂ + 1 from rfl, pow_succ, ← div_div, abs_div,
          abs_of_pos (two_pos (α := ℝ))]
      linarith
    have hv' : |v / 2 ^ n| < δ / 4 := by
      have h1 : |v / 2 ^ (max n₁ n₂)| < δ / 2 :=
        (hdiv_le v n₂ _ (le_max_right _ _)).trans_lt hn₂
      have h2 : |v / 2 ^ n| = |v / 2 ^ (max n₁ n₂)| / 2 := by
        rw [show n = max n₁ n₂ + 1 from rfl, pow_succ, ← div_div, abs_div,
          abs_of_pos (two_pos (α := ℝ))]
      linarith
    have huv' : |(u + v) / 2 ^ n| < δ / 2 := by
      rw [add_div]
      exact (abs_add_le _ _).trans_lt (by linarith)
    rw [hψ_eq_of (u + v) n huv', hψ_eq_of u n (by linarith), hψ_eq_of v n (by linarith),
      add_div, harg_add _ _ (by linarith) (by linarith), mul_add]
  let ψ : ℝ →+ ℝ :=
    { toFun := ψfun
      map_zero' := by
        rw [hψ_small 0 (by simpa using half_pos hδ), hφ0, Circle.coe_one, Complex.arg_one]
      map_add' := hψ_add }
  have hψ_cont : Continuous ψ := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    obtain ⟨n, hn⟩ := hex_n x₀
    have hopen : IsOpen {x : ℝ | |x / 2 ^ n| < δ / 2} :=
      isOpen_lt (continuous_abs.comp (continuous_id.div_const _)) continuous_const
    have hinner : Continuous fun x : ℝ ↦ (φ (x / 2 ^ n) : ℂ) :=
      continuous_subtypeVal.comp (hφ_cont.comp (continuous_id.div_const _))
    have hslit : (φ (x₀ / 2 ^ n) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_not_le_zero]
      intro hle
      have harg := hstep (x₀ / 2 ^ n) (lt_trans hn (half_lt_self hδ))
      have hne0 : (φ (x₀ / 2 ^ n) : ℂ) ≠ 0 := Circle.coe_ne_zero _
      have hre : (φ (x₀ / 2 ^ n) : ℂ).re < 0 := lt_of_le_of_ne hle.1 fun h0 ↦
        hne0 (Complex.ext h0 hle.2)
      have hpi : Complex.arg (φ (x₀ / 2 ^ n) : ℂ) = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨hre, hle.2⟩
      rw [hpi, abs_of_pos Real.pi_pos] at harg
      linarith [Real.pi_pos]
    have harg_at : ContinuousAt (fun x : ℝ ↦ Complex.arg (φ (x / 2 ^ n) : ℂ)) x₀ :=
      ContinuousAt.comp (g := Complex.arg) (f := fun x : ℝ ↦ (φ (x / 2 ^ n) : ℂ))
        (Complex.continuousAt_arg hslit) hinner.continuousAt
    have hloc : ContinuousAt (fun x : ℝ ↦ (2 : ℝ) ^ n * Complex.arg (φ (x / 2 ^ n) : ℂ)) x₀ :=
      continuousAt_const.mul harg_at
    refine hloc.congr ?_
    filter_upwards [hopen.mem_nhds hn] with x hx
    exact (hψ_eq_of x n hx).symm
  refine ⟨ψ 1, fun u ↦ ?_⟩
  have hψ_lin : ψ u = ψ 1 * u := by
    have h1 : ψ u = u * ψ 1 := by simpa using map_real_smul ψ hψ_cont u 1
    rw [h1, mul_comm]
  obtain ⟨n, hn⟩ := hex_n u
  have hsmall : (φ (u / 2 ^ n) : ℂ) =
      Complex.exp (Complex.I * (Complex.arg (φ (u / 2 ^ n) : ℂ) : ℂ)) := by
    have hnorm : ‖(φ (u / 2 ^ n) : ℂ)‖ = 1 := Circle.norm_coe _
    have := Complex.norm_mul_exp_arg_mul_I (φ (u / 2 ^ n) : ℂ)
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at this
    exact this.symm
  have hpow_φ : ∀ (k : ℕ) (v : ℝ), (φ ((2 : ℝ) ^ k * v) : ℂ) = (φ v : ℂ) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      have h2 : (2 : ℝ) ^ (k + 1) * v = (2 : ℝ) ^ k * v + (2 : ℝ) ^ k * v := by
        rw [pow_succ]; ring
      rw [h2, hφ_add, Circle.coe_mul, ih v, pow_succ, pow_mul, pow_two]
  have hu_eq : u = (2 : ℝ) ^ n * (u / 2 ^ n) := by field_simp
  conv_lhs => rw [hu_eq]
  rw [hpow_φ n (u / 2 ^ n), hsmall, ← exp_natCast_mul]
  congr 1
  have hψu : ψ 1 * u = (2 : ℝ) ^ n * Complex.arg (φ (u / 2 ^ n) : ℂ) := by
    rw [← hψ_lin]
    exact hψ_eq_of u n hn
  have hcast : ((ψ 1 * u : ℝ) : ℂ) = (2 : ℂ) ^ n * (Complex.arg (φ (u / 2 ^ n) : ℂ) : ℂ) := by
    exact_mod_cast hψu
  rw [hcast]
  push_cast
  ring

/-- Every Hecke quasi-character `c` on the component `Ω(C_K)(ω)` is uniquely of the form
`quasiCharOfSection τ ω s` for a complex number `s : ℂ` (with `s.re = c.shift`). -/
theorem existsUnique_quasiCharOfSection (τ : IdeleNormSection K) (c : HeckeCharacter K) :
    ∃! s : ℂ, c = quasiCharOfSection τ (quasiCharNormOneRestriction c) s := by
  let φ : ℝ → Circle := fun u ↦
    ⟨((c.unitaryPart (τ.toClassHom (expNNRealUnits u)) : ℂˣ) : ℂ),
      mem_sphere_zero_iff_norm.mpr (HeckeCharacter.norm_unitaryPart c _)⟩
  have hφ_cont : Continuous φ :=
    (Units.continuous_val.comp
      (c.unitaryPart.continuous.comp
        (τ.toClassHom.continuous.comp continuous_expNNRealUnits))).subtype_mk _
  have hφ0 : φ 0 = 1 := Subtype.ext (by
    change ((c.unitaryPart (τ.toClassHom (expNNRealUnits 0)) : ℂˣ) : ℂ) = 1
    rw [expNNRealUnits_zero, map_one, map_one, Units.val_one])
  have hφ_add : ∀ u v : ℝ, φ (u + v) = φ u * φ v := fun u v ↦ Subtype.ext (by
    change ((c.unitaryPart (τ.toClassHom (expNNRealUnits (u + v))) : ℂˣ) : ℂ) = _
    rw [expNNRealUnits_add, map_mul, map_mul, Units.val_mul]
    rfl)
  obtain ⟨β, hβ⟩ := exists_real_eq_exp_I_mul_of_circle_hom φ hφ_cont hφ0 hφ_add
  have hc_exp : ∀ u : ℝ, ((c (τ.toClassHom (expNNRealUnits u)) : ℂˣ) : ℂ) =
      Complex.exp (((c.shift : ℂ) + Complex.I * (β : ℂ)) * (u : ℂ)) := fun u ↦ by
    have hpos : 0 < Real.exp u := Real.exp_pos u
    have hunit := HeckeCharacter.unitaryPart_apply c (τ.toClassHom (expNNRealUnits u))
    rw [IdeleNormSection.ideleClassNorm_toClassHom, coe_expNNRealUnits] at hunit
    have hφ_val : (φ u : ℂ) = ((c.unitaryPart (τ.toClassHom (expNNRealUnits u)) : ℂˣ) : ℂ) := rfl
    have hc_val : ((c (τ.toClassHom (expNNRealUnits u)) : ℂˣ) : ℂ) =
        (φ u : ℂ) * ((Real.exp u : ℝ) : ℂ) ^ (c.shift : ℂ) := by
      rw [hφ_val, hunit, mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne'),
        neg_add_cancel, Complex.cpow_zero, mul_one]
    rw [hc_val, hβ u,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, Real.log_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨(c.shift : ℂ) + Complex.I * (β : ℂ), ?_, ?_⟩
  · ext x
    have hx_split := (τ.normOneProdEquiv.symm_apply_apply x).symm
    rw [IdeleNormSection.normOneProdEquiv_symm_apply,
      IdeleNormSection.normOneProdEquiv_snd] at hx_split
    set t := ideleClassNorm x
    have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := ideleClassNormReal_pos x
    have ht_eq : t = expNNRealUnits (Real.log ((t : ℝ≥0) : ℝ)) :=
      Units.ext (NNReal.eq (by rw [coe_expNNRealUnits, Real.exp_log ht_pos]))
    have hct : ((c (τ.toClassHom t) : ℂˣ) : ℂ) =
        (ideleClassNormReal K x : ℂ) ^ ((c.shift : ℂ) + Complex.I * (β : ℂ)) := by
      have h1 : ((c (τ.toClassHom t) : ℂˣ) : ℂ) =
          Complex.exp (((c.shift : ℂ) + Complex.I * (β : ℂ)) * (Real.log ((t : ℝ≥0) : ℝ) : ℂ)) := by
        conv_lhs => rw [ht_eq]
        exact hc_exp (Real.log ((t : ℝ≥0) : ℝ))
      rw [h1, ideleClassNormReal_def,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
        ← Complex.ofReal_log ht_pos.le, mul_comm]
    conv_lhs => rw [hx_split, map_mul, Units.val_mul]
    rw [hct, coe_quasiCharOfSection_apply]
    rfl
  · intro s' hs'
    have hexp_eq : ∀ u : ℝ,
        Complex.exp (s' * (u : ℂ)) =
          Complex.exp (((c.shift : ℂ) + Complex.I * (β : ℂ)) * (u : ℂ)) := fun u ↦ by
      have hu := congrArg (fun χ : HeckeCharacter K ↦
        ((χ (τ.toClassHom (expNNRealUnits u)) : ℂˣ) : ℂ)) hs'
      rw [hc_exp, quasiCharOfSection_apply_section, coe_expNNRealUnits] at hu
      have hpos : 0 < Real.exp u := Real.exp_pos u
      have hcp : ((Real.exp u : ℝ) : ℂ) ^ s' = Complex.exp (s' * (u : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
          ← Complex.ofReal_log hpos.le, Real.log_exp, mul_comm]
      rw [hcp] at hu
      exact hu.symm
    have hd1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (s' * (u : ℂ))) s' 0 := by
      have hlin : HasDerivAt (fun u : ℝ ↦ s' * (u : ℂ)) s' 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul s'
      simpa using hlin.cexp
    have hd2 : HasDerivAt
        (fun u : ℝ ↦ Complex.exp (((c.shift : ℂ) + Complex.I * (β : ℂ)) * (u : ℂ)))
        ((c.shift : ℂ) + Complex.I * (β : ℂ)) 0 := by
      have hlin : HasDerivAt (fun u : ℝ ↦ ((c.shift : ℂ) + Complex.I * (β : ℂ)) * (u : ℂ))
          ((c.shift : ℂ) + Complex.I * (β : ℂ)) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
          ((c.shift : ℂ) + Complex.I * (β : ℂ))
      simpa using hlin.cexp
    have hfun : (fun u : ℝ ↦ Complex.exp (s' * (u : ℂ))) =
        (fun u : ℝ ↦ Complex.exp (((c.shift : ℂ) + Complex.I * (β : ℂ)) * (u : ℂ))) :=
      funext hexp_eq
    rw [hfun] at hd1
    exact hd1.unique hd2

/-- The dual quasi-character $\hat{c}(x) = |x|_K \cdot c(x)^{-1}$ in Tate's functional equation
$Z(f, c) = Z(\hat{f}, \hat{c})$. -/
@[expose] def dualQuasiChar (c : HeckeCharacter K) : HeckeCharacter K :=
  HeckeCharacter.normPow K 1 * c⁻¹

theorem dualQuasiChar_def (c : HeckeCharacter K) :
    dualQuasiChar c = HeckeCharacter.normPow K 1 * c⁻¹ := rfl

@[simp, grind =]
theorem coe_dualQuasiChar_apply (c : HeckeCharacter K) (x : IdeleClassGroup (𝓞 K) K) :
    ((dualQuasiChar c x : ℂˣ) : ℂ) = (ideleClassNormReal K x : ℂ) * ((c x : ℂˣ) : ℂ)⁻¹ := by
  have hinv : ((c⁻¹ x : ℂˣ) : ℂ) = ((c x : ℂˣ) : ℂ)⁻¹ := by
    change (((c x)⁻¹ : ℂˣ) : ℂ) = ((c x : ℂˣ) : ℂ)⁻¹
    exact Units.val_inv_eq_inv_val (c x)
  simp [dualQuasiChar, ideleClassNormReal]

@[simp, grind =]
theorem dualQuasiChar_dualQuasiChar (c : HeckeCharacter K) :
    dualQuasiChar (dualQuasiChar c) = c := by
  ext x
  simp [dualQuasiChar, mul_comm, mul_left_comm]

@[simp, grind =]
theorem shift_dualQuasiChar (c : HeckeCharacter K) :
    (dualQuasiChar c).shift = 1 - c.shift := by
  simp [dualQuasiChar, sub_eq_add_neg]

@[simp, grind =]
theorem dualQuasiChar_one :
    dualQuasiChar (1 : HeckeCharacter K) = HeckeCharacter.normPow K 1 := by
  simp [dualQuasiChar]

@[simp, grind =]
theorem dualQuasiChar_normPow_one :
    dualQuasiChar (HeckeCharacter.normPow K 1) = (1 : HeckeCharacter K) := by
  simp [dualQuasiChar]

@[simp, grind =]
theorem dualQuasiChar_quasiCharOfSection (τ : IdeleNormSection K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (s : ℂ) :
    dualQuasiChar (quasiCharOfSection τ ω s) = quasiCharOfSection τ ω⁻¹ (1 - s) := by
  ext x
  simp only [coe_dualQuasiChar_apply, coe_quasiCharOfSection_apply, mul_inv]
  have hpos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
  have hne : (ideleClassNormReal K x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hω : ((ω (τ.normOneProdEquiv x).1 : Circle) : ℂ)⁻¹ =
      ((ω⁻¹ (τ.normOneProdEquiv x).1 : Circle) : ℂ) := by
    have hmul : ((ω (τ.normOneProdEquiv x).1 : Circle) : ℂ) *
        ((ω⁻¹ (τ.normOneProdEquiv x).1 : Circle) : ℂ) = 1 := by
      change ((ω (τ.normOneProdEquiv x).1 : Circle) : ℂ) *
          (((ω (τ.normOneProdEquiv x).1)⁻¹ : Circle) : ℂ) = 1
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    exact inv_eq_of_mul_eq_one_right hmul
  rw [Complex.cpow_sub _ _ hne, Complex.cpow_one, div_eq_mul_inv, hω]
  ring

end NumberField.IdelicZeta
