/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.KoetheBochner

/-!
# Banach Lattice Structure on Köthe–Bochner Spaces

Over a measure space $(\Omega, \Sigma, \mu)$, a Köthe function space $Z(\mu)$, and a normed
lattice-ordered real Banach space $E$, this module endows `MeasureTheory.KoetheBochner μ Z E`
with its canonical pointwise $\mu$-almost-everywhere Banach lattice structure and verifies
nontriviality and concrete inhabitation. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Pointwise $\mu$-a.e. order and ordered module structure**:
  `MeasureTheory.KoetheBochner.val_injective`, `MeasureTheory.KoetheBochner.instPartialOrder`,
  `MeasureTheory.KoetheBochner.le_def`, `MeasureTheory.KoetheBochner.val_le_val`,
  `MeasureTheory.KoetheBochner.val_lt_val`, `MeasureTheory.KoetheBochner.nonneg_def`,
  `MeasureTheory.KoetheBochner.le_iff_ae`, `MeasureTheory.KoetheBochner.nonneg_iff_ae`,
  `MeasureTheory.KoetheBochner.instIsOrderedAddMonoid`,
  `MeasureTheory.KoetheBochner.instPosSMulMono`, `MeasureTheory.KoetheBochner.instSMulPosMono`,
  and `MeasureTheory.KoetheBochner.instIsOrderedModule`.
- **Pointwise lattice operations and solid norm**:
  `MeasureTheory.KoetheBochner.instSup`, `MeasureTheory.KoetheBochner.instInf`,
  `MeasureTheory.KoetheBochner.instLattice`, `MeasureTheory.KoetheBochner.val_sup`,
  `MeasureTheory.KoetheBochner.val_inf`, `MeasureTheory.KoetheBochner.val_abs`,
  `MeasureTheory.KoetheBochner.val_posPart`, `MeasureTheory.KoetheBochner.val_negPart`,
  `MeasureTheory.KoetheBochner.coeFn_sup_ae`, `MeasureTheory.KoetheBochner.coeFn_inf_ae`,
  `MeasureTheory.KoetheBochner.coeFn_abs_ae`, `MeasureTheory.KoetheBochner.coeFn_posPart_ae`,
  `MeasureTheory.KoetheBochner.coeFn_negPart_ae`, `MeasureTheory.KoetheBochner.normElement_abs`,
  `MeasureTheory.KoetheBochner.normElement_le_normElement_of_abs_le`,
  `MeasureTheory.KoetheBochner.normElement_le_normElement_of_nonneg_of_le`,
  `MeasureTheory.KoetheBochner.normElement_sup_le`,
  `MeasureTheory.KoetheBochner.normElement_inf_le`,
  `MeasureTheory.KoetheBochner.normElement_posPart_le`,
  `MeasureTheory.KoetheBochner.normElement_negPart_le`, and
  `MeasureTheory.KoetheBochner.instHasSolidNorm`.
- **Order compatibility with dual evaluation, tensors, and Bochner $L^r$ spaces**:
  `MeasureTheory.KoetheBochner.evalDualCLM_nonneg`,
  `MeasureTheory.KoetheBochner.evalDualCLM_mono`,
  `MeasureTheory.KoetheBochner.tensorToKoetheBochner_nonneg`,
  `MeasureTheory.KoetheBochner.lpEquivBochnerLp_le_iff`,
  `MeasureTheory.KoetheBochner.lpEquivBochnerLp_sup`,
  `MeasureTheory.KoetheBochner.lpEquivBochnerLp_inf`,
  `MeasureTheory.KoetheBochner.lpEquivBochnerLp_abs`,
  `MeasureTheory.KoetheBochner.ofLpTop_le_iff`, `MeasureTheory.KoetheBochner.ofLpTop_sup`,
  `MeasureTheory.KoetheBochner.ofLpTop_inf`, and `MeasureTheory.KoetheBochner.ofLpTop_abs`.
- **Nontriviality and concrete Banach lattice witnesses**:
  `MeasureTheory.KoetheBochner.instNontrivial`,
  `MeasureTheory.KoetheBochner.nontrivial_and_banachLattice_lp_two_Icc`, and
  `MeasureTheory.KoetheBochner.nontrivial_and_banachLattice_lp_two_lp_two_Icc`.

## References

- P.-K. Lin, *Köthe-Bochner Function Spaces*, Birkhäuser, Boston, 2004,
  `doi:10.1007/978-0-8176-8188-3`.
- P. Meyer-Nieberg, *Banach Lattices*, Universitext, Springer-Verlag, Berlin, 1991,
  `doi:10.1007/978-3-642-76724-1`, `ISBN 3-540-54201-9`.
- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II: Function Spaces*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete **97**, Springer-Verlag, Berlin–New York, 1979,
  `doi:10.1007/978-3-662-35347-9`.
- D. H. Fremlin, *Tensor products of Archimedean vector lattices*, Amer. J. Math. **94** (1972),
  no. 3, 777–798, `doi:10.2307/2373758`.
* Stefano Ciaci, *Locally almost square Banach lattices*, arXiv:2210.13306 (2022) (source
  licensed under CC BY 4.0).

## Tags

Köthe–Bochner space, Banach lattice, solid norm, order ideal, Bochner space
-/

public section

open scoped ENNReal

namespace MeasureTheory

namespace KoetheBochner

/-! ### 1. Pointwise Almost-Everywhere Partial Order and Ordered Module Structure -/

section Basic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inclusion `KoetheBochner.val` into `Ω →ₘ[μ] E` is injective. -/
theorem val_injective :
    Function.Injective (val : KoetheBochner μ Z E → (Ω →ₘ[μ] E)) :=
  fun _ _ ↦ KoetheBochner.ext

end Basic

section PartialOrder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]

/-- Canonical `μ`-almost-everywhere partial order on `KoetheBochner μ Z E`. -/
instance instPartialOrder : PartialOrder (KoetheBochner μ Z E) :=
  PartialOrder.lift val val_injective

/-- Defining equivalence for the partial order on `KoetheBochner μ Z E`. -/
theorem le_def {Φ Ψ : KoetheBochner μ Z E} : Φ ≤ Ψ ↔ Φ.val ≤ Ψ.val := Iff.rfl

/-- `KoetheBochner.val` reflects and preserves `≤`. -/
@[simp, grind =]
theorem val_le_val {Φ Ψ : KoetheBochner μ Z E} : Φ.val ≤ Ψ.val ↔ Φ ≤ Ψ := Iff.rfl

/-- `KoetheBochner.val` reflects and preserves `<`. -/
@[simp, grind =]
theorem val_lt_val {Φ Ψ : KoetheBochner μ Z E} : Φ.val < Ψ.val ↔ Φ < Ψ := Iff.rfl

/-- Characterization of `0 ≤ Φ` in `KoetheBochner μ Z E` via `Ω →ₘ[μ] E`. -/
theorem nonneg_def {Φ : KoetheBochner μ Z E} : 0 ≤ Φ ↔ (0 : Ω →ₘ[μ] E) ≤ Φ.val := Iff.rfl

/-- Almost-everywhere characterization of `Φ ≤ Ψ` in `KoetheBochner μ Z E`. -/
theorem le_iff_ae {Φ Ψ : KoetheBochner μ Z E} :
    Φ ≤ Ψ ↔ ∀ᵐ ω ∂μ, (Φ.val : Ω → E) ω ≤ Ψ.val ω :=
  AEEqFun.coeFn_le.symm

/-- Almost-everywhere characterization of nonnegativity `0 ≤ Φ` in `KoetheBochner μ Z E`. -/
theorem nonneg_iff_ae {Φ : KoetheBochner μ Z E} :
    0 ≤ Φ ↔ ∀ᵐ ω ∂μ, (0 : E) ≤ Φ.val ω := by
  rw [le_iff_ae, val_zero]
  have h0 : ((0 : Ω →ₘ[μ] E) : Ω → E) =ᵐ[μ] (0 : Ω → E) := AEEqFun.coeFn_zero
  exact ⟨fun h ↦ by filter_upwards [h, h0] with ω hle hω; rwa [hω] at hle,
    fun h ↦ by filter_upwards [h, h0] with ω hle hω; rwa [hω]⟩

end PartialOrder

section OrderedModule

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]

/-- Addition on `KoetheBochner μ Z E` preserves the `μ`-a.e. partial order. -/
instance instIsOrderedAddMonoid [IsOrderedAddMonoid E] :
    IsOrderedAddMonoid (KoetheBochner μ Z E) where
  add_le_add_left Φ Ψ hle Γ := by
    rw [le_iff_ae] at hle ⊢
    rw [val_add, val_add]
    filter_upwards [AEEqFun.coeFn_add Φ.val Γ.val, AEEqFun.coeFn_add Ψ.val Γ.val, hle]
      with ω h1 h2 hω
    rw [h1, h2, Pi.add_apply, Pi.add_apply]
    exact add_le_add_left hω (Γ.val ω)

/-- Nonnegative real scalar multiplication preserves the `μ`-a.e. order on `KoetheBochner μ Z E`.
-/
instance instPosSMulMono [PosSMulMono ℝ E] : PosSMulMono ℝ (KoetheBochner μ Z E) where
  smul_le_smul_of_nonneg_left c hc Φ Ψ hle := by
    rw [le_iff_ae] at hle ⊢
    rw [val_smul, val_smul]
    filter_upwards [AEEqFun.coeFn_smul c Φ.val, AEEqFun.coeFn_smul c Ψ.val, hle]
      with ω h1 h2 hω
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply]
    exact smul_le_smul_of_nonneg_left hω hc

/-- Scalar multiplication of nonnegative elements in `KoetheBochner μ Z E` is monotone in the
scalar. -/
instance instSMulPosMono [SMulPosMono ℝ E] : SMulPosMono ℝ (KoetheBochner μ Z E) where
  smul_le_smul_of_nonneg_right Φ hΦ c d hcd := by
    rw [nonneg_iff_ae] at hΦ
    rw [le_iff_ae, val_smul, val_smul]
    filter_upwards [AEEqFun.coeFn_smul c Φ.val, AEEqFun.coeFn_smul d Φ.val, hΦ]
      with ω h1 h2 hω
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply]
    exact smul_le_smul_of_nonneg_right hcd hω

/-- `KoetheBochner μ Z E` is an ordered real vector space whenever `E` is. -/
instance instIsOrderedModule [PosSMulMono ℝ E] [SMulPosMono ℝ E] :
    IsOrderedModule ℝ (KoetheBochner μ Z E) where

end OrderedModule

/-! ### 2. Pointwise Lattice Operations and Solid Norm -/

section Lattice

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] in
private lemma normProfile_le_toAEEqFun_add {φ : Ω →ₘ[μ] E} {Φ Ψ : KoetheBochner μ Z E}
    (hφ : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ ‖Φ.val ω‖ + ‖Ψ.val ω‖) :
    AEEqFun.normProfile φ ≤
      KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement + Ψ.normElement) := by
  rw [← AEEqFun.coeFn_le, map_add]
  filter_upwards [AEEqFun.coeFn_normProfile φ, Φ.coeFn_toAEEqFun_normElement,
    Ψ.coeFn_toAEEqFun_normElement,
    AEEqFun.coeFn_add (KoetheFunctionSpace.toAEEqFun (μ := μ) Φ.normElement)
      (KoetheFunctionSpace.toAEEqFun (μ := μ) Ψ.normElement), hφ]
    with ω hnp hΦ hΨ hadd hω
  rw [hnp, hadd, Pi.add_apply, hΦ, hΨ]
  exact hω

private lemma normProfile_sup_le (Φ Ψ : KoetheBochner μ Z E) :
    AEEqFun.normProfile (Φ.val ⊔ Ψ.val) ≤
      KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement + Ψ.normElement) :=
  normProfile_le_toAEEqFun_add <| by
    filter_upwards [AEEqFun.coeFn_sup Φ.val Ψ.val] with ω hsup
    rw [hsup]
    exact norm_sup_le_add (Φ.val ω) (Ψ.val ω)

private lemma normProfile_inf_le (Φ Ψ : KoetheBochner μ Z E) :
    AEEqFun.normProfile (Φ.val ⊓ Ψ.val) ≤
      KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement + Ψ.normElement) :=
  normProfile_le_toAEEqFun_add <| by
    filter_upwards [AEEqFun.coeFn_inf Φ.val Ψ.val] with ω hinf
    rw [hinf]
    exact norm_inf_le_add (Φ.val ω) (Ψ.val ω)

/-- Pointwise `μ`-a.e. binary supremum on `KoetheBochner μ Z E`. -/
noncomputable instance instSup : Max (KoetheBochner μ Z E) where
  max Φ Ψ := ofNormProfileLe (φ := Φ.val ⊔ Ψ.val) (g := Φ.normElement + Ψ.normElement) <| by
    exact (normProfile_sup_le Φ Ψ).trans (le_abs_self _)

/-- Pointwise `μ`-a.e. binary infimum on `KoetheBochner μ Z E`. -/
noncomputable instance instInf : Min (KoetheBochner μ Z E) where
  min Φ Ψ := ofNormProfileLe (φ := Φ.val ⊓ Ψ.val) (g := Φ.normElement + Ψ.normElement) <| by
    exact (normProfile_inf_le Φ Ψ).trans (le_abs_self _)

/-- `KoetheBochner.val` preserves binary suprema. -/
@[simp, grind =]
theorem val_sup (Φ Ψ : KoetheBochner μ Z E) : (Φ ⊔ Ψ).val = Φ.val ⊔ Ψ.val := rfl

/-- `KoetheBochner.val` preserves binary infima. -/
@[simp, grind =]
theorem val_inf (Φ Ψ : KoetheBochner μ Z E) : (Φ ⊓ Ψ).val = Φ.val ⊓ Ψ.val := rfl

/-- Canonical pointwise `μ`-a.e. lattice structure on `KoetheBochner μ Z E`. Its underlying
`PartialOrder` is definitionally `KoetheBochner.instPartialOrder`. -/
noncomputable instance instLattice : Lattice (KoetheBochner μ Z E) :=
  val_injective.lattice val (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) val_sup val_inf

/-- `KoetheBochner.val` preserves lattice absolute values. -/
@[simp, grind =]
theorem val_abs (Φ : KoetheBochner μ Z E) : |Φ|.val = |Φ.val| := by
  change (Φ ⊔ -Φ).val = Φ.val ⊔ -Φ.val
  rw [val_sup, val_neg]

/-- `KoetheBochner.val` preserves positive parts. -/
@[simp, grind =]
theorem val_posPart (Φ : KoetheBochner μ Z E) : Φ⁺.val = (Φ.val)⁺ := by
  rw [posPart_def, posPart_def, val_sup, val_zero]

/-- `KoetheBochner.val` preserves negative parts. -/
@[simp, grind =]
theorem val_negPart (Φ : KoetheBochner μ Z E) : Φ⁻.val = (Φ.val)⁻ := by
  rw [negPart_def, negPart_def, val_sup, val_neg, val_zero]

/-- Almost-everywhere representative identity for binary suprema in `KoetheBochner μ Z E`. -/
theorem coeFn_sup_ae (Φ Ψ : KoetheBochner μ Z E) :
    ((Φ ⊔ Ψ).val : Ω → E) =ᵐ[μ] fun ω ↦ Φ.val ω ⊔ Ψ.val ω := by
  rw [val_sup]
  exact AEEqFun.coeFn_sup Φ.val Ψ.val

/-- Almost-everywhere representative identity for binary infima in `KoetheBochner μ Z E`. -/
theorem coeFn_inf_ae (Φ Ψ : KoetheBochner μ Z E) :
    ((Φ ⊓ Ψ).val : Ω → E) =ᵐ[μ] fun ω ↦ Φ.val ω ⊓ Ψ.val ω := by
  rw [val_inf]
  exact AEEqFun.coeFn_inf Φ.val Ψ.val

/-- Almost-everywhere representative identity for lattice absolute values in
`KoetheBochner μ Z E`. -/
theorem coeFn_abs_ae (Φ : KoetheBochner μ Z E) :
    (|Φ|.val : Ω → E) =ᵐ[μ] fun ω ↦ |Φ.val ω| := by
  rw [val_abs]
  exact AEEqFun.coeFn_abs Φ.val

/-- Almost-everywhere representative identity for positive parts in `KoetheBochner μ Z E`. -/
theorem coeFn_posPart_ae (Φ : KoetheBochner μ Z E) :
    (Φ⁺.val : Ω → E) =ᵐ[μ] fun ω ↦ (Φ.val ω)⁺ := by
  rw [val_posPart, posPart_def]
  filter_upwards [AEEqFun.coeFn_sup Φ.val 0,
    (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] E) : Ω → E) =ᵐ[μ] 0)] with ω hsup h0
  rw [hsup, h0, Pi.zero_apply, ← posPart_def]

/-- Almost-everywhere representative identity for negative parts in `KoetheBochner μ Z E`. -/
theorem coeFn_negPart_ae (Φ : KoetheBochner μ Z E) :
    (Φ⁻.val : Ω → E) =ᵐ[μ] fun ω ↦ (Φ.val ω)⁻ := by
  rw [val_negPart, negPart_def]
  filter_upwards [AEEqFun.coeFn_sup (-Φ.val) 0, AEEqFun.coeFn_neg Φ.val,
    (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] E) : Ω → E) =ᵐ[μ] 0)] with ω hsup hneg h0
  rw [hsup, hneg, h0, Pi.neg_apply, Pi.zero_apply, ← negPart_def]

/-- The norm element in `Z` is invariant under taking the lattice modulus `|Φ|`. -/
@[simp, grind =]
theorem normElement_abs (Φ : KoetheBochner μ Z E) : |Φ|.normElement = Φ.normElement := by
  apply KoetheFunctionSpace.ext_ae (μ := μ)
  filter_upwards [|Φ|.coeFn_toAEEqFun_normElement, Φ.coeFn_toAEEqFun_normElement,
    coeFn_abs_ae Φ] with ω h1 h2 habs
  rw [h1, h2, habs, norm_abs_eq_norm]

/-- Domination `|Φ| ≤ |Ψ|` in `KoetheBochner μ Z E` implies `Φ.normElement ≤ Ψ.normElement` in
`Z`. -/
theorem normElement_le_normElement_of_abs_le {Φ Ψ : KoetheBochner μ Z E} (h : |Φ| ≤ |Ψ|) :
    Φ.normElement ≤ Ψ.normElement := by
  rw [← KoetheFunctionSpace.ae_le_iff_le (μ := μ)]
  filter_upwards [le_iff_ae.mp h, coeFn_abs_ae Φ, coeFn_abs_ae Ψ,
    Φ.coeFn_toAEEqFun_normElement, Ψ.coeFn_toAEEqFun_normElement]
    with ω hle hΦabs hΨabs hΦnp hΨnp
  rw [hΦabs, hΨabs] at hle
  rw [hΦnp, hΨnp]
  exact HasSolidNorm.solid hle

/-- If `0 ≤ Φ ≤ Ψ` in `KoetheBochner μ Z E`, then `Φ.normElement ≤ Ψ.normElement` in `Z`. -/
theorem normElement_le_normElement_of_nonneg_of_le {Φ Ψ : KoetheBochner μ Z E}
    (hΦ : 0 ≤ Φ) (hΦΨ : Φ ≤ Ψ) : Φ.normElement ≤ Ψ.normElement :=
  normElement_le_normElement_of_abs_le (abs_le_abs_of_nonneg hΦ hΦΨ)

/-- Subadditivity of `normElement` under binary suprema: `(Φ ⊔ Ψ).normElement ≤ Φ.normElement +
Ψ.normElement`. -/
theorem normElement_sup_le (Φ Ψ : KoetheBochner μ Z E) :
    (Φ ⊔ Ψ).normElement ≤ Φ.normElement + Ψ.normElement := by
  rw [← KoetheFunctionSpace.toAEEqFun_le_toAEEqFun (μ := μ), toAEEqFun_normElement, val_sup]
  exact normProfile_sup_le Φ Ψ

/-- Subadditivity of `normElement` under binary infima: `(Φ ⊓ Ψ).normElement ≤ Φ.normElement +
Ψ.normElement`. -/
theorem normElement_inf_le (Φ Ψ : KoetheBochner μ Z E) :
    (Φ ⊓ Ψ).normElement ≤ Φ.normElement + Ψ.normElement := by
  rw [← KoetheFunctionSpace.toAEEqFun_le_toAEEqFun (μ := μ), toAEEqFun_normElement, val_inf]
  exact normProfile_inf_le Φ Ψ

/-- Norm-element domination for the positive part: `Φ⁺.normElement ≤ Φ.normElement`. -/
theorem normElement_posPart_le (Φ : KoetheBochner μ Z E) : Φ⁺.normElement ≤ Φ.normElement :=
  normElement_le_normElement_of_abs_le <| by
    rw [abs_of_nonneg (posPart_nonneg Φ)]
    exact sup_le (le_abs_self Φ) (abs_nonneg Φ)

/-- Norm-element domination for the negative part: `Φ⁻.normElement ≤ Φ.normElement`. -/
theorem normElement_negPart_le (Φ : KoetheBochner μ Z E) : Φ⁻.normElement ≤ Φ.normElement :=
  normElement_le_normElement_of_abs_le <| by
    rw [abs_of_nonneg (negPart_nonneg Φ)]
    exact sup_le (neg_le_abs Φ) (abs_nonneg Φ)

/-- Solid-norm Banach lattice instance on `KoetheBochner μ Z E`. -/
instance instHasSolidNorm : HasSolidNorm (KoetheBochner μ Z E) where
  solid Φ Ψ h := by
    rw [norm_def, norm_def]
    exact HasSolidNorm.solid <| abs_le_abs_of_nonneg Φ.normElement_nonneg <|
      normElement_le_normElement_of_abs_le h

end Lattice

/-! ### 3. Order Compatibility with Dual Evaluation, Tensor Products, and Bochner `Lᵖ` -/

section Compatibility

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive continuous linear functional `ℓ : StrongDual ℝ E` induces a positive operator
`KoetheBochner.evalDualCLM ℓ : KoetheBochner μ Z E →L[ℝ] Z`. -/
theorem evalDualCLM_nonneg [PartialOrder E] {ℓ : StrongDual ℝ E}
    (hℓ : ∀ x : E, 0 ≤ x → 0 ≤ ℓ x) {Φ : KoetheBochner μ Z E} (hΦ : 0 ≤ Φ) :
    0 ≤ evalDualCLM (μ := μ) ℓ Φ := by
  rw [← KoetheFunctionSpace.ae_nonneg_iff_nonneg (μ := μ)]
  rw [nonneg_iff_ae] at hΦ
  filter_upwards [coeFn_toAEEqFun_evalDualCLM (μ := μ) ℓ Φ, hΦ] with ω hev hω
  rw [hev]
  exact hℓ (Φ.val ω) hω

/-- A positive continuous linear functional `ℓ : StrongDual ℝ E` induces a monotone operator
`KoetheBochner.evalDualCLM ℓ : KoetheBochner μ Z E →L[ℝ] Z`. -/
theorem evalDualCLM_mono [PartialOrder E] [IsOrderedAddMonoid E] {ℓ : StrongDual ℝ E}
    (hℓ : ∀ x : E, 0 ≤ x → 0 ≤ ℓ x) :
    Monotone (evalDualCLM (μ := μ) (Z := Z) ℓ) := by
  intro Φ Ψ hle
  rw [← sub_nonneg, ← map_sub]
  exact evalDualCLM_nonneg hℓ (sub_nonneg.mpr hle)

/-- Pure tensors `x ⊗ₜ g` of nonnegative factors map into the positive cone of
`KoetheBochner μ Z E`. -/
theorem tensorToKoetheBochner_nonneg [PartialOrder E] [PosSMulMono ℝ E] {x : E} {g : Z}
    (hx : 0 ≤ x) (hg : 0 ≤ g) :
    0 ≤ tensorToKoetheBochner (μ := μ) (x ⊗ₜ[ℝ] g) := by
  rw [nonneg_iff_ae]
  have hg_ae : (0 : Ω → ℝ) ≤ᵐ[μ] KoetheFunctionSpace.toAEEqFun (μ := μ) g :=
    (KoetheFunctionSpace.ae_nonneg_iff_nonneg (μ := μ)).mpr hg
  filter_upwards [coeFn_val_tensorToKoetheBochner_tmul (μ := μ) x g, hg_ae] with ω htm hω
  rw [htm]
  exact smul_nonneg hω hx

/-- The canonical identification `KoetheBochner.lpEquivBochnerLp` preserves and reflects the
`μ`-a.e. partial order. -/
@[simp, grind =]
theorem lpEquivBochnerLp_le_iff [PartialOrder E] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {Φ Ψ : KoetheBochner μ (Lp ℝ r μ) E} :
    lpEquivBochnerLp Φ ≤ lpEquivBochnerLp Ψ ↔ Φ ≤ Ψ := by
  rw [← Subtype.coe_le_coe, coe_lpEquivBochnerLp, coe_lpEquivBochnerLp, val_le_val]

/-- `KoetheBochner.lpEquivBochnerLp` preserves binary suprema. -/
@[simp, grind =]
theorem lpEquivBochnerLp_sup [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (Φ Ψ : KoetheBochner μ (Lp ℝ r μ) E) :
    lpEquivBochnerLp (Φ ⊔ Ψ) = lpEquivBochnerLp Φ ⊔ lpEquivBochnerLp Ψ := by
  apply Subtype.ext
  change (lpEquivBochnerLp (Φ ⊔ Ψ) : Ω →ₘ[μ] E) = (lpEquivBochnerLp Φ : Ω →ₘ[μ] E) ⊔ _
  rw [coe_lpEquivBochnerLp, coe_lpEquivBochnerLp, coe_lpEquivBochnerLp, val_sup]

/-- `KoetheBochner.lpEquivBochnerLp` preserves binary infima. -/
@[simp, grind =]
theorem lpEquivBochnerLp_inf [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (Φ Ψ : KoetheBochner μ (Lp ℝ r μ) E) :
    lpEquivBochnerLp (Φ ⊓ Ψ) = lpEquivBochnerLp Φ ⊓ lpEquivBochnerLp Ψ := by
  apply Subtype.ext
  change (lpEquivBochnerLp (Φ ⊓ Ψ) : Ω →ₘ[μ] E) = (lpEquivBochnerLp Φ : Ω →ₘ[μ] E) ⊓ _
  rw [coe_lpEquivBochnerLp, coe_lpEquivBochnerLp, coe_lpEquivBochnerLp, val_inf]

/-- `KoetheBochner.lpEquivBochnerLp` preserves lattice absolute values. -/
@[simp, grind =]
theorem lpEquivBochnerLp_abs [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (Φ : KoetheBochner μ (Lp ℝ r μ) E) :
    lpEquivBochnerLp |Φ| = |lpEquivBochnerLp Φ| := by
  change lpEquivBochnerLp (Φ ⊔ -Φ) = lpEquivBochnerLp Φ ⊔ -lpEquivBochnerLp Φ
  rw [lpEquivBochnerLp_sup, map_neg]

section BanachFunctionSpace

variable [IsBanachFunctionSpace μ Z]

/-- The bounded embedding `KoetheBochner.ofLpTop` preserves and reflects the `μ`-a.e. partial
order. -/
@[simp, grind =]
theorem ofLpTop_le_iff [PartialOrder E] {f g : Lp E ∞ μ} :
    ofLpTop (μ := μ) (Z := Z) f ≤ ofLpTop (μ := μ) (Z := Z) g ↔ f ≤ g := by
  rw [← val_le_val, val_ofLpTop, val_ofLpTop, Subtype.coe_le_coe]

/-- `KoetheBochner.ofLpTop` preserves binary suprema. -/
@[simp, grind =]
theorem ofLpTop_sup [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    (f g : Lp E ∞ μ) :
    ofLpTop (μ := μ) (Z := Z) (f ⊔ g) =
      ofLpTop (μ := μ) (Z := Z) f ⊔ ofLpTop (μ := μ) (Z := Z) g :=
  KoetheBochner.ext <| by simp only [val_ofLpTop, val_sup]; rfl

/-- `KoetheBochner.ofLpTop` preserves binary infima. -/
@[simp, grind =]
theorem ofLpTop_inf [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    (f g : Lp E ∞ μ) :
    ofLpTop (μ := μ) (Z := Z) (f ⊓ g) =
      ofLpTop (μ := μ) (Z := Z) f ⊓ ofLpTop (μ := μ) (Z := Z) g :=
  KoetheBochner.ext <| by simp only [val_ofLpTop, val_inf]; rfl

/-- `KoetheBochner.ofLpTop` preserves lattice absolute values. -/
@[simp, grind =]
theorem ofLpTop_abs [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    (f : Lp E ∞ μ) :
    ofLpTop (μ := μ) (Z := Z) |f| = |ofLpTop (μ := μ) (Z := Z) f| := by
  change ofLpTop (μ := μ) (Z := Z) (f ⊔ -f) =
    ofLpTop (μ := μ) (Z := Z) f ⊔ -ofLpTop (μ := μ) (Z := Z) f
  rw [ofLpTop_sup, map_neg]

end BanachFunctionSpace

end Compatibility

/-! ### 4. Nontriviality and Concrete Banach Lattice Witnesses -/

section Nontrivial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `KoetheBochner μ Z E` is nontrivial whenever both `Z` and `E` are nontrivial. -/
instance instNontrivial [Nontrivial Z] [Nontrivial E] : Nontrivial (KoetheBochner μ Z E) := by
  obtain ⟨g, hg⟩ := exists_ne (0 : Z)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨tensorToKoetheBochner (μ := μ) (x ⊗ₜ[ℝ] g), 0, fun h0 ↦ ?_⟩
  have hnorm : ‖tensorToKoetheBochner (μ := μ) (x ⊗ₜ[ℝ] g)‖ = 0 := by rw [h0, norm_zero]
  rw [norm_tensorToKoetheBochner_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm
  exact hnorm.elim hx hg

end Nontrivial

section Witnesses

/-- Concrete non-vacuity witness: `KoetheBochner μ₀ (Lp ℝ 2 μ₀) ℝ` for
`μ₀ = volume.restrict (Set.Icc 0 1)` is a nontrivial complete Banach lattice. -/
theorem nontrivial_and_banachLattice_lp_two_Icc :
    Nontrivial (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ℝ) ∧
    CompleteSpace (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ℝ) ∧
    IsOrderedAddMonoid (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ℝ) ∧
    PosSMulMono ℝ (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ℝ) ∧
    SMulPosMono ℝ (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ℝ) ∧
    IsOrderedModule ℝ (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ℝ) ∧
    HasSolidNorm (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ℝ) := by
  have : Nontrivial (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
    nontrivial_and_isBanachFunctionSpace_lp_two_Icc.1
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- Infinite-dimensional fiber non-vacuity witness: `KoetheBochner μ₀ (Lp ℝ 2 μ₀) (Lp ℝ 2 μ₀)`
for `μ₀ = volume.restrict (Set.Icc 0 1)` is a nontrivial complete Banach lattice. -/
theorem nontrivial_and_banachLattice_lp_two_lp_two_Icc :
    Nontrivial (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
    CompleteSpace (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
    IsOrderedAddMonoid (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
    PosSMulMono ℝ (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
    SMulPosMono ℝ (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
    IsOrderedModule ℝ (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
    HasSolidNorm (KoetheBochner ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) := by
  have : Nontrivial (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
    nontrivial_and_isBanachFunctionSpace_lp_two_Icc.1
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

end Witnesses

end KoetheBochner

end MeasureTheory
