module

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Basic
public import PaperLib.MeasureTheory.OptimalTransport.LipschitzFree
public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm

import Mathlib.Analysis.Normed.Group.Completeness

/-!
# Köthe–Bochner Spaces and the $\Delta_Z$ Tensor Crossnorm

Over a measure space $(\Omega, \Sigma, \mu)$, a Köthe function space $Z(\mu)$, and a real normed
space $E$, this module develops:
1. **Norm profiles and Köthe–Bochner spaces**: `AEEqFun.normProfile`, `KoetheBochner μ Z E` with
   Riesz–Fischer completeness (`CompleteSpace` without Fatou hypotheses), dual evaluation
   `KoetheBochner.evalDualCLM`, $L^\infty$ and simple-function embeddings in Banach function
   spaces, general Köthe simple-fiber decomposition, and `KoetheBochner.lpEquivBochnerLp`.
2. **The $\Delta_Z$ tensor crossnorm and completion**: `KoetheBochner.tensorToKoetheBochner`,
   `DeltaTensor μ E Z`, the reasonable crossnorm sandwich between `injectiveSeminorm` and
   `projectiveSeminorm`, `CompletedDeltaTensor μ E Z`, `CompletedDeltaTensor.toKoetheBochnerLI`,
   density criteria for surjectivity, and Bochner $L^r(\mu; E)$ isometries ($1 \le r < \infty$).
3. **Endpoint counterexample at $r = \infty$**: non-surjectivity of `toKoetheBochnerLI` and
   non-density of simple functions for $\mu_0 = \mathrm{volume}|_{[0, 1]}$ and
   $E = \mathrm{Lip}_0(\mathbb{R}, 0)$, contrasted with surjectivity at $r = 2$.

## Main declarations

- `AEEqFun`: `normProfile`, `coeFn_normProfile`, `normProfile_add_le`.
- `KoetheBochner`: `normElement`, `instNormedAddCommGroup`, `instNormedSpace`, `instCompleteSpace`,
  `evalDualCLM`, `ofLpTop`, `ofSimpleFunc`, `indicator_preimage_mem_range_of_simpleFunc`,
  `exists_fin_disjoint_indicator_tmul_sum_of_simpleFunc`, `lpEquivBochnerLp`,
  `tensorToKoetheBochner`, `tensorToKoetheBochner_injective`.
- `DeltaTensor`: `equiv`, `tmul`, `norm_tmul`, `injectiveSeminorm_le_norm`,
  `norm_le_projectiveSeminorm`, `toKoetheBochnerLI`.
- `CompletedDeltaTensor`: `toKoetheBochnerLI`, `surjective_toKoetheBochnerLI_iff`,
  `surjective_toKoetheBochnerLI_of_dense_simpleFunc`, `equivKoetheBochnerOfDense`,
  `lpEquivKoetheBochner`, `lpEquivBochnerLp`,
  `not_surjective_toKoetheBochnerLI_lp_top_lipZero_Icc`,
  `not_dense_simpleFunc_koetheBochner_lp_top_lipZero_Icc`,
  `surjective_toKoetheBochnerLI_lp_two_lipZero_Icc`.

## References

* Roger Arnau, Jose M. Calabuig, Ezgi Erdoğan, Enrique A. Sánchez Pérez, *Lattice Lipschitz
  superposition operators on Banach function spaces*, arXiv:2406.03895 (2024) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open Filter
open scoped ENNReal NNReal TensorProduct Topology

namespace MeasureTheory

/-! ### 1. Pointwise Norm Profile in $L^0(\mu)$ -/

namespace AEEqFun
section Seminormed
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [SeminormedAddCommGroup E]

/-- Pointwise norm profile `ω ↦ ‖Φ ω‖` of an `L⁰(μ; E)` class `Φ : Ω →ₘ[μ] E` in `Ω →ₘ[μ] ℝ`. -/
def normProfile (Φ : Ω →ₘ[μ] E) : Ω →ₘ[μ] ℝ := AEEqFun.comp Norm.norm continuous_norm Φ

/-- Defining identity for `AEEqFun.normProfile`. -/
theorem normProfile_def (Φ : Ω →ₘ[μ] E) :
    normProfile Φ = AEEqFun.comp Norm.norm continuous_norm Φ := by rfl

/-- Any representative of `AEEqFun.normProfile Φ` agrees `μ`-a.e. with `ω ↦ ‖Φ ω‖`. -/
theorem coeFn_normProfile (Φ : Ω →ₘ[μ] E) : (normProfile Φ : Ω → ℝ) =ᵐ[μ] fun ω ↦ ‖Φ ω‖ :=
  AEEqFun.coeFn_comp Norm.norm continuous_norm Φ

/-- The norm profile of `0 : Ω →ₘ[μ] E` is `0`. -/
@[simp, grind =] theorem normProfile_zero : normProfile (0 : Ω →ₘ[μ] E) = 0 := by
  apply AEEqFun.ext
  filter_upwards [coeFn_normProfile (0 : Ω →ₘ[μ] E),
    (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] E) : Ω → E) =ᵐ[μ] 0),
    (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with ω hnp h0E h0R
  rw [hnp, h0E, h0R, Pi.zero_apply, Pi.zero_apply, norm_zero]

/-- Negation leaves `AEEqFun.normProfile` unchanged. -/
@[simp, grind =] theorem normProfile_neg (Φ : Ω →ₘ[μ] E) : normProfile (-Φ) = normProfile Φ := by
  apply AEEqFun.ext
  filter_upwards [coeFn_normProfile (-Φ), coeFn_normProfile Φ, AEEqFun.coeFn_neg Φ]
    with ω hneg hpos hcoe
  rw [hneg, hpos, hcoe, Pi.neg_apply, norm_neg]

/-- Positive-homogeneity of `AEEqFun.normProfile` under scalar multiplication. -/
@[simp, grind =] theorem normProfile_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (Φ : Ω →ₘ[μ] E) : normProfile (c • Φ) = ‖c‖ • normProfile Φ := by
  apply AEEqFun.ext
  filter_upwards [coeFn_normProfile (c • Φ), coeFn_normProfile Φ, AEEqFun.coeFn_smul c Φ,
    AEEqFun.coeFn_smul ‖c‖ (normProfile Φ)] with ω hcΦ hΦ hsm₁ hsm₂
  rw [hcΦ, hsm₁, Pi.smul_apply, norm_smul, hsm₂, Pi.smul_apply, smul_eq_mul, hΦ]

/-- The norm profile of any `Φ : Ω →ₘ[μ] E` is nonnegative in `Ω →ₘ[μ] ℝ`. -/
theorem normProfile_nonneg (Φ : Ω →ₘ[μ] E) : 0 ≤ normProfile Φ := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [(AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0),
    coeFn_normProfile Φ] with ω h0 hΦ
  rw [h0, Pi.zero_apply, hΦ]; exact norm_nonneg _

@[simp, grind =] theorem abs_normProfile (Φ : Ω →ₘ[μ] E) : |normProfile Φ| = normProfile Φ := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_abs (normProfile Φ), coeFn_normProfile Φ] with ω habs hnp
  rw [habs, hnp, abs_of_nonneg (norm_nonneg _)]

/-- Pointwise triangle inequality for `AEEqFun.normProfile` in `Ω →ₘ[μ] ℝ`. -/
theorem normProfile_add_le (Φ Ψ : Ω →ₘ[μ] E) :
    normProfile (Φ + Ψ) ≤ normProfile Φ + normProfile Ψ := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [coeFn_normProfile (Φ + Ψ), coeFn_normProfile Φ, coeFn_normProfile Ψ,
    AEEqFun.coeFn_add Φ Ψ, AEEqFun.coeFn_add (normProfile Φ) (normProfile Ψ)]
    with ω hΦΨ hΦ hΨ hadd₁ hadd₂
  rw [hΦΨ, hadd₁, Pi.add_apply, hadd₂, Pi.add_apply, hΦ, hΨ]; exact norm_add_le _ _

/-- Subtractive triangle inequality for `AEEqFun.normProfile` in `Ω →ₘ[μ] ℝ`. -/
theorem normProfile_sub_le (Φ Ψ : Ω →ₘ[μ] E) :
    normProfile (Φ - Ψ) ≤ normProfile Φ + normProfile Ψ := by
  simpa only [sub_eq_add_neg, normProfile_neg] using normProfile_add_le Φ (-Ψ)
end Seminormed

section Normed
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E]
@[simp, grind =] theorem normProfile_eq_zero {Φ : Ω →ₘ[μ] E} : normProfile Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h ↦ AEEqFun.ext ?_, fun h ↦ h ▸ normProfile_zero⟩
  have h0R : (normProfile Φ : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := h ▸ AEEqFun.coeFn_zero
  filter_upwards [coeFn_normProfile Φ, h0R,
    (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] E) : Ω → E) =ᵐ[μ] 0)] with ω hnp h0 h0E
  rw [h0E, Pi.zero_apply]; exact norm_eq_zero.mp (hnp.symm.trans h0)
end Normed
end AEEqFun

private lemma abs_ae_eq_fun_le_iff_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω →ₘ[μ] ℝ} : |a| ≤ |b| ↔ ∀ᵐ ω ∂μ, |a ω| ≤ |b ω| := by
  rw [← AEEqFun.coeFn_le]
  exact ⟨fun h ↦ by filter_upwards [h, AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω hω ha hb
                    rwa [ha, hb] at hω,
         fun h ↦ by filter_upwards [h, AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω hω ha hb
                    rwa [ha, hb]⟩

/-! ### 2. Köthe–Bochner Space `KoetheBochner μ Z E` -/

/-- The *Köthe–Bochner space* $Z(\mu, E)$ of `μ`-equivalence classes `Φ : Ω →ₘ[μ] E` whose
pointwise norm profile `AEEqFun.normProfile Φ` belongs to the image of a Köthe function space `Z`
inside `Ω →ₘ[μ] ℝ`. -/
@[ext]
structure KoetheBochner {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z E : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    [KoetheFunctionSpace μ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying `μ`-a.e. equivalence class in `Ω →ₘ[μ] E`. -/
  val : Ω →ₘ[μ] E
  /-- Membership of the norm profile `ω ↦ ‖val ω‖` in the Köthe ideal `Z`. -/
  exists_toAEEqFun_eq_normProfile :
    ∃ g : Z, KoetheFunctionSpace.toAEEqFun (μ := μ) g = AEEqFun.normProfile val

namespace KoetheBochner

section Basic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unique element of `Z` whose `L⁰(μ)` image equals `AEEqFun.normProfile Φ.val`. -/
@[expose] def normElement (Φ : KoetheBochner μ Z E) : Z :=
  Φ.exists_toAEEqFun_eq_normProfile.choose

/-- Defining identity for `KoetheBochner.normElement`. -/
theorem normElement_def (Φ : KoetheBochner μ Z E) :
    Φ.normElement = Φ.exists_toAEEqFun_eq_normProfile.choose := rfl

@[simp, grind =] theorem toAEEqFun_normElement (Φ : KoetheBochner μ Z E) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) Φ.normElement = AEEqFun.normProfile Φ.val :=
  Φ.exists_toAEEqFun_eq_normProfile.choose_spec

/-- Representative characterization of `Φ.normElement` via `ω ↦ ‖Φ.val ω‖`. -/
theorem coeFn_toAEEqFun_normElement (Φ : KoetheBochner μ Z E) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) Φ.normElement : Ω → ℝ) =ᵐ[μ] fun ω ↦ ‖Φ.val ω‖ := by
  rw [toAEEqFun_normElement]; exact AEEqFun.coeFn_normProfile Φ.val

/-- The norm element `Φ.normElement` lies in the positive cone of `Z`. -/
theorem normElement_nonneg (Φ : KoetheBochner μ Z E) : 0 ≤ Φ.normElement := by
  rw [← KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ), toAEEqFun_normElement]
  exact AEEqFun.normProfile_nonneg Φ.val

@[simp, grind =] theorem abs_normElement (Φ : KoetheBochner μ Z E) :
    |Φ.normElement| = Φ.normElement := abs_of_nonneg Φ.normElement_nonneg

/-- Almost-everywhere equality of representatives implies equality in `KoetheBochner μ Z E`. -/
theorem ext_ae {Φ Ψ : KoetheBochner μ Z E} (h : (Φ.val : Ω → E) =ᵐ[μ] Ψ.val) : Φ = Ψ :=
  KoetheBochner.ext (AEEqFun.ext h)

/-- Constructor for `KoetheBochner μ Z E` from domination of `normProfile φ` by `|g|` in `L⁰(μ)`. -/
@[expose] def ofNormProfileLe {φ : Ω →ₘ[μ] E} {g : Z}
    (hle : AEEqFun.normProfile φ ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) g|) :
    KoetheBochner μ Z E where
  val := φ
  exists_toAEEqFun_eq_normProfile := by
    have habs : |AEEqFun.normProfile φ| ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) g| := by
      rwa [AEEqFun.abs_normProfile]
    exact ⟨KoetheFunctionSpace.ofAbsLe habs, KoetheFunctionSpace.toAEEqFun_ofAbsLe habs⟩

@[simp, grind =] theorem val_ofNormProfileLe {φ : Ω →ₘ[μ] E} {g : Z}
    (hle : AEEqFun.normProfile φ ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) g|) :
    (ofNormProfileLe hle).val = φ := rfl

private lemma norm_normElement_ofNormProfileLe_le {φ : Ω →ₘ[μ] E} {g : Z}
    (hle : AEEqFun.normProfile φ ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) g|) :
    ‖(ofNormProfileLe hle).normElement‖ ≤ ‖g‖ := by
  refine KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le (μ := μ) ?_
  simpa only [toAEEqFun_normElement, val_ofNormProfileLe, AEEqFun.abs_normProfile] using hle

/-- Zero element of `KoetheBochner μ Z E`. -/
instance instZero : Zero (KoetheBochner μ Z E) := ⟨⟨0, ⟨0, by simp⟩⟩⟩

@[simp, grind =] theorem val_zero : (0 : KoetheBochner μ Z E).val = 0 := rfl

@[simp, grind =] theorem normElement_zero : (0 : KoetheBochner μ Z E).normElement = 0 :=
  KoetheFunctionSpace.ext (μ := μ) (by simp)

/-- Negation on `KoetheBochner μ Z E`. -/
instance instNeg : Neg (KoetheBochner μ Z E) := ⟨fun Φ ↦ ⟨-Φ.val, ⟨Φ.normElement, by simp⟩⟩⟩

@[simp, grind =] theorem val_neg (Φ : KoetheBochner μ Z E) : (-Φ).val = -Φ.val := rfl

@[simp, grind =] theorem normElement_neg (Φ : KoetheBochner μ Z E) :
    (-Φ).normElement = Φ.normElement := KoetheFunctionSpace.ext (μ := μ) (by simp)

/-- Addition on `KoetheBochner μ Z E`. -/
instance instAdd : Add (KoetheBochner μ Z E) where
  add Φ Ψ := ofNormProfileLe (φ := Φ.val + Ψ.val) (g := Φ.normElement + Ψ.normElement) <| by
    calc AEEqFun.normProfile (Φ.val + Ψ.val)
        ≤ AEEqFun.normProfile Φ.val + AEEqFun.normProfile Ψ.val :=
          AEEqFun.normProfile_add_le Φ.val Ψ.val
      _ = KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement + Ψ.normElement) := by
          rw [map_add, toAEEqFun_normElement, toAEEqFun_normElement]
      _ ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement + Ψ.normElement)| := le_abs_self _

@[simp, grind =] theorem val_add (Φ Ψ : KoetheBochner μ Z E) : (Φ + Ψ).val = Φ.val + Ψ.val := rfl

/-- Subadditivity of `KoetheBochner.normElement` in the lattice order of `Z`. -/
theorem normElement_add_le (Φ Ψ : KoetheBochner μ Z E) :
    (Φ + Ψ).normElement ≤ Φ.normElement + Ψ.normElement := by
  rw [← KoetheFunctionSpace.toAEEqFun_le_toAEEqFun (μ := μ), map_add, toAEEqFun_normElement,
    toAEEqFun_normElement, toAEEqFun_normElement, val_add]
  exact AEEqFun.normProfile_add_le Φ.val Ψ.val

/-- Subtraction on `KoetheBochner μ Z E`. -/
instance instSub : Sub (KoetheBochner μ Z E) where
  sub Φ Ψ := ofNormProfileLe (φ := Φ.val - Ψ.val) (g := Φ.normElement + Ψ.normElement) <| by
    calc AEEqFun.normProfile (Φ.val - Ψ.val)
        ≤ AEEqFun.normProfile Φ.val + AEEqFun.normProfile Ψ.val :=
          AEEqFun.normProfile_sub_le Φ.val Ψ.val
      _ = KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement + Ψ.normElement) := by
          rw [map_add, toAEEqFun_normElement, toAEEqFun_normElement]
      _ ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ.normElement + Ψ.normElement)| := le_abs_self _

@[simp, grind =] theorem val_sub (Φ Ψ : KoetheBochner μ Z E) : (Φ - Ψ).val = Φ.val - Ψ.val := rfl

/-- Real scalar multiplication on `KoetheBochner μ Z E`. -/
instance instSMulReal : SMul ℝ (KoetheBochner μ Z E) where
  smul c Φ := ⟨c • Φ.val, ⟨|c| • Φ.normElement, by
    rw [map_smul, toAEEqFun_normElement, AEEqFun.normProfile_smul, Real.norm_eq_abs]⟩⟩

@[simp, grind =] theorem val_smul (c : ℝ) (Φ : KoetheBochner μ Z E) : (c • Φ).val = c • Φ.val := rfl

@[simp, grind =] theorem normElement_smul (c : ℝ) (Φ : KoetheBochner μ Z E) :
    (c • Φ).normElement = |c| • Φ.normElement :=
  KoetheFunctionSpace.ext (μ := μ) <| by
    rw [toAEEqFun_normElement, val_smul, AEEqFun.normProfile_smul, map_smul, toAEEqFun_normElement,
      Real.norm_eq_abs]

/-- Natural-number scalar multiplication on `KoetheBochner μ Z E`. -/
instance instSMulNat : SMul ℕ (KoetheBochner μ Z E) := ⟨fun n Φ ↦ (n : ℝ) • Φ⟩

/-- Integer scalar multiplication on `KoetheBochner μ Z E`. -/
instance instSMulInt : SMul ℤ (KoetheBochner μ Z E) := ⟨fun z Φ ↦ (z : ℝ) • Φ⟩

/-- Additive commutative group structure on `KoetheBochner μ Z E`. -/
instance instAddCommGroup : AddCommGroup (KoetheBochner μ Z E) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ KoetheBochner.ext) val_zero val_add val_neg
    val_sub (fun Φ n ↦ Nat.cast_smul_eq_nsmul ℝ n Φ.val)
    (fun Φ z ↦ Int.cast_smul_eq_zsmul ℝ z Φ.val)

/-- Real vector-space structure on `KoetheBochner μ Z E`. -/
instance instModule : Module ℝ (KoetheBochner μ Z E) :=
  Function.Injective.module ℝ { toFun := val, map_zero' := val_zero, map_add' := val_add }
    (fun _ _ ↦ KoetheBochner.ext) val_smul

/-- Canonical `ℝ`-linear inclusion `KoetheBochner μ Z E →ₗ[ℝ] (Ω →ₘ[μ] E)`. -/
@[expose] def valLinearMap : KoetheBochner μ Z E →ₗ[ℝ] (Ω →ₘ[μ] E) where
  toFun := val; map_add' := val_add; map_smul' := val_smul

@[simp, grind =] theorem valLinearMap_apply (Φ : KoetheBochner μ Z E) : valLinearMap Φ = Φ.val :=
  rfl

@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → KoetheBochner μ Z E) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := map_sum valLinearMap f s

/-- Normed additive group structure on `KoetheBochner μ Z E` with `‖Φ‖ = ‖Φ.normElement‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (KoetheBochner μ Z E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun Φ ↦ ‖Φ.normElement‖
      map_zero' := by rw [normElement_zero, norm_zero]
      neg' := fun Φ ↦ by rw [normElement_neg]
      add_le' := fun Φ Ψ ↦ (HasSolidNorm.solid <| by
        rw [abs_normElement, abs_of_nonneg (add_nonneg Φ.normElement_nonneg Ψ.normElement_nonneg)]
        exact normElement_add_le Φ Ψ).trans (norm_add_le _ _)
      eq_zero_of_map_eq_zero' := fun Φ h0 ↦ by
        have hnp : AEEqFun.normProfile Φ.val = 0 := by
          rw [← toAEEqFun_normElement (μ := μ), norm_eq_zero.mp h0, map_zero]
        exact KoetheBochner.ext (AEEqFun.normProfile_eq_zero.mp hnp) }

/-- Defining identity for the Köthe–Bochner norm `‖Φ‖ = ‖Φ.normElement‖`. -/
theorem norm_def (Φ : KoetheBochner μ Z E) : ‖Φ‖ = ‖Φ.normElement‖ := rfl

/-- Norm bound for `KoetheBochner.ofNormProfileLe`. -/
theorem norm_ofNormProfileLe_le {φ : Ω →ₘ[μ] E} {g : Z}
    (hle : AEEqFun.normProfile φ ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) g|) :
    ‖ofNormProfileLe hle‖ ≤ ‖g‖ := norm_normElement_ofNormProfileLe_le hle

/-- Real normed-space structure on `KoetheBochner μ Z E`. -/
instance instNormedSpace : NormedSpace ℝ (KoetheBochner μ Z E) where
  norm_smul_le c Φ := by
    rw [norm_def, norm_def, normElement_smul, norm_smul, Real.norm_eq_abs, abs_abs,
      Real.norm_eq_abs]

/-- **Riesz–Fischer completeness of Köthe–Bochner spaces**: when `E` is complete,
`KoetheBochner μ Z E` is a Banach space without requiring any Fatou hypothesis on `Z`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (KoetheBochner μ Z E) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun Ψ hΨ ↦ ?_
  let g : ℕ → Z := fun k ↦ (Ψ k).normElement
  have hg_norm : Summable fun k ↦ ‖g k‖ := hΨ
  have hg_abs : ∀ k, |g k| = g k := fun k ↦ (Ψ k).abs_normElement
  have hg_abs_norm : Summable fun k ↦ ‖|g k|‖ := by simpa only [hg_abs] using hg_norm
  have hg_ae : ∀ k, ∀ᵐ ω ∂μ,
      KoetheFunctionSpace.toAEEqFun (μ := μ) (g k) ω = ‖(Ψ k).val ω‖ :=
    fun k ↦ (Ψ k).coeFn_toAEEqFun_normElement
  have hsum_ae : ∀ᵐ ω ∂μ, Summable fun k ↦ ‖(Ψ k).val ω‖ := by
    filter_upwards [KoetheFunctionSpace.ae_summable_norm_toAEEqFun (μ := μ) hg_norm,
      ae_all_iff.mpr hg_ae] with ω hω hgk
    exact hω.congr fun k ↦ by rw [hgk k, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let φ : Ω → E := fun ω ↦ ∑' k, (Ψ k).val ω
  have hφ_tendsto : ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (Ψ k).val ω) atTop (nhds (φ ω)) := by
    filter_upwards [hsum_ae] with ω hω using hω.of_norm.hasSum.tendsto_sum_nat
  have hφ_meas : AEStronglyMeasurable φ μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N)
      fun k _ ↦ (Ψ k).val.aestronglyMeasurable) hφ_tendsto
  let R : ℕ → Z := fun N ↦ ∑' k, |g (k + N)|
  have hR_ae : ∀ N, ∀ᵐ ω ∂μ, KoetheFunctionSpace.toAEEqFun (μ := μ) (R N) ω =
      ∑' k, ‖(Ψ (k + N)).val ω‖ := fun N ↦ by
    have hsh : Summable fun k ↦ ‖|g (k + N)|‖ := (summable_nat_add_iff N).mpr hg_abs_norm
    filter_upwards [KoetheFunctionSpace.ae_toAEEqFun_tsum (μ := μ) hsh,
      ae_all_iff.mpr hg_ae] with ω htsum hgk
    exact htsum.trans (tsum_congr fun k ↦ by rw [hg_abs (k + N), hgk (k + N)])
  have hφ_dom : AEEqFun.normProfile (AEEqFun.mk φ hφ_meas) ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (R 0)| := by
    rw [← AEEqFun.abs_normProfile, abs_ae_eq_fun_le_iff_ae]
    filter_upwards [AEEqFun.coeFn_normProfile (AEEqFun.mk φ hφ_meas),
      AEEqFun.coeFn_mk φ hφ_meas, hsum_ae, hR_ae 0] with ω hnp hmk hω hR0
    rw [hnp, hmk, abs_of_nonneg (norm_nonneg _)]
    have hR0' : ∑' k, ‖(Ψ k).val ω‖ = KoetheFunctionSpace.toAEEqFun (μ := μ) (R 0) ω := by
      simpa only [Nat.add_zero] using hR0.symm
    exact (norm_tsum_le_tsum_norm hω).trans (hR0'.le.trans (le_abs_self _))
  let Φ : KoetheBochner μ Z E := ofNormProfileLe hφ_dom
  have hdiff_bound : ∀ N : ℕ, ‖(∑ k ∈ Finset.range N, Ψ k) - Φ‖ ≤ ∑' k, ‖Ψ (k + N)‖ := fun N ↦ by
    rw [norm_sub_rev]
    have hdom_N : |KoetheFunctionSpace.toAEEqFun (μ := μ)
        (Φ - ∑ k ∈ Finset.range N, Ψ k).normElement| ≤
        |KoetheFunctionSpace.toAEEqFun (μ := μ) (R N)| := by
      rw [toAEEqFun_normElement, AEEqFun.abs_normProfile, val_sub, val_ofNormProfileLe, val_sum,
        ← AEEqFun.abs_normProfile, abs_ae_eq_fun_le_iff_ae]
      filter_upwards [AEEqFun.coeFn_normProfile
          (AEEqFun.mk φ hφ_meas - ∑ k ∈ Finset.range N, (Ψ k).val),
        AEEqFun.coeFn_sub (AEEqFun.mk φ hφ_meas) (∑ k ∈ Finset.range N, (Ψ k).val),
        AEEqFun.coeFn_mk φ hφ_meas,
        AEEqFun.coeFn_fun_finsetSum (Finset.range N) (fun k ↦ (Ψ k).val),
        hsum_ae, hR_ae N] with ω hnp hsub hmk hfin hω hRN
      rw [hnp, abs_of_nonneg (norm_nonneg _), hsub, Pi.sub_apply, hmk, hfin,
        (eq_sub_of_add_eq' (hω.of_norm.sum_add_tsum_nat_add N)).symm]
      have hsh_ω : Summable fun k ↦ ‖(Ψ (k + N)).val ω‖ := (summable_nat_add_iff N).mpr hω
      exact (norm_tsum_le_tsum_norm hsh_ω).trans (hRN.symm.le.trans (le_abs_self _))
    calc ‖Φ - ∑ k ∈ Finset.range N, Ψ k‖
        ≤ ‖R N‖ := KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le (μ := μ) hdom_N
      _ ≤ ∑' k, ‖|g (k + N)|‖ :=
          norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr hg_abs_norm)
      _ = ∑' k, ‖Ψ (k + N)‖ := tsum_congr fun k ↦ by rw [hg_abs (k + N)]; rfl
  have htail_zero : Tendsto (fun N ↦ ∑' k, ‖Ψ (k + N)‖) atTop (nhds 0) := by
    rw [show (fun N ↦ ∑' k, ‖Ψ (k + N)‖) =
        fun N ↦ (∑' k, ‖Ψ k‖) - ∑ k ∈ Finset.range N, ‖Ψ k‖ from
      funext fun N ↦ eq_sub_of_add_eq' (hΨ.sum_add_tsum_nat_add N), ← sub_self (∑' k, ‖Ψ k‖)]
    exact tendsto_const_nhds.sub hΨ.hasSum.tendsto_sum_nat
  exact ⟨Φ, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_bound htail_zero⟩

/-! #### Continuous Dual Evaluation, Tensor Map, and Simple-Fiber Decomposition -/

private lemma evalDual_abs_le (ℓ : StrongDual ℝ E) (Φ : KoetheBochner μ Z E) :
    |AEEqFun.comp ℓ ℓ.continuous Φ.val| ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (‖ℓ‖ • Φ.normElement)| := by
  rw [abs_ae_eq_fun_le_iff_ae, map_smul, toAEEqFun_normElement]
  filter_upwards [AEEqFun.coeFn_comp ℓ ℓ.continuous Φ.val,
    AEEqFun.coeFn_smul ‖ℓ‖ (AEEqFun.normProfile Φ.val),
    AEEqFun.coeFn_normProfile Φ.val] with ω hcomp hsm hnp
  rw [hcomp, Function.comp_apply, hsm, Pi.smul_apply, smul_eq_mul, hnp, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm (Φ.val ω)).trans (le_abs_self _)

/-- Continuous linear scalar evaluation operator `Φ ↦ (ω ↦ ℓ (Φ.val ω))` from `KoetheBochner μ Z E`
into `Z` induced by `ℓ : StrongDual ℝ E`. -/
def evalDualCLM (ℓ : StrongDual ℝ E) : KoetheBochner μ Z E →L[ℝ] Z :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ KoetheFunctionSpace.ofAbsLe (evalDual_abs_le (μ := μ) ℓ Φ)
      map_add' := fun Φ Ψ ↦ by
        apply KoetheFunctionSpace.ext_ae (μ := μ)
        simp only [KoetheFunctionSpace.toAEEqFun_ofAbsLe, map_add, val_add]
        filter_upwards [AEEqFun.coeFn_comp ℓ ℓ.continuous (Φ.val + Ψ.val),
          AEEqFun.coeFn_comp ℓ ℓ.continuous Φ.val, AEEqFun.coeFn_comp ℓ ℓ.continuous Ψ.val,
          AEEqFun.coeFn_add Φ.val Ψ.val, AEEqFun.coeFn_add (AEEqFun.comp ℓ ℓ.continuous Φ.val)
            (AEEqFun.comp ℓ ℓ.continuous Ψ.val)] with ω h1 h2 h3 hadd₁ hadd₂
        rw [h1, Function.comp_apply, hadd₁, Pi.add_apply, map_add, hadd₂, Pi.add_apply,
          h2, h3, Function.comp_apply, Function.comp_apply]
      map_smul' := fun c Φ ↦ by
        apply KoetheFunctionSpace.ext_ae (μ := μ)
        simp only [KoetheFunctionSpace.toAEEqFun_ofAbsLe, RingHom.id_apply, map_smul, val_smul]
        filter_upwards [AEEqFun.coeFn_comp ℓ ℓ.continuous (c • Φ.val),
          AEEqFun.coeFn_comp ℓ ℓ.continuous Φ.val, AEEqFun.coeFn_smul c Φ.val,
          AEEqFun.coeFn_smul c (AEEqFun.comp ℓ ℓ.continuous Φ.val)] with ω h1 h2 hsm₁ hsm₂
        rw [h1, Function.comp_apply, hsm₁, Pi.smul_apply, map_smul, hsm₂, Pi.smul_apply, h2,
          Function.comp_apply] }
    ‖ℓ‖ (fun Φ ↦ (KoetheFunctionSpace.norm_ofAbsLe_le (evalDual_abs_le (μ := μ) ℓ Φ)).trans_eq <|
      by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ℓ), norm_def])

@[simp, grind =] theorem toAEEqFun_evalDualCLM (ℓ : StrongDual ℝ E) (Φ : KoetheBochner μ Z E) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (evalDualCLM ℓ Φ) =
      AEEqFun.comp ℓ ℓ.continuous Φ.val :=
  KoetheFunctionSpace.toAEEqFun_ofAbsLe (evalDual_abs_le (μ := μ) ℓ Φ)

/-- Almost-everywhere representative formula for `KoetheBochner.evalDualCLM`. -/
theorem coeFn_toAEEqFun_evalDualCLM (ℓ : StrongDual ℝ E) (Φ : KoetheBochner μ Z E) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (evalDualCLM ℓ Φ) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ℓ (Φ.val ω) := by
  rw [toAEEqFun_evalDualCLM]; exact AEEqFun.coeFn_comp ℓ ℓ.continuous Φ.val

/-- Norm bound `‖evalDualCLM ℓ Φ‖ ≤ ‖ℓ‖ * ‖Φ‖` for dual evaluation on `KoetheBochner μ Z E`. -/
theorem norm_evalDualCLM_apply_le (ℓ : StrongDual ℝ E) (Φ : KoetheBochner μ Z E) :
    ‖evalDualCLM ℓ Φ‖ ≤ ‖ℓ‖ * ‖Φ‖ := by
  change ‖KoetheFunctionSpace.ofAbsLe (evalDual_abs_le (μ := μ) ℓ Φ)‖ ≤ ‖ℓ‖ * ‖Φ‖
  exact (KoetheFunctionSpace.norm_ofAbsLe_le (evalDual_abs_le (μ := μ) ℓ Φ)).trans_eq <| by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ℓ), norm_def]

/-- Operator-norm bound `‖evalDualCLM ℓ‖ ≤ ‖ℓ‖`. -/
theorem norm_evalDualCLM_le (ℓ : StrongDual ℝ E) :
    ‖evalDualCLM (μ := μ) (Z := Z) ℓ‖ ≤ ‖ℓ‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg ℓ) _

private def smulPureAEEqFun (x : E) (g : Z) : Ω →ₘ[μ] E :=
  AEEqFun.comp (fun c : ℝ ↦ c • x) (continuous_id.smul continuous_const)
    (KoetheFunctionSpace.toAEEqFun (μ := μ) g)

private lemma coeFn_smulPureAEEqFun (x : E) (g : Z) :
    (smulPureAEEqFun (μ := μ) x g : Ω → E) =ᵐ[μ]
      fun ω ↦ (KoetheFunctionSpace.toAEEqFun (μ := μ) g ω) • x :=
  AEEqFun.coeFn_comp (fun c : ℝ ↦ c • x) (continuous_id.smul continuous_const)
    (KoetheFunctionSpace.toAEEqFun (μ := μ) g)

private lemma normProfile_smulPureAEEqFun (x : E) (g : Z) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (‖x‖ • |g|) =
      AEEqFun.normProfile (smulPureAEEqFun (μ := μ) x g) := by
  rw [map_smul, KoetheFunctionSpace.toAEEqFun_abs]; apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul ‖x‖ |KoetheFunctionSpace.toAEEqFun (μ := μ) g|,
    AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) g),
    AEEqFun.coeFn_normProfile (smulPureAEEqFun (μ := μ) x g),
    coeFn_smulPureAEEqFun (μ := μ) x g] with ω hsm habs hnp hpure
  rw [hsm, Pi.smul_apply, smul_eq_mul, habs, hnp, hpure, norm_smul, Real.norm_eq_abs, mul_comm]

private def tmulKoetheBochnerLinear : E →ₗ[ℝ] Z →ₗ[ℝ] KoetheBochner μ Z E where
  toFun x :=
    { toFun := fun g ↦ ⟨smulPureAEEqFun (μ := μ) x g, ⟨‖x‖ • |g|, normProfile_smulPureAEEqFun x g⟩⟩
      map_add' := fun g₁ g₂ ↦ ext_ae <| by
        rw [val_add]
        filter_upwards [coeFn_smulPureAEEqFun (μ := μ) x (g₁ + g₂),
          coeFn_smulPureAEEqFun (μ := μ) x g₁, coeFn_smulPureAEEqFun (μ := μ) x g₂,
          (map_add (KoetheFunctionSpace.toAEEqFun (μ := μ)) g₁ g₂) ▸ AEEqFun.coeFn_add
            (KoetheFunctionSpace.toAEEqFun (μ := μ) g₁) (KoetheFunctionSpace.toAEEqFun (μ := μ) g₂),
          AEEqFun.coeFn_add (smulPureAEEqFun (μ := μ) x g₁) (smulPureAEEqFun (μ := μ) x g₂)]
          with ω h12 h1 h2 hg_add hv_add
        rw [h12, hg_add, Pi.add_apply, add_smul, hv_add, Pi.add_apply, h1, h2]
      map_smul' := fun c g ↦ ext_ae <| by
        rw [RingHom.id_apply, val_smul]
        filter_upwards [coeFn_smulPureAEEqFun (μ := μ) x (c • g),
          coeFn_smulPureAEEqFun (μ := μ) x g,
          (map_smul (KoetheFunctionSpace.toAEEqFun (μ := μ)) c g) ▸
            AEEqFun.coeFn_smul c (KoetheFunctionSpace.toAEEqFun (μ := μ) g),
          AEEqFun.coeFn_smul c (smulPureAEEqFun (μ := μ) x g)] with ω hcg hg hc_sm hv_sm
        rw [hcg, hc_sm, Pi.smul_apply, smul_eq_mul, mul_smul, hv_sm, Pi.smul_apply, hg] }
  map_add' x₁ x₂ := LinearMap.ext fun g ↦ ext_ae <| by
    change (smulPureAEEqFun (μ := μ) (x₁ + x₂) g : Ω → E) =ᵐ[μ]
      ((⟨smulPureAEEqFun (μ := μ) x₁ g, _⟩ + ⟨smulPureAEEqFun (μ := μ) x₂ g, _⟩ :
        KoetheBochner μ Z E)).val; rw [val_add]
    filter_upwards [coeFn_smulPureAEEqFun (μ := μ) (x₁ + x₂) g,
      coeFn_smulPureAEEqFun (μ := μ) x₁ g, coeFn_smulPureAEEqFun (μ := μ) x₂ g,
      AEEqFun.coeFn_add (smulPureAEEqFun (μ := μ) x₁ g) (smulPureAEEqFun (μ := μ) x₂ g)]
      with ω h12 h1 h2 hv_add
    rw [h12, smul_add, hv_add, Pi.add_apply, h1, h2]
  map_smul' c x := LinearMap.ext fun g ↦ ext_ae <| by
    change (smulPureAEEqFun (μ := μ) (c • x) g : Ω → E) =ᵐ[μ]
      (c • (⟨smulPureAEEqFun (μ := μ) x g, _⟩ : KoetheBochner μ Z E)).val; rw [val_smul]
    filter_upwards [coeFn_smulPureAEEqFun (μ := μ) (c • x) g, coeFn_smulPureAEEqFun (μ := μ) x g,
      AEEqFun.coeFn_smul c (smulPureAEEqFun (μ := μ) x g)] with ω hcx hx hv_sm
    rw [hcx, smul_comm, hv_sm, Pi.smul_apply, hx]

/-- Canonical `ℝ`-linear map `E ⊗[ℝ] Z →ₗ[ℝ] KoetheBochner μ Z E` sending `x ⊗ₜ g` to the class of
`ω ↦ (toAEEqFun g ω) • x`. -/
def tensorToKoetheBochner : E ⊗[ℝ] Z →ₗ[ℝ] KoetheBochner μ Z E :=
  TensorProduct.lift (tmulKoetheBochnerLinear (μ := μ))

/-- Almost-everywhere representative of `tensorToKoetheBochner (x ⊗ₜ g)` on pure tensors. -/
theorem coeFn_val_tensorToKoetheBochner_tmul (x : E) (g : Z) :
    ((tensorToKoetheBochner (μ := μ) (x ⊗ₜ[ℝ] g)).val : Ω → E) =ᵐ[μ]
      fun ω ↦ (KoetheFunctionSpace.toAEEqFun (μ := μ) g ω) • x := coeFn_smulPureAEEqFun x g

@[simp, grind =] theorem normElement_tensorToKoetheBochner_tmul (x : E) (g : Z) :
    (tensorToKoetheBochner (μ := μ) (x ⊗ₜ[ℝ] g)).normElement = ‖x‖ • |g| :=
  KoetheFunctionSpace.ext (μ := μ) <| by
    rw [toAEEqFun_normElement]; exact (normProfile_smulPureAEEqFun (μ := μ) x g).symm

@[simp, grind =] theorem norm_tensorToKoetheBochner_tmul (x : E) (g : Z) :
    ‖tensorToKoetheBochner (μ := μ) (x ⊗ₜ[ℝ] g)‖ = ‖x‖ * ‖g‖ := by
  rw [norm_def, normElement_tensorToKoetheBochner_tmul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x), norm_abs_eq_norm]

/-- **General Köthe simple-fiber membership**: if a measurable simple function `s : SimpleFunc Ω E`
represents `Φ : KoetheBochner μ Z E`, then for every nonzero value `x : E`, the indicator class of
the fiber `s ⁻¹' {x}` belongs to `Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Z))`
without requiring `IsBanachFunctionSpace μ Z`. -/
theorem indicator_preimage_mem_range_of_simpleFunc (Φ : KoetheBochner μ Z E)
    (s : SimpleFunc Ω E) (hs : AEEqFun.mk s s.aestronglyMeasurable = Φ.val) {x : E} (hx : x ≠ 0) :
    AEEqFun.mk ((s ⁻¹' {x}).indicator fun _ ↦ (1 : ℝ))
      (aestronglyMeasurable_const.indicator (s.measurableSet_fiber x)) ∈
      Set.range (KoetheFunctionSpace.toAEEqFun (μ := μ) (X := Z)) := by
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let indA : Ω →ₘ[μ] ℝ := AEEqFun.mk ((s ⁻¹' {x}).indicator fun _ ↦ (1 : ℝ))
    (aestronglyMeasurable_const.indicator (s.measurableSet_fiber x))
  have hdom : |indA| ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) (‖x‖⁻¹ • Φ.normElement)| := by
    rw [abs_ae_eq_fun_le_iff_ae, map_smul]
    filter_upwards [AEEqFun.coeFn_mk ((s ⁻¹' {x}).indicator fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.indicator (s.measurableSet_fiber x)),
      AEEqFun.coeFn_smul ‖x‖⁻¹ (KoetheFunctionSpace.toAEEqFun (μ := μ) Φ.normElement),
      Φ.coeFn_toAEEqFun_normElement, hs ▸ AEEqFun.coeFn_mk s s.aestronglyMeasurable]
      with ω hind hsm hnp hsω
    rw [hind, hsm, Pi.smul_apply, smul_eq_mul, hnp, hsω]
    by_cases hω : ω ∈ s ⁻¹' {x}
    · rw [Set.indicator_of_mem hω, abs_one, Set.mem_singleton_iff.mp (Set.mem_preimage.mp hω),
        inv_mul_cancel₀ hx_norm, abs_one]
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg _
  exact ⟨KoetheFunctionSpace.ofAbsLe hdom, KoetheFunctionSpace.toAEEqFun_ofAbsLe hdom⟩

/-- **General Köthe simple-fiber tensor decomposition**: every `Φ : KoetheBochner μ Z E`
represented by `s : SimpleFunc Ω E` equals `tensorToKoetheBochner (∑ i : Fin k, v i ⊗ₜ g i)` for
pairwise disjoint measurable sets `A i` whose indicators lift to `g i : Z`. -/
theorem exists_fin_disjoint_indicator_tmul_sum_of_simpleFunc (Φ : KoetheBochner μ Z E)
    (s : SimpleFunc Ω E) (hs : AEEqFun.mk s s.aestronglyMeasurable = Φ.val) :
    ∃ (k : ℕ) (v : Fin k → E) (A : Fin k → Set Ω) (hA : ∀ i, MeasurableSet (A i))
      (g : Fin k → Z), Pairwise (Function.onFun Disjoint A) ∧
      (∀ i, KoetheFunctionSpace.toAEEqFun (μ := μ) (g i) =
        AEEqFun.mk ((A i).indicator fun _ ↦ (1 : ℝ))
          (aestronglyMeasurable_const.indicator (hA i))) ∧
      tensorToKoetheBochner (μ := μ) (∑ i : Fin k, v i ⊗ₜ[ℝ] g i) = Φ := by
  classical
  let F : Finset E := s.range.filter (· ≠ 0)
  let e : Fin F.card ≃ F := F.equivFin.symm
  let v : Fin F.card → E := fun i ↦ (e i : E)
  let A : Fin F.card → Set Ω := fun i ↦ s ⁻¹' {v i}
  have hv_ne : ∀ i, v i ≠ 0 := fun i ↦ (Finset.mem_filter.mp (e i).property).2
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ s.measurableSet_fiber (v i)
  choose g hg using fun i ↦ indicator_preimage_mem_range_of_simpleFunc Φ s hs (hv_ne i)
  refine ⟨F.card, v, A, hA, g, fun i j hij ↦ Set.disjoint_left.mpr fun ω hωi hωj ↦ hij
    (e.injective (Subtype.ext ((Set.mem_singleton_iff.mp hωi).symm.trans
      (Set.mem_singleton_iff.mp hωj)))), hg, ?_⟩
  apply ext_ae; rw [map_sum, val_sum]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin F.card)),
      ((tensorToKoetheBochner (μ := μ) (v i ⊗ₜ[ℝ] g i)).val : Ω → E) =ᵐ[μ]
        fun ω ↦ ((A i).indicator (fun _ ↦ (1 : ℝ)) ω) • v i := fun i _ ↦ by
    filter_upwards [coeFn_val_tensorToKoetheBochner_tmul (μ := μ) (v i) (g i),
      hg i ▸ AEEqFun.coeFn_mk ((A i).indicator fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.indicator (hA i))] with ω htm hind
    rw [htm, hind]
  filter_upwards [AEEqFun.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ (tensorToKoetheBochner (μ := μ) (v i ⊗ₜ[ℝ] g i)).val),
    Finset.univ.eventually_all.mpr hterm,
    hs ▸ AEEqFun.coeFn_mk s s.aestronglyMeasurable] with ω hsum hterms hsω
  rw [hsum, Finset.sum_congr rfl (fun i hi ↦ hterms i hi), hsω]
  by_cases hs0 : s ω = 0
  · rw [hs0]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ω ∉ A i := fun hω ↦ hv_ne i ((Set.mem_singleton_iff.mp hω).symm.trans hs0)
    rw [Set.indicator_of_notMem hnot, zero_smul]
  · have hsF : s ω ∈ F := Finset.mem_filter.mpr ⟨s.mem_range_self ω, hs0⟩
    let i₀ : Fin F.card := e.symm ⟨s ω, hsF⟩
    have hvi₀ : v i₀ = s ω := congrArg Subtype.val (e.apply_symm_apply ⟨s ω, hsF⟩)
    rw [Finset.sum_eq_single i₀]
    · have hmem₀ : ω ∈ A i₀ := Set.mem_singleton_iff.mpr hvi₀.symm
      rw [Set.indicator_of_mem hmem₀, one_smul, hvi₀]
    · intro i _ hi_ne
      have hnot : ω ∉ A i := fun hω ↦ hi_ne <| e.injective <| Subtype.ext <| by
        change v i = v i₀; rw [hvi₀, ← Set.mem_singleton_iff.mp hω]
      rw [Set.indicator_of_notMem hnot, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim

/-- Every element of `KoetheBochner μ Z E` represented by a measurable simple function lies in the
range of `tensorToKoetheBochner`. -/
theorem mem_range_tensorToKoetheBochner_of_simpleFunc {Φ : KoetheBochner μ Z E}
    (s : SimpleFunc Ω E) (hs : Φ.val = AEEqFun.mk s s.aestronglyMeasurable) :
    Φ ∈ Set.range (tensorToKoetheBochner (μ := μ) (Z := Z) (E := E)) := by
  obtain ⟨k, v, _, _, g, -, -, hu⟩ :=
    exists_fin_disjoint_indicator_tmul_sum_of_simpleFunc Φ s hs.symm
  exact ⟨∑ i : Fin k, v i ⊗ₜ[ℝ] g i, hu⟩

/-- Compatibility between `TensorProduct.contractStrongDual` and `KoetheBochner.evalDualCLM`. -/
theorem evalDualCLM_tensorToKoetheBochner (ℓ : StrongDual ℝ E) (u : E ⊗[ℝ] Z) :
    evalDualCLM (μ := μ) ℓ (tensorToKoetheBochner (μ := μ) u) =
      TensorProduct.contractStrongDual ℝ E Z u ℓ := by
  induction u with
  | tmul x g =>
    rw [TensorProduct.contractStrongDual_tmul]
    apply KoetheFunctionSpace.ext_ae (μ := μ); rw [map_smul]
    filter_upwards [coeFn_toAEEqFun_evalDualCLM (μ := μ) ℓ
        (tensorToKoetheBochner (μ := μ) (x ⊗ₜ[ℝ] g)),
      coeFn_val_tensorToKoetheBochner_tmul (μ := μ) x g,
      AEEqFun.coeFn_smul (ℓ x) (KoetheFunctionSpace.toAEEqFun (μ := μ) g)] with ω hev htm hsm
    rw [hev, htm, map_smul, smul_eq_mul, mul_comm, hsm, Pi.smul_apply, smul_eq_mul]
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, map_add, add_apply, ih₁, ih₂]

private lemma injectiveSeminorm_le_norm_tensorToKoetheBochner (u : E ⊗[ℝ] Z) :
    TensorProduct.injectiveSeminorm ℝ E Z u ≤ ‖tensorToKoetheBochner (μ := μ) u‖ := by
  rw [TensorProduct.injectiveSeminorm_le_iff_forall_norm_contractStrongDual_le (norm_nonneg _)]
  intro ℓ hℓ; rw [← evalDualCLM_tensorToKoetheBochner (μ := μ)]
  calc ‖evalDualCLM (μ := μ) ℓ (tensorToKoetheBochner (μ := μ) u)‖
      ≤ ‖ℓ‖ * ‖tensorToKoetheBochner (μ := μ) u‖ := norm_evalDualCLM_apply_le ℓ _
    _ ≤ 1 * ‖tensorToKoetheBochner (μ := μ) u‖ :=
        mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
    _ = ‖tensorToKoetheBochner (μ := μ) u‖ := one_mul _

/-- Injectivity of the canonical tensor map `E ⊗[ℝ] Z →ₗ[ℝ] KoetheBochner μ Z E`. -/
theorem tensorToKoetheBochner_injective :
    Function.Injective (tensorToKoetheBochner (μ := μ) (Z := Z) (E := E)) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hle : TensorProduct.injectiveSeminorm ℝ E Z u ≤ 0 := by
    simpa only [hu, norm_zero] using injectiveSeminorm_le_norm_tensorToKoetheBochner (μ := μ) u
  exact TensorProduct.injectiveSeminorm_eq_zero_iff.mp (le_antisymm hle (apply_nonneg _ u))
end Basic

/-! #### Embeddings of $L^\infty(\mu; E)$ and Simple Functions in Banach Function Spaces -/

section BanachFunctionSpaceHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z] [IsBanachFunctionSpace μ Z] [NormedAddCommGroup E]

private lemma ae_norm_lp_top_le {F : Type*} [NormedAddCommGroup F] (f : Lp F ∞ μ) :
    ∀ᵐ ω ∂μ, ‖f ω‖ ≤ ‖f‖ := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with ω hω
  have htop : eLpNorm f ∞ μ = eLpNormEssSup f μ := eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
  simpa only [toReal_eNorm, Lp.norm_def, htop] using
    ENNReal.toReal_mono (htop ▸ Lp.eLpNorm_ne_top f) hω

private lemma ofLpTop_normProfile_le (f : Lp E ∞ μ) :
    AEEqFun.normProfile (f : Ω →ₘ[μ] E) ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.const μ Z ‖f‖)| := by
  rw [KoetheFunctionSpace.toAEEqFun_const, ← AEEqFun.abs_normProfile, abs_ae_eq_fun_le_iff_ae]
  filter_upwards [AEEqFun.coeFn_normProfile (f : Ω →ₘ[μ] E), ae_norm_lp_top_le f,
    AEEqFun.coeFn_const Ω ‖f‖] with ω hnp hω hc
  rw [hnp, hc, Function.const_apply, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg f)]
  exact hω

private lemma simpleFunc_memLp_top_vec (s : SimpleFunc Ω E) : MemLp s ∞ μ := by
  classical
  exact memLp_top_of_bound s.aestronglyMeasurable (∑ x ∈ s.range, ‖x‖)
    (Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun x _ ↦ norm_nonneg x) (s.mem_range_self ω))
end BanachFunctionSpaceHelpers

section BanachFunctionSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z] [IsBanachFunctionSpace μ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical continuous linear embedding `Lp E ∞ μ →L[ℝ] KoetheBochner μ Z E` when `Z` is a
Banach function space (`1 ∈ Z`). -/
def ofLpTop : Lp E ∞ μ →L[ℝ] KoetheBochner μ Z E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofNormProfileLe (ofLpTop_normProfile_le (μ := μ) (Z := Z) f)
      map_add' := fun _ _ ↦ KoetheBochner.ext rfl
      map_smul' := fun _ _ ↦ KoetheBochner.ext rfl }
    ‖KoetheFunctionSpace.constOne μ Z‖ (fun f ↦
      (norm_ofNormProfileLe_le (ofLpTop_normProfile_le (μ := μ) (Z := Z) f)).trans_eq <| by
        rw [KoetheFunctionSpace.norm_const, abs_of_nonneg (norm_nonneg f), mul_comm])

@[simp, grind =] theorem val_ofLpTop (f : Lp E ∞ μ) :
    (ofLpTop (μ := μ) (Z := Z) f).val = (f : Ω →ₘ[μ] E) := by rfl

/-- Almost-everywhere representative identity for `KoetheBochner.ofLpTop`. -/
theorem coeFn_val_ofLpTop (f : Lp E ∞ μ) : ((ofLpTop (μ := μ) (Z := Z) f).val : Ω → E) =ᵐ[μ] f := by
  rw [val_ofLpTop]

/-- Norm bound `‖ofLpTop f‖ ≤ ‖f‖ * ‖constOne μ Z‖`. -/
theorem norm_ofLpTop_apply_le (f : Lp E ∞ μ) :
    ‖ofLpTop (μ := μ) (Z := Z) f‖ ≤ ‖f‖ * ‖KoetheFunctionSpace.constOne μ Z‖ := by
  change ‖ofNormProfileLe (ofLpTop_normProfile_le (μ := μ) (Z := Z) f)‖ ≤ _
  exact (norm_ofNormProfileLe_le (ofLpTop_normProfile_le (μ := μ) (Z := Z) f)).trans_eq <| by
    rw [KoetheFunctionSpace.norm_const, abs_of_nonneg (norm_nonneg f)]

/-- Canonical `ℝ`-linear map `SimpleFunc Ω E →ₗ[ℝ] KoetheBochner μ Z E` when `Z` is a Banach
function space. -/
def ofSimpleFunc : SimpleFunc Ω E →ₗ[ℝ] KoetheBochner μ Z E where
  toFun s := ofLpTop (μ := μ) (Z := Z) ((simpleFunc_memLp_top_vec (μ := μ) s).toLp s)
  map_add' s₁ s₂ := ext_ae <| by
    rw [val_ofLpTop, val_add, val_ofLpTop, val_ofLpTop]
    filter_upwards [MemLp.coeFn_toLp (simpleFunc_memLp_top_vec (μ := μ) (s₁ + s₂)),
      MemLp.coeFn_toLp (simpleFunc_memLp_top_vec (μ := μ) s₁),
      MemLp.coeFn_toLp (simpleFunc_memLp_top_vec (μ := μ) s₂),
      AEEqFun.coeFn_add (((simpleFunc_memLp_top_vec (μ := μ) s₁).toLp s₁) : Ω →ₘ[μ] E)
        (((simpleFunc_memLp_top_vec (μ := μ) s₂).toLp s₂) : Ω →ₘ[μ] E)] with ω h12 h1 h2 hadd
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c s := ext_ae <| by
    rw [RingHom.id_apply, val_ofLpTop, val_smul, val_ofLpTop]
    filter_upwards [MemLp.coeFn_toLp (simpleFunc_memLp_top_vec (μ := μ) (c • s)),
      MemLp.coeFn_toLp (simpleFunc_memLp_top_vec (μ := μ) s),
      AEEqFun.coeFn_smul c (((simpleFunc_memLp_top_vec (μ := μ) s).toLp s) : Ω →ₘ[μ] E)]
      with ω hcs hs hsm
    rw [hcs, hsm, Pi.smul_apply, hs]; rfl

@[simp, grind =] theorem val_ofSimpleFunc (s : SimpleFunc Ω E) :
    (ofSimpleFunc (μ := μ) (Z := Z) s).val = AEEqFun.mk s s.aestronglyMeasurable := by
  change (ofLpTop (μ := μ) (Z := Z) ((simpleFunc_memLp_top_vec (μ := μ) s).toLp s)).val = _
  rw [val_ofLpTop]; exact AEEqFun.mk_eq_mk.mpr EventuallyEq.rfl

/-- Almost-everywhere representative identity for `KoetheBochner.ofSimpleFunc`. -/
theorem coeFn_val_ofSimpleFunc (s : SimpleFunc Ω E) :
    ((ofSimpleFunc (μ := μ) (Z := Z) s).val : Ω → E) =ᵐ[μ] s := by
  rw [val_ofSimpleFunc]; exact AEEqFun.coeFn_mk s s.aestronglyMeasurable
end BanachFunctionSpace

/-! #### Identification with Bochner Lebesgue Spaces `Lp E r μ` -/

private lemma exists_lp_eq_normProfile {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (f : Lp E r μ) :
    ∃ g : Lp ℝ r μ,
      KoetheFunctionSpace.toAEEqFun (μ := μ) g = AEEqFun.normProfile (f : Ω →ₘ[μ] E) := by
  have hmem : MemLp (AEEqFun.normProfile (f : Ω →ₘ[μ] E)) r μ :=
    (Lp.memLp f).norm.ae_eq (AEEqFun.coeFn_normProfile (f : Ω →ₘ[μ] E)).symm
  exact ⟨⟨AEEqFun.normProfile (f : Ω →ₘ[μ] E), Lp.mem_Lp_iff_memLp.mpr hmem⟩, rfl⟩

section BochnerLp
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ≥0∞} [Fact (1 ≤ r)]

private lemma mem_bochner_lp_of_koethe (Φ : KoetheBochner μ (Lp ℝ r μ) E) :
    Φ.val ∈ Lp E r μ := by
  rw [Lp.mem_Lp_iff_memLp]
  exact (memLp_norm_iff Φ.val.aestronglyMeasurable).mp
    ((Lp.memLp Φ.normElement).ae_eq Φ.coeFn_toAEEqFun_normElement)

/-- Canonical surjective linear isometry identifying `KoetheBochner μ (Lp ℝ r μ) E` with the
Bochner Lebesgue space `Lp E r μ` for `1 ≤ r ≤ ∞`. -/
def lpEquivBochnerLp : KoetheBochner μ (Lp ℝ r μ) E ≃ₗᵢ[ℝ] Lp E r μ where
  toFun Φ := ⟨Φ.val, mem_bochner_lp_of_koethe Φ⟩
  invFun f := ⟨(f : Ω →ₘ[μ] E), exists_lp_eq_normProfile f⟩
  left_inv _ := KoetheBochner.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  norm_map' Φ := by
    rw [Lp.norm_def, norm_def, Lp.norm_def]; congr 1
    change eLpNorm Φ.val r μ = eLpNorm Φ.normElement r μ
    rw [← eLpNorm_norm Φ.val Φ.val.aestronglyMeasurable]
    exact eLpNorm_congr_ae Φ.coeFn_toAEEqFun_normElement.symm

@[simp, grind =] theorem coe_lpEquivBochnerLp (Φ : KoetheBochner μ (Lp ℝ r μ) E) :
    (lpEquivBochnerLp Φ : Ω →ₘ[μ] E) = Φ.val := by rfl

@[simp, grind =] theorem val_lpEquivBochnerLp_symm (f : Lp E r μ) :
    (lpEquivBochnerLp.symm f : KoetheBochner μ (Lp ℝ r μ) E).val = (f : Ω →ₘ[μ] E) := by rfl
end BochnerLp

end KoetheBochner

/-! ### 3. The $\Delta_Z$ Tensor Norm and Completed Tensor Product -/

/-- The algebraic tensor product `E ⊗[ℝ] Z` endowed with the Köthe–Bochner crossnorm $\Delta_Z$
over `(Ω, μ)`. -/
@[ext]
structure DeltaTensor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E Z : Type*)
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z] where
  /-- Underlying algebraic tensor in `E ⊗[ℝ] Z`. -/
  toTensor : E ⊗[ℝ] Z

namespace DeltaTensor
section Algebraic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E Z : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]

/-- Zero element of `DeltaTensor μ E Z`. -/
instance instZero : Zero (DeltaTensor μ E Z) := ⟨⟨0⟩⟩

/-- Addition on `DeltaTensor μ E Z`. -/
instance instAdd : Add (DeltaTensor μ E Z) := ⟨fun u v ↦ ⟨u.toTensor + v.toTensor⟩⟩

/-- Negation on `DeltaTensor μ E Z`. -/
instance instNeg : Neg (DeltaTensor μ E Z) := ⟨fun u ↦ ⟨-u.toTensor⟩⟩

/-- Subtraction on `DeltaTensor μ E Z`. -/
instance instSub : Sub (DeltaTensor μ E Z) := ⟨fun u v ↦ ⟨u.toTensor - v.toTensor⟩⟩

/-- Natural-number scalar multiplication on `DeltaTensor μ E Z`. -/
instance instSMulNat : SMul ℕ (DeltaTensor μ E Z) := ⟨fun n u ↦ ⟨n • u.toTensor⟩⟩

/-- Integer scalar multiplication on `DeltaTensor μ E Z`. -/
instance instSMulInt : SMul ℤ (DeltaTensor μ E Z) := ⟨fun z u ↦ ⟨z • u.toTensor⟩⟩

/-- Real scalar multiplication on `DeltaTensor μ E Z`. -/
instance instSMulReal : SMul ℝ (DeltaTensor μ E Z) := ⟨fun c u ↦ ⟨c • u.toTensor⟩⟩

/-- Additive commutative group structure on `DeltaTensor μ E Z`. -/
instance instAddCommGroup : AddCommGroup (DeltaTensor μ E Z) :=
  Function.Injective.addCommGroup toTensor (fun _ _ ↦ DeltaTensor.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `DeltaTensor μ E Z`. -/
instance instModule : Module ℝ (DeltaTensor μ E Z) :=
  Function.Injective.module ℝ { toFun := toTensor, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ DeltaTensor.ext) (fun _ _ ↦ rfl)

@[simp, grind =] theorem toTensor_zero : (0 : DeltaTensor μ E Z).toTensor = 0 := rfl

@[simp, grind =] theorem toTensor_add (u v : DeltaTensor μ E Z) :
    (u + v).toTensor = u.toTensor + v.toTensor := rfl

@[simp, grind =] theorem toTensor_neg (u : DeltaTensor μ E Z) :
    (-u).toTensor = -u.toTensor := rfl

@[simp, grind =] theorem toTensor_sub (u v : DeltaTensor μ E Z) :
    (u - v).toTensor = u.toTensor - v.toTensor := rfl

@[simp, grind =] theorem toTensor_smul (c : ℝ) (u : DeltaTensor μ E Z) :
    (c • u).toTensor = c • u.toTensor := rfl

variable (μ E Z) in
/-- Canonical `ℝ`-linear equivalence `E ⊗[ℝ] Z ≃ₗ[ℝ] DeltaTensor μ E Z`. -/
@[expose] def equiv : (E ⊗[ℝ] Z) ≃ₗ[ℝ] DeltaTensor μ E Z where
  toFun := mk; invFun := toTensor; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem equiv_apply (u : E ⊗[ℝ] Z) : equiv μ E Z u = ⟨u⟩ := rfl

@[simp, grind =] theorem equiv_symm_apply (u : DeltaTensor μ E Z) :
    (equiv μ E Z).symm u = u.toTensor := rfl

/-- Pure tensor `x ⊗ₜ[ℝ] g` inside `DeltaTensor μ E Z`. -/
@[expose] def tmul (x : E) (g : Z) : DeltaTensor μ E Z := ⟨x ⊗ₜ[ℝ] g⟩

/-- Defining identity for `DeltaTensor.tmul`. -/
theorem tmul_def (x : E) (g : Z) : tmul (μ := μ) x g = ⟨x ⊗ₜ[ℝ] g⟩ := rfl

@[simp, grind =] theorem toTensor_tmul (x : E) (g : Z) :
    (tmul (μ := μ) x g).toTensor = x ⊗ₜ[ℝ] g := rfl
end Algebraic

section Normed
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normed additive commutative group structure on `DeltaTensor μ E Z` induced by the $\Delta_Z$
norm `‖tensorToKoetheBochner u.toTensor‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DeltaTensor μ E Z) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ ‖KoetheBochner.tensorToKoetheBochner (μ := μ) u.toTensor‖
      map_zero' := by rw [toTensor_zero, map_zero, norm_zero]
      neg' := fun u ↦ by rw [toTensor_neg, map_neg, norm_neg]
      add_le' := fun u v ↦ by rw [toTensor_add, map_add]; exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun u hu ↦ DeltaTensor.ext <|
        (map_eq_zero_iff _ (KoetheBochner.tensorToKoetheBochner_injective (μ := μ))).mp
          (norm_eq_zero.mp hu) }

/-- Defining identity for the $\Delta_Z$ norm on `DeltaTensor μ E Z`. -/
theorem norm_def (u : DeltaTensor μ E Z) :
    ‖u‖ = ‖KoetheBochner.tensorToKoetheBochner (μ := μ) u.toTensor‖ := rfl

/-- Real normed-space structure on `DeltaTensor μ E Z`. -/
instance instNormedSpace : NormedSpace ℝ (DeltaTensor μ E Z) where
  norm_smul_le c u := by rw [norm_def, norm_def, toTensor_smul, map_smul, norm_smul]

/-- Crossnorm identity `‖tmul x g‖ = ‖x‖ * ‖g‖` on elementary tensors in `DeltaTensor μ E Z`. -/
@[simp, grind =] theorem norm_tmul (x : E) (g : Z) : ‖tmul (μ := μ) x g‖ = ‖x‖ * ‖g‖ := by
  rw [norm_def, toTensor_tmul, KoetheBochner.norm_tensorToKoetheBochner_tmul]

/-- Lower reasonable-crossnorm bound: the injective tensor norm is bounded above by $\Delta_Z$. -/
theorem injectiveSeminorm_le_norm (u : E ⊗[ℝ] Z) :
    TensorProduct.injectiveSeminorm ℝ E Z u ≤ ‖equiv μ E Z u‖ :=
  KoetheBochner.injectiveSeminorm_le_norm_tensorToKoetheBochner (μ := μ) u

/-- Upper reasonable-crossnorm bound: $\Delta_Z$ is bounded above by the projective tensor norm. -/
theorem norm_le_projectiveSeminorm (u : E ⊗[ℝ] Z) :
    ‖equiv μ E Z u‖ ≤ TensorProduct.projectiveSeminorm ℝ E Z u := by
  simpa only [norm_def, equiv_apply, coe_normSeminorm, one_mul] using
    TensorProduct.apply_le_mul_projectiveSeminorm
      (p := normSeminorm ℝ (KoetheBochner μ Z E))
      (f := KoetheBochner.tensorToKoetheBochner (μ := μ))
      zero_le_one (fun x g ↦ by simp) u

/-- Canonical linear isometric embedding `DeltaTensor μ E Z →ₗᵢ[ℝ] KoetheBochner μ Z E`. -/
def toKoetheBochnerLI : DeltaTensor μ E Z →ₗᵢ[ℝ] KoetheBochner μ Z E where
  toLinearMap := KoetheBochner.tensorToKoetheBochner (μ := μ) ∘ₗ (equiv μ E Z).symm.toLinearMap
  norm_map' _ := rfl

@[simp, grind =] theorem toKoetheBochnerLI_apply (u : DeltaTensor μ E Z) :
    toKoetheBochnerLI u = KoetheBochner.tensorToKoetheBochner (μ := μ) u.toTensor := by rfl

@[grind =] theorem toKoetheBochnerLI_equiv (u : E ⊗[ℝ] Z) :
    toKoetheBochnerLI (equiv μ E Z u) = KoetheBochner.tensorToKoetheBochner (μ := μ) u := by rfl
end Normed
end DeltaTensor

/-- The completed Köthe–Bochner tensor product $E \widehat{\otimes}_{\Delta_Z} Z(\mu)$, defined as
the uniform completion of `DeltaTensor μ E Z`. -/
abbrev CompletedDeltaTensor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    [KoetheFunctionSpace μ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  UniformSpace.Completion (DeltaTensor μ E Z)

namespace CompletedDeltaTensor

section SimpleFuncDensity
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm density of measurable simple functions inside `KoetheBochner μ Z E` implies norm density
of `Set.range KoetheBochner.tensorToKoetheBochner`. -/
theorem denseRange_tensorToKoetheBochner_of_dense_simpleFunc
    (hdense : Dense {Φ : KoetheBochner μ Z E |
      ∃ s : SimpleFunc Ω E, Φ.val = AEEqFun.mk s s.aestronglyMeasurable}) :
    DenseRange (KoetheBochner.tensorToKoetheBochner (μ := μ) (Z := Z) (E := E)) := by
  refine hdense.mono ?_; rintro _ ⟨s, hs⟩
  exact KoetheBochner.mem_range_tensorToKoetheBochner_of_simpleFunc s hs
end SimpleFuncDensity

section General
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
  [KoetheFunctionSpace μ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Canonical linear isometric embedding
`CompletedDeltaTensor μ E Z →ₗᵢ[ℝ] KoetheBochner μ Z E` extending `DeltaTensor.toKoetheBochnerLI`
when `E` is a Banach space. -/
def toKoetheBochnerLI : CompletedDeltaTensor μ E Z →ₗᵢ[ℝ] KoetheBochner μ Z E where
  toLinearMap := ((DeltaTensor.toKoetheBochnerLI (μ := μ) (E := E)
    (Z := Z)).toContinuousLinearMap).fromCompletion.toLinearMap
  norm_map' u := by
    let J := ((DeltaTensor.toKoetheBochnerLI (μ := μ) (E := E)
      (Z := Z)).toContinuousLinearMap).fromCompletion
    refine UniformSpace.Completion.induction_on u
      (isClosed_eq J.continuous.norm continuous_norm) fun x ↦ ?_
    change ‖J (x : CompletedDeltaTensor μ E Z)‖ = ‖(x : CompletedDeltaTensor μ E Z)‖
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]

@[simp, grind =] theorem toKoetheBochnerLI_coe (u : DeltaTensor μ E Z) :
    toKoetheBochnerLI (u : CompletedDeltaTensor μ E Z) = DeltaTensor.toKoetheBochnerLI u := by
  change ((DeltaTensor.toKoetheBochnerLI (μ := μ) (E := E)
    (Z := Z)).toContinuousLinearMap).fromCompletion (u : CompletedDeltaTensor μ E Z) =
    DeltaTensor.toKoetheBochnerLI u
  rw [ContinuousLinearMap.fromCompletion_apply_coe, LinearIsometry.coe_toContinuousLinearMap]

/-- Uniqueness of `CompletedDeltaTensor.toKoetheBochnerLI` among continuous linear maps extending
`DeltaTensor.toKoetheBochnerLI`. -/
theorem toKoetheBochnerLI_unique (L : CompletedDeltaTensor μ E Z →L[ℝ] KoetheBochner μ Z E)
    (hL : ∀ u : DeltaTensor μ E Z,
      L (u : CompletedDeltaTensor μ E Z) = DeltaTensor.toKoetheBochnerLI u) :
    L = (toKoetheBochnerLI (μ := μ) (E := E) (Z := Z)).toContinuousLinearMap :=
  (ContinuousLinearMap.fromCompletion_unique
    (DeltaTensor.toKoetheBochnerLI (μ := μ) (E := E) (Z := Z)).toContinuousLinearMap L
    fun u ↦ (hL u).symm).symm

/-- The range of `CompletedDeltaTensor.toKoetheBochnerLI` equals the norm closure of the algebraic
tensor image `Set.range KoetheBochner.tensorToKoetheBochner`. -/
theorem range_toKoetheBochnerLI :
    Set.range (toKoetheBochnerLI (μ := μ) (E := E) (Z := Z)) =
      closure (Set.range (KoetheBochner.tensorToKoetheBochner (μ := μ) (Z := Z) (E := E))) := by
  have halg_eq : (toKoetheBochnerLI (μ := μ) (E := E) (Z := Z)) ''
      Set.range ((↑) : DeltaTensor μ E Z → CompletedDeltaTensor μ E Z) =
      Set.range (KoetheBochner.tensorToKoetheBochner (μ := μ) (Z := Z) (E := E)) := by
    ext Φ; constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u.toTensor, by simp⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(DeltaTensor.equiv μ E Z t : CompletedDeltaTensor μ E Z), ⟨_, rfl⟩, by simp⟩
  refine Set.Subset.antisymm ?_ ?_
  · rw [← halg_eq]; rintro _ ⟨w, rfl⟩
    have hw : w ∈ closure (Set.range ((↑) : DeltaTensor μ E Z → CompletedDeltaTensor μ E Z)) := by
      rw [UniformSpace.Completion.denseRange_coe.closure_eq]; exact Set.mem_univ w
    exact image_closure_subset_closure_image (toKoetheBochnerLI (μ := μ)).continuous ⟨w, hw, rfl⟩
  · refine closure_minimal ?_
      (toKoetheBochnerLI (μ := μ) (E := E) (Z := Z)).isometry.isClosedEmbedding.isClosed_range
    rw [← halg_eq]; exact Set.image_subset_range _ _

/-- `CompletedDeltaTensor.toKoetheBochnerLI` is surjective if and only if the algebraic tensor map
`KoetheBochner.tensorToKoetheBochner` has dense range in `KoetheBochner μ Z E`. -/
theorem surjective_toKoetheBochnerLI_iff :
    Function.Surjective (toKoetheBochnerLI (μ := μ) (E := E) (Z := Z)) ↔
      DenseRange (KoetheBochner.tensorToKoetheBochner (μ := μ) (Z := Z) (E := E)) := by
  rw [← Set.range_eq_univ, range_toKoetheBochnerLI, denseRange_iff_closure_range]

/-- Norm density of measurable simple functions inside `KoetheBochner μ Z E` implies surjectivity
of `CompletedDeltaTensor.toKoetheBochnerLI`. -/
theorem surjective_toKoetheBochnerLI_of_dense_simpleFunc
    (hdense : Dense {Φ : KoetheBochner μ Z E |
      ∃ s : SimpleFunc Ω E, Φ.val = AEEqFun.mk s s.aestronglyMeasurable}) :
    Function.Surjective (toKoetheBochnerLI (μ := μ) (E := E) (Z := Z)) :=
  (surjective_toKoetheBochnerLI_iff (μ := μ) (E := E) (Z := Z)).mpr
    (denseRange_tensorToKoetheBochner_of_dense_simpleFunc hdense)

/-- Canonical surjective linear isometry `CompletedDeltaTensor μ E Z ≃ₗᵢ[ℝ] KoetheBochner μ Z E`
under norm density of `KoetheBochner.tensorToKoetheBochner`. -/
def equivKoetheBochnerOfDense
    (hdense : DenseRange (KoetheBochner.tensorToKoetheBochner (μ := μ) (Z := Z) (E := E))) :
    CompletedDeltaTensor μ E Z ≃ₗᵢ[ℝ] KoetheBochner μ Z E :=
  LinearIsometryEquiv.ofSurjective (toKoetheBochnerLI (μ := μ) (E := E) (Z := Z))
    ((surjective_toKoetheBochnerLI_iff (μ := μ) (E := E) (Z := Z)).mpr hdense)

@[simp, grind =] theorem equivKoetheBochnerOfDense_apply
    (hdense : DenseRange (KoetheBochner.tensorToKoetheBochner (μ := μ) (Z := Z) (E := E)))
    (w : CompletedDeltaTensor μ E Z) :
    equivKoetheBochnerOfDense hdense w = toKoetheBochnerLI w := by rfl
end General

/-! #### Surjective Linear Isometry onto Bochner $L^r(\mu; E)$ for $1 \le r < \infty$ -/

/-- For `1 ≤ r < ∞`, measurable simple functions are norm-dense in
`KoetheBochner μ (Lp ℝ r μ) E`. -/
theorem dense_simpleFunc_koetheBochner_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) :
    Dense {Φ : KoetheBochner μ (Lp ℝ r μ) E |
      ∃ s : SimpleFunc Ω E, Φ.val = AEEqFun.mk s s.aestronglyMeasurable} := by
  let e := (KoetheBochner.lpEquivBochnerLp (μ := μ) (r := r) (E := E)).symm
  rw [Metric.dense_iff]; intro Φ ε hε
  obtain ⟨f, hdist, hf⟩ := Metric.dense_iff.mp (Lp.simpleFunc.dense hr) (e.symm Φ) ε hε
  refine ⟨e f, ?_, ?_⟩
  · rw [Metric.mem_ball] at hdist ⊢; rwa [← e.apply_symm_apply Φ, e.isometry.dist_eq]
  · let sf : Lp.simpleFunc E r μ := ⟨f, hf⟩
    refine ⟨Lp.simpleFunc.toSimpleFunc sf, ?_⟩
    rw [KoetheBochner.val_lpEquivBochnerLp_symm]
    exact AEEqFun.ext ((Lp.simpleFunc.toSimpleFunc_eq_toFun sf).symm.trans
      (AEEqFun.coeFn_mk _ _).symm)

section BochnerLpCompletion
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- For any Banach space `E` and `1 ≤ r < ∞`, `CompletedDeltaTensor μ E (Lp ℝ r μ)` is linearly
isometric to `KoetheBochner μ (Lp ℝ r μ) E`. -/
def lpEquivKoetheBochner (hr : r ≠ ∞) :
    CompletedDeltaTensor μ E (Lp ℝ r μ) ≃ₗᵢ[ℝ] KoetheBochner μ (Lp ℝ r μ) E :=
  equivKoetheBochnerOfDense <|
    denseRange_tensorToKoetheBochner_of_dense_simpleFunc (dense_simpleFunc_koetheBochner_lp hr)

@[simp, grind =] theorem lpEquivKoetheBochner_apply (hr : r ≠ ∞)
    (w : CompletedDeltaTensor μ E (Lp ℝ r μ)) :
    lpEquivKoetheBochner hr w = toKoetheBochnerLI w := by rfl

/-- For any Banach space `E` and `1 ≤ r < ∞`, `CompletedDeltaTensor μ E (Lp ℝ r μ)` is linearly
isometric to the Bochner Lebesgue space `Lp E r μ`. -/
def lpEquivBochnerLp (hr : r ≠ ∞) :
    CompletedDeltaTensor μ E (Lp ℝ r μ) ≃ₗᵢ[ℝ] Lp E r μ :=
  (lpEquivKoetheBochner hr).trans (KoetheBochner.lpEquivBochnerLp (μ := μ) (r := r) (E := E))

@[simp, grind =] theorem lpEquivBochnerLp_apply (hr : r ≠ ∞)
    (w : CompletedDeltaTensor μ E (Lp ℝ r μ)) :
    lpEquivBochnerLp hr w = KoetheBochner.lpEquivBochnerLp (toKoetheBochnerLI w) := by
  change KoetheBochner.lpEquivBochnerLp (lpEquivKoetheBochner hr w) = _
  rw [lpEquivKoetheBochner_apply]
end BochnerLpCompletion

/-! ### 4. Counterexample in $L^\infty([0, 1]; \mathrm{Lip}_0(\mathbb{R}, 0))$ -/

section Counterexample

private abbrev dyadicInterval (k : ℕ) : Set ℝ := Set.Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)

private lemma dyadicInterval_subset_Icc (k : ℕ) : dyadicInterval k ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ ⟨ht₁, ht₂⟩ ↦ ⟨(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1)).le.trans ht₁.le,
    ht₂.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩

private lemma pairwise_disjoint_dyadicInterval :
    Pairwise (Function.onFun Disjoint dyadicInterval) := by
  have hlt : ∀ {j k : ℕ}, j < k → Disjoint (dyadicInterval j) (dyadicInterval k) :=
    fun {j k} hjk ↦ Set.disjoint_left.mpr fun t htj htk ↦ by
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hjk)
      linarith [htj.1, htk.2]
  intro j k hne; exact (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm

private lemma restrict_Icc_dyadicInterval_pos (k : ℕ) :
    0 < ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (dyadicInterval k) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr (dyadicInterval_subset_Icc k), Real.volume_Ioc, ENNReal.ofReal_pos,
    sub_pos, pow_succ]
  have hpos : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  linarith

private abbrev dyadicLipVec (k : ℕ) : OptimalTransport.LipZero ℝ 0 :=
  OptimalTransport.lipZeroSepFamily (1 / 2) (by norm_num) {k + 1}

private lemma norm_dyadicLipVec (k : ℕ) : ‖dyadicLipVec k‖ = 1 :=
  OptimalTransport.norm_lipZeroSepFamily (by norm_num) (by norm_num) {k + 1}

private lemma norm_dyadicLipVec_sub {j k : ℕ} (hjk : j ≠ k) :
    ‖dyadicLipVec j - dyadicLipVec k‖ = 1 := by
  refine OptimalTransport.norm_lipZeroSepFamily_sub (by norm_num) (by norm_num) (by norm_num)
    fun heq ↦ ?_
  have hmem : j + 1 ∈ ({j + 1} : Set ℕ) \ {0} := ⟨rfl, Nat.succ_ne_zero j⟩
  rw [heq] at hmem; exact hjk (Nat.succ.inj hmem.1)

private noncomputable def dyadicStepFun : ℝ → OptimalTransport.LipZero ℝ 0 :=
  fun ω ↦ ∑' k : ℕ, (dyadicInterval k).indicator (fun _ ↦ dyadicLipVec k) ω

private lemma dyadicStepFun_apply_of_mem {k : ℕ} {ω : ℝ} (hω : ω ∈ dyadicInterval k) :
    dyadicStepFun ω = dyadicLipVec k := by
  change (∑' n : ℕ, (dyadicInterval n).indicator (fun _ ↦ dyadicLipVec n) ω) = dyadicLipVec k
  rw [tsum_eq_single k]
  · exact Set.indicator_of_mem hω _
  · exact fun n hnk ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_dyadicInterval hnk.symm) hω) _

private lemma norm_dyadicStepFun_le_one (ω : ℝ) : ‖dyadicStepFun ω‖ ≤ 1 := by
  by_cases hex : ∃ k : ℕ, ω ∈ dyadicInterval k
  · obtain ⟨k, hk⟩ := hex; rw [dyadicStepFun_apply_of_mem hk, norm_dyadicLipVec]
  · push Not at hex
    have h0 : dyadicStepFun ω = 0 := by
      change (∑' k : ℕ, (dyadicInterval k).indicator (fun _ ↦ dyadicLipVec k) ω) = 0; simp [hex]
    rw [h0, norm_zero]; exact zero_le_one

private lemma aestronglyMeasurable_dyadicStepFun :
    AEStronglyMeasurable dyadicStepFun ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N ω ↦
      ∑ k ∈ Finset.range N, (dyadicInterval k).indicator (fun _ ↦ dyadicLipVec k) ω)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N)
      fun k _ ↦ aestronglyMeasurable_const.indicator measurableSet_Ioc)
    (Eventually.of_forall fun ω ↦ ?_)
  by_cases hex : ∃ k : ℕ, ω ∈ dyadicInterval k
  · obtain ⟨k₀, hk₀⟩ := hex
    refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
    rw [dyadicStepFun_apply_of_mem hk₀, Finset.sum_eq_single k₀]
    · exact Set.indicator_of_mem hk₀ _
    · exact fun k _ hne ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (pairwise_disjoint_dyadicInterval hne.symm) hk₀) _
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hN)).elim
  · push Not at hex
    have h0 : dyadicStepFun ω = 0 := by
      change (∑' k : ℕ, (dyadicInterval k).indicator (fun _ ↦ dyadicLipVec k) ω) = 0; simp [hex]
    rw [h0]; exact tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ by simp [hex]

/-- In `KoetheBochner μ₀ (Lp ℝ ∞ μ₀) (OptimalTransport.LipZero ℝ 0)` over
`μ₀ = volume.restrict (Set.Icc 0 1)`, the algebraic tensor image
`Set.range KoetheBochner.tensorToKoetheBochner` is not norm-dense. -/
theorem not_denseRange_tensorToKoetheBochner_lp_top_lipZero_Icc :
    ¬ DenseRange (KoetheBochner.tensorToKoetheBochner
      (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Z := Lp ℝ ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (E := OptimalTransport.LipZero ℝ 0)) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let E₀ := OptimalTransport.LipZero ℝ 0
  intro hdense
  have hmemLp : MemLp dyadicStepFun ∞ μ₀ := memLp_top_of_bound aestronglyMeasurable_dyadicStepFun 1
    (Eventually.of_forall norm_dyadicStepFun_le_one)
  let Φ₀ : KoetheBochner μ₀ (Lp ℝ ∞ μ₀) E₀ :=
    KoetheBochner.ofLpTop (μ := μ₀) (Z := Lp ℝ ∞ μ₀) (hmemLp.toLp dyadicStepFun)
  obtain ⟨u, hdist⟩ := Metric.denseRange_iff.mp hdense Φ₀ (1 / 4) (by norm_num)
  rw [dist_comm, dist_eq_norm] at hdist
  obtain ⟨m, v, g, rfl⟩ := _root_.TensorProduct.exists_sum_tmul_eq u
  let V : Submodule ℝ E₀ := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let ψ : ℝ → E₀ := fun ω ↦ ∑ i : Fin m, ((g i : ℝ →ₘ[μ₀] ℝ) ω) • v i
  have hψ_mem : ∀ ω : ℝ, ψ ω ∈ V := fun ω ↦
    Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
  have hΨ_coe : ((KoetheBochner.tensorToKoetheBochner (μ := μ₀)
      (∑ i : Fin m, v i ⊗ₜ[ℝ] g i)).val : ℝ → E₀) =ᵐ[μ₀] ψ := by
    rw [map_sum, KoetheBochner.val_sum]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ((KoetheBochner.tensorToKoetheBochner (μ := μ₀) (v i ⊗ₜ[ℝ] g i)).val : ℝ → E₀) =ᵐ[μ₀]
          fun ω ↦ ((g i : ℝ →ₘ[μ₀] ℝ) ω) • v i :=
      fun i _ ↦ KoetheBochner.coeFn_val_tensorToKoetheBochner_tmul (v i) (g i)
    filter_upwards [AEEqFun.coeFn_fun_finsetSum Finset.univ
        (fun i ↦ (KoetheBochner.tensorToKoetheBochner (μ := μ₀) (v i ⊗ₜ[ℝ] g i)).val),
      Finset.univ.eventually_all.mpr hterm] with ω hsum hterms
    exact hsum.trans (Finset.sum_congr rfl fun i hi ↦ hterms i hi)
  let Δ : KoetheBochner μ₀ (Lp ℝ ∞ μ₀) E₀ :=
    KoetheBochner.tensorToKoetheBochner (μ := μ₀) (∑ i : Fin m, v i ⊗ₜ[ℝ] g i) - Φ₀
  have hΔ_ae : ∀ᵐ ω ∂μ₀, ‖ψ ω - dyadicStepFun ω‖ < 1 / 4 := by
    filter_upwards [KoetheBochner.ae_norm_lp_top_le Δ.normElement, Δ.coeFn_toAEEqFun_normElement,
      AEEqFun.coeFn_sub
        (KoetheBochner.tensorToKoetheBochner (μ := μ₀) (∑ i : Fin m, v i ⊗ₜ[ℝ] g i)).val Φ₀.val,
      hΨ_coe, MemLp.coeFn_toLp hmemLp] with ω hbd hnp hsub hψω hφω
    have hlt : ‖Δ.normElement ω‖ < 1 / 4 := hbd.trans_lt hdist
    rw [KoetheFunctionSpace.toAEEqFun_lp] at hnp
    rw [Real.norm_eq_abs, hnp, abs_of_nonneg (norm_nonneg _)] at hlt
    rwa [KoetheBochner.val_sub, hsub, Pi.sub_apply, hψω, KoetheBochner.val_ofLpTop, hφω] at hlt
  have hex_pt : ∀ k : ℕ, ∃ ω ∈ dyadicInterval k, ‖ψ ω - dyadicStepFun ω‖ < 1 / 4 := fun k ↦ by
    by_contra hno; push Not at hno
    have hsub : dyadicInterval k ⊆ {ω : ℝ | ¬ ‖ψ ω - dyadicStepFun ω‖ < 1 / 4} :=
      fun ω hω hlt ↦ not_lt_of_ge (hno ω hω) hlt
    exact (restrict_Icc_dyadicInterval_pos k).ne' (measure_mono_null hsub (ae_iff.mp hΔ_ae))
  choose ω_seq hω_mem hω_lt using hex_pt
  have hω_e : ∀ k : ℕ, ‖ψ (ω_seq k) - dyadicLipVec k‖ < 1 / 4 := fun k ↦ by
    simpa only [dyadicStepFun_apply_of_mem (hω_mem k)] using hω_lt k
  let y : ℕ → V := fun k ↦ ⟨ψ (ω_seq k), hψ_mem (ω_seq k)⟩
  have hy_ball : ∀ k : ℕ, y k ∈ Metric.closedBall (0 : V) (5 / 4) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; change ‖ψ (ω_seq k)‖ ≤ 5 / 4
    linarith [norm_sub_norm_le (ψ (ω_seq k)) (dyadicLipVec k), (hω_e k).le, norm_dyadicLipVec k]
  have hy_sep : ∀ {j k : ℕ}, j ≠ k → (1 / 2 : ℝ) < dist (y j) (y k) := fun {j k} hjk ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
    have heq : dyadicLipVec j - dyadicLipVec k =
        (dyadicLipVec j - ψ (ω_seq j)) + (ψ (ω_seq j) - ψ (ω_seq k)) +
          (ψ (ω_seq k) - dyadicLipVec k) := by abel
    have htri : ‖dyadicLipVec j - dyadicLipVec k‖ ≤
        ‖dyadicLipVec j - ψ (ω_seq j)‖ + ‖ψ (ω_seq j) - ψ (ω_seq k)‖ +
          ‖ψ (ω_seq k) - dyadicLipVec k‖ := heq ▸ norm_add₃_le
    rw [norm_dyadicLipVec_sub hjk, norm_sub_rev (dyadicLipVec j)] at htri
    linarith [hω_e j, hω_e k]
  obtain ⟨_, -, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_closedBall (0 : V) (5 / 4)).tendsto_subseq hy_ball
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hσ_lim.cauchySeq (1 / 2) (by norm_num)
  have hclose : dist (y (σ N)) (y (σ (N + 1))) < 1 / 2 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hfar : (1 / 2 : ℝ) < dist (y (σ N)) (y (σ (N + 1))) :=
    hy_sep (hσ_mono (Nat.lt_succ_self N)).ne
  linarith

/-- **Failure of completed $\Delta_\infty$ tensor surjectivity into
$L^\infty([0, 1]; \mathrm{Lip}_0(\mathbb{R}, 0))$**: for Lebesgue measure restricted to `[0, 1]`
and `E = OptimalTransport.LipZero ℝ 0`, the isometric embedding
`CompletedDeltaTensor.toKoetheBochnerLI` into `KoetheBochner μ₀ (Lp ℝ ∞ μ₀) E` is not surjective. -/
theorem not_surjective_toKoetheBochnerLI_lp_top_lipZero_Icc :
    ¬ Function.Surjective (toKoetheBochnerLI
      (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Z := Lp ℝ ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (E := OptimalTransport.LipZero ℝ 0)) := by
  rw [surjective_toKoetheBochnerLI_iff]
  exact not_denseRange_tensorToKoetheBochner_lp_top_lipZero_Icc

/-- Measurable simple functions are not norm-dense in
`KoetheBochner μ₀ (Lp ℝ ∞ μ₀) (OptimalTransport.LipZero ℝ 0)` for
`μ₀ = volume.restrict (Set.Icc 0 1)`. -/
theorem not_dense_simpleFunc_koetheBochner_lp_top_lipZero_Icc :
    ¬ Dense {Φ : KoetheBochner
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (Lp ℝ ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
        (OptimalTransport.LipZero ℝ 0) |
      ∃ s : SimpleFunc ℝ (OptimalTransport.LipZero ℝ 0),
        Φ.val = AEEqFun.mk s s.aestronglyMeasurable} :=
  fun hdense ↦ not_surjective_toKoetheBochnerLI_lp_top_lipZero_Icc
    (surjective_toKoetheBochnerLI_of_dense_simpleFunc hdense)

/-- **Positive infinite-dimensional witness at $r = 2$**: on the same domain
`μ₀ = volume.restrict (Set.Icc 0 1)` and infinite-dimensional target `OptimalTransport.LipZero ℝ 0`,
`CompletedDeltaTensor μ₀ (OptimalTransport.LipZero ℝ 0) (Lp ℝ 2 μ₀)` is nontrivial and
`CompletedDeltaTensor.toKoetheBochnerLI` is surjective. -/
theorem surjective_toKoetheBochnerLI_lp_two_lipZero_Icc :
    Nontrivial (CompletedDeltaTensor
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (OptimalTransport.LipZero ℝ 0)
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
    Function.Surjective (toKoetheBochnerLI
      (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Z := Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
      (E := OptimalTransport.LipZero ℝ 0)) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let E₀ := OptimalTransport.LipZero ℝ 0
  have hfin : Fact ((volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  have hsurj : Function.Surjective (toKoetheBochnerLI (μ := μ₀) (Z := Lp ℝ 2 μ₀) (E := E₀)) :=
    surjective_toKoetheBochnerLI_of_dense_simpleFunc
      (dense_simpleFunc_koetheBochner_lp (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  let w : CompletedDeltaTensor μ₀ E₀ (Lp ℝ 2 μ₀) :=
    (DeltaTensor.tmul (μ := μ₀) (OptimalTransport.LipZero.linearEmbed 1)
      (KoetheFunctionSpace.constOne μ₀ (Lp ℝ 2 μ₀)) : DeltaTensor μ₀ E₀ (Lp ℝ 2 μ₀))
  refine ⟨⟨w, 0, fun h0 ↦ ?_⟩, hsurj⟩
  have hn : ‖w‖ = 0 := by rw [h0]; exact norm_zero
  rw [UniformSpace.Completion.norm_coe, DeltaTensor.norm_tmul,
    OptimalTransport.LipZero.norm_linearEmbed, abs_one, one_mul, norm_eq_zero] at hn
  have hμ₀_univ : μ₀ Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have h0' := (KoetheFunctionSpace.indicatorConst_univ (μ := μ₀) (X := Lp ℝ 2 μ₀) (1 : ℝ)).trans
    ((KoetheFunctionSpace.const_one (μ := μ₀) (X := Lp ℝ 2 μ₀)).trans hn)
  exact hμ₀_univ ((KoetheFunctionSpace.indicatorConst_eq_zero_iff
    (μ := μ₀) (X := Lp ℝ 2 μ₀) MeasurableSet.univ one_ne_zero).mp h0')

end Counterexample
end CompletedDeltaTensor
end MeasureTheory
