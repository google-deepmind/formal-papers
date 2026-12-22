module

public import PaperLib.Algebra.Coalgebra.FiniteDual
public import PaperLib.Algebra.Coalgebra.LeftCoideal
public import Mathlib.Algebra.Category.CoalgCat.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.RingTheory.Coalgebra.Quotient
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure

import PaperLib.Algebra.Coalgebra.Basic
import Mathlib.Algebra.Module.Shrink
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Limits, Colimits, and Sweedler's Cofree Coalgebra

Constructs all small limits and colimits of coalgebras over a field `K` (and coproducts and
coequalizers over general commutative rings), together with Sweedler's cofree coalgebra on a vector
space and explicit non-vacuity and separation witnesses over `ℚ`:

1. **Equalizers (`Coalgebra.equalizerSubcoalgebra`, `Coalgebra.equalizerIncl`)**: the largest
   subcoalgebra of `C` contained in `LinearMap.eqLocus f.toLinearMap g.toLinearMap`, with
   universal equivalence `Coalgebra.equalizerLiftEquiv`.
2. **Sweedler's cofree coalgebra (`Coalgebra.Cofree`, `Coalgebra.cofreeCounit`,
   `Coalgebra.cofreeLift`)**: carved out of `Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))`
   as the largest subcoalgebra whose elements restrict on `FreeAlgebra.ι K` to evaluations at
   vectors of `V`, with universal equivalence `Coalgebra.cofreeLiftEquiv`.
3. **Products (`Coalgebra.Product`, `Coalgebra.productProj`)**: the largest subcoalgebra of
   `Coalgebra.Cofree K (∀ i, C i)` on which each coordinate projection `LinearMap.proj i ∘ₗ
   Coalgebra.cofreeCounit K (∀ j, C j)` preserves `counit` and `comul`, with universal equivalence
   `Coalgebra.productLiftEquiv`.
4. **Coproducts (`Coalgebra.instCoalgebraDirectSum`, `Coalgebra.coproductIncl`)**: the direct-sum
   coalgebra `⨁ i, C i` over any commutative semiring `R`, with universal equivalence
   `Coalgebra.coproductDescEquiv`.
5. **Coequalizers (`Coalgebra.coequalizerCoideal`, `Coalgebra.coequalizerProj`)**: the quotient
   `D ⧸ LinearMap.range (f.toLinearMap - g.toLinearMap)` over any commutative ring `R`, with
   universal equivalence `Coalgebra.coequalizerDescEquiv`.
6. **Categorical completeness and cocompleteness (`CoalgCat`)**: `HasEqualizers`, `HasProducts`,
   `HasLimits`, `HasCoequalizers`, `HasCoproducts`, and `HasColimits` for `CoalgCat.{v, u} K`.
7. **Witnesses over `ℚ`**: infinite-dimensionality and group-like separation for `Cofree ℚ ℚ`,
   comparison of binary products `Product ℚ (fun _ : Fin 2 ↦ ℚ) ≃ₗc[ℚ] ℚ` and
   `Product ℚ (fun _ : Fin 2 ↦ (Fin 2 →₀ ℚ))` against coproducts, and strict containment
   `equalizerSubcoalgebra f g < LinearMap.eqLocus f.toLinearMap g.toLinearMap` on `Fin 3 →₀ ℚ`.

## Main declarations

- `Coalgebra.equalizerSubcoalgebra`, `Coalgebra.equalizerIncl`, `Coalgebra.equalizer_condition`,
  `Coalgebra.equalizerLift`, `Coalgebra.equalizerLiftEquiv`.
- `Coalgebra.cofreeSubmodule`, `Coalgebra.cofreeSubcoalgebra`, `Coalgebra.Cofree`,
  `Coalgebra.cofreeCounit`, `Coalgebra.cofreeLift`, `Coalgebra.cofreeCounit_comp_cofreeLift`,
  `Coalgebra.cofreeLiftEquiv`.
- `Coalgebra.productSubcoalgebra`, `Coalgebra.Product`, `Coalgebra.productProj`,
  `Coalgebra.productLift`, `Coalgebra.productLiftEquiv`.
- `Coalgebra.instCoalgebraDirectSum`, `Coalgebra.coproductIncl`, `Coalgebra.coproductDesc`,
  `Coalgebra.coproductDescEquiv`.
- `Coalgebra.coequalizerCoideal`, `Coalgebra.instIsCoidealCoequalizerCoideal`,
  `Coalgebra.coequalizerProj`, `Coalgebra.coequalizerDesc`, `Coalgebra.coequalizerDescEquiv`.
- `CoalgCat.instHasEqualizers`, `CoalgCat.instHasProducts`, `CoalgCat.instHasLimits`,
  `CoalgCat.instHasCoequalizers`, `CoalgCat.instHasCoproducts`, `CoalgCat.instHasColimits`.
- Witnesses: `Coalgebra.nontrivial_cofree_rat`, `Coalgebra.not_finiteDimensional_cofree_rat`,
  `Coalgebra.productFinTwoRatEquiv`, `Coalgebra.nontrivial_product_fin_two_setLike_rat`,
  `Coalgebra.equalizerSubcoalgebra_lt_eqLocus_witness_rat`.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct DirectSum

namespace Coalgebra

universe u v w x

/-! ### 1. Equalizers of coalgebras -/

section Equalizer

variable {K : Type u} {C : Type v} {D : Type w}
  [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
  [AddCommGroup D] [Module K D] [Coalgebra K D]

/-- The equalizer subcoalgebra of two `K`-coalgebra homomorphisms `f, g : C →ₗc[K] D`: the
largest subcoalgebra of `C` contained in `LinearMap.eqLocus f.toLinearMap g.toLinearMap`. -/
noncomputable def equalizerSubcoalgebra (f g : C →ₗc[K] D) : TauCeti.Subcoalgebra K C :=
  sSup {S | S.toSubmodule ≤ LinearMap.eqLocus f.toLinearMap g.toLinearMap}

/-- Definitional formula for `Coalgebra.equalizerSubcoalgebra`. -/
theorem equalizerSubcoalgebra_def (f g : C →ₗc[K] D) :
    equalizerSubcoalgebra f g =
      sSup {S | S.toSubmodule ≤ LinearMap.eqLocus f.toLinearMap g.toLinearMap} :=
  (rfl)

/-- The underlying submodule of `equalizerSubcoalgebra f g` lies in `LinearMap.eqLocus f g`. -/
theorem equalizerSubcoalgebra_le_eqLocus (f g : C →ₗc[K] D) :
    (equalizerSubcoalgebra f g).toSubmodule ≤ LinearMap.eqLocus f.toLinearMap g.toLinearMap := by
  rw [equalizerSubcoalgebra_def, TauCeti.Subcoalgebra.sSup_toSubmodule]
  exact iSup_le fun S ↦ S.property

/-- A subcoalgebra `S ≤ C` lies in `equalizerSubcoalgebra f g` iff `f` and `g` agree on `S`. -/
theorem le_equalizerSubcoalgebra_iff (f g : C →ₗc[K] D) {S : TauCeti.Subcoalgebra K C} :
    S ≤ equalizerSubcoalgebra f g ↔ S.toSubmodule ≤ LinearMap.eqLocus f.toLinearMap g.toLinearMap :=
  ⟨fun h ↦ (TauCeti.Subcoalgebra.toSubmodule_le_toSubmodule.mpr h).trans
      (equalizerSubcoalgebra_le_eqLocus f g),
    fun h ↦ le_sSup h⟩

/-- Canonical coalgebra inclusion `equalizerSubcoalgebra f g →ₗc[K] C`. -/
noncomputable def equalizerIncl (f g : C →ₗc[K] D) : equalizerSubcoalgebra f g →ₗc[K] C :=
  PaperLib.Subcoalgebra.subtypeCoalgHom (equalizerSubcoalgebra f g)

/-- Definitional unfolding of `Coalgebra.equalizerIncl`. -/
theorem equalizerIncl_def (f g : C →ₗc[K] D) :
    equalizerIncl f g = PaperLib.Subcoalgebra.subtypeCoalgHom (equalizerSubcoalgebra f g) :=
  (rfl)

/-- Evaluating `equalizerIncl f g` returns the underlying element of `C`. -/
@[simp, grind =] theorem equalizerIncl_apply (f g : C →ₗc[K] D) (x : equalizerSubcoalgebra f g) :
    equalizerIncl f g x = (x : C) :=
  PaperLib.Subcoalgebra.subtypeCoalgHom_apply (equalizerSubcoalgebra f g) x

/-- `equalizerIncl f g` is injective. -/
theorem equalizerIncl_injective (f g : C →ₗc[K] D) : Function.Injective (equalizerIncl f g) :=
  PaperLib.Subcoalgebra.subtypeCoalgHom_injective (equalizerSubcoalgebra f g)

/-- Equalizer identity `f ∘ equalizerIncl f g = g ∘ equalizerIncl f g`. -/
theorem equalizer_condition (f g : C →ₗc[K] D) :
    f.comp (equalizerIncl f g) = g.comp (equalizerIncl f g) :=
  CoalgHom.ext fun x ↦ by
    rw [CoalgHom.comp_apply, CoalgHom.comp_apply, equalizerIncl_apply]
    exact equalizerSubcoalgebra_le_eqLocus f g x.property

/-- Universal lift into `equalizerSubcoalgebra f g` for a coalgebra morphism `h : E →ₗc[K] C`
satisfying `f.comp h = g.comp h`. -/
noncomputable def equalizerLift {E : Type x} [AddCommGroup E] [Module K E] [Coalgebra K E]
    (f g : C →ₗc[K] D) (h : E →ₗc[K] C) (hh : f.comp h = g.comp h) :
    E →ₗc[K] equalizerSubcoalgebra f g :=
  PaperLib.CoalgHom.codRestrict h (equalizerSubcoalgebra f g) fun e ↦ by
    have hle : (⊤ : TauCeti.Subcoalgebra K E).map h ≤ equalizerSubcoalgebra f g :=
      (le_equalizerSubcoalgebra_iff f g).mpr fun c hc ↦ by
        obtain ⟨e', _, rfl⟩ := (TauCeti.Subcoalgebra.mem_map (f := h)).mp hc
        exact CoalgHom.congr_fun hh e'
    exact hle (TauCeti.Subcoalgebra.mem_map_of_mem h (TauCeti.Subcoalgebra.mem_top e))

/-- Underlying element of `equalizerLift f g h hh e` in `C` is `h e`. -/
@[simp, grind =] theorem coe_equalizerLift_apply {E : Type x}
    [AddCommGroup E] [Module K E] [Coalgebra K E]
    (f g : C →ₗc[K] D) (h : E →ₗc[K] C) (hh : f.comp h = g.comp h) (e : E) :
    (equalizerLift f g h hh e : C) = h e :=
  PaperLib.CoalgHom.coe_codRestrict_apply h (equalizerSubcoalgebra f g) _ e

/-- Composing `equalizerIncl f g` with `equalizerLift f g h hh` recovers `h`. -/
@[simp] theorem equalizerIncl_comp_equalizerLift {E : Type x}
    [AddCommGroup E] [Module K E] [Coalgebra K E]
    (f g : C →ₗc[K] D) (h : E →ₗc[K] C) (hh : f.comp h = g.comp h) :
    (equalizerIncl f g).comp (equalizerLift f g h hh) = h :=
  PaperLib.CoalgHom.subtypeCoalgHom_comp_codRestrict h (equalizerSubcoalgebra f g) _

/-- Uniqueness of `equalizerLift`. -/
theorem equalizerLift_unique {E : Type x} [AddCommGroup E] [Module K E] [Coalgebra K E]
    (f g : C →ₗc[K] D) (h : E →ₗc[K] C) (hh : f.comp h = g.comp h)
    (k : E →ₗc[K] equalizerSubcoalgebra f g) (hk : (equalizerIncl f g).comp k = h) :
    k = equalizerLift f g h hh :=
  CoalgHom.ext fun e ↦ equalizerIncl_injective f g <| by
    rw [equalizerIncl_apply (x := equalizerLift f g h hh e), coe_equalizerLift_apply]
    exact CoalgHom.congr_fun hk e

/-- Universal equivalence `{ h : E →ₗc[K] C // f.comp h = g.comp h } ≃
(E →ₗc[K] equalizerSubcoalgebra f g)`. -/
noncomputable def equalizerLiftEquiv {E : Type x} [AddCommGroup E] [Module K E] [Coalgebra K E]
    (f g : C →ₗc[K] D) :
    { h : E →ₗc[K] C // f.comp h = g.comp h } ≃ (E →ₗc[K] equalizerSubcoalgebra f g) where
  toFun h := equalizerLift f g h.val h.property
  invFun k := ⟨(equalizerIncl f g).comp k, by
    rw [← CoalgHom.comp_assoc, equalizer_condition, CoalgHom.comp_assoc]⟩
  left_inv h := Subtype.ext (equalizerIncl_comp_equalizerLift f g h.val h.property)
  right_inv k := (equalizerLift_unique f g ((equalizerIncl f g).comp k) _ k rfl).symm

@[simp, grind =] theorem equalizerLiftEquiv_apply {E : Type x}
    [AddCommGroup E] [Module K E] [Coalgebra K E]
    (f g : C →ₗc[K] D) (h : { h : E →ₗc[K] C // f.comp h = g.comp h }) :
    equalizerLiftEquiv f g h = equalizerLift f g h.val h.property :=
  (rfl)

@[simp, grind =] theorem equalizerLiftEquiv_symm_apply {E : Type x}
    [AddCommGroup E] [Module K E] [Coalgebra K E]
    (f g : C →ₗc[K] D) (k : E →ₗc[K] equalizerSubcoalgebra f g) :
    ((equalizerLiftEquiv f g).symm k : E →ₗc[K] C) = (equalizerIncl f g).comp k :=
  (rfl)

end Equalizer

/-! ### 2. Sweedler's cofree coalgebra -/

section Cofree

section Bridge

variable {K : Type u} {A : Type v} {D : Type w}
  [Field K] [Ring A] [Algebra K A]
  [AddCommGroup D] [Module K D] [Coalgebra K D]

omit [Coalgebra K D] in
private lemma toDualTensor_map_eval
    (F : D →ₗ[K] Algebra.FiniteDual K A) (Φ : A → D →ₗ[K] K)
    (hF : ∀ (d : D) (a : A), F d a = Φ a d)
    (w : D ⊗[K] D) (a b : A) :
    Algebra.FiniteDual.toDualTensor K A (_root_.TensorProduct.map F F w) (a ⊗ₜ[K] b) =
      LinearMap.mul' K K (_root_.TensorProduct.map (Φ a) (Φ b) w) := by
  induction w using _root_.TensorProduct.inductionOn with
  | tmul d₁ d₂ =>
      simp only [_root_.TensorProduct.map_tmul, Algebra.FiniteDual.toDualTensor_tmul_apply,
        hF, LinearMap.mul'_apply]
  | add _ _ hw₁ hw₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂

private lemma eval_mem_sweedlerFiniteDual
    (Φ : A →ₐ[K] TauCeti.ConvolutionDual K D) (d : D) :
    ({ toFun := fun a ↦ (Φ a).ofConv d
       map_add' := fun a b ↦ by simp
       map_smul' := fun c a ↦ by simp } : Module.Dual K A) ∈
      Algebra.sweedlerFiniteDual K A := by
  obtain ⟨E, hEfin, hd⟩ := TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) d
  let _ : FiniteDimensional K E.toSubmodule := hEfin
  let _ : FiniteDimensional K E :=
    Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv E)
  let _ : FiniteDimensional K (TauCeti.ConvolutionDual K E) :=
    TauCeti.ConvolutionDual.instFinite K E
  let Ψ : A →ₐ[K] TauCeti.ConvolutionDual K E := E.dualRestrictAlgHom.comp Φ
  let I : Ideal A := RingHom.ker Ψ.toRingHom
  let φ : Module.Dual K A :=
    { toFun := fun a ↦ (Φ a).ofConv d
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  have hker : I.restrictScalars K ≤ LinearMap.ker φ := fun a ha ↦ by
    rw [LinearMap.mem_ker]
    have hΨa : Ψ a = 0 := RingHom.mem_ker.mp ha
    have h0 : (E.dualRestrictAlgHom (Φ a)).ofConv ⟨d, hd⟩ = 0 := by
      simpa [Ψ] using DFunLike.congr_fun (congrArg WithConv.ofConv hΨa) ⟨d, hd⟩
    simpa [φ, TauCeti.Subcoalgebra.dualRestrictAlgHom_apply] using h0
  let ι : (A ⧸ I.restrictScalars K) →ₗ[K] TauCeti.ConvolutionDual K E :=
    (I.restrictScalars K).liftQ Ψ.toLinearMap fun a ha ↦ by
      have hΨ : Ψ a = 0 := RingHom.mem_ker.mp ha
      exact LinearMap.mem_ker.mpr hΨ
  have hι : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ]
    have hkerΨ : LinearMap.ker Ψ.toLinearMap = I.restrictScalars K := by
      ext a
      rfl
    rw [hkerΨ]
    exact (I.restrictScalars K).mkQ_map_self
  have : Module.Finite K (A ⧸ I.restrictScalars K) :=
    FiniteDimensional.of_injective ι hι
  have hfinQ : FiniteDimensional K (A ⧸ I) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K I)
  exact (Algebra.mem_sweedlerFiniteDual_iff_exists_leftIdeal K A φ).mpr ⟨I, hker, hfinQ⟩

end Bridge

variable (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]

/-- Submodule of `Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))` consisting of functionals
whose restriction to generators `FreeAlgebra.ι K φ` is evaluation at some vector `v : V`. -/
def cofreeSubmodule :
    Submodule K (Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))) where
  carrier := {x | ∃ v : V, ∀ φ : Module.Dual K V, x (FreeAlgebra.ι K φ) = φ v}
  add_mem' := by
    rintro x y ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, fun φ ↦ by rw [Algebra.FiniteDual.add_apply, hv φ, hw φ, map_add]⟩
  zero_mem' := ⟨0, fun φ ↦ by rw [Algebra.FiniteDual.zero_apply, map_zero]⟩
  smul_mem' c := by
    rintro x ⟨v, hv⟩
    exact ⟨c • v, fun φ ↦ by rw [Algebra.FiniteDual.smul_apply, hv φ, map_smul, smul_eq_mul]⟩

/-- Definitional carrier of `Coalgebra.cofreeSubmodule`. -/
theorem cofreeSubmodule_def :
    (cofreeSubmodule K V : Set (Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V)))) =
      {x | ∃ v : V, ∀ φ : Module.Dual K V, x (FreeAlgebra.ι K φ) = φ v} :=
  (rfl)

/-- Membership criterion for `Coalgebra.cofreeSubmodule`. -/
@[simp, grind =] theorem mem_cofreeSubmodule
    {x : Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))} :
    x ∈ cofreeSubmodule K V ↔ ∃ v : V, ∀ φ : Module.Dual K V, x (FreeAlgebra.ι K φ) = φ v :=
  Iff.rfl

/-- Characterization of `Coalgebra.cofreeSubmodule` via `LinearMap.range (Module.Dual.eval K V)`. -/
theorem mem_cofreeSubmodule_iff_mem_range_eval
    {x : Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))} :
    x ∈ cofreeSubmodule K V ↔
      ∃ Φ ∈ LinearMap.range (Module.Dual.eval K V),
        ∀ φ : Module.Dual K V, x (FreeAlgebra.ι K φ) = Φ φ := by
  simp only [mem_cofreeSubmodule, LinearMap.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨Module.Dual.eval K V v, ⟨v, rfl⟩, hv⟩,
    fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, hv⟩⟩

/-- Sweedler's cofree subcoalgebra inside
`Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))`. -/
noncomputable def cofreeSubcoalgebra :
    TauCeti.Subcoalgebra K (Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))) :=
  sSup {S | S.toSubmodule ≤ cofreeSubmodule K V}

/-- Definitional formula for `Coalgebra.cofreeSubcoalgebra`. -/
theorem cofreeSubcoalgebra_def :
    cofreeSubcoalgebra K V = sSup {S | S.toSubmodule ≤ cofreeSubmodule K V} :=
  (rfl)

/-- The underlying submodule of `cofreeSubcoalgebra K V` lies in `cofreeSubmodule K V`. -/
theorem cofreeSubcoalgebra_le_cofreeSubmodule :
    (cofreeSubcoalgebra K V).toSubmodule ≤ cofreeSubmodule K V := by
  rw [cofreeSubcoalgebra_def, TauCeti.Subcoalgebra.sSup_toSubmodule]
  exact iSup_le fun S ↦ S.property

/-- Sweedler's cofree coalgebra `Coalgebra.Cofree K V` on a `K`-vector space `V`. -/
abbrev Cofree : Type (max u v) :=
  cofreeSubcoalgebra K V

/-- Every element of `Cofree K V` evaluates on `FreeAlgebra.ι K` as evaluation at a unique
vector in `V`. -/
theorem existsUnique_eval_of_mem_cofreeSubcoalgebra (x : Cofree K V) :
    ∃! v : V, ∀ φ : Module.Dual K V,
      (x : Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))) (FreeAlgebra.ι K φ) = φ v := by
  obtain ⟨v, hv⟩ := cofreeSubcoalgebra_le_cofreeSubmodule K V x.property
  refine ⟨v, hv, fun w hw ↦ ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  rw [map_sub, ← hv φ, ← hw φ, sub_self]

/-- Canonical counit projection `cofreeCounit K V : Cofree K V →ₗ[K] V`. -/
noncomputable def cofreeCounit : Cofree K V →ₗ[K] V where
  toFun x := (existsUnique_eval_of_mem_cofreeSubcoalgebra K V x).choose
  map_add' x y := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have hx := (existsUnique_eval_of_mem_cofreeSubcoalgebra K V x).choose_spec.1 φ
    have hy := (existsUnique_eval_of_mem_cofreeSubcoalgebra K V y).choose_spec.1 φ
    have hxy := (existsUnique_eval_of_mem_cofreeSubcoalgebra K V (x + y)).choose_spec.1 φ
    rw [map_sub, map_add, ← hx, ← hy, ← hxy]
    change (x.val : Algebra.FiniteDual K _) _ + (y.val : Algebra.FiniteDual K _) _ -
      ((x.val : Algebra.FiniteDual K _) _ + (y.val : Algebra.FiniteDual K _) _) = 0
    ring
  map_smul' c x := by
    rw [RingHom.id_apply, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have hx := (existsUnique_eval_of_mem_cofreeSubcoalgebra K V x).choose_spec.1 φ
    have hcx := (existsUnique_eval_of_mem_cofreeSubcoalgebra K V (c • x)).choose_spec.1 φ
    rw [map_sub, map_smul, smul_eq_mul, ← hx, ← hcx]
    change c * (x.val : Algebra.FiniteDual K _) _ - c * (x.val : Algebra.FiniteDual K _) _ = 0
    ring

/-- Characteristic property of `cofreeCounit K V`: applying `φ : Module.Dual K V` to
`cofreeCounit K V x` evaluates `x` on `FreeAlgebra.ι K φ`. -/
@[simp, grind =] theorem dual_cofreeCounit_apply (x : Cofree K V) (φ : Module.Dual K V) :
    φ (cofreeCounit K V x) =
      (x : Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))) (FreeAlgebra.ι K φ) :=
  ((existsUnique_eval_of_mem_cofreeSubcoalgebra K V x).choose_spec.1 φ).symm

/-- Characterization of `cofreeCounit K V x = v`. -/
theorem cofreeCounit_eq_iff (x : Cofree K V) (v : V) :
    cofreeCounit K V x = v ↔
      ∀ φ : Module.Dual K V,
        (x : Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))) (FreeAlgebra.ι K φ) = φ v := by
  refine ⟨fun h φ ↦ h ▸ (dual_cofreeCounit_apply K V x φ).symm, fun h ↦ ?_⟩
  exact ((existsUnique_eval_of_mem_cofreeSubcoalgebra K V x).choose_spec.2 v h).symm

variable {K V}

private noncomputable def cofreeLiftAux {D : Type w} [AddCommGroup D] [Module K D] [Coalgebra K D]
    (f : D →ₗ[K] V) : D →ₗc[K] Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V)) :=
  let Φ : FreeAlgebra K (Module.Dual K V) →ₐ[K] TauCeti.ConvolutionDual K D :=
    FreeAlgebra.lift K fun φ ↦ WithConv.toConv (φ ∘ₗ f)
  let F₀ : D →ₗ[K] Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V)) :=
    { toFun := fun d ↦
        ⟨{ toFun := fun a ↦ (Φ a).ofConv d
           map_add' := fun a b ↦ by simp
           map_smul' := fun c a ↦ by simp },
         eval_mem_sweedlerFiniteDual Φ d⟩
      map_add' := fun d₁ d₂ ↦ Algebra.FiniteDual.ext fun a ↦ map_add (Φ a).ofConv d₁ d₂
      map_smul' := fun c d ↦ Algebra.FiniteDual.ext fun a ↦ map_smul (Φ a).ofConv c d }
  { toLinearMap := F₀
    counit_comp := by
      ext d
      change (Φ 1).ofConv d = Coalgebra.counit d
      rw [map_one, LinearMap.ofConv_one_eq_counit]
    map_comp_comul := by
      ext d
      apply Algebra.FiniteDual.toDualTensor_injective K _
      refine _root_.TensorProduct.ext' fun a b ↦ ?_
      simp only [LinearMap.comp_apply]
      rw [toDualTensor_map_eval F₀ (fun x ↦ (Φ x).ofConv) (fun _ _ ↦ rfl)]
      change ((Φ a) * (Φ b)) d = _
      rw [← map_mul Φ a b]
      exact (Algebra.FiniteDual.toDualTensor_comul_apply K _ (F₀ d) a b).symm }

/-- Universal coalgebra lift `cofreeLift : (D →ₗ[K] V) → (D →ₗc[K] Cofree K V)`. -/
noncomputable def cofreeLift {D : Type w} [AddCommGroup D] [Module K D] [Coalgebra K D]
    (f : D →ₗ[K] V) : D →ₗc[K] Cofree K V :=
  PaperLib.CoalgHom.codRestrict (cofreeLiftAux (K := K) (V := V) f) (cofreeSubcoalgebra K V)
    fun d ↦ by
      have hle : (⊤ : TauCeti.Subcoalgebra K D).map (cofreeLiftAux (K := K) (V := V) f) ≤
          cofreeSubcoalgebra K V :=
        le_sSup fun y hy ↦ by
          obtain ⟨d', _, rfl⟩ :=
            (TauCeti.Subcoalgebra.mem_map (f := cofreeLiftAux (K := K) (V := V) f)).mp hy
          exact ⟨f d', fun φ ↦ by
            change (FreeAlgebra.lift K (fun ψ ↦ WithConv.toConv (ψ ∘ₗ f))
              (FreeAlgebra.ι K φ)).ofConv d' = φ (f d')
            rw [FreeAlgebra.lift_ι_apply, WithConv.ofConv_toConv, LinearMap.comp_apply]⟩
      exact hle (TauCeti.Subcoalgebra.mem_map_of_mem _ (TauCeti.Subcoalgebra.mem_top d))

/-- Underlying functional evaluation of `cofreeLift f d` on `FreeAlgebra K (Module.Dual K V)`. -/
@[simp, grind =] theorem coe_cofreeLift_apply {D : Type w}
    [AddCommGroup D] [Module K D] [Coalgebra K D]
    (f : D →ₗ[K] V) (d : D) (a : FreeAlgebra K (Module.Dual K V)) :
    (cofreeLift f d : Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V))) a =
      (FreeAlgebra.lift K (fun φ ↦ WithConv.toConv (φ ∘ₗ f)) a).ofConv d := by
  rw [cofreeLift, PaperLib.CoalgHom.coe_codRestrict_apply]
  rfl

/-- Universal projection identity `cofreeCounit K V ∘ₗ (cofreeLift f).toLinearMap = f`. -/
theorem cofreeCounit_comp_cofreeLift {D : Type w}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (f : D →ₗ[K] V) :
    cofreeCounit K V ∘ₗ (cofreeLift f).toLinearMap = f := by
  ext d
  change cofreeCounit K V (cofreeLift f d) = f d
  rw [cofreeCounit_eq_iff]
  intro φ
  rw [coe_cofreeLift_apply, FreeAlgebra.lift_ι_apply, WithConv.ofConv_toConv, LinearMap.comp_apply]

/-- Pointwise form of `cofreeCounit_comp_cofreeLift`. -/
@[simp, grind =] theorem cofreeCounit_cofreeLift_apply {D : Type w}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (f : D →ₗ[K] V) (d : D) :
    cofreeCounit K V (cofreeLift f d) = f d :=
  LinearMap.congr_fun (cofreeCounit_comp_cofreeLift f) d

/-- Every coalgebra homomorphism `g : D →ₗc[K] Cofree K V` is uniquely recovered by `cofreeLift`. -/
theorem cofreeLift_counit_comp {D : Type w}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (g : D →ₗc[K] Cofree K V) :
    cofreeLift (cofreeCounit K V ∘ₗ g.toLinearMap) = g := by
  let g' : D →ₗc[K] Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K V)) :=
    (PaperLib.Subcoalgebra.subtypeCoalgHom (cofreeSubcoalgebra K V)).comp g
  let toFunLin : FreeAlgebra K (Module.Dual K V) → D →ₗ[K] K := fun a ↦
    { toFun := fun d ↦ g' d a
      map_add' := fun d₁ d₂ ↦ by rw [map_add, Algebra.FiniteDual.add_apply]
      map_smul' := fun c d ↦ by simp }
  let algG : FreeAlgebra K (Module.Dual K V) →ₐ[K] TauCeti.ConvolutionDual K D :=
    { toFun := fun a ↦ WithConv.toConv (toFunLin a)
      map_one' := WithConv.ext <| LinearMap.ext fun d ↦
        CoalgHomClass.counit_comp_apply g' d
      map_mul' := fun a b ↦ WithConv.ext <| LinearMap.ext fun d ↦ by
        change g' d (a * b) = LinearMap.mul' K K
          (_root_.TensorProduct.map (toFunLin a) (toFunLin b) (Coalgebra.comul d))
        rw [← Algebra.FiniteDual.toDualTensor_comul_apply K _ (g' d) a b,
          ← CoalgHomClass.map_comp_comul_apply]
        exact toDualTensor_map_eval g'.toLinearMap toFunLin (fun _ _ ↦ rfl) _ a b
      map_zero' := WithConv.ext <| LinearMap.ext fun d ↦ map_zero (g' d)
      map_add' := fun a b ↦ WithConv.ext <| LinearMap.ext fun d ↦ map_add (g' d) a b
      commutes' := fun r ↦ WithConv.ext <| LinearMap.ext fun d ↦ by
        change g' d (algebraMap K _ r) = (algebraMap K (TauCeti.ConvolutionDual K D) r).ofConv d
        rw [Algebra.algebraMap_eq_smul_one r, map_smul, smul_eq_mul,
          ← Algebra.FiniteDual.counit_apply, CoalgHomClass.counit_comp_apply]
        rw [Algebra.algebraMap_eq_smul_one r, WithConv.ofConv_smul, LinearMap.smul_apply,
          LinearMap.ofConv_one_eq_counit, smul_eq_mul] }
  have halg : algG =
      FreeAlgebra.lift K (fun φ ↦ WithConv.toConv (φ ∘ₗ (cofreeCounit K V ∘ₗ g.toLinearMap))) := by
    refine FreeAlgebra.hom_ext (funext fun φ ↦ WithConv.ext <| LinearMap.ext fun d ↦ ?_)
    change (algG (FreeAlgebra.ι K φ)).ofConv d =
      (FreeAlgebra.lift K (fun φ ↦ WithConv.toConv (φ ∘ₗ (cofreeCounit K V ∘ₗ g.toLinearMap)))
        (FreeAlgebra.ι K φ)).ofConv d
    rw [FreeAlgebra.lift_ι_apply]
    change g' d (FreeAlgebra.ι K φ) = φ (cofreeCounit K V (g d))
    rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply,
      dual_cofreeCounit_apply]
  refine CoalgHom.ext fun d ↦
    PaperLib.Subcoalgebra.subtypeCoalgHom_injective (cofreeSubcoalgebra K V) <|
      Algebra.FiniteDual.ext fun a ↦ ?_
  have hda := DFunLike.congr_fun (congrArg WithConv.ofConv (AlgHom.congr_fun halg a)) d
  rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, coe_cofreeLift_apply]
  exact hda.symm

/-- Uniqueness of `cofreeLift`. -/
theorem cofreeLift_unique {D : Type w} [AddCommGroup D] [Module K D] [Coalgebra K D]
    (f : D →ₗ[K] V) (g : D →ₗc[K] Cofree K V)
    (hg : cofreeCounit K V ∘ₗ g.toLinearMap = f) :
    g = cofreeLift f := by
  rw [← hg, cofreeLift_counit_comp]

variable (K V)

/-- Universal adjunction equivalence `(D →ₗ[K] V) ≃ (D →ₗc[K] Cofree K V)`. -/
noncomputable def cofreeLiftEquiv {D : Type w} [AddCommGroup D] [Module K D] [Coalgebra K D] :
    (D →ₗ[K] V) ≃ (D →ₗc[K] Cofree K V) where
  toFun := cofreeLift
  invFun g := cofreeCounit K V ∘ₗ g.toLinearMap
  left_inv := cofreeCounit_comp_cofreeLift
  right_inv := cofreeLift_counit_comp

@[simp, grind =] theorem cofreeLiftEquiv_apply {D : Type w}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (f : D →ₗ[K] V) :
    cofreeLiftEquiv K V f = cofreeLift f :=
  (rfl)

@[simp, grind =] theorem cofreeLiftEquiv_symm_apply {D : Type w}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (g : D →ₗc[K] Cofree K V) :
    (cofreeLiftEquiv K V).symm g = cofreeCounit K V ∘ₗ g.toLinearMap :=
  (rfl)

end Cofree

/-! ### 3. Products of coalgebras -/

section Product

variable (K : Type u) {ι : Type w} (C : ι → Type v)
  [Field K] [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, Coalgebra K (C i)]

private noncomputable def coordCounitDefect (i : ι) : Cofree K (∀ j, C j) →ₗ[K] K :=
  (Coalgebra.counit (R := K) (A := C i)) ∘ₗ
      (LinearMap.proj (R := K) i) ∘ₗ cofreeCounit K (∀ j, C j) -
    Coalgebra.counit (R := K) (A := Cofree K (∀ j, C j))

private noncomputable def coordComulDefect (i : ι) :
    Cofree K (∀ j, C j) →ₗ[K] C i ⊗[K] C i :=
  _root_.TensorProduct.map
      ((LinearMap.proj (R := K) i) ∘ₗ cofreeCounit K (∀ j, C j))
      ((LinearMap.proj (R := K) i) ∘ₗ cofreeCounit K (∀ j, C j)) ∘ₗ
    Coalgebra.comul (R := K) (A := Cofree K (∀ j, C j)) -
  (Coalgebra.comul (R := K) (A := C i)) ∘ₗ
    (LinearMap.proj (R := K) i) ∘ₗ cofreeCounit K (∀ j, C j)

/-- Submodule of `Cofree K (∀ j, C j)` where every coordinate projection preserves `counit` and
`comul`. -/
noncomputable def productLocus : Submodule K (Cofree K (∀ j, C j)) :=
  ⨅ i : ι, LinearMap.ker (coordCounitDefect K C i) ⊓ LinearMap.ker (coordComulDefect K C i)

private lemma mem_productLocus_iff {x : Cofree K (∀ j, C j)} :
    x ∈ productLocus K C ↔
      ∀ i : ι,
        Coalgebra.counit (R := K) (cofreeCounit K (∀ j, C j) x i) =
          Coalgebra.counit (R := K) x ∧
        _root_.TensorProduct.map
            ((LinearMap.proj (R := K) i) ∘ₗ cofreeCounit K (∀ j, C j))
            ((LinearMap.proj (R := K) i) ∘ₗ cofreeCounit K (∀ j, C j))
            (Coalgebra.comul (R := K) x) =
          Coalgebra.comul (R := K) (cofreeCounit K (∀ j, C j) x i) := by
  simp only [productLocus, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker,
    coordCounitDefect, coordComulDefect, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, sub_eq_zero]

omit [∀ i, Coalgebra K (C i)] in
private lemma tensorMap_cofreeCounit_subtype
    (S : TauCeti.Subcoalgebra K (Cofree K (∀ j, C j))) (i : ι) (x : S) :
    _root_.TensorProduct.map
        (LinearMap.proj (R := K) i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
          (PaperLib.Subcoalgebra.subtypeCoalgHom S).toLinearMap)
        (LinearMap.proj (R := K) i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
          (PaperLib.Subcoalgebra.subtypeCoalgHom S).toLinearMap)
        (Coalgebra.comul (R := K) x) =
      _root_.TensorProduct.map
        (LinearMap.proj (R := K) i ∘ₗ cofreeCounit K (∀ j, C j))
        (LinearMap.proj (R := K) i ∘ₗ cofreeCounit K (∀ j, C j))
        (Coalgebra.comul (R := K) (x : Cofree K (∀ j, C j))) := by
  have hcom := CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom S) x
  rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hcom
  have hmap :
      _root_.TensorProduct.map
          (LinearMap.proj (R := K) i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
            (PaperLib.Subcoalgebra.subtypeCoalgHom S).toLinearMap)
          (LinearMap.proj (R := K) i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
            (PaperLib.Subcoalgebra.subtypeCoalgHom S).toLinearMap) =
        _root_.TensorProduct.map
          (LinearMap.proj (R := K) i ∘ₗ cofreeCounit K (∀ j, C j))
          (LinearMap.proj (R := K) i ∘ₗ cofreeCounit K (∀ j, C j)) ∘ₗ
        _root_.TensorProduct.map
          (PaperLib.Subcoalgebra.subtypeCoalgHom S : S →ₗ[K] Cofree K (∀ j, C j))
          (PaperLib.Subcoalgebra.subtypeCoalgHom S : S →ₗ[K] Cofree K (∀ j, C j)) := by
    rw [← _root_.TensorProduct.map_comp]
    rfl
  rw [hmap, LinearMap.comp_apply, hcom]

/-- The product subcoalgebra inside `Cofree K (∀ j, C j)`: the largest subcoalgebra on which
every coordinate projection `LinearMap.proj i ∘ₗ cofreeCounit K (∀ j, C j)` preserves `counit` and
`comul`. -/
noncomputable def productSubcoalgebra : TauCeti.Subcoalgebra K (Cofree K (∀ j, C j)) :=
  sSup {S | S.toSubmodule ≤ productLocus K C}

/-- Definitional formula for `Coalgebra.productSubcoalgebra`. -/
theorem productSubcoalgebra_def :
    productSubcoalgebra K C = sSup {S | S.toSubmodule ≤ productLocus K C} :=
  (rfl)

/-- Characterization of `productSubcoalgebra K C` in terms of `CoalgHom` laws on coordinate
projections. -/
theorem productSubcoalgebra_eq_sSup :
    productSubcoalgebra K C =
      sSup {S : TauCeti.Subcoalgebra K (Cofree K (∀ j, C j)) |
        ∀ i : ι,
          (Coalgebra.counit ∘ₗ
              (LinearMap.proj i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
                (PaperLib.Subcoalgebra.subtypeCoalgHom S).toLinearMap) =
            Coalgebra.counit) ∧
          (_root_.TensorProduct.map
              (LinearMap.proj i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
                (PaperLib.Subcoalgebra.subtypeCoalgHom S).toLinearMap)
              (LinearMap.proj i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
                (PaperLib.Subcoalgebra.subtypeCoalgHom S).toLinearMap) ∘ₗ
            Coalgebra.comul =
            Coalgebra.comul ∘ₗ
              (LinearMap.proj i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
                (PaperLib.Subcoalgebra.subtypeCoalgHom S).toLinearMap))} := by
  rw [productSubcoalgebra_def]
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, le_iff_mem_imp_mem, mem_productLocus_iff, LinearMap.ext_iff,
    LinearMap.comp_apply, LinearMap.proj_apply]
  constructor
  · intro h i
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have hx := (h x.property i).1
      simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using hx
    · simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using
        (tensorMap_cofreeCounit_subtype K C S i x).trans (h x.property i).2
  · intro h x hx i
    refine ⟨?_, ?_⟩
    · simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using (h i).1 ⟨x, hx⟩
    · simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using
        (tensorMap_cofreeCounit_subtype K C S i ⟨x, hx⟩).symm.trans ((h i).2 ⟨x, hx⟩)

private theorem productSubcoalgebra_le_productLocus :
    (productSubcoalgebra K C).toSubmodule ≤ productLocus K C := by
  rw [productSubcoalgebra_def, TauCeti.Subcoalgebra.sSup_toSubmodule]
  exact iSup_le fun S ↦ S.property

/-- Categorical product coalgebra `Coalgebra.Product K C` of a family `C : ι → Type v`. -/
abbrev Product : Type (max u v w) :=
  productSubcoalgebra K C

variable {C}

/-- Canonical `i`-th coalgebra projection `productProj K i : Product K C →ₗc[K] C i`. -/
noncomputable def productProj (i : ι) : Product K C →ₗc[K] C i where
  toLinearMap :=
    LinearMap.proj i ∘ₗ cofreeCounit K (∀ j, C j) ∘ₗ
      (PaperLib.Subcoalgebra.subtypeCoalgHom (productSubcoalgebra K C)).toLinearMap
  counit_comp := LinearMap.ext fun x ↦ by
    have hx := ((mem_productLocus_iff K C).mp
        (productSubcoalgebra_le_productLocus K C x.property) i).1
    simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using hx
  map_comp_comul := LinearMap.ext fun x ↦ by
    have hx := ((mem_productLocus_iff K C).mp
        (productSubcoalgebra_le_productLocus K C x.property) i).2
    simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using
      (tensorMap_cofreeCounit_subtype K C (productSubcoalgebra K C) i x).trans hx

/-- Evaluating `productProj K i` at `x : Product K C` returns `cofreeCounit K (∀ j, C j) x i`. -/
@[simp, grind =] theorem productProj_apply (i : ι) (x : Product K C) :
    productProj K i x = cofreeCounit K (∀ j, C j) (x : Cofree K (∀ j, C j)) i := by
  change (LinearMap.proj (R := K) i (cofreeCounit K (∀ j, C j)
    (PaperLib.Subcoalgebra.subtypeCoalgHom (productSubcoalgebra K C) x))) = _
  rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
  rfl

variable {K}

/-- Universal lift `productLift f : D →ₗc[K] Product K C` of a family `f : ∀ i, D →ₗc[K] C i`. -/
noncomputable def productLift {D : Type x} [AddCommGroup D] [Module K D] [Coalgebra K D]
    (f : ∀ i, D →ₗc[K] C i) : D →ₗc[K] Product K C :=
  let F : D →ₗc[K] Cofree K (∀ j, C j) := cofreeLift (LinearMap.pi fun i ↦ (f i).toLinearMap)
  PaperLib.CoalgHom.codRestrict F (productSubcoalgebra K C) fun d ↦ by
    have hle : (⊤ : TauCeti.Subcoalgebra K D).map F ≤ productSubcoalgebra K C :=
      le_sSup fun y hy ↦ by
        obtain ⟨d', _, rfl⟩ := (TauCeti.Subcoalgebra.mem_map (f := F)).mp hy
        rw [mem_productLocus_iff]
        intro i
        have hproj : ∀ z : D, cofreeCounit K (∀ j, C j) (F z) i = f i z := fun z ↦ by
          simp [F]
        refine ⟨by rw [hproj, CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply], ?_⟩
        have hmap :
            _root_.TensorProduct.map
                ((LinearMap.proj (R := K) i) ∘ₗ cofreeCounit K (∀ j, C j))
                ((LinearMap.proj (R := K) i) ∘ₗ cofreeCounit K (∀ j, C j)) ∘ₗ
              _root_.TensorProduct.map F.toLinearMap F.toLinearMap =
            _root_.TensorProduct.map (f i).toLinearMap (f i).toLinearMap := by
          rw [← _root_.TensorProduct.map_comp]
          congr 1 <;> exact LinearMap.ext hproj
        have hcomF : Coalgebra.comul (R := K) (F d') =
            _root_.TensorProduct.map F.toLinearMap F.toLinearMap (Coalgebra.comul (R := K) d') :=
          (LinearMap.congr_fun F.map_comp_comul d').symm
        have hcomf : Coalgebra.comul (R := K) (f i d') =
            _root_.TensorProduct.map (f i).toLinearMap (f i).toLinearMap
              (Coalgebra.comul (R := K) d') :=
          (LinearMap.congr_fun (f i).map_comp_comul d').symm
        rw [hproj, hcomF, hcomf, ← LinearMap.comp_apply, hmap]
    exact hle (TauCeti.Subcoalgebra.mem_map_of_mem F (TauCeti.Subcoalgebra.mem_top d))

/-- Underlying element of `productLift f d` in `Cofree K (∀ j, C j)`. -/
@[simp, grind =] theorem coe_productLift_apply {D : Type x}
    [AddCommGroup D] [Module K D] [Coalgebra K D]
    (f : ∀ i, D →ₗc[K] C i) (d : D) :
    (productLift f d : Cofree K (∀ j, C j)) =
      cofreeLift (LinearMap.pi fun i ↦ (f i).toLinearMap) d := by
  rw [productLift, PaperLib.CoalgHom.coe_codRestrict_apply]

/-- Composing `productProj K i` with `productLift f` recovers `f i`. -/
@[simp] theorem productProj_comp_productLift {D : Type x}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (f : ∀ i, D →ₗc[K] C i) (i : ι) :
    (productProj K i).comp (productLift f) = f i := by
  ext d
  rw [CoalgHom.comp_apply, productProj_apply, coe_productLift_apply,
    cofreeCounit_cofreeLift_apply, LinearMap.pi_apply]
  rfl

/-- Pointwise evaluation of `productProj K i (productLift f d)`. -/
@[grind =] theorem productProj_productLift_apply {D : Type x}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (f : ∀ i, D →ₗc[K] C i) (i : ι) (d : D) :
    productProj K i (productLift f d) = f i d :=
  CoalgHom.congr_fun (productProj_comp_productLift f i) d

/-- Uniqueness of `productLift`. -/
theorem productLift_unique {D : Type x} [AddCommGroup D] [Module K D] [Coalgebra K D]
    (f : ∀ i, D →ₗc[K] C i) (g : D →ₗc[K] Product K C)
    (hg : ∀ i, (productProj K i).comp g = f i) :
    g = productLift f := by
  let h : D →ₗc[K] Cofree K (∀ j, C j) :=
    (PaperLib.Subcoalgebra.subtypeCoalgHom (productSubcoalgebra K C)).comp g
  have hcounit : cofreeCounit K (∀ j, C j) ∘ₗ h.toLinearMap =
      LinearMap.pi fun i ↦ (f i).toLinearMap := by
    ext d i
    exact CoalgHom.congr_fun (hg i) d
  have hlift : h = cofreeLift (LinearMap.pi fun i ↦ (f i).toLinearMap) :=
    cofreeLift_unique _ h hcounit
  refine CoalgHom.ext fun d ↦
    PaperLib.Subcoalgebra.subtypeCoalgHom_injective (productSubcoalgebra K C) ?_
  change h d = PaperLib.Subcoalgebra.subtypeCoalgHom (productSubcoalgebra K C) (productLift f d)
  rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, coe_productLift_apply]
  exact CoalgHom.congr_fun hlift d

variable (K C)

/-- Universal equivalence `(∀ i, D →ₗc[K] C i) ≃ (D →ₗc[K] Product K C)`. -/
noncomputable def productLiftEquiv {D : Type x} [AddCommGroup D] [Module K D] [Coalgebra K D] :
    (∀ i, D →ₗc[K] C i) ≃ (D →ₗc[K] Product K C) where
  toFun := productLift
  invFun g i := (productProj K i).comp g
  left_inv f := funext (productProj_comp_productLift f)
  right_inv g := (productLift_unique (fun i ↦ (productProj K i).comp g) g fun _ ↦ rfl).symm

@[simp, grind =] theorem productLiftEquiv_apply {D : Type x}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (f : ∀ i, D →ₗc[K] C i) :
    productLiftEquiv K C f = productLift f :=
  (rfl)

@[simp, grind =] theorem productLiftEquiv_symm_apply {D : Type x}
    [AddCommGroup D] [Module K D] [Coalgebra K D] (g : D →ₗc[K] Product K C) (i : ι) :
    (productLiftEquiv K C).symm g i = (productProj K i).comp g :=
  (rfl)

end Product

/-! ### 4. Coproducts of coalgebras -/

section Coproduct

variable {R : Type u} {ι : Type w} (C : ι → Type v) [DecidableEq ι]
  [CommSemiring R] [∀ i, AddCommMonoid (C i)] [∀ i, Module R (C i)] [∀ i, Coalgebra R (C i)]

/-- Scoped coalgebra structure on `DirectSum ι C` (`⨁ i, C i`), inherited from
`DFinsupp.instCoalgebra`. -/
scoped instance instCoalgebraDirectSum : Coalgebra R (⨁ i, C i) :=
  @DFinsupp.instCoalgebra R ι C _ _ _ _ _

variable {C}

/-- Canonical `i`-th coalgebra inclusion `coproductIncl i : C i →ₗc[R] DirectSum ι C`. -/
def coproductIncl (i : ι) : C i →ₗc[R] ⨁ j, C j where
  toLinearMap := DirectSum.lof R ι C i
  counit_comp := DFinsupp.counit_comp_lsingle R ι C i
  map_comp_comul := (DFinsupp.comul_comp_lsingle R ι C i).symm

/-- Evaluating `coproductIncl i x` yields `DirectSum.lof R ι C i x`. -/
@[simp, grind =] theorem coproductIncl_apply (i : ι) (x : C i) :
    coproductIncl (R := R) i x = DirectSum.lof R ι C i x :=
  (rfl)

/-- Universal descender `coproductDesc f : (⨁ i, C i) →ₗc[R] D` out of a direct-sum coalgebra.
-/
def coproductDesc {D : Type x} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : ∀ i, C i →ₗc[R] D) : (⨁ i, C i) →ₗc[R] D where
  toLinearMap := DirectSum.toModule R ι D fun i ↦ (f i).toLinearMap
  counit_comp := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
    exact (LinearMap.congr_fun (f i).counit_comp x).trans
      (LinearMap.congr_fun (DFinsupp.counit_comp_lsingle R ι C i) x).symm
  map_comp_comul := by
    apply DirectSum.linearMap_ext
    intro i
    have hlof : (DirectSum.toModule R ι D fun j ↦ (f j).toLinearMap) ∘ₗ DirectSum.lof R ι C i =
        (f i).toLinearMap :=
      LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
    have hcomp :
        _root_.TensorProduct.map
            (DirectSum.toModule R ι D fun j ↦ (f j).toLinearMap)
            (DirectSum.toModule R ι D fun j ↦ (f j).toLinearMap) ∘ₗ
          _root_.TensorProduct.map (DirectSum.lof R ι C i) (DirectSum.lof R ι C i) =
        _root_.TensorProduct.map (f i).toLinearMap (f i).toLinearMap := by
      rw [← _root_.TensorProduct.map_comp, hlof]
    have hcom : Coalgebra.comul (R := R) ∘ₗ DirectSum.lof R ι C i =
        _root_.TensorProduct.map (DirectSum.lof R ι C i) (DirectSum.lof R ι C i) ∘ₗ
          Coalgebra.comul (R := R) :=
      (coproductIncl (R := R) i).map_comp_comul.symm
    rw [LinearMap.comp_assoc, hcom, ← LinearMap.comp_assoc, hcomp,
      (f i).map_comp_comul, LinearMap.comp_assoc, hlof]

/-- Evaluating `coproductDesc f` on `DirectSum.lof R ι C i x` yields `f i x`. -/
@[simp] theorem coproductDesc_lof {D : Type x}
    [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : ∀ i, C i →ₗc[R] D) (i : ι) (x : C i) :
    coproductDesc f (DirectSum.lof R ι C i x) = f i x :=
  DirectSum.toModule_lof R i x

/-- Composing `coproductDesc f` with `coproductIncl i` recovers `f i`. -/
@[simp] theorem coproductDesc_comp_coproductIncl {D : Type x}
    [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : ∀ i, C i →ₗc[R] D) (i : ι) :
    (coproductDesc f).comp (coproductIncl i) = f i :=
  CoalgHom.ext fun x ↦ coproductDesc_lof f i x

/-- Pointwise evaluation of `coproductDesc f (coproductIncl i x)`. -/
@[grind =] theorem coproductDesc_coproductIncl_apply {D : Type x}
    [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : ∀ i, C i →ₗc[R] D) (i : ι) (x : C i) :
    coproductDesc f (coproductIncl (R := R) i x) = f i x :=
  coproductDesc_lof f i x

/-- Uniqueness of `coproductDesc`. -/
theorem coproductDesc_unique {D : Type x} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : ∀ i, C i →ₗc[R] D) (g : (⨁ i, C i) →ₗc[R] D)
    (hg : ∀ i, g.comp (coproductIncl i) = f i) :
    g = coproductDesc f := by
  apply CoalgHom.linearMapOfClass_injective
  apply DirectSum.linearMap_ext
  intro i
  change (g.comp (coproductIncl (R := R) i) : C i →ₗ[R] D) =
    ((coproductDesc f).comp (coproductIncl (R := R) i) : C i →ₗ[R] D)
  rw [hg i, coproductDesc_comp_coproductIncl]

/-- Universal equivalence `(∀ i, C i →ₗc[R] D) ≃ ((⨁ i, C i) →ₗc[R] D)`. -/
def coproductDescEquiv {D : Type x} [AddCommMonoid D] [Module R D] [Coalgebra R D] :
    (∀ i, C i →ₗc[R] D) ≃ ((⨁ i, C i) →ₗc[R] D) where
  toFun := coproductDesc
  invFun g i := g.comp (coproductIncl i)
  left_inv f := funext (coproductDesc_comp_coproductIncl f)
  right_inv g := (coproductDesc_unique (fun i ↦ g.comp (coproductIncl i)) g fun _ ↦ rfl).symm

@[simp, grind =] theorem coproductDescEquiv_apply {D : Type x}
    [AddCommMonoid D] [Module R D] [Coalgebra R D] (f : ∀ i, C i →ₗc[R] D) :
    coproductDescEquiv f = coproductDesc f :=
  (rfl)

@[simp, grind =] theorem coproductDescEquiv_symm_apply {D : Type x}
    [AddCommMonoid D] [Module R D] [Coalgebra R D] (g : (⨁ i, C i) →ₗc[R] D) (i : ι) :
    coproductDescEquiv.symm g i = g.comp (coproductIncl i) :=
  (rfl)

end Coproduct

/-! ### 5. Coequalizers of coalgebras -/

section Coequalizer

variable {R : Type u} {C : Type v} {D : Type w}
  [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- The coequalizer coideal `LinearMap.range (f.toLinearMap - g.toLinearMap)` of two coalgebra
homomorphisms `f, g : C →ₗc[R] D`. -/
def coequalizerCoideal (f g : C →ₗc[R] D) : Submodule R D :=
  LinearMap.range (f.toLinearMap - g.toLinearMap)

/-- Definitional unfolding of `Coalgebra.coequalizerCoideal`. -/
theorem coequalizerCoideal_def (f g : C →ₗc[R] D) :
    coequalizerCoideal f g = LinearMap.range (f.toLinearMap - g.toLinearMap) :=
  (rfl)

/-- Membership criterion for `Coalgebra.coequalizerCoideal`. -/
@[simp, grind =] theorem mem_coequalizerCoideal (f g : C →ₗc[R] D) {y : D} :
    y ∈ coequalizerCoideal f g ↔ ∃ c : C, f c - g c = y :=
  Iff.rfl

/-- `coequalizerCoideal f g` is a coideal of `D`. -/
instance instIsCoidealCoequalizerCoideal (f g : C →ₗc[R] D) :
    (coequalizerCoideal f g).IsCoideal where
  counit_eq_zero := by
    rintro _ ⟨c, rfl⟩
    simp
  map_mkQ_comul_eq_zero := by
    rintro _ ⟨c, rfl⟩
    have hq : (coequalizerCoideal f g).mkQ ∘ₗ f.toLinearMap =
        (coequalizerCoideal f g).mkQ ∘ₗ g.toLinearMap := LinearMap.ext fun y ↦
      sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩)
    rw [LinearMap.sub_apply, map_sub, map_sub]
    change (_root_.TensorProduct.map (coequalizerCoideal f g).mkQ (coequalizerCoideal f g).mkQ)
        ((Coalgebra.comul ∘ₗ f.toLinearMap) c) -
      (_root_.TensorProduct.map (coequalizerCoideal f g).mkQ (coequalizerCoideal f g).mkQ)
        ((Coalgebra.comul ∘ₗ g.toLinearMap) c) = 0
    rw [← f.map_comp_comul, ← g.map_comp_comul, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp,
      ← _root_.TensorProduct.map_comp, hq, sub_self]

/-- Canonical coequalizer quotient projection `coequalizerProj f g : D →ₗc[R]
D ⧸ coequalizerCoideal f g`. -/
def coequalizerProj (f g : C →ₗc[R] D) : D →ₗc[R] D ⧸ coequalizerCoideal f g :=
  Coalgebra.Quotient.mkQCoalgHom (coequalizerCoideal f g)

/-- Evaluating `coequalizerProj f g y` yields `Submodule.Quotient.mk y`. -/
@[simp, grind =] theorem coequalizerProj_apply (f g : C →ₗc[R] D) (y : D) :
    coequalizerProj f g y = Submodule.Quotient.mk y :=
  (rfl)

/-- Coequalizer identity `(coequalizerProj f g).comp f = (coequalizerProj f g).comp g`. -/
theorem coequalizer_condition (f g : C →ₗc[R] D) :
    (coequalizerProj f g).comp f = (coequalizerProj f g).comp g :=
  CoalgHom.ext fun c ↦ sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr ⟨c, rfl⟩)

/-- Universal descender `coequalizerDesc f g h hh : (D ⧸ coequalizerCoideal f g) →ₗc[R] E`
for a coalgebra morphism `h : D →ₗc[R] E` satisfying `h.comp f = h.comp g`. -/
def coequalizerDesc {E : Type x} [AddCommGroup E] [Module R E] [Coalgebra R E]
    (f g : C →ₗc[R] D) (h : D →ₗc[R] E) (hh : h.comp f = h.comp g) :
    (D ⧸ coequalizerCoideal f g) →ₗc[R] E :=
  PaperLib.Coalgebra.Quotient.liftCoalgHom (coequalizerCoideal f g) h <| by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply]
    change h (f c - g c) = 0
    rw [map_sub, sub_eq_zero]
    exact CoalgHom.congr_fun hh c

/-- Evaluating `coequalizerDesc f g h hh` on `Submodule.Quotient.mk y` yields `h y`. -/
@[simp, grind =] theorem coequalizerDesc_mk {E : Type x}
    [AddCommGroup E] [Module R E] [Coalgebra R E]
    (f g : C →ₗc[R] D) (h : D →ₗc[R] E) (hh : h.comp f = h.comp g) (y : D) :
    coequalizerDesc f g h hh (Submodule.Quotient.mk y) = h y :=
  PaperLib.Coalgebra.Quotient.liftCoalgHom_mk (coequalizerCoideal f g) h _ y

/-- Composing `coequalizerDesc f g h hh` with `coequalizerProj f g` recovers `h`. -/
@[simp] theorem coequalizerDesc_comp_coequalizerProj {E : Type x}
    [AddCommGroup E] [Module R E] [Coalgebra R E]
    (f g : C →ₗc[R] D) (h : D →ₗc[R] E) (hh : h.comp f = h.comp g) :
    (coequalizerDesc f g h hh).comp (coequalizerProj f g) = h :=
  PaperLib.Coalgebra.Quotient.liftCoalgHom_comp_mkQCoalgHom (coequalizerCoideal f g) h _

/-- Uniqueness of `coequalizerDesc`. -/
theorem coequalizerDesc_unique {E : Type x} [AddCommGroup E] [Module R E] [Coalgebra R E]
    (f g : C →ₗc[R] D) (h : D →ₗc[R] E) (hh : h.comp f = h.comp g)
    (k : (D ⧸ coequalizerCoideal f g) →ₗc[R] E) (hk : k.comp (coequalizerProj f g) = h) :
    k = coequalizerDesc f g h hh :=
  PaperLib.Coalgebra.Quotient.liftCoalgHom_unique (coequalizerCoideal f g) h _ k hk

/-- Universal equivalence `{ h : D →ₗc[R] E // h.comp f = h.comp g } ≃
((D ⧸ coequalizerCoideal f g) →ₗc[R] E)`. -/
def coequalizerDescEquiv {E : Type x} [AddCommGroup E] [Module R E] [Coalgebra R E]
    (f g : C →ₗc[R] D) :
    { h : D →ₗc[R] E // h.comp f = h.comp g } ≃ ((D ⧸ coequalizerCoideal f g) →ₗc[R] E) where
  toFun h := coequalizerDesc f g h.val h.property
  invFun k := ⟨k.comp (coequalizerProj f g), by
    rw [CoalgHom.comp_assoc, coequalizer_condition, ← CoalgHom.comp_assoc]⟩
  left_inv h := Subtype.ext (coequalizerDesc_comp_coequalizerProj f g h.val h.property)
  right_inv k := (coequalizerDesc_unique f g (k.comp (coequalizerProj f g)) _ k rfl).symm

@[simp, grind =] theorem coequalizerDescEquiv_apply {E : Type x}
    [AddCommGroup E] [Module R E] [Coalgebra R E]
    (f g : C →ₗc[R] D) (h : { h : D →ₗc[R] E // h.comp f = h.comp g }) :
    coequalizerDescEquiv f g h = coequalizerDesc f g h.val h.property :=
  (rfl)

@[simp, grind =] theorem coequalizerDescEquiv_symm_apply {E : Type x}
    [AddCommGroup E] [Module R E] [Coalgebra R E]
    (f g : C →ₗc[R] D) (k : (D ⧸ coequalizerCoideal f g) →ₗc[R] E) :
    ((coequalizerDescEquiv f g).symm k : D →ₗc[R] E) = k.comp (coequalizerProj f g) :=
  (rfl)

end Coequalizer

end Coalgebra

/-! ### 6. Categorical limits and colimits in `CoalgCat` -/

namespace CoalgCat

open CategoryTheory CategoryTheory.Limits Coalgebra

universe v u w

section Limits

variable (K : Type u) [Field K]

private noncomputable def equalizerFork {X Y : CoalgCat.{v, u} K} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (CoalgCat.ofHom (equalizerIncl f.toCoalgHom g.toCoalgHom)) <|
    CoalgCat.hom_ext _ _ (equalizer_condition f.toCoalgHom g.toCoalgHom)

private noncomputable def isLimitEqualizerFork {X Y : CoalgCat.{v, u} K} (f g : X ⟶ Y) :
    IsLimit (equalizerFork K f g) :=
  Fork.IsLimit.mk _
    (fun s ↦ CoalgCat.ofHom (equalizerLift f.toCoalgHom g.toCoalgHom s.ι.toCoalgHom
      (by simpa using congrArg Hom.toCoalgHom s.condition)))
    (fun s ↦ CoalgCat.hom_ext _ _ (equalizerIncl_comp_equalizerLift _ _ _
      (by simpa using congrArg Hom.toCoalgHom s.condition)))
    (fun s m hm ↦ CoalgCat.hom_ext _ _
      (equalizerLift_unique _ _ _ (by simpa using congrArg Hom.toCoalgHom s.condition)
        m.toCoalgHom (congrArg Hom.toCoalgHom hm)))

/-- `CoalgCat.{v, u} K` has all equalizers. -/
noncomputable scoped instance instHasEqualizers : HasEqualizers (CoalgCat.{v, u} K) :=
  @hasEqualizers_of_hasLimit_parallelPair (CoalgCat.{v, u} K) _ fun {_ _} f g ↦
    HasLimit.mk
      { cone := equalizerFork K f g
        isLimit := isLimitEqualizerFork K f g }

private lemma subsingleton_of_not_small (hK : ¬ Small.{v} K)
    (D : Type v) [AddCommGroup D] [Module K D] : Subsingleton D := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  exact hK (small_of_injective (smul_left_injective K (sub_ne_zero.mpr hxy)))

private lemma small_freeAlgebra_of_small {X : Type*} [Small.{v} K] [Small.{v} X] :
    Small.{v} (FreeAlgebra K X) := by
  have hfm : Small.{v} (FreeMonoid X) :=
    small_map ⟨FreeMonoid.toList, FreeMonoid.ofList, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfs : Small.{v} (FreeMonoid X →₀ K) :=
    small_of_injective (f := (DFunLike.coe : (FreeMonoid X →₀ K) → FreeMonoid X → K))
      DFunLike.coe_injective
  have hma : Small.{v} (MonoidAlgebra K (FreeMonoid X)) :=
    small_map ⟨MonoidAlgebra.coeff, MonoidAlgebra.ofCoeff, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  exact small_map (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := X)).toEquiv

private lemma small_product_of_small [Small.{v} K] {J : Type w} [Small.{v} J]
    (F : J → CoalgCat.{v, u} K) : Small.{v} (Product K fun j ↦ F j) := by
  have hV : Small.{v} (∀ j, F j) := inferInstance
  have hDualV : Small.{v} (Module.Dual K (∀ j, F j)) :=
    small_of_injective (f := (DFunLike.coe : Module.Dual K (∀ j, F j) → (∀ j, F j) → K))
      DFunLike.coe_injective
  have hFree : Small.{v} (FreeAlgebra K (Module.Dual K (∀ j, F j))) :=
    small_freeAlgebra_of_small K
  have hFinDual : Small.{v} (Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K (∀ j, F j)))) :=
    small_of_injective (f := (DFunLike.coe : Algebra.FiniteDual K _ → _ → K))
      DFunLike.coe_injective
  have hCofree : Small.{v} (Cofree K (∀ j, F j)) :=
    small_subtype (Algebra.FiniteDual K (FreeAlgebra K (Module.Dual K (∀ j, F j)))) _
  exact small_subtype (Cofree K (∀ j, F j)) _

private noncomputable def linearEquivCoalgEquiv {A : Type*} {B : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [Coalgebra K B]
    (e : A ≃ₗ[K] B) :
    let _ := e.coalgebra K
    A ≃ₗc[K] B :=
  let _ := e.coalgebra K
  { toLinearEquiv := e
    counit_comp := rfl
    map_comp_comul := by
      ext x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Coalgebra.comul,
        _root_.TensorProduct.map_map]
      have hid : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun y ↦ e.apply_symm_apply y
      rw [hid, _root_.TensorProduct.map_id, LinearMap.id_apply] }

private noncomputable def productFanOfSmall [Small.{v} K] {J : Type w} [Small.{v} J]
    (F : J → CoalgCat.{v, u} K) : Fan F :=
  let _ : Small.{v} (Product K fun j ↦ F j) := small_product_of_small K F
  let P := Shrink.{v} (Product K fun j ↦ F j)
  let e := Shrink.linearEquiv.{v} K (Product K fun j ↦ F j)
  let _ : Coalgebra K P := e.coalgebra K
  let eC : P ≃ₗc[K] Product K fun j ↦ F j := linearEquivCoalgEquiv K e
  Fan.mk (CoalgCat.of K P) fun j ↦
    CoalgCat.ofHom ((productProj K (C := fun i ↦ F i) j).comp eC.toCoalgHom)

private noncomputable def isLimitProductFanOfSmall [Small.{v} K] {J : Type w} [Small.{v} J]
    (F : J → CoalgCat.{v, u} K) : IsLimit (productFanOfSmall K F) :=
  let _ : Small.{v} (Product K fun j ↦ F j) := small_product_of_small K F
  let P := Shrink.{v} (Product K fun j ↦ F j)
  let e := Shrink.linearEquiv.{v} K (Product K fun j ↦ F j)
  let _ : Coalgebra K P := e.coalgebra K
  let eC : P ≃ₗc[K] Product K fun j ↦ F j := linearEquivCoalgEquiv K e
  Fan.IsLimit.mk _
    (fun s ↦ CoalgCat.ofHom (eC.symm.toCoalgHom.comp (productLift fun j ↦ (s.proj j).toCoalgHom)))
    (fun s j ↦ CoalgCat.hom_ext _ _ <| CoalgHom.ext fun x ↦ by
      change productProj K (C := fun i ↦ F i) j
        (eC (eC.symm (productLift (fun i ↦ (s.proj i).toCoalgHom) x))) = s.proj j x
      rw [eC.apply_symm_apply, productProj_productLift_apply])
    (fun s m hm ↦ CoalgCat.hom_ext _ _ <| CoalgHom.ext fun x ↦ by
      have huniq : eC.toCoalgHom.comp m.toCoalgHom = productLift fun j ↦ (s.proj j).toCoalgHom :=
        productLift_unique _ _ fun j ↦ CoalgHom.ext fun y ↦
          CoalgHom.congr_fun (congrArg Hom.toCoalgHom (hm j)) y
      let y : P := m.toCoalgHom x
      have hy : eC.toCoalgHom y = productLift (fun j ↦ (s.proj j).toCoalgHom) x :=
        CoalgHom.congr_fun huniq x
      have hx := congrArg eC.symm.toCoalgHom hy
      exact (eC.symm_apply_apply y).symm.trans hx)

@[instance_reducible] private noncomputable def zeroCoalgebraOfNotSmall :
    Coalgebra K (PUnit : Type v) where
  comul := 0
  counit := 0
  coassoc := by ext x; exact Subsingleton.elim _ _
  rTensor_counit_comp_comul := by ext x; exact Subsingleton.elim _ _
  lTensor_counit_comp_comul := by ext x; exact Subsingleton.elim _ _

private noncomputable abbrev productFanOfNotSmall {J : Type w}
    (F : J → CoalgCat.{v, u} K) : Fan F :=
  let _ : Coalgebra K (PUnit : Type v) := zeroCoalgebraOfNotSmall K
  Fan.mk (CoalgCat.of K PUnit) fun _ ↦
    CoalgCat.ofHom
      { toLinearMap := 0
        counit_comp := by ext x; rw [Subsingleton.elim x 0]; simp; rfl
        map_comp_comul := by ext x; simp }

private noncomputable def isLimitProductFanOfNotSmall (hK : ¬ Small.{v} K) {J : Type w}
    (F : J → CoalgCat.{v, u} K) : IsLimit (productFanOfNotSmall K F) :=
  let _ : Coalgebra K (PUnit : Type v) := zeroCoalgebraOfNotSmall K
  Fan.IsLimit.mk _
    (fun s ↦
      let _ : Subsingleton s.pt := subsingleton_of_not_small K hK s.pt
      CoalgCat.ofHom
        { toLinearMap := 0
          counit_comp := by ext x; rw [Subsingleton.elim x 0]; simp
          map_comp_comul := by ext x; simp })
    (fun s j ↦
      let _ : Subsingleton (F j) := subsingleton_of_not_small K hK (F j)
      CoalgCat.hom_ext _ _ <| CoalgHom.ext fun _ ↦ Subsingleton.elim _ _)
    (fun s m _ ↦ CoalgCat.hom_ext _ _ <| CoalgHom.ext fun x ↦
      Subsingleton.elim (α := PUnit.{v + 1}) (m.toCoalgHom x) _)

/-- `CoalgCat.{v, u} K` has all `Type w`-indexed products whenever `UnivLE.{w, v}` (in particular
all `Type v`-indexed and `Type 0`-indexed products). -/
noncomputable scoped instance instHasProducts [UnivLE.{w, v}] :
    HasProducts.{w} (CoalgCat.{v, u} K) := by
  by_cases hK : Small.{v} K
  · exact hasProducts_of_limit_fans (productFanOfSmall K) (isLimitProductFanOfSmall K)
  · exact hasProducts_of_limit_fans (productFanOfNotSmall K) (isLimitProductFanOfNotSmall K hK)

/-- `CoalgCat.{v, u} K` has all small limits. -/
noncomputable scoped instance instHasLimits : HasLimits (CoalgCat.{v, u} K) :=
  has_limits_of_hasEqualizers_and_products

end Limits

section Colimits

variable (K : Type u) [Field K]

private def coequalizerCofork {X Y : CoalgCat.{v, u} K} (f g : X ⟶ Y) : Cofork f g :=
  Cofork.ofπ (CoalgCat.ofHom (coequalizerProj f.toCoalgHom g.toCoalgHom)) <|
    CoalgCat.hom_ext _ _ (coequalizer_condition f.toCoalgHom g.toCoalgHom)

private def isColimitCoequalizerCofork {X Y : CoalgCat.{v, u} K} (f g : X ⟶ Y) :
    IsColimit (coequalizerCofork K f g) :=
  Cofork.IsColimit.mk _
    (fun s ↦ CoalgCat.ofHom (coequalizerDesc f.toCoalgHom g.toCoalgHom s.π.toCoalgHom
      (by simpa using congrArg Hom.toCoalgHom s.condition)))
    (fun s ↦ CoalgCat.hom_ext _ _ (coequalizerDesc_comp_coequalizerProj _ _ _
      (by simpa using congrArg Hom.toCoalgHom s.condition)))
    (fun s m hm ↦ CoalgCat.hom_ext _ _
      (coequalizerDesc_unique _ _ _ (by simpa using congrArg Hom.toCoalgHom s.condition)
        m.toCoalgHom (congrArg Hom.toCoalgHom hm)))

/-- `CoalgCat.{v, u} K` has all coequalizers. -/
scoped instance instHasCoequalizers : HasCoequalizers (CoalgCat.{v, u} K) :=
  @hasCoequalizers_of_hasColimit_parallelPair (CoalgCat.{v, u} K) _ fun {_ _} f g ↦
    HasColimit.mk
      { cocone := coequalizerCofork K f g
        isColimit := isColimitCoequalizerCofork K f g }

private noncomputable def coproductCofan {J : Type v} (F : J → CoalgCat.{v, u} K) : Cofan F := by
  classical
  exact Cofan.mk (CoalgCat.of K (⨁ j, F j)) fun j ↦
    CoalgCat.ofHom (coproductIncl (C := fun i ↦ F i) j)

private noncomputable def isColimitCoproductCofan {J : Type v} (F : J → CoalgCat.{v, u} K) :
    IsColimit (coproductCofan K F) := by
  classical
  exact Cofan.IsColimit.mk (coproductCofan K F)
    (fun s ↦ CoalgCat.ofHom (coproductDesc (C := fun i ↦ F i) fun j ↦ (s.inj j).toCoalgHom))
    (fun s j ↦ CoalgCat.hom_ext _ _ (coproductDesc_comp_coproductIncl _ j))
    (fun s m hm ↦ CoalgCat.hom_ext _ _
      (coproductDesc_unique _ m.toCoalgHom fun j ↦ congrArg Hom.toCoalgHom (hm j)))

/-- `CoalgCat.{v, u} K` has all `Type w`-indexed coproducts whenever `UnivLE.{w, v}` (in particular
all `Type v`-indexed and `Type 0`-indexed coproducts). -/
noncomputable scoped instance instHasCoproducts [UnivLE.{w, v}] :
    HasCoproducts.{w} (CoalgCat.{v, u} K) := by
  have hbase : HasCoproducts.{v} (CoalgCat.{v, u} K) :=
    hasCoproducts_of_colimit_cofans (coproductCofan K) (isColimitCoproductCofan K)
  refine ⟨fun J ↦ ⟨fun F ↦ ?_⟩⟩
  have h1 : HasCoproduct (fun j : Shrink.{v} J ↦ F.obj ⟨(equivShrink.{v} J).symm j⟩) :=
    (hbase.hasColimitsOfShape_discrete (Shrink.{v} J)).has_colimit _
  have h2 : HasCoproduct (fun j : J ↦ F.obj ⟨j⟩) :=
    @hasCoproduct_of_equiv_of_iso _ _ _ _ _ _ h1 (equivShrink.{v} J) fun j ↦
      eqToIso (by simp)
  exact @hasColimit_of_iso _ _ _ _ _ _ h2 Discrete.natIsoFunctor

/-- `CoalgCat.{v, u} K` has all small colimits. -/
noncomputable scoped instance instHasColimits : HasColimits (CoalgCat.{v, u} K) :=
  has_colimits_of_hasCoequalizers_and_coproducts

end Colimits

end CoalgCat

/-! ### 7. Non-vacuity and separation witnesses over `ℚ` -/

namespace Coalgebra

section Witnesses

/-- Positive `[Nontrivial]` witness: `Cofree ℚ ℚ` is nontrivial and `cofreeCounit ℚ ℚ` is
surjective. -/
theorem nontrivial_cofree_rat :
    Nontrivial (Cofree ℚ ℚ) ∧ Function.Surjective (cofreeCounit ℚ ℚ) := by
  let g := cofreeLift (K := ℚ) (V := ℚ) (D := ℚ) LinearMap.id
  have hsurj : Function.Surjective (cofreeCounit ℚ ℚ) := fun q ↦
    ⟨g q, by simp [g]⟩
  exact ⟨hsurj.nontrivial, hsurj⟩

/-- Infinite-dimensionality witness: `Cofree ℚ ℚ` contains infinitely many distinct group-like
elements (via `cofreeLift` applied to `ℕ →₀ ℚ`), hence is not finite-dimensional over `ℚ`. -/
theorem not_finiteDimensional_cofree_rat :
    ¬ FiniteDimensional ℚ (Cofree ℚ ℚ) := by
  intro hfin
  let f : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ fun n : ℕ ↦ (n : ℚ)
  let φ := cofreeLift (K := ℚ) (V := ℚ) (D := ℕ →₀ ℚ) f
  let g : ℕ → GroupLike ℚ (Cofree ℚ ℚ) := fun n ↦
    ⟨φ (Finsupp.single n 1),
      { counit_eq_one := by simp [φ]
        comul_eq_tmul_self := by
          rw [← CoalgHomClass.map_comp_comul_apply]
          simp }⟩
  have hginj : Function.Injective g := fun m n hmn ↦ by
    have hc := congrArg (cofreeCounit ℚ ℚ) (congrArg GroupLike.val hmn)
    simpa [g, φ, f] using hc
  have hev : Function.Injective (evalGroupLikeCoalgHom ℚ (Cofree ℚ ℚ)) :=
    evalGroupLikeCoalgHom_injective_of_field ℚ (Cofree ℚ ℚ)
  have hlin : Function.Injective ((evalGroupLikeCoalgHom ℚ (Cofree ℚ ℚ)).toLinearMap ∘ₗ
      Finsupp.lmapDomain ℚ ℚ g) :=
    hev.comp (Finsupp.mapDomain_injective hginj)
  have hfinN : FiniteDimensional ℚ (ℕ →₀ ℚ) :=
    FiniteDimensional.of_injective _ hlin
  have hfinType : Fintype ℕ :=
    FiniteDimensional.fintypeBasisIndex (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-- `ℚ` is terminal in `CoalgCat ℚ`: the categorical product `Product ℚ (fun _ : Fin 2 ↦ ℚ)`
is canonically isomorphic to `ℚ` (dimension `1`), whereas the coproduct
`⨁ _ : Fin 2, ℚ` has dimension `2`. -/
noncomputable def productFinTwoRatEquiv :
    Product ℚ (fun _ : Fin 2 ↦ ℚ) ≃ₗc[ℚ] ℚ :=
  let toFun : Product ℚ (fun _ : Fin 2 ↦ ℚ) →ₗc[ℚ] ℚ :=
    { toLinearMap := Coalgebra.counit
      counit_comp := rfl
      map_comp_comul := by
        ext x
        have h := Coalgebra.rTensor_counit_comul (R := ℚ) x
        have hl : _root_.TensorProduct.map
              (Coalgebra.counit (R := ℚ) (A := Product ℚ (fun _ : Fin 2 ↦ ℚ)))
              (Coalgebra.counit (R := ℚ) (A := Product ℚ (fun _ : Fin 2 ↦ ℚ))) =
            (Coalgebra.counit (R := ℚ)).lTensor ℚ ∘ₗ (Coalgebra.counit (R := ℚ)).rTensor _ := by
          ext a b
          simp
        have h' : _root_.TensorProduct.map
              (Coalgebra.counit (R := ℚ) (A := Product ℚ (fun _ : Fin 2 ↦ ℚ)))
              (Coalgebra.counit (R := ℚ) (A := Product ℚ (fun _ : Fin 2 ↦ ℚ)))
              (Coalgebra.comul x) =
            (1 : ℚ) ⊗ₜ[ℚ] (Coalgebra.counit (R := ℚ) x) := by
          rw [hl, LinearMap.comp_apply, h, LinearMap.lTensor_tmul]
        simpa [Coalgebra.comul] using h' }
  let invFun : ℚ →ₗc[ℚ] Product ℚ (fun _ : Fin 2 ↦ ℚ) :=
    productLift fun _ ↦ CoalgHom.id ℚ ℚ
  CoalgEquiv.ofCoalgHom toFun invFun
    (CoalgHom.ext fun q ↦ by
      change Coalgebra.counit (R := ℚ) (invFun q) = q
      rw [CoalgHomClass.counit_comp_apply]
      rfl)
    (CoalgHom.ext fun x ↦ by
      have huniq := productLift_unique (fun j ↦ productProj ℚ (C := fun _ : Fin 2 ↦ ℚ) j)
        (invFun.comp toFun) (fun j ↦ CoalgHom.ext fun y ↦ by
          have hc : Coalgebra.counit (R := ℚ) y = productProj ℚ (C := fun _ : Fin 2 ↦ ℚ) j y := by
            have := CoalgHomClass.counit_comp_apply (productProj ℚ (C := fun _ : Fin 2 ↦ ℚ) j) y
            simpa using this.symm
          change productProj ℚ (C := fun _ : Fin 2 ↦ ℚ) j
            (productLift (fun _ : Fin 2 ↦ CoalgHom.id ℚ ℚ) (toFun y)) =
            productProj ℚ (C := fun _ : Fin 2 ↦ ℚ) j y
          rw [productProj_productLift_apply]
          exact hc)
      have hid := productLift_unique (fun j ↦ productProj ℚ (C := fun _ : Fin 2 ↦ ℚ) j)
        (CoalgHom.id ℚ _) (fun _ ↦ rfl)
      exact CoalgHom.congr_fun (huniq.trans hid.symm) x)

/-- Nontriviality and 4-element group-like separation for the binary product
`Product ℚ (fun _ : Fin 2 ↦ (Fin 2 →₀ ℚ))` of two copies of the set-like coalgebra `Fin 2 →₀ ℚ`.
-/
theorem nontrivial_product_fin_two_setLike_rat :
    Nontrivial (Product ℚ (fun _ : Fin 2 ↦ (Fin 2 →₀ ℚ))) ∧
      ∃ g : Fin 2 × Fin 2 → Product ℚ (fun _ : Fin 2 ↦ (Fin 2 →₀ ℚ)),
        Function.Injective g ∧ ∀ p, IsGroupLikeElem ℚ (g p) := by
  let liftPair : Fin 2 × Fin 2 → (ℚ →ₗc[ℚ] Product ℚ (fun _ : Fin 2 ↦ (Fin 2 →₀ ℚ))) :=
    fun p ↦ productLift fun i ↦ (Finsupp.singleGroupLike ℚ (if i = 0 then p.1 else p.2)).toCoalgHom
  let g : Fin 2 × Fin 2 → Product ℚ (fun _ : Fin 2 ↦ (Fin 2 →₀ ℚ)) := fun p ↦ liftPair p 1
  have hginj : Function.Injective g := fun p q hpq ↦ by
    have h0 := congrArg (productProj ℚ (C := fun _ : Fin 2 ↦ (Fin 2 →₀ ℚ)) 0) hpq
    have h1 := congrArg (productProj ℚ (C := fun _ : Fin 2 ↦ (Fin 2 →₀ ℚ)) 1) hpq
    simp only [g, liftPair, productProj_productLift_apply, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false] at h0 h1
    have hp0 : p.1 = q.1 := by
      have h := DFunLike.congr_fun h0 p.1
      by_contra hne
      simp [Ne.symm hne] at h
    have hp1 : p.2 = q.2 := by
      have h := DFunLike.congr_fun h1 p.2
      by_contra hne
      simp [Ne.symm hne] at h
    exact Prod.ext hp0 hp1
  have hgl : ∀ p, IsGroupLikeElem ℚ (g p) := fun p ↦
    { counit_eq_one := by
        rw [CoalgHomClass.counit_comp_apply]
        rfl
      comul_eq_tmul_self := by
        rw [← CoalgHomClass.map_comp_comul_apply]
        simp [g] }
  refine ⟨⟨⟨g (0, 0), g (0, 1), fun h ↦ by have := hginj h; simp at this⟩⟩, g, hginj, hgl⟩

/-- Equalizer witness over `ℚ`: for `f, g : (Fin 3 →₀ ℚ) →ₗc[ℚ] (Fin 2 →₀ ℚ)` swapping the
images of basis elements `1` and `2`, the equalizer subcoalgebra `equalizerSubcoalgebra f g` is
nontrivial (containing `Finsupp.single 0 1`) and strictly smaller than
`LinearMap.eqLocus f.toLinearMap g.toLinearMap` (which contains `Finsupp.single 1 1 +
Finsupp.single 2 1`, whereas `equalizerSubcoalgebra f g` does not). -/
theorem equalizerSubcoalgebra_lt_eqLocus_witness_rat :
    ∃ (f g : (Fin 3 →₀ ℚ) →ₗc[ℚ] (Fin 2 →₀ ℚ)),
      Nontrivial (equalizerSubcoalgebra f g) ∧
        (equalizerSubcoalgebra f g).toSubmodule <
          LinearMap.eqLocus f.toLinearMap g.toLinearMap := by
  let f : (Fin 3 →₀ ℚ) →ₗc[ℚ] (Fin 2 →₀ ℚ) :=
    Finsupp.liftGroupLikeCoalgHom fun i : Fin 3 ↦
      Finsupp.singleGroupLike ℚ (if i = 2 then (1 : Fin 2) else 0)
  let g : (Fin 3 →₀ ℚ) →ₗc[ℚ] (Fin 2 →₀ ℚ) :=
    Finsupp.liftGroupLikeCoalgHom fun i : Fin 3 ↦
      Finsupp.singleGroupLike ℚ (if i = 1 then (1 : Fin 2) else 0)
  have he0_mem : Finsupp.single (0 : Fin 3) (1 : ℚ) ∈ equalizerSubcoalgebra f g := by
    let h : ℚ →ₗc[ℚ] (Fin 3 →₀ ℚ) := (Finsupp.singleGroupLike ℚ (0 : Fin 3)).toCoalgHom
    have hh : f.comp h = g.comp h := CoalgHom.ext_of_ring (by simp [f, g, h])
    have hmem := (equalizerLift f g h hh 1).property
    simpa [h] using hmem
  have hnontriv : Nontrivial (equalizerSubcoalgebra f g) :=
    ⟨⟨⟨_, he0_mem⟩, 0, fun h ↦ by
      have h0 := DFunLike.congr_fun (congrArg Subtype.val h) (0 : Fin 3)
      simp at h0⟩⟩
  let v : Fin 3 →₀ ℚ := Finsupp.single 1 1 + Finsupp.single 2 1
  have hv_eq : v ∈ LinearMap.eqLocus f.toLinearMap g.toLinearMap := by
    rw [LinearMap.mem_eqLocus]
    simp [v, f, g, add_comm]
  have hv_not : v ∉ equalizerSubcoalgebra f g := by
    intro hv
    obtain ⟨t, ht⟩ := (equalizerSubcoalgebra f g).comul_mem hv
    let π : (Fin 3 →₀ ℚ) ⊗[ℚ] (Fin 3 →₀ ℚ) →ₗ[ℚ] (Fin 2 →₀ ℚ) ⊗[ℚ] (Fin 3 →₀ ℚ) :=
      _root_.TensorProduct.map (f.toLinearMap - g.toLinearMap) LinearMap.id
    have hπt : π (_root_.TensorProduct.map (equalizerSubcoalgebra f g).carrier.subtype
        (equalizerSubcoalgebra f g).carrier.subtype t) = 0 := by
      have hsub : (f.toLinearMap - g.toLinearMap) ∘ₗ
          (equalizerSubcoalgebra f g).carrier.subtype = 0 :=
        LinearMap.ext fun x ↦ sub_eq_zero.mpr (equalizerSubcoalgebra_le_eqLocus f g x.property)
      change π (_root_.TensorProduct.map (equalizerSubcoalgebra f g).carrier.subtype
        (equalizerSubcoalgebra f g).carrier.subtype t) = 0
      dsimp only [π]
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, hsub,
        _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
    rw [ht] at hπt
    have hcom : Coalgebra.comul (R := ℚ) v =
        Finsupp.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single (1 : Fin 3) (1 : ℚ) +
        Finsupp.single (2 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single (2 : Fin 3) (1 : ℚ) := by
      simp [v]
    rw [hcom] at hπt
    let ev : (Fin 2 →₀ ℚ) ⊗[ℚ] (Fin 3 →₀ ℚ) →ₗ[ℚ] ℚ :=
      LinearMap.mul' ℚ ℚ ∘ₗ _root_.TensorProduct.map
        (FunLike.evalLinearMap ℚ (Fin 2 →₀ ℚ) (0 : Fin 2))
        (FunLike.evalLinearMap ℚ (Fin 3 →₀ ℚ) (1 : Fin 3))
    have heval := congrArg ev hπt
    simp [ev, π, f, g] at heval
  exact ⟨f, g, hnontriv, lt_of_le_not_ge (equalizerSubcoalgebra_le_eqLocus f g)
    fun hle ↦ hv_not (hle hv_eq)⟩

end Witnesses

end Coalgebra
