/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Second
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Trace

import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Conformal Killing Vector Fields and Second-Order Conformal Killing Tensors
Pseudo-Riemannian theory of conformal Killing and homothetic vector fields, symmetrized covariant
derivatives and tensor products of $1$-forms, and second-order conformal Killing and Killing
tensors on smooth manifolds $(M, g)$ equipped with `TauCeti.Manifold.ContMDiffNondegenerateMetric`
of arbitrary signature (without `[RiemannianBundle]` or `[T2Space M]`), proved under standard Lean
axioms following Walker and Penrose (1970), Weir (1977), Prince (1983), and Rani, Edgar, and
Barnes (2003).

## Main declarations
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsConformalKillingFieldWith`,
  `IsConformalKillingField`, `IsHomotheticFieldWith`, `IsHomotheticField`: conformal Killing
  (`𝓛_X g = 2 ψ g`) and homothetic vector fields, diagonal polarization, `div X = n ψ`, and
  uniqueness and smoothness of `ψ`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.symmCovDerivOneForm`, `symmProductOneForm`,
  `smulMetricBilin`: `L_{(a;b)}`, `α_{(a} β_{b)}`, `f • g`, smoothness, musical Lie-derivative
  bridge, Hessian bridge `dG_{(a;b)} = Hess_g G`, and $1$-form conformal Killing equivalences.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsConformalKillingTensor2With`, `traceBilin`,
  `cktAssociatedOneForm`, `IsConformalKillingTensor2`, `IsKillingTensor2`,
  `IsProperConformalKillingTensor2`, `IsHomotheticKillingTensor2With`,
  `IsHomotheticKillingTensor2`, `IsTraceFreeConformalKillingTensor2With`,
  `IsTraceFreeConformalKillingTensor2`, `IsGradientConformalKillingTensor2With`,
  `IsGradientConformalKillingTensor2`: second-order CKT taxonomy, $6$-permutation and cubic
  diagonal equivalences, `u = (n + 2)⁻¹ (d(tr_g U) + 2 div_g U)`, uniqueness, smoothness,
  reducible Walker--Penrose--Koutras combinations, and 4D Lorentzian Minkowski witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 1. Conformal Killing and Homothetic Vector Fields -/

section ConformalKillingFields
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
/-- `X` is a **conformal Killing vector field** of `g` with conformal factor `ψ : M → ℝ` if `X` is
`C^∞` and `(𝓛_X g)_x(u, v) = 2 ψ(x) g_x(u, v)` for all `x ∈ M` and `u, v ∈ T_x M`. -/
structure IsConformalKillingFieldWith (ψ : M → ℝ) (X : Π x : M, TangentSpace I x) : Prop where
  /-- Smoothness of the vector field `X`. -/
  contMDiff : CMDiff ∞ (T% X)
  /-- Conformal Killing Lie-derivative equation `𝓛_X g = 2 ψ g`. -/
  lieDeriv_eq : ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric g.leviCivitaConnection X x u v = 2 * ψ x * g x u v
@[grind =] theorem isConformalKillingFieldWith_iff (ψ : M → ℝ) (X : Π x : M, TangentSpace I x) :
    g.IsConformalKillingFieldWith ψ X ↔ CMDiff ∞ (T% X) ∧ ∀ (x : M) (u v : TangentSpace I x),
      g.lieDerivMetric g.leviCivitaConnection X x u v = 2 * ψ x * g x u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.lieDeriv_eq⟩, fun ⟨hc, hl⟩ ↦ ⟨hc, hl⟩⟩
/-- `X` is a **conformal Killing vector field** of `g` if `g.IsConformalKillingFieldWith ψ X` for
some `ψ : M → ℝ`. -/
@[expose] def IsConformalKillingField (X : Π x : M, TangentSpace I x) : Prop :=
  ∃ ψ : M → ℝ, g.IsConformalKillingFieldWith ψ X
theorem isConformalKillingField_def (X : Π x : M, TangentSpace I x) :
    g.IsConformalKillingField X = ∃ ψ : M → ℝ, g.IsConformalKillingFieldWith ψ X := rfl
@[simp, grind =] theorem isConformalKillingField_iff (X : Π x : M, TangentSpace I x) :
    g.IsConformalKillingField X ↔ ∃ ψ : M → ℝ, g.IsConformalKillingFieldWith ψ X := Iff.rfl
/-- `X` is a **homothetic vector field** of `g` with constant `c : ℝ` if `ψ ≡ c`. -/
@[expose] def IsHomotheticFieldWith (c : ℝ) (X : Π x : M, TangentSpace I x) : Prop :=
  g.IsConformalKillingFieldWith (fun _ ↦ c) X
theorem isHomotheticFieldWith_def (c : ℝ) (X : Π x : M, TangentSpace I x) :
    g.IsHomotheticFieldWith c X = g.IsConformalKillingFieldWith (fun _ ↦ c) X := rfl
@[grind =] theorem isHomotheticFieldWith_iff (c : ℝ) (X : Π x : M, TangentSpace I x) :
    g.IsHomotheticFieldWith c X ↔ g.IsConformalKillingFieldWith (fun _ ↦ c) X := Iff.rfl
/-- `X` is a **homothetic vector field** of `g` if `g.IsHomotheticFieldWith c X` for some `c`. -/
@[expose] def IsHomotheticField (X : Π x : M, TangentSpace I x) : Prop :=
  ∃ c : ℝ, g.IsHomotheticFieldWith c X
theorem isHomotheticField_def (X : Π x : M, TangentSpace I x) :
    g.IsHomotheticField X = ∃ c : ℝ, g.IsHomotheticFieldWith c X := rfl
@[simp, grind =] theorem isHomotheticField_iff (X : Π x : M, TangentSpace I x) :
    g.IsHomotheticField X ↔ ∃ c : ℝ, g.IsHomotheticFieldWith c X := Iff.rfl
variable {g} {ψ ψ' ψ₁ ψ₂ : M → ℝ} {c c₁ c₂ : ℝ} {X X₁ X₂ : Π x : M, TangentSpace I x}
theorem IsConformalKillingFieldWith.congr (h : g.IsConformalKillingFieldWith ψ X)
    (hψ : ∀ x, ψ x = ψ' x) : g.IsConformalKillingFieldWith ψ' X :=
  ⟨h.contMDiff, fun x u v ↦ by rw [h.lieDeriv_eq x u v, hψ x]⟩
theorem IsConformalKillingFieldWith.isConformalKillingField
    (h : g.IsConformalKillingFieldWith ψ X) : g.IsConformalKillingField X := ⟨ψ, h⟩
theorem IsHomotheticFieldWith.isConformalKillingFieldWith (h : g.IsHomotheticFieldWith c X) :
    g.IsConformalKillingFieldWith (fun _ ↦ c) X := h
theorem IsHomotheticFieldWith.isHomotheticField (h : g.IsHomotheticFieldWith c X) :
    g.IsHomotheticField X := ⟨c, h⟩
theorem IsHomotheticField.isConformalKillingField (h : g.IsHomotheticField X) :
    g.IsConformalKillingField X :=
  let ⟨_, hc⟩ := h
  hc.isConformalKillingFieldWith.isConformalKillingField
variable (g) in
@[simp, grind =] theorem isConformalKillingFieldWith_zero_iff (X : Π x : M, TangentSpace I x) :
    g.IsConformalKillingFieldWith 0 X ↔
      CMDiff ∞ (T% X) ∧ g.IsKillingField g.leviCivitaConnection X := by
  rw [isConformalKillingFieldWith_iff, isKillingField_iff]
  exact and_congr_right' ⟨fun h x ↦ by ext u v; simpa using h x u v,
    fun h x u v ↦ by simpa using congr($(h x) u v)⟩
variable (g) in
@[simp, grind =] theorem isHomotheticFieldWith_zero_iff (X : Π x : M, TangentSpace I x) :
    g.IsHomotheticFieldWith 0 X ↔
      CMDiff ∞ (T% X) ∧ g.IsKillingField g.leviCivitaConnection X := by
  rw [isHomotheticFieldWith_iff, show (fun _ : M ↦ (0 : ℝ)) = 0 from rfl]
  exact g.isConformalKillingFieldWith_zero_iff X
variable (g) in
theorem isConformalKillingFieldWith_zero :
    g.IsConformalKillingFieldWith 0 (0 : Π x : M, TangentSpace I x) :=
  (g.isConformalKillingFieldWith_zero_iff 0).2
    ⟨Bundle.contMDiff_zeroSection ℝ (TangentSpace I),
      g.isKillingField_zero g.leviCivitaConnection⟩
variable (g) in
theorem isHomotheticFieldWith_zero :
    g.IsHomotheticFieldWith 0 (0 : Π x : M, TangentSpace I x) :=
  (g.isHomotheticFieldWith_iff 0 0).2 g.isConformalKillingFieldWith_zero
private theorem lieDerivMetric_add_of_mdiff {x : M} (hX₁ : MDiffAt (T% X₁) x)
    (hX₂ : MDiffAt (T% X₂) x) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection (X₁ + X₂) x u v =
      g.lieDerivMetric g.leviCivitaConnection X₁ x u v +
        g.lieDerivMetric g.leviCivitaConnection X₂ x u v := by
  simp only [lieDerivMetric_apply, g.leviCivitaConnection.isCovariantDerivativeOnUniv.add hX₁ hX₂,
    _root_.add_apply, map_add]; ring
private theorem lieDerivMetric_const_smul_of_mdiff (r : ℝ) {x : M} (hX : MDiffAt (T% X) x)
    (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection (r • X) x u v =
      r * g.lieDerivMetric g.leviCivitaConnection X x u v := by
  have hleib := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
    (g := fun _ : M ↦ r) hX mdifferentiableAt_const (Set.mem_univ x)
  have hr : (fun _ : M ↦ r) • X = r • X := rfl
  rw [hr, mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hleib
  simp only [lieDerivMetric_apply, hleib, _root_.smul_apply, map_smul, smul_eq_mul]; ring
theorem IsConformalKillingFieldWith.const_smul (h : g.IsConformalKillingFieldWith ψ X) (r : ℝ) :
    g.IsConformalKillingFieldWith (r • ψ) (r • X) where
  contMDiff := (contMDiff_const (c := r)).smul_section h.contMDiff
  lieDeriv_eq x u v := by
    rw [lieDerivMetric_const_smul_of_mdiff r ((h.contMDiff x).mdifferentiableAt (by simp)) u v,
      h.lieDeriv_eq x u v, Pi.smul_apply, smul_eq_mul]; ring
theorem IsConformalKillingFieldWith.neg (h : g.IsConformalKillingFieldWith ψ X) :
    g.IsConformalKillingFieldWith (-ψ) (-X) := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℝ)
theorem IsConformalKillingFieldWith.add (h₁ : g.IsConformalKillingFieldWith ψ₁ X₁)
    (h₂ : g.IsConformalKillingFieldWith ψ₂ X₂) :
    g.IsConformalKillingFieldWith (ψ₁ + ψ₂) (X₁ + X₂) where
  contMDiff := h₁.contMDiff.add_section h₂.contMDiff
  lieDeriv_eq x u v := by
    rw [lieDerivMetric_add_of_mdiff ((h₁.contMDiff x).mdifferentiableAt (by simp))
        ((h₂.contMDiff x).mdifferentiableAt (by simp)) u v,
      h₁.lieDeriv_eq x u v, h₂.lieDeriv_eq x u v, Pi.add_apply]; ring
theorem IsConformalKillingFieldWith.sub (h₁ : g.IsConformalKillingFieldWith ψ₁ X₁)
    (h₂ : g.IsConformalKillingFieldWith ψ₂ X₂) :
    g.IsConformalKillingFieldWith (ψ₁ - ψ₂) (X₁ - X₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem IsHomotheticFieldWith.const_smul (h : g.IsHomotheticFieldWith c X) (r : ℝ) :
    g.IsHomotheticFieldWith (r * c) (r • X) :=
  (g.isHomotheticFieldWith_iff _ _).2 (h.isConformalKillingFieldWith.const_smul r)
theorem IsHomotheticFieldWith.neg (h : g.IsHomotheticFieldWith c X) :
    g.IsHomotheticFieldWith (-c) (-X) := by simpa using h.const_smul (-1 : ℝ)
theorem IsHomotheticFieldWith.add (h₁ : g.IsHomotheticFieldWith c₁ X₁)
    (h₂ : g.IsHomotheticFieldWith c₂ X₂) : g.IsHomotheticFieldWith (c₁ + c₂) (X₁ + X₂) :=
  (g.isHomotheticFieldWith_iff _ _).2
    (h₁.isConformalKillingFieldWith.add h₂.isConformalKillingFieldWith)
theorem IsHomotheticFieldWith.sub (h₁ : g.IsHomotheticFieldWith c₁ X₁)
    (h₂ : g.IsHomotheticFieldWith c₂ X₂) : g.IsHomotheticFieldWith (c₁ - c₂) (X₁ - X₂) :=
  (g.isHomotheticFieldWith_iff _ _).2
    (h₁.isConformalKillingFieldWith.sub h₂.isConformalKillingFieldWith)
theorem IsConformalKillingFieldWith.apply_leviCivitaConnection_self
    (h : g.IsConformalKillingFieldWith ψ X) (x : M) (u : TangentSpace I x) :
    g x (g.leviCivitaConnection X x u) u = ψ x * g x u u := by
  have hdiag := h.lieDeriv_eq x u u
  rw [lieDerivMetric_apply, g.apply_comm x u] at hdiag; linarith
variable (g) in
theorem isConformalKillingFieldWith_iff_self (ψ : M → ℝ) (X : Π x : M, TangentSpace I x) :
    g.IsConformalKillingFieldWith ψ X ↔ CMDiff ∞ (T% X) ∧
      ∀ (x : M) (u : TangentSpace I x), g x (g.leviCivitaConnection X x u) u = ψ x * g x u u := by
  refine ⟨fun h ↦ ⟨h.contMDiff, h.apply_leviCivitaConnection_self⟩, fun ⟨hc, hd⟩ ↦ ⟨hc, ?_⟩⟩
  intro x u v
  have huv := hd x (u + v); have hu := hd x u; have hv := hd x v
  simp only [map_add, _root_.add_apply, g.apply_comm x v u] at huv
  rw [lieDerivMetric_apply, g.apply_comm x u (g.leviCivitaConnection X x v)]; linarith
theorem IsConformalKillingFieldWith.divVec_eq (h : g.IsConformalKillingFieldWith ψ X) (x : M) :
    TauCeti.Manifold.divVec g.leviCivitaConnection X x = (Module.finrank ℝ E : ℝ) * ψ x := by
  have hlie : g.lieDerivMetric g.leviCivitaConnection X x = (2 * ψ x) • (g x).toBilinForm := by
    ext u v; simpa [mul_assoc] using h.lieDeriv_eq x u v
  have htr := g.metricTrace_lieDerivMetric g.leviCivitaConnection X x
  rw [hlie, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    TauCeti.finrank_tangentSpace] at htr; linarith
theorem IsConformalKillingFieldWith.conformalFactor_eq_divVec_div
    (h : g.IsConformalKillingFieldWith ψ X) (hn : 0 < Module.finrank ℝ E) (x : M) :
    ψ x = TauCeti.Manifold.divVec g.leviCivitaConnection X x / (Module.finrank ℝ E : ℝ) := by
  rw [h.divVec_eq x, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
theorem IsConformalKillingFieldWith.conformalFactor_unique (hn : 0 < Module.finrank ℝ E)
    (h₁ : g.IsConformalKillingFieldWith ψ₁ X) (h₂ : g.IsConformalKillingFieldWith ψ₂ X) :
    ψ₁ = ψ₂ :=
  funext fun x ↦ (h₁.conformalFactor_eq_divVec_div hn x).trans
    (h₂.conformalFactor_eq_divVec_div hn x).symm
theorem IsConformalKillingFieldWith.contMDiff_conformalFactor (hn : 0 < Module.finrank ℝ E)
    (h : g.IsConformalKillingFieldWith ψ X) : ContMDiff I 𝓘(ℝ) ∞ ψ := by
  have hdiv := g.contMDiff_divVec (n := ∞) le_rfl (by simpa using h.contMDiff)
  refine (hdiv.mul (contMDiff_const (c := ((Module.finrank ℝ E : ℝ))⁻¹))).congr fun x ↦ ?_
  rw [h.conformalFactor_eq_divVec_div hn x, div_eq_mul_inv]; rfl

end ConformalKillingFields

/-! ### 2. Symmetrized Covariant Derivative of 1-Forms and Symmetrized Tensor Products -/

section SymmProductAndScale
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (α α₁ α₂ β β₁ β₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
/-- The **symmetrized tensor product** `α ⊙ β` (`α_{(a} β_{b)}`) sending `(u, v)` to
`(1 / 2) (α_x(u) β_x(v) + α_x(v) β_x(u))`. -/
@[expose] def symmProductOneForm (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((α x).smulRight (β x) + (β x).smulRight (α x))
theorem symmProductOneForm_def (x : M) :
    symmProductOneForm α β x = (1 / 2 : ℝ) • ((α x).smulRight (β x) + (β x).smulRight (α x)) :=
  rfl
@[simp, grind =] theorem symmProductOneForm_apply (x : M) (u v : TangentSpace I x) :
    symmProductOneForm α β x u v = (1 / 2 : ℝ) * (α x u * β x v + α x v * β x u) := by
  simp only [symmProductOneForm_def, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
theorem symmProductOneForm_comm (x : M) (u v : TangentSpace I x) :
    symmProductOneForm α β x u v = symmProductOneForm α β x v u := by
  simp only [symmProductOneForm_apply]; ring
theorem symmProductOneForm_symm : symmProductOneForm α β = symmProductOneForm β α := by
  funext x; ext u v; simp only [symmProductOneForm_apply]; ring
@[simp] theorem symmProductOneForm_zero_left (x : M) : symmProductOneForm 0 β x = 0 := by
  ext u v; simp
@[simp] theorem symmProductOneForm_zero_right (x : M) : symmProductOneForm α 0 x = 0 := by
  ext u v; simp
theorem symmProductOneForm_add_left (x : M) :
    symmProductOneForm (α₁ + α₂) β x = symmProductOneForm α₁ β x + symmProductOneForm α₂ β x := by
  ext u v; simp only [symmProductOneForm_apply, Pi.add_apply, _root_.add_apply]; ring
theorem symmProductOneForm_add_right (x : M) :
    symmProductOneForm α (β₁ + β₂) x = symmProductOneForm α β₁ x + symmProductOneForm α β₂ x := by
  ext u v; simp only [symmProductOneForm_apply, Pi.add_apply, _root_.add_apply]; ring
@[simp] theorem symmProductOneForm_smul_left (f : M → ℝ) (x : M) :
    symmProductOneForm (f • α) β x = f x • symmProductOneForm α β x := by
  ext u v; simp only [symmProductOneForm_apply, Pi.smul_apply', _root_.smul_apply, smul_eq_mul]
  ring
@[simp] theorem symmProductOneForm_smul_right (f : M → ℝ) (x : M) :
    symmProductOneForm α (f • β) x = f x • symmProductOneForm α β x := by
  ext u v; simp only [symmProductOneForm_apply, Pi.smul_apply', _root_.smul_apply, smul_eq_mul]
  ring
@[simp] theorem symmProductOneForm_const_smul_left (c : ℝ) (x : M) :
    symmProductOneForm (c • α) β x = c • symmProductOneForm α β x :=
  symmProductOneForm_smul_left α β (fun _ ↦ c) x
@[simp] theorem symmProductOneForm_const_smul_right (c : ℝ) (x : M) :
    symmProductOneForm α (c • β) x = c • symmProductOneForm α β x :=
  symmProductOneForm_smul_right α β (fun _ ↦ c) x
@[simp] theorem symmProductOneForm_neg_left (x : M) :
    symmProductOneForm (-α) β x = -symmProductOneForm α β x := by
  simpa only [neg_one_smul] using symmProductOneForm_const_smul_left α β (-1 : ℝ) x
@[simp] theorem symmProductOneForm_neg_right (x : M) :
    symmProductOneForm α (-β) x = -symmProductOneForm α β x := by
  simpa only [neg_one_smul] using symmProductOneForm_const_smul_right α β (-1 : ℝ) x
theorem symmProductOneForm_sub_left (x : M) :
    symmProductOneForm (α₁ - α₂) β x = symmProductOneForm α₁ β x - symmProductOneForm α₂ β x := by
  rw [sub_eq_add_neg, symmProductOneForm_add_left, symmProductOneForm_neg_left, sub_eq_add_neg]
theorem symmProductOneForm_sub_right (x : M) :
    symmProductOneForm α (β₁ - β₂) x = symmProductOneForm α β₁ x - symmProductOneForm α β₂ x := by
  rw [sub_eq_add_neg, symmProductOneForm_add_right, symmProductOneForm_neg_right, sub_eq_add_neg]

section MetricScale
variable [IsManifold I ∞ M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
/-- Scalar multiple `f(x) • g_x` of `g` as a `(0, 2)` continuous bilinear tensor field. -/
@[expose] def smulMetricBilin (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  f x • g x
theorem smulMetricBilin_def (f : M → ℝ) (x : M) : g.smulMetricBilin f x = f x • g x := rfl
@[simp, grind =] theorem smulMetricBilin_apply (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    g.smulMetricBilin f x u v = f x * g x u v := rfl
theorem smulMetricBilin_comm (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    g.smulMetricBilin f x u v = g.smulMetricBilin f x v u := by
  rw [smulMetricBilin_apply, smulMetricBilin_apply, g.apply_comm]
theorem contMDiff_smulMetricBilin {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.smulMetricBilin f x)) :=
  hf.smul_section g.contMDiff
end MetricScale
end SymmProductAndScale

section SymmOneForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
private theorem contMDiff_bilin_of_localFrame
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : ∀ (x : M) (j k : Fin (Module.finrank ℝ E)), ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ B y ((trivializationAt E (TangentSpace I) x).localFrame (Module.finBasis ℝ E) j y)
        ((trivializationAt E (TangentSpace I) x).localFrame (Module.finBasis ℝ E) k y))
      (trivializationAt E (TangentSpace I) x).baseSet) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x)) := by
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let V' : M → Type _ := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y
  let e' := trivializationAt (E →L[ℝ] ℝ) V' x
  let eR := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  have hstep1 (j : Fin (Module.finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := V') y
        (B y (e.localFrame (Module.finBasis ℝ E) j y))) (e.baseSet ∩ eR.baseSet) := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (f := fun y ↦ y)
      (e := e) (e' := eR) (Module.finBasis ℝ E) contMDiffOn_id (fun y hy ↦ hy)
      (A := fun y ↦ B y (e.localFrame (Module.finBasis ℝ E) j y)) fun k y hy ↦ ?_
    refine contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id, ?_⟩
    simpa only [e, eR, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using ((hB x j k).mono inter_subset_left) y hy
  let u := e.baseSet ∩ eR.baseSet ∩ e'.baseSet
  have hu_open : IsOpen u := (e.open_baseSet.inter eR.open_baseSet).inter e'.open_baseSet
  have hxu : x ∈ u := ⟨⟨mem_baseSet_trivializationAt E (TangentSpace I) x,
    mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x⟩,
    mem_baseSet_trivializationAt (E →L[ℝ] ℝ) V' x⟩
  exact (TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (f := fun y ↦ y)
    (e := e) (e' := e') (Module.finBasis ℝ E) (u := u) contMDiffOn_id (fun y hy ↦ ⟨hy.1.1, hy.2⟩)
    (A := B) (fun j ↦ (hstep1 j).mono inter_subset_left)).contMDiffAt (hu_open.mem_nhds hxu)
theorem contMDiff_symmProductOneForm {α β : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (α x)))
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (β x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (symmProductOneForm α β x)) := by
  refine contMDiff_bilin_of_localFrame (symmProductOneForm α β) fun x j k ↦ ?_
  let e := trivializationAt E (TangentSpace I) x
  have he (l : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I I.tangent ∞ (T% (e.localFrame (Module.finBasis ℝ E) l)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E) l
  have hval (φ : (y : M) → TangentSpace I y →L[ℝ] ℝ)
      (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (φ y))) (l : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ φ y (e.localFrame (Module.finBasis ℝ E) l y)) e.baseSet :=
    fun y hy ↦ by simpa using (contMDiffWithinAt_totalSpace_iff.mp
      (((hφ y).contMDiffWithinAt).clm_bundle_apply (he l y hy))).2
  exact ((contMDiffOn_const (c := (1 / 2 : ℝ))).mul
    (((hval α hα j).mul (hval β hβ k)).add ((hval α hα k).mul (hval β hβ j)))).congr fun y _ ↦ by
    dsimp [e]; rw [symmProductOneForm_apply]
/-- The **symmetrized covariant derivative** `L_{(a;b)}` of a $1$-form `L`, sending `(u, v)` to
`(1 / 2) ((∇_u L)(v) + (∇_v L)(u))`. -/
@[expose] def symmCovDerivOneForm (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let D := g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun u v ↦ (1 / 2 : ℝ) * (D u v + D v u))
      (fun _ _ _ ↦ by simp only [map_add, _root_.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [map_add, _root_.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)))
theorem symmCovDerivOneForm_def (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.symmCovDerivOneForm L x =
      let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      let D := g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x
      LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
        (LinearMap.mk₂ ℝ (fun u v ↦ (1 / 2 : ℝ) * (D u v + D v u))
          (fun _ _ _ ↦ by simp only [map_add, _root_.add_apply]; ring)
          (fun _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
          (fun _ _ _ ↦ by simp only [map_add, _root_.add_apply]; ring)
          (fun _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring))) := rfl
@[simp, grind =] theorem symmCovDerivOneForm_apply (L : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) :
    g.symmCovDerivOneForm L x u v = (1 / 2 : ℝ) *
      (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x u v +
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x v u) := rfl
theorem symmCovDerivOneForm_comm (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M)
    (u v : TangentSpace I x) :
    g.symmCovDerivOneForm L x u v = g.symmCovDerivOneForm L x v u := by
  rw [symmCovDerivOneForm_apply, symmCovDerivOneForm_apply, add_comm]
@[simp] theorem symmCovDerivOneForm_zero (x : M) :
    g.symmCovDerivOneForm (0 : (y : M) → TangentSpace I y →L[ℝ] ℝ) x = 0 := by
  ext u v; simp [(g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)).zero]
@[simp] theorem symmCovDerivOneForm_const_smul (c : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.symmCovDerivOneForm (c • L) x = c • g.symmCovDerivOneForm L x := by
  let cov1 := g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
  by_cases hc : c = 0
  · subst hc; simp [zero_smul]
  · by_cases hL : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L y)) x
    · have hleib := cov1.isCovariantDerivativeOnUniv.leibniz (g := fun _ : M ↦ c) hL
        mdifferentiableAt_const (Set.mem_univ x)
      have hfun : (fun _ : M ↦ c) • L = c • L := rfl
      rw [hfun, mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hleib
      ext u v; simp only [symmCovDerivOneForm_apply, cov1, hleib, _root_.smul_apply, smul_eq_mul]
      ring
    · have hcL : ¬ MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y ((c • L) y)) x := fun h ↦
        hL (by
          simpa [inv_smul_smul₀ hc] using (mdifferentiableAt_const (c := c⁻¹)).smul_section h)
      ext u v
      simp [CovariantDerivative.hom_eq_zero_of_not_mdifferentiableAt _ _ hL,
        CovariantDerivative.hom_eq_zero_of_not_mdifferentiableAt _ _ hcL]
@[simp] theorem symmCovDerivOneForm_neg (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.symmCovDerivOneForm (-L) x = -g.symmCovDerivOneForm L x := by
  simpa only [neg_one_smul] using g.symmCovDerivOneForm_const_smul (-1 : ℝ) L x
theorem symmCovDerivOneForm_add {L₁ L₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (h₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L₁ y)) x)
    (h₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L₂ y)) x) :
    g.symmCovDerivOneForm (L₁ + L₂) x =
      g.symmCovDerivOneForm L₁ x + g.symmCovDerivOneForm L₂ x := by
  let cov1 := g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
  have hadd := cov1.isCovariantDerivativeOnUniv.add h₁ h₂ (Set.mem_univ x)
  ext u v; simp only [symmCovDerivOneForm_apply, cov1, hadd, _root_.add_apply]; ring
theorem symmCovDerivOneForm_sub {L₁ L₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (h₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L₁ y)) x)
    (h₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L₂ y)) x) :
    g.symmCovDerivOneForm (L₁ - L₂) x =
      g.symmCovDerivOneForm L₁ x - g.symmCovDerivOneForm L₂ x := by
  have hneg : (-L₂ : (y : M) → TangentSpace I y →L[ℝ] ℝ) = (fun _ : M ↦ (-1 : ℝ)) • L₂ := by
    funext y; simp
  have h₂' : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y ((-L₂) y)) x := by
    rw [hneg]; exact (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section h₂
  rw [sub_eq_add_neg, g.symmCovDerivOneForm_add h₁ h₂', g.symmCovDerivOneForm_neg, sub_eq_add_neg]
theorem hom_trivial_eq_apply_leviCivitaConnection_sharp
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hL : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L y)) x) (u v : TangentSpace I x) :
    g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) L x u v =
      g x (g.leviCivitaConnection (fun y ↦ g.sharp y (L y)) x u) v := by
  rw [g.leviCivitaConnection_sharp_apply hL u, g.apply_sharp_apply]; rfl
theorem symmCovDerivOneForm_eq_half_lieDerivMetric
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hL : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (L y)) x) (u v : TangentSpace I x) :
    g.symmCovDerivOneForm L x u v =
      (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection (fun y ↦ g.sharp y (L y)) x u v := by
  rw [symmCovDerivOneForm_apply, g.hom_trivial_eq_apply_leviCivitaConnection_sharp hL u v,
    g.hom_trivial_eq_apply_leviCivitaConnection_sharp hL v u, lieDerivMetric_apply,
    g.apply_comm x u]
theorem contMDiff_symmCovDerivOneForm {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.symmCovDerivOneForm L x)) := by
  have hXL := g.contMDiff_sharp le_rfl hL
  have hA := contMDiffOn_univ.mp
    (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl isOpen_univ hXL.contMDiffOn)
  refine contMDiff_bilin_of_localFrame (g.symmCovDerivOneForm L) fun x j k ↦ ?_
  let e := trivializationAt E (TangentSpace I) x
  let ej := e.localFrame (Module.finBasis ℝ E) j; let ek := e.localFrame (Module.finBasis ℝ E) k
  have hej : ContMDiffOn I I.tangent ∞ (T% ej) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E) j
  have hek : ContMDiffOn I I.tangent ∞ (T% ek) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ (Module.finBasis ℝ E) k
  have hpair (s t : Π y : M, TangentSpace I y) (hs : ContMDiffOn I I.tangent ∞ (T% s) e.baseSet)
      (ht : ContMDiffOn I I.tangent ∞ (T% t) e.baseSet) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ g y (g.leviCivitaConnection (fun z ↦ g.sharp z (L z)) y (s y))
        (t y)) e.baseSet := fun y hy ↦ by
    have hAs := (hA.contMDiffOn.clm_bundle_apply hs) y hy
    simpa using (contMDiffWithinAt_totalSpace_iff.mp
      (((g.contMDiff y).contMDiffWithinAt).clm_bundle_apply₂ hAs (ht y hy))).2
  refine ((contMDiffOn_const (c := (1 / 2 : ℝ))).mul
    ((hpair ej ek hej hek).add (hpair ek ej hek hej))).congr fun y _ ↦ ?_
  simp only [Pi.mul_apply, Pi.add_apply, symmCovDerivOneForm_apply,
    g.hom_trivial_eq_apply_leviCivitaConnection_sharp ((hL y).mdifferentiableAt (by simp))]; rfl
theorem symmCovDerivOneForm_mvfderiv_apply {G : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) ∞ G)
    (x : M) (u v : TangentSpace I x) :
    g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y) x u v = g.hessian G x u v := by
  have hdG := ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using hG)
  rw [g.symmCovDerivOneForm_eq_half_lieDerivMetric ((hdG x).mdifferentiableAt (by simp)) u v,
    show (fun y ↦ g.sharp y (mvfderiv I G y)) = TauCeti.Manifold.lorentzGrad g G from rfl,
    g.lieDerivMetric_lorentzGrad_apply hG x u v]; ring
theorem toBilinForm_symmCovDerivOneForm_mvfderiv {G : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) ∞ G)
    (x : M) : (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y) x).toBilinForm = g.hessian G x := by
  ext u v; exact g.symmCovDerivOneForm_mvfderiv_apply hG x u v
theorem isConformalKillingFieldWith_sharp_iff {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)))
    (ψ : M → ℝ) :
    g.IsConformalKillingFieldWith ψ (fun x ↦ g.sharp x (L x)) ↔
      ∀ x : M, g.symmCovDerivOneForm L x = ψ x • g x := by
  rw [isConformalKillingFieldWith_iff]
  refine ⟨fun ⟨_, hlie⟩ x ↦ ?_, fun h ↦ ⟨g.contMDiff_sharp le_rfl hL, fun x u v ↦ ?_⟩⟩
  · ext u v
    rw [g.symmCovDerivOneForm_eq_half_lieDerivMetric ((hL x).mdifferentiableAt (by simp)) u v,
      hlie x u v, _root_.smul_apply, _root_.smul_apply, smul_eq_mul]; ring
  · have hval := congr($(h x) u v)
    rw [g.symmCovDerivOneForm_eq_half_lieDerivMetric ((hL x).mdifferentiableAt (by simp)) u v,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul] at hval; linarith
theorem isConformalKillingFieldWith_iff_symmCovDerivOneForm (ψ : M → ℝ)
    (X : Π x : M, TangentSpace I x) :
    g.IsConformalKillingFieldWith ψ X ↔
      CMDiff ∞ (T% X) ∧ ∀ x : M, g.symmCovDerivOneForm (fun y ↦ g y (X y)) x = ψ x • g x := by
  have hsharp_flat : (fun y : M ↦ g.sharp y (g y (X y))) = X :=
    funext fun y ↦ ((g.eq_sharp_iff y (X y) (g y (X y))).2 fun _ ↦ rfl).symm
  exact ⟨fun h ↦ ⟨h.contMDiff, (g.isConformalKillingFieldWith_sharp_iff
      (g.contMDiff.clm_bundle_apply h.contMDiff) ψ).mp (hsharp_flat.symm ▸ h)⟩,
    fun ⟨hX, hsym⟩ ↦ hsharp_flat ▸ (g.isConformalKillingFieldWith_sharp_iff
      (g.contMDiff.clm_bundle_apply hX) ψ).mpr hsym⟩

end SymmOneForms

/-! ### 3. Second-Order Conformal Killing Tensors: Equivalences, Trace Law, and Taxonomy -/

section ConformalKillingTensors
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
/-- A symmetric `C^∞` `(0, 2)` tensor field `U` is a **second-order conformal Killing tensor**
(CKT) of `g` with associated $1$-form `u` if
`U_{ab;c} + U_{bc;a} + U_{ca;b} = u_a g_{bc} + u_b g_{ca} + u_c g_{ab}`. -/
structure IsConformalKillingTensor2With (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Smoothness (`C^∞`) of `U`. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x))
  /-- Fibrewise symmetry `U_x(a, b) = U_x(b, a)`. -/
  isSymm : ∀ (x : M) (a b : TangentSpace I x), U x a b = U x b a
  /-- Cyclic equation `U_{ab;c} + U_{bc;a} + U_{ca;b} = u_a g_{bc} + u_b g_{ca} + u_c g_{ab}`. -/
  cyclic_deriv : ∀ (x : M) (a b c : TangentSpace I x),
    g.leviCivitaConnection.derivBilinearTensor U x a b c +
      g.leviCivitaConnection.derivBilinearTensor U x b c a +
      g.leviCivitaConnection.derivBilinearTensor U x c a b =
      u x a * g x b c + u x b * g x c a + u x c * g x a b
@[grind =] theorem isConformalKillingTensor2With_iff (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsConformalKillingTensor2With u U ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x)) ∧
        (∀ (x : M) (a b : TangentSpace I x), U x a b = U x b a) ∧
        (∀ (x : M) (a b c : TangentSpace I x),
          g.leviCivitaConnection.derivBilinearTensor U x a b c +
            g.leviCivitaConnection.derivBilinearTensor U x b c a +
            g.leviCivitaConnection.derivBilinearTensor U x c a b =
            u x a * g x b c + u x b * g x c a + u x c * g x a b) :=
  ⟨fun h ↦ ⟨h.contMDiff, h.isSymm, h.cyclic_deriv⟩, fun ⟨hc, hs, hd⟩ ↦ ⟨hc, hs, hd⟩⟩
theorem isConformalKillingTensor2With_iff_third_cyclic
    (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsConformalKillingTensor2With u U ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x)) ∧
        (∀ (x : M) (a b : TangentSpace I x), U x a b = U x b a) ∧
        (∀ (x : M) (a b c : TangentSpace I x), (1 / 3 : ℝ) *
          (g.leviCivitaConnection.derivBilinearTensor U x a b c +
            g.leviCivitaConnection.derivBilinearTensor U x b c a +
            g.leviCivitaConnection.derivBilinearTensor U x c a b) =
          (1 / 3 : ℝ) * (u x a * g x b c + u x b * g x c a + u x c * g x a b)) := by
  rw [isConformalKillingTensor2With_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x a b c ↦ by rw [h x a b c], fun h x a b c ↦ by have h3 := h x a b c; linarith⟩
theorem isConformalKillingTensor2With_iff_symm6 (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsConformalKillingTensor2With u U ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x)) ∧
        (∀ (x : M) (a b : TangentSpace I x), U x a b = U x b a) ∧
        (∀ (x : M) (a b c : TangentSpace I x), (1 / 6 : ℝ) *
          (g.leviCivitaConnection.derivBilinearTensor U x a b c +
            g.leviCivitaConnection.derivBilinearTensor U x b a c +
            g.leviCivitaConnection.derivBilinearTensor U x b c a +
            g.leviCivitaConnection.derivBilinearTensor U x c b a +
            g.leviCivitaConnection.derivBilinearTensor U x c a b +
            g.leviCivitaConnection.derivBilinearTensor U x a c b) =
          (1 / 6 : ℝ) * (u x a * g x b c + u x b * g x a c + u x b * g x c a +
            u x c * g x b a + u x c * g x a b + u x a * g x c b)) := by
  rw [isConformalKillingTensor2With_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hsymm ↦ ?_
  have hdcomm (x : M) (p q r : TangentSpace I x) :
      g.leviCivitaConnection.derivBilinearTensor U x p q r =
        g.leviCivitaConnection.derivBilinearTensor U x q p r :=
    congr($(g.leviCivitaConnection.derivBilinearTensor_apply_comm hsymm p q) r)
  refine ⟨fun h x a b c ↦ ?_, fun h x a b c ↦ ?_⟩
  · have hc := h x a b c
    rw [hdcomm x b a c, hdcomm x c b a, hdcomm x a c b,
      g.apply_comm x a c, g.apply_comm x b a, g.apply_comm x c b]; linarith
  · have hc := h x a b c
    rw [hdcomm x b a c, hdcomm x c b a, hdcomm x a c b,
      g.apply_comm x a c, g.apply_comm x b a, g.apply_comm x c b] at hc; linarith
private theorem symmetric_trilinear_eq_zero_of_diag {V : Type*} [AddCommGroup V]
    (D : V → V → V → ℝ) (hadd : ∀ p₁ p₂ q r, D (p₁ + p₂) q r = D p₁ q r + D p₂ q r)
    (h12 : ∀ a b c, D a b c = D b a c) (h23 : ∀ a b c, D a b c = D a c b)
    (hdiag : ∀ v, D v v v = 0) (a b c : V) : D a b c = 0 := by
  have h13 (p q r : V) : D p q r = D r q p := by rw [h12, h23, h12]
  have hadd2 (p q₁ q₂ r : V) : D p (q₁ + q₂) r = D p q₁ r + D p q₂ r := by
    rw [h12, hadd, h12 q₁, h12 q₂]
  have hadd3 (p q r₁ r₂ : V) : D p q (r₁ + r₂) = D p q r₁ + D p q r₂ := by
    rw [h23, hadd2, h23 p r₁, h23 p r₂]
  have hexp2 (p q : V) : D (p + q) (p + q) (p + q) - D p p p - D q q q =
      3 * D p p q + 3 * D p q q := by
    simp only [hadd, hadd2, hadd3]; rw [h23 p q p, h12 q p p, h23 p q p, h12 q p q, h13 q q p]
    ring
  have h0_bc : 3 * D b b c + 3 * D b c c = 0 := by
    have h := hexp2 b c; rw [hdiag (b + c), hdiag b, hdiag c] at h; linarith
  have h0_ac : 3 * D a a c + 3 * D a c c = 0 := by
    have h := hexp2 a c; rw [hdiag (a + c), hdiag a, hdiag c] at h; linarith
  have hexp3 : D ((a + b) + c) ((a + b) + c) ((a + b) + c) =
      D (a + b) (a + b) (a + b) + D c c c + 3 * D (a + b) (a + b) c + 3 * D (a + b) c c := by
    have h := hexp2 (a + b) c; linarith
  rw [hdiag ((a + b) + c), hdiag (a + b), hdiag c] at hexp3
  simp only [hadd, hadd2] at hexp3; rw [h12 b a c] at hexp3; linarith
theorem isConformalKillingTensor2With_iff_diag (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsConformalKillingTensor2With u U ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x)) ∧
        (∀ (x : M) (a b : TangentSpace I x), U x a b = U x b a) ∧
        (∀ (x : M) (v : TangentSpace I x),
          g.leviCivitaConnection.derivBilinearTensor U x v v v = u x v * g x v v) := by
  rw [isConformalKillingTensor2With_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hsymm ↦
    ⟨fun h x v ↦ by have hv := h x v v v; linarith, fun h x a b c ↦ ?_⟩
  have hdcomm (p q r : TangentSpace I x) :
      g.leviCivitaConnection.derivBilinearTensor U x p q r =
        g.leviCivitaConnection.derivBilinearTensor U x q p r :=
    congr($(g.leviCivitaConnection.derivBilinearTensor_apply_comm hsymm p q) r)
  let T := g.leviCivitaConnection.derivBilinearTensor U x
  let D (p q r : TangentSpace I x) : ℝ :=
    (T p q r + T q r p + T r p q) - (u x p * g x q r + u x q * g x r p + u x r * g x p q)
  have hzero : D a b c = 0 := symmetric_trilinear_eq_zero_of_diag D
    (fun p₁ p₂ q r ↦ by simp only [D, map_add, _root_.add_apply]; ring)
    (fun p q r ↦ by simp only [D]; rw [hdcomm p q r, hdcomm q r p, hdcomm r p q, hdcomm p r q,
      hdcomm r q p, g.apply_comm x p r, g.apply_comm x r q, g.apply_comm x q p]; ring)
    (fun p q r ↦ by simp only [D]; rw [hdcomm p q r, hdcomm q r p, hdcomm r p q, hdcomm p r q,
      hdcomm r q p, hdcomm q p r, g.apply_comm x r q, g.apply_comm x q p,
      g.apply_comm x r p]; ring)
    (fun v ↦ by simp only [D, T, h x v]; ring) a b c
  dsimp only [D] at hzero; linarith
/-- Scalar **metric trace** `tr_g(U)(x) = g^{ab} U_{ab}` of a `(0, 2)` tensor field `U`. -/
@[expose] def traceBilin (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) (U x).toBilinForm
theorem traceBilin_def (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.traceBilin U =
      fun x ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) (U x).toBilinForm := rfl
@[grind =] theorem traceBilin_apply
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.traceBilin U x = (g x).toBilinForm.metricTrace (g.nondegenerate x) (U x).toBilinForm := rfl
private theorem traceBilin_eq_trace_inverse_comp
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.traceBilin U x =
      LinearMap.trace ℝ (TangentSpace I x) (((g x).inverse.comp (U x)).toLinearMap) := by
  have hop : ((g x).inverse.comp (U x)).toLinearMap =
      (g x).toBilinForm.metricOp (g.nondegenerate x) (U x).toBilinForm :=
    (LinearMap.BilinForm.eq_metricOp_iff (g.nondegenerate x) (U x).toBilinForm _).2 fun u v ↦ by
      change g x ((g x).inverse (U x u)) v = U x u v
      rw [g.inverse_apply, g.apply_sharp_apply]; rfl
  rw [traceBilin_apply, LinearMap.BilinForm.metricTrace_def, hop]
@[simp] theorem traceBilin_zero (x : M) :
    g.traceBilin (0 : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x = 0 := by
  rw [traceBilin_eq_trace_inverse_comp]; simp
@[simp] theorem traceBilin_metric (x : M) : g.traceBilin g x = (Module.finrank ℝ E : ℝ) := by
  rw [traceBilin_apply, LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace]
@[simp] theorem traceBilin_smulMetricBilin (f : M → ℝ) (x : M) :
    g.traceBilin (g.smulMetricBilin f) x = f x * (Module.finrank ℝ E : ℝ) := by
  have hsmul : (g.smulMetricBilin f x).toBilinForm = f x • (g x).toBilinForm := by ext u v; simp
  rw [traceBilin_apply, hsmul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace]
theorem traceBilin_symmProductOneForm
    (α β : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.traceBilin (symmProductOneForm α β) x = α x (g.sharp x (β x)) := by
  have hbilin : (symmProductOneForm α β x).toBilinForm =
      (1 / 2 : ℝ) • ((α x).toLinearMap.smulRight (β x).toLinearMap +
        (β x).toLinearMap.smulRight (α x).toLinearMap) := by
    ext u v; simp only [ContinuousLinearMap.toBilinForm_apply, symmProductOneForm_apply,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul]; ring
  rw [traceBilin_apply, hbilin, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smulRight,
    LinearMap.BilinForm.metricTrace_smulRight_symm (g.symm x) (g.nondegenerate x),
    ← g.sharp_eq_metricSharp x]
  change (1 / 2 : ℝ) * (α x (g.sharp x (β x)) + α x (g.sharp x (β x))) = α x (g.sharp x (β x))
  ring
theorem contMDiff_traceBilin {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x))) :
    ContMDiff I 𝓘(ℝ) ∞ (g.traceBilin U) := by
  let Q : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x := fun x ↦ (g x).inverse.comp (U x)
  have hQ := g.isStrong.contMDiff_inverse.clm_bundle_comp hU
  intro x
  let e := trivializationAt E (TangentSpace I) x; let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y ↦ (eh ⟨y, Q y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    exact hQ.contMDiffOn.mono (Set.subset_univ _)
  have hEq : ContMDiffOn I 𝓘(ℝ) ∞ (g.traceBilin U) e.baseSet :=
    (ContMDiffOn.clm_apply (g := fun _ ↦ TauCeti.traceCLM ℝ E) contMDiffOn_const heh).congr
      fun y hy ↦ by
        let L := e.continuousLinearEquivAt ℝ y hy
        have hconj : (eh ⟨y, Q y⟩).2 =
            L.toContinuousLinearMap.comp ((Q y).comp L.symm.toContinuousLinearMap) := by
          ext v; simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
            Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
            e.continuousLinearMapAt_apply_of_mem ℝ hy]
        have hlin : (L.toContinuousLinearMap.comp
            ((Q y).comp L.symm.toContinuousLinearMap)).toLinearMap =
            L.toLinearEquiv.conj (Q y).toLinearMap := by ext v; rfl
        rw [g.traceBilin_eq_trace_inverse_comp U y, hconj, TauCeti.traceCLM_apply, hlin,
          LinearMap.trace_conj']
  exact hEq.contMDiffAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))
/-- The **canonical associated $1$-form** `(n + 2)⁻¹ (d(tr_g U) + 2 div_g U)` of `U`. -/
@[expose] def cktAssociatedOneForm
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  ((Module.finrank ℝ E : ℝ) + 2)⁻¹ • (mvfderiv I (g.traceBilin U) x +
    (2 : ℝ) • LinearMap.toContinuousLinearMap (g.divBilin g.leviCivitaConnection U x))
theorem cktAssociatedOneForm_def
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.cktAssociatedOneForm U x =
      let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      ((Module.finrank ℝ E : ℝ) + 2)⁻¹ • (mvfderiv I (g.traceBilin U) x +
        (2 : ℝ) • LinearMap.toContinuousLinearMap (g.divBilin g.leviCivitaConnection U x)) :=
  rfl
@[simp, grind =] theorem cktAssociatedOneForm_apply
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (a : TangentSpace I x) :
    g.cktAssociatedOneForm U x a = ((Module.finrank ℝ E : ℝ) + 2)⁻¹ *
      (mvfderiv I (g.traceBilin U) x a + 2 * g.divBilin g.leviCivitaConnection U x a) := rfl
private theorem contMDiff_divBilin_clm
    {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦
      let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      TotalSpace.mk' (E →L[ℝ] ℝ) x
        (LinearMap.toContinuousLinearMap (g.divBilin g.leviCivitaConnection U x))) := by
  let Q : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x := fun x ↦ (g x).inverse.comp (U x)
  have hQ := g.isStrong.contMDiff_inverse.clm_bundle_comp hU
  have hUQ (y : M) (u v : TangentSpace I y) : U y u v = g y (Q y u) v := by
    change U y u v = g y ((g y).inverse (U y u)) v
    rw [g.inverse_apply, g.apply_sharp_apply]; rfl
  have hdivEndo : CMDiff ∞ (T% (g.divEndo g.leviCivitaConnection Q)) := by
    intro x
    let e := trivializationAt E (TangentSpace I) x; let b := Module.finBasis ℝ E
    let eR := trivializationAt ℝ (Bundle.Trivial M ℝ) x; let u0 := e.baseSet ∩ eR.baseSet
    have hu0 : IsOpen u0 := e.open_baseSet.inter eR.open_baseSet
    have hx0 : x ∈ u0 := ⟨mem_baseSet_trivializationAt E (TangentSpace I) x,
      mem_baseSet_trivializationAt ℝ (Bundle.Trivial M ℝ) x⟩
    let φ : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y →L[ℝ] ℝ := fun i y ↦
      let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) y
      LinearMap.toContinuousLinearMap (e.localFrameCoeff I b i y)
    have hφ (i : Fin (Module.finrank ℝ E)) :
        ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (φ i y)) u0 := by
      refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (f := fun y ↦ y)
        (e := e) (e' := eR) b contMDiffOn_id (fun y hy ↦ hy) (A := φ i) fun j y hy ↦ ?_
      refine contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id, ?_⟩
      refine (contMDiffWithinAt_const (c := if i = j then (1 : ℝ) else 0)).congr
        (fun z hz ↦ ?_) ?_
      · simpa [eR, Bundle.Trivial.fiberBundle_trivializationAt', φ] using
          TauCeti.Manifold.localFrameCoeff_localFrame (I := I) b hz.1 i j
      · simpa [eR, Bundle.Trivial.fiberBundle_trivializationAt', φ] using
          TauCeti.Manifold.localFrameCoeff_localFrame (I := I) b hy.1 i j
    let d : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y := fun i y ↦ g.sharp y (φ i y)
    have hd (i) : ContMDiffOn I I.tangent ∞ (T% (d i)) u0 := g.contMDiffOn_sharp le_rfl (hφ i)
    have hei (i) : ContMDiffOn I I.tangent ∞ (T% (e.localFrame b i)) u0 :=
      (e.contMDiffOn_localFrame_baseSet ∞ b i).mono inter_subset_left
    have hterm (i : Fin (Module.finrank ℝ E)) : ContMDiffOn I I.tangent ∞
        (T% (fun y ↦ g.leviCivitaConnection (fun z ↦ Q z (e.localFrame b i z)) y (d i y) -
          Q y (g.leviCivitaConnection (e.localFrame b i) y (d i y)))) u0 :=
      ((g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl hu0
        (hQ.contMDiffOn.clm_bundle_apply (hei i))).clm_bundle_apply (hd i)).sub_section
        (hQ.contMDiffOn.clm_bundle_apply
          ((g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl hu0
            (hei i)).clm_bundle_apply (hd i)))
    have hsum : ContMDiffOn I I.tangent ∞
        (T% (fun y ↦ ∑ i, (g.leviCivitaConnection (fun z ↦ Q z (e.localFrame b i z)) y (d i y) -
          Q y (g.leviCivitaConnection (e.localFrame b i) y (d i y))))) u0 :=
      ContMDiffOn.sum_section fun i _ ↦ hterm i
    refine (hsum.congr fun y hy ↦ ?_).contMDiffAt (hu0.mem_nhds hx0)
    change TotalSpace.mk' E y _ = TotalSpace.mk' E y _; congr 1
    let by_basis := e.basisAt b hy.1
    have hd_eq : ((g y).toBilinForm.dualBasis (g.nondegenerate y) by_basis :
        Fin (Module.finrank ℝ E) → TangentSpace I y) = fun i ↦ d i y :=
      (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate y) by_basis _).2 fun i j ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, show d i y = g.sharp y (φ i y) from rfl,
          g.apply_sharp_apply]
        simpa [φ, eq_comm] using TauCeti.Manifold.localFrameCoeff_basisAt b hy.1 i j
    rw [g.divEndo_eq_sum_dualBasis g.leviCivitaConnection Q y by_basis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hei_diff : MDiffAt (T% (e.localFrame b i)) y :=
      ((hei i y hy).contMDiffAt (hu0.mem_nhds hy)).mdifferentiableAt (by simp)
    have hQy := (hQ y).mdifferentiableAt (by simp)
    rw [congrFun hd_eq i, ← e.localFrame_apply_of_mem_baseSet b hy.1,
      g.leviCivitaConnection.hom_apply g.leviCivitaConnection hQy hei_diff (d i y)]
  refine (g.contMDiff.clm_bundle_apply hdivEndo).congr fun x ↦ ?_
  change TotalSpace.mk' (E →L[ℝ] ℝ) x _ = TotalSpace.mk' (E →L[ℝ] ℝ) x _; congr 1; ext z
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  exact (hmc.apply_divEndo_eq_divBilin g ((hQ x).mdifferentiableAt (by simp)) hUQ z).symm
theorem contMDiff_cktAssociatedOneForm
    {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (g.cktAssociatedOneForm U x)) :=
  (contMDiff_const (c := ((Module.finrank ℝ E : ℝ) + 2)⁻¹)).smul_section
    (((g.contMDiff_traceBilin hU).contMDiff_totalSpaceMk_mvfderiv (n := ∞)).add_section
      ((contMDiff_const (c := (2 : ℝ))).smul_section (g.contMDiff_divBilin_clm hU)))

section AssociatedProperties
variable {g} {u u₁ u₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
theorem IsConformalKillingTensor2With.eq_cktAssociatedOneForm
    (h : g.IsConformalKillingTensor2With u U) : u = g.cktAssociatedOneForm U := by
  funext x; ext a
  let cov := g.leviCivitaConnection
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let Q : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y := fun y ↦ (g y).inverse.comp (U y)
  have hQx : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (Q y)) x :=
    ((g.isStrong.contMDiff_inverse.clm_bundle_comp h.contMDiff) x).mdifferentiableAt (by simp)
  have hUQ (y : M) (p q : TangentSpace I y) : U y p q = g y (Q y p) q := by
    change U y p q = g y ((g y).inverse (U y p)) q
    rw [g.inverse_apply, g.apply_sharp_apply]; rfl
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hsum : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      (cov.derivBilinearTensor U x a (b i) (d i) + cov.derivBilinearTensor U x (b i) (d i) a +
        cov.derivBilinearTensor U x (d i) a (b i)) =
      ∑ i, (u x a * g x (b i) (d i) + u x (b i) * g x (d i) a + u x (d i) * g x a (b i)) :=
    Finset.sum_congr rfl fun i _ ↦ h.cyclic_deriv x a (b i) (d i)
  simp only [Finset.sum_add_distrib] at hsum
  have hterm1 : ∑ i, cov.derivBilinearTensor U x a (b i) (d i) = g.divBilin cov U x a := by
    rw [g.divBilin_eq_sum_dualBasis cov U x b a]
    exact Finset.sum_congr rfl fun i _ ↦
      congr($(cov.derivBilinearTensor_apply_comm h.isSymm a (b i)) (d i))
  have hterm2 : ∑ i, cov.derivBilinearTensor U x (b i) (d i) a =
      mvfderiv I (g.traceBilin U) x a := by
    rw [funext (g.traceBilin_eq_trace_inverse_comp U), cov.mvfderiv_trace_eq_trace_hom hQx a,
      ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
    exact Finset.sum_congr rfl fun i _ ↦
      hmc.derivBilinearTensor_eq_apply_hom hQx hUQ a (b i) (d i)
  have hdd := LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
  have hterm3 : ∑ i, cov.derivBilinearTensor U x (d i) a (b i) = g.divBilin cov U x a := by
    rw [g.divBilin_eq_sum_dualBasis cov U x d a]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdd]
  have hrhs1 : ∑ i, u x a * g x (b i) (d i) = (Module.finrank ℝ E : ℝ) * u x a := by
    have h1 (i) : g x (b i) (d i) = 1 := by
      simpa using LinearMap.BilinForm.apply_dualBasis_right (g.nondegenerate x) (g.symm x) b i i
    simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      TauCeti.finrank_tangentSpace, nsmul_eq_mul]
  have hrhs2 : ∑ i, u x (b i) * g x (d i) a = u x a := by
    have hrepr : ∑ i, g x (d i) a • b i = a := by
      conv_rhs => rw [← b.sum_repr a]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := LinearMap.BilinForm.dualBasis_repr_apply (g.nondegenerate x) d a i
      rw [hdd] at hi; rw [hi]; change g x (d i) a • b i = g x a (d i) • b i
      rw [g.apply_comm x (d i) a]
    calc ∑ i, u x (b i) * g x (d i) a = ∑ i, u x (g x (d i) a • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      _ = u x (∑ i, g x (d i) a • b i) := (map_sum (u x) _ _).symm
      _ = u x a := by rw [hrepr]
  have hrhs3 : ∑ i, u x (d i) * g x a (b i) = u x a := by
    have hrepr : ∑ i, g x a (b i) • d i = a := by
      conv_rhs => rw [← d.sum_repr a]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.BilinForm.dualBasis_repr_apply (g.nondegenerate x) b a i]; rfl
    calc ∑ i, u x (d i) * g x a (b i) = ∑ i, u x (g x a (b i) • d i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      _ = u x (∑ i, g x a (b i) • d i) := (map_sum (u x) _ _).symm
      _ = u x a := by rw [hrepr]
  rw [hterm1, hterm2, hterm3, hrhs1, hrhs2, hrhs3] at hsum
  have hpos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 2 := by positivity
  rw [cktAssociatedOneForm_apply, eq_inv_mul_iff_mul_eq₀ hpos.ne']; linarith
theorem IsConformalKillingTensor2With.associated_apply
    (h : g.IsConformalKillingTensor2With u U) (x : M) (a : TangentSpace I x) :
    u x a = (1 / ((Module.finrank ℝ E : ℝ) + 2)) *
      (mvfderiv I (g.traceBilin U) x a + 2 * g.divBilin g.leviCivitaConnection U x a) := by
  rw [h.eq_cktAssociatedOneForm, cktAssociatedOneForm_apply, one_div]
theorem IsConformalKillingTensor2With.associated_unique
    (h₁ : g.IsConformalKillingTensor2With u₁ U) (h₂ : g.IsConformalKillingTensor2With u₂ U) :
    u₁ = u₂ := h₁.eq_cktAssociatedOneForm.trans h₂.eq_cktAssociatedOneForm.symm
theorem IsConformalKillingTensor2With.contMDiff_associated
    (h : g.IsConformalKillingTensor2With u U) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (u x)) := by
  rw [h.eq_cktAssociatedOneForm]; exact g.contMDiff_cktAssociatedOneForm h.contMDiff
theorem IsConformalKillingTensor2With.congr (h : g.IsConformalKillingTensor2With u₁ U)
    (hu : ∀ x, u₁ x = u₂ x) : g.IsConformalKillingTensor2With u₂ U :=
  ⟨h.contMDiff, h.isSymm, fun x a b c ↦ by rw [h.cyclic_deriv x a b c, hu x]⟩
end AssociatedProperties

/-- `U` is a **second-order conformal Killing tensor** if `g.IsConformalKillingTensor2With u U`
for some `u`. -/
@[expose] def IsConformalKillingTensor2
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ u, g.IsConformalKillingTensor2With u U
theorem isConformalKillingTensor2_def
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsConformalKillingTensor2 U = ∃ u, g.IsConformalKillingTensor2With u U := rfl
@[simp, grind =] theorem isConformalKillingTensor2_iff
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsConformalKillingTensor2 U ↔ ∃ u, g.IsConformalKillingTensor2With u U := Iff.rfl
theorem isConformalKillingTensor2_iff_cktAssociatedOneForm
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsConformalKillingTensor2 U ↔
      g.IsConformalKillingTensor2With (g.cktAssociatedOneForm U) U := by
  rw [isConformalKillingTensor2_iff]
  exact ⟨fun ⟨_, hu⟩ ↦ hu.eq_cktAssociatedOneForm ▸ hu, fun h ↦ ⟨_, h⟩⟩
/-- `U` is a **second-order Killing tensor** (improper CKT, `u = 0`) if `U_{(ab;c)} = 0`. -/
@[expose] def IsKillingTensor2
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  g.IsConformalKillingTensor2With 0 U
theorem isKillingTensor2_def (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsKillingTensor2 U = g.IsConformalKillingTensor2With 0 U := rfl
@[grind =] theorem isKillingTensor2_iff
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsKillingTensor2 U ↔ g.IsConformalKillingTensor2With 0 U := Iff.rfl
theorem isKillingTensor2_iff_diag
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsKillingTensor2 U ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x)) ∧
        (∀ (x : M) (a b : TangentSpace I x), U x a b = U x b a) ∧
        (∀ (x : M) (v : TangentSpace I x),
          g.leviCivitaConnection.derivBilinearTensor U x v v v = 0) := by
  rw [isKillingTensor2_iff, isConformalKillingTensor2With_iff_diag]; simp
/-- `U` is a **proper second-order conformal Killing tensor** if `u ≠ 0`. -/
@[expose] def IsProperConformalKillingTensor2
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ u, g.IsConformalKillingTensor2With u U ∧ u ≠ 0
theorem isProperConformalKillingTensor2_def
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsProperConformalKillingTensor2 U = ∃ u, g.IsConformalKillingTensor2With u U ∧ u ≠ 0 := rfl
@[simp, grind =] theorem isProperConformalKillingTensor2_iff
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsProperConformalKillingTensor2 U ↔ ∃ u, g.IsConformalKillingTensor2With u U ∧ u ≠ 0 :=
  Iff.rfl
theorem isProperConformalKillingTensor2_iff_not_isKillingTensor2
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsProperConformalKillingTensor2 U ↔
      g.IsConformalKillingTensor2 U ∧ ¬ g.IsKillingTensor2 U := by
  rw [isProperConformalKillingTensor2_iff, isConformalKillingTensor2_iff, isKillingTensor2_iff]
  exact ⟨fun ⟨u, hu, hne⟩ ↦ ⟨⟨u, hu⟩, fun hk ↦ hne (hu.associated_unique hk)⟩,
    fun ⟨⟨u, hu⟩, hnk⟩ ↦ ⟨u, hu, fun h0 ↦ hnk (h0 ▸ hu)⟩⟩
/-- `U` is a **homothetic Killing tensor** with `u` if `u^{♯_g}` is a Killing vector field. -/
@[expose] def IsHomotheticKillingTensor2With (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  g.IsConformalKillingTensor2With u U ∧
    g.IsKillingField g.leviCivitaConnection (fun x ↦ g.sharp x (u x))
theorem isHomotheticKillingTensor2With_def (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsHomotheticKillingTensor2With u U = (g.IsConformalKillingTensor2With u U ∧
      g.IsKillingField g.leviCivitaConnection (fun x ↦ g.sharp x (u x))) := rfl
@[simp, grind =] theorem isHomotheticKillingTensor2With_iff
    (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsHomotheticKillingTensor2With u U ↔ g.IsConformalKillingTensor2With u U ∧
      g.IsKillingField g.leviCivitaConnection (fun x ↦ g.sharp x (u x)) := Iff.rfl
/-- `U` is a **homothetic Killing tensor** if `g.IsHomotheticKillingTensor2With u U` for some `u`.
-/
@[expose] def IsHomotheticKillingTensor2
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ u, g.IsHomotheticKillingTensor2With u U
theorem isHomotheticKillingTensor2_def
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsHomotheticKillingTensor2 U = ∃ u, g.IsHomotheticKillingTensor2With u U := rfl
@[simp, grind =] theorem isHomotheticKillingTensor2_iff
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsHomotheticKillingTensor2 U ↔ ∃ u, g.IsHomotheticKillingTensor2With u U := Iff.rfl
/-- `U` is a **trace-free second-order CKT** with `u` if `tr_g(U) = 0` everywhere. -/
@[expose] def IsTraceFreeConformalKillingTensor2With (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  g.IsConformalKillingTensor2With u U ∧ ∀ x, g.traceBilin U x = 0
theorem isTraceFreeConformalKillingTensor2With_def (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsTraceFreeConformalKillingTensor2With u U =
      (g.IsConformalKillingTensor2With u U ∧ ∀ x, g.traceBilin U x = 0) := rfl
@[simp, grind =] theorem isTraceFreeConformalKillingTensor2With_iff
    (u : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsTraceFreeConformalKillingTensor2With u U ↔
      g.IsConformalKillingTensor2With u U ∧ ∀ x, g.traceBilin U x = 0 := Iff.rfl
/-- `U` is a **trace-free second-order conformal Killing tensor** if `tr_g(U) = 0`. -/
@[expose] def IsTraceFreeConformalKillingTensor2
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ u, g.IsTraceFreeConformalKillingTensor2With u U
theorem isTraceFreeConformalKillingTensor2_def
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsTraceFreeConformalKillingTensor2 U = ∃ u, g.IsTraceFreeConformalKillingTensor2With u U :=
  rfl
@[simp, grind =] theorem isTraceFreeConformalKillingTensor2_iff
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsTraceFreeConformalKillingTensor2 U ↔ ∃ u, g.IsTraceFreeConformalKillingTensor2With u U :=
  Iff.rfl
/-- `U` is a **gradient-type second-order CKT** with potential `f` (`f ∈ C^∞`, `u = df`). -/
@[expose] def IsGradientConformalKillingTensor2With (f : M → ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧ g.IsConformalKillingTensor2With (fun x ↦ mvfderiv I f x) U
theorem isGradientConformalKillingTensor2With_def (f : M → ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsGradientConformalKillingTensor2With f U = (ContMDiff I 𝓘(ℝ) ∞ f ∧
      g.IsConformalKillingTensor2With (fun x ↦ mvfderiv I f x) U) := rfl
@[simp, grind =] theorem isGradientConformalKillingTensor2With_iff (f : M → ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsGradientConformalKillingTensor2With f U ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ g.IsConformalKillingTensor2With (fun x ↦ mvfderiv I f x) U :=
  Iff.rfl
/-- `U` is a **gradient-type second-order CKT** if `u = df` for some `C^∞` potential `f`. -/
@[expose] def IsGradientConformalKillingTensor2
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ f, g.IsGradientConformalKillingTensor2With f U
theorem isGradientConformalKillingTensor2_def
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsGradientConformalKillingTensor2 U =
      ∃ f, g.IsGradientConformalKillingTensor2With f U := rfl
@[simp, grind =] theorem isGradientConformalKillingTensor2_iff
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsGradientConformalKillingTensor2 U ↔ ∃ f, g.IsGradientConformalKillingTensor2With f U :=
  Iff.rfl
theorem IsTraceFreeConformalKillingTensor2With.associated_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : g.IsTraceFreeConformalKillingTensor2With u U) (x : M) (a : TangentSpace I x) :
    u x a = (2 / ((Module.finrank ℝ E : ℝ) + 2)) * g.divBilin g.leviCivitaConnection U x a := by
  rw [g.isTraceFreeConformalKillingTensor2With_iff] at h
  have htr : g.traceBilin U = fun _ ↦ (0 : ℝ) := funext h.2
  rw [h.1.associated_apply x a, htr, mvfderiv_const, _root_.zero_apply, zero_add]; ring
theorem IsKillingTensor2.isHomotheticKillingTensor2
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (h : g.IsKillingTensor2 U) :
    g.IsHomotheticKillingTensor2 U := by
  rw [g.isHomotheticKillingTensor2_iff]
  refine ⟨0, (g.isHomotheticKillingTensor2With_iff 0 U).2 ⟨(g.isKillingTensor2_iff U).1 h, ?_⟩⟩
  have hzero : (fun x : M ↦ g.sharp x ((0 : (y : M) → TangentSpace I y →L[ℝ] ℝ) x)) = 0 :=
    funext fun x ↦ map_zero (g.sharp x)
  rw [hzero]; exact g.isKillingField_zero g.leviCivitaConnection

end ConformalKillingTensors

/-! ### 4. Algebraic Closure, Reducible Constructions, and Minkowski Spacetime Witnesses -/

section ConstructionsAndWitnesses
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
omit [FiniteDimensional ℝ E] in
private theorem mdiff_pair_of_contMDiff_bilin
    {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x))) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ U y (σ y) (τ y)) x := fun _ _ hσ hτ ↦ by
  simpa [mdifferentiableAt_section_iff] using
    ((hU x).mdifferentiableAt (by simp)).clm_bundle_apply₂ hσ hτ
private theorem derivBilinearTensor_add_diag
    {U₁ U₂ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h₁ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U₁ x)))
    (h₂ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U₂ x)))
    (x : M) (v : TangentSpace I x) :
    g.leviCivitaConnection.derivBilinearTensor (U₁ + U₂) x v v v =
      g.leviCivitaConnection.derivBilinearTensor U₁ x v v v +
        g.leviCivitaConnection.derivBilinearTensor U₂ x v v v := by
  let cov := g.leviCivitaConnection; let V := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  rw [cov.derivBilinearTensor_apply_eq_extend
      (mdiff_pair_of_contMDiff_bilin (h₁.add_section h₂) x),
    cov.derivBilinearTensor_apply_eq_extend (mdiff_pair_of_contMDiff_bilin h₁ x),
    cov.derivBilinearTensor_apply_eq_extend (mdiff_pair_of_contMDiff_bilin h₂ x)]
  have hsum : (fun y ↦ (U₁ + U₂) y (V y) (V y)) =
      (fun y ↦ U₁ y (V y) (V y)) + fun y ↦ U₂ y (V y) (V y) := by funext y; simp
  rw [hsum, mvfderiv_add (mdiff_pair_of_contMDiff_bilin h₁ x hV hV)
    (mdiff_pair_of_contMDiff_bilin h₂ x hV hV)]
  simp only [Pi.add_apply, _root_.add_apply]; ring
private theorem derivBilinearTensor_const_smul_diag (c : ℝ)
    {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (U x))) (x : M) (v : TangentSpace I x) :
    g.leviCivitaConnection.derivBilinearTensor (c • U) x v v v =
      c * g.leviCivitaConnection.derivBilinearTensor U x v v v := by
  have hcU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((c • U) x)) :=
    (contMDiff_const (c := c)).smul_section hU
  let cov := g.leviCivitaConnection; let V := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  rw [cov.derivBilinearTensor_apply_eq_extend (mdiff_pair_of_contMDiff_bilin hcU x),
    cov.derivBilinearTensor_apply_eq_extend (mdiff_pair_of_contMDiff_bilin hU x)]
  have hsmul : (fun y ↦ (c • U) y (V y) (V y)) = (fun _ ↦ c) * fun y ↦ U y (V y) (V y) := by
    funext y; simp
  rw [hsmul, mvfderiv_mul mdifferentiableAt_const (mdiff_pair_of_contMDiff_bilin hU x hV hV)]
  simp only [mvfderiv_const, Pi.smul_apply, _root_.add_apply, _root_.smul_apply,
    _root_.zero_apply, smul_eq_mul, mul_zero, add_zero]; ring
theorem isConformalKillingTensor2With_zero :
    g.IsConformalKillingTensor2With 0
      (0 : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  have hz : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((0 : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x)) :=
    Bundle.contMDiff_zeroSection ℝ _
  rw [isConformalKillingTensor2With_iff_diag]; refine ⟨hz, fun _ _ _ ↦ rfl, fun x v ↦ ?_⟩
  have hconst : (fun y ↦ (0 : (z : M) → TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y
      (extend E v y) (extend E v y)) = fun _ ↦ (0 : ℝ) := by funext y; simp
  rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend
    (mdiff_pair_of_contMDiff_bilin hz x), hconst, mvfderiv_const]; simp
theorem isKillingTensor2_zero :
    g.IsKillingTensor2 (0 : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  (g.isKillingTensor2_iff 0).2 g.isConformalKillingTensor2With_zero

section AlgebraicClosure
variable {g} {u u₁ u₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {U U₁ U₂ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
theorem IsConformalKillingTensor2With.const_smul
    (h : g.IsConformalKillingTensor2With u U) (c : ℝ) :
    g.IsConformalKillingTensor2With (c • u) (c • U) := by
  rw [isConformalKillingTensor2With_iff_diag] at h ⊢
  refine ⟨(contMDiff_const (c := c)).smul_section h.1, fun x a b ↦ by simp [h.2.1 x a b],
    fun x v ↦ ?_⟩
  rw [derivBilinearTensor_const_smul_diag g c h.1 x v, h.2.2 x v]
  simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul, mul_assoc]
theorem IsConformalKillingTensor2With.neg (h : g.IsConformalKillingTensor2With u U) :
    g.IsConformalKillingTensor2With (-u) (-U) := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℝ)
theorem IsConformalKillingTensor2With.add (h₁ : g.IsConformalKillingTensor2With u₁ U₁)
    (h₂ : g.IsConformalKillingTensor2With u₂ U₂) :
    g.IsConformalKillingTensor2With (u₁ + u₂) (U₁ + U₂) := by
  rw [isConformalKillingTensor2With_iff_diag] at h₁ h₂ ⊢
  refine ⟨h₁.1.add_section h₂.1, fun x a b ↦ by simp [h₁.2.1 x a b, h₂.2.1 x a b], fun x v ↦ ?_⟩
  rw [derivBilinearTensor_add_diag g h₁.1 h₂.1 x v, h₁.2.2 x v, h₂.2.2 x v]
  simp only [Pi.add_apply, _root_.add_apply, add_mul]
theorem IsConformalKillingTensor2With.sub (h₁ : g.IsConformalKillingTensor2With u₁ U₁)
    (h₂ : g.IsConformalKillingTensor2With u₂ U₂) :
    g.IsConformalKillingTensor2With (u₁ - u₂) (U₁ - U₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem IsKillingTensor2.const_smul (h : g.IsKillingTensor2 U) (c : ℝ) :
    g.IsKillingTensor2 (c • U) := by
  rw [g.isKillingTensor2_iff] at h ⊢; simpa only [smul_zero] using h.const_smul c
theorem IsKillingTensor2.neg (h : g.IsKillingTensor2 U) : g.IsKillingTensor2 (-U) := by
  rw [g.isKillingTensor2_iff] at h ⊢; simpa only [neg_zero] using h.neg
theorem IsKillingTensor2.add (h₁ : g.IsKillingTensor2 U₁) (h₂ : g.IsKillingTensor2 U₂) :
    g.IsKillingTensor2 (U₁ + U₂) := by
  rw [g.isKillingTensor2_iff] at h₁ h₂ ⊢; simpa only [add_zero] using h₁.add h₂
theorem IsKillingTensor2.sub (h₁ : g.IsKillingTensor2 U₁) (h₂ : g.IsKillingTensor2 U₂) :
    g.IsKillingTensor2 (U₁ - U₂) := by
  rw [g.isKillingTensor2_iff] at h₁ h₂ ⊢; simpa only [sub_zero] using h₁.sub h₂
end AlgebraicClosure

theorem isConformalKillingTensor2With_finset_sum {κ : Type*} (s : Finset κ)
    {u : κ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {U : κ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ i ∈ s, g.IsConformalKillingTensor2With (u i) (U i)) :
    g.IsConformalKillingTensor2With (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, U i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact g.isConformalKillingTensor2With_zero
  | @insert a s ha ih =>
      have hsum := (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      have h1 : (fun x ↦ ∑ i ∈ insert a s, u i x) = u a + fun x ↦ ∑ i ∈ s, u i x :=
        funext fun _ ↦ Finset.sum_insert ha
      have h2 : (fun x ↦ ∑ i ∈ insert a s, U i x) = U a + fun x ↦ ∑ i ∈ s, U i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rwa [h1, h2]
theorem isKillingTensor2_finset_sum {κ : Type*} (s : Finset κ)
    {U : κ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ i ∈ s, g.IsKillingTensor2 (U i)) :
    g.IsKillingTensor2 (fun x ↦ ∑ i ∈ s, U i x) := by
  rw [g.isKillingTensor2_iff]
  exact (g.isConformalKillingTensor2With_finset_sum s (u := fun _ ↦ 0)
    (fun i hi ↦ (g.isKillingTensor2_iff _).1 (h i hi))).congr fun _ ↦ by simp
theorem isConformalKillingTensor2With_smul_metric {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    g.IsConformalKillingTensor2With (fun x ↦ mvfderiv I f x) (fun x ↦ f x • g x) := by
  have hfg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (f x • g x)) := hf.smul_section g.contMDiff
  rw [isConformalKillingTensor2With_iff_diag]
  refine ⟨hfg, fun x a b ↦ by simp [g.apply_comm x a b], fun x v ↦ ?_⟩
  let V := extend E v; have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend
    (mdiff_pair_of_contMDiff_bilin hfg x)]
  have hfun : (fun y ↦ (f y • g y) (V y) (V y)) = f * fun y ↦ g y (V y) (V y) := rfl
  rw [hfun, mvfderiv_mul ((hf x).mdifferentiableAt (by simp))
      (g.mdifferentiableAt_apply (by simp) hV hV),
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hV hV v
  simp only [V, extend_apply_self, _root_.smul_apply, smul_eq_mul] at hm ⊢; rw [hm]; ring
theorem isGradientConformalKillingTensor2With_smul_metric {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    g.IsGradientConformalKillingTensor2With f (fun x ↦ f x • g x) :=
  (g.isGradientConformalKillingTensor2With_iff f _).2
    ⟨hf, g.isConformalKillingTensor2With_smul_metric hf⟩
theorem isKillingTensor2_const_smul_metric (c : ℝ) : g.IsKillingTensor2 (fun x ↦ c • g x) := by
  rw [g.isKillingTensor2_iff]
  refine (g.isConformalKillingTensor2With_smul_metric (contMDiff_const (c := c))).congr fun x ↦ ?_
  rw [mvfderiv_const]; rfl
theorem isKillingTensor2_metric : g.IsKillingTensor2 g := by
  simpa only [one_smul] using g.isKillingTensor2_const_smul_metric 1
theorem IsConformalKillingTensor2With.add_smul_metric
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {u : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hU : g.IsConformalKillingTensor2With u U) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    g.IsConformalKillingTensor2With (fun x ↦ u x + mvfderiv I f x)
      (fun x ↦ U x + f x • g x) := hU.add (g.isConformalKillingTensor2With_smul_metric hf)
theorem IsGradientConformalKillingTensor2With.isKillingTensor2_sub_smul_metric
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {f : M → ℝ}
    {U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hU : g.IsGradientConformalKillingTensor2With f U) :
    g.IsKillingTensor2 (fun x ↦ U x - f x • g x) := by
  rw [g.isGradientConformalKillingTensor2With_iff] at hU; rw [g.isKillingTensor2_iff]
  exact (hU.2.sub (g.isConformalKillingTensor2With_smul_metric hU.1)).congr fun x ↦
    sub_self (mvfderiv I f x)
theorem isGradientConformalKillingTensor2With_iff_exists_isKillingTensor2 (f : M → ℝ)
    (U : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    g.IsGradientConformalKillingTensor2With f U ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∃ K, g.IsKillingTensor2 K ∧ U = fun x ↦ K x + f x • g x := by
  refine ⟨fun h ↦ ⟨((g.isGradientConformalKillingTensor2With_iff f U).1 h).1,
      fun x ↦ U x - f x • g x, h.isKillingTensor2_sub_smul_metric,
      funext fun x ↦ (sub_add_cancel (U x) (f x • g x)).symm⟩,
    fun ⟨hf, K, hK, hU⟩ ↦ (g.isGradientConformalKillingTensor2With_iff f U).2 ⟨hf, ?_⟩⟩
  subst hU; exact (((g.isKillingTensor2_iff K).1 hK).add_smul_metric hf).congr fun _ ↦ zero_add _
theorem isConformalKillingTensor2With_symmProductOneForm
    {ψX ψY : M → ℝ} {X Y : Π x : M, TangentSpace I x}
    (hX : g.IsConformalKillingFieldWith ψX X) (hY : g.IsConformalKillingFieldWith ψY Y) :
    g.IsConformalKillingTensor2With (fun x ↦ ψX x • g x (Y x) + ψY x • g x (X x))
      (symmProductOneForm (fun y ↦ g y (X y)) (fun y ↦ g y (Y y))) := by
  have hprod := contMDiff_symmProductOneForm (g.contMDiff.clm_bundle_apply hX.contMDiff)
    (g.contMDiff.clm_bundle_apply hY.contMDiff)
  rw [isConformalKillingTensor2With_iff_diag]
  refine ⟨hprod, symmProductOneForm_comm _ _, fun x v ↦ ?_⟩
  let V := extend E v; have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hXx : MDiffAt (T% X) x := (hX.contMDiff x).mdifferentiableAt (by simp)
  have hYx : MDiffAt (T% Y) x := (hY.contMDiff x).mdifferentiableAt (by simp)
  rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend
    (mdiff_pair_of_contMDiff_bilin hprod x)]
  have hfun : (fun y ↦ symmProductOneForm (fun z ↦ g z (X z)) (fun z ↦ g z (Y z)) y (V y) (V y)) =
      (fun y ↦ g y (X y) (V y)) * fun y ↦ g y (Y y) (V y) := by
    funext y; simp only [Pi.mul_apply, symmProductOneForm_apply]; ring
  rw [hfun, mvfderiv_mul (g.mdifferentiableAt_apply (by simp) hXx hV)
      (g.mdifferentiableAt_apply (by simp) hYx hV),
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hXx hV v,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hYx hV v]
  simp only [V, extend_apply_self, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    symmProductOneForm_apply, hX.apply_leviCivitaConnection_self x v,
    hY.apply_leviCivitaConnection_self x v]; ring
theorem isKillingTensor2_symmProductOneForm_of_isKillingField {X Y : Π x : M, TangentSpace I x}
    (hX_smooth : CMDiff ∞ (T% X)) (hX : g.IsKillingField g.leviCivitaConnection X)
    (hY_smooth : CMDiff ∞ (T% Y)) (hY : g.IsKillingField g.leviCivitaConnection Y) :
    g.IsKillingTensor2 (symmProductOneForm (fun y ↦ g y (X y)) (fun y ↦ g y (Y y))) := by
  rw [g.isKillingTensor2_iff]
  exact (g.isConformalKillingTensor2With_symmProductOneForm
    ((g.isConformalKillingFieldWith_zero_iff X).2 ⟨hX_smooth, hX⟩)
    ((g.isConformalKillingFieldWith_zero_iff Y).2 ⟨hY_smooth, hY⟩)).congr fun _ ↦ by simp
theorem isConformalKillingTensor2With_smul_metric_add_sum {κ : Type*} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (s : Finset κ) (c : κ → κ → ℝ) (ψ : κ → M → ℝ)
    (X : κ → Π x : M, TangentSpace I x)
    (hX : ∀ i ∈ s, g.IsConformalKillingFieldWith (ψ i) (X i)) :
    g.IsConformalKillingTensor2With
      (fun x ↦ mvfderiv I f x +
        ∑ i ∈ s, ∑ j ∈ s, c i j • (ψ i x • g x (X j x) + ψ j x • g x (X i x)))
      (fun x ↦ f x • g x + ∑ i ∈ s, ∑ j ∈ s,
        c i j • symmProductOneForm (fun y ↦ g y (X i y)) (fun y ↦ g y (X j y)) x) :=
  (g.isConformalKillingTensor2With_smul_metric hf).add
    (g.isConformalKillingTensor2With_finset_sum s fun i hi ↦
      g.isConformalKillingTensor2With_finset_sum s fun j hj ↦
        (g.isConformalKillingTensor2With_symmProductOneForm (hX i hi) (hX j hj)).const_smul
          (c i j))
theorem isConformalKillingTensor2With_smul_metric_add_sum_pairs {κ : Type*} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (pairs : Finset (κ × κ)) (c : κ × κ → ℝ) (ψ : κ → M → ℝ)
    (X : κ → Π x : M, TangentSpace I x)
    (hX : ∀ p ∈ pairs, g.IsConformalKillingFieldWith (ψ p.1) (X p.1) ∧
      g.IsConformalKillingFieldWith (ψ p.2) (X p.2)) :
    g.IsConformalKillingTensor2With
      (fun x ↦ mvfderiv I f x +
        ∑ p ∈ pairs, c p • (ψ p.1 x • g x (X p.2 x) + ψ p.2 x • g x (X p.1 x)))
      (fun x ↦ f x • g x + ∑ p ∈ pairs,
        c p • symmProductOneForm (fun y ↦ g y (X p.1 y)) (fun y ↦ g y (X p.2 y)) x) :=
  (g.isConformalKillingTensor2With_smul_metric hf).add
    (g.isConformalKillingTensor2With_finset_sum pairs fun p hp ↦
      (g.isConformalKillingTensor2With_symmProductOneForm
        (hX p hp).1 (hX p hp).2).const_smul (c p))

end ConstructionsAndWitnesses

/-! ### 5. Four-Dimensional Lorentzian Minkowski Spacetime Witnesses -/

section MinkowskiWitnesses
private theorem leviCivitaConnection_minkowskiMetric4_eq_fderiv
    {W : (y : EuclideanSpace ℝ (Fin 4)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hW : DifferentiableAt ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    TauCeti.Manifold.minkowskiMetric4.leviCivitaConnection W x u =
      (fderiv ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x
        (NormedSpace.fromTangentSpace x u) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) := by
  have hmdiff : MDiffAt (T% W) x := mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hW
  rw [TauCeti.Manifold.minkowskiMetric4_def,
    TauCeti.Manifold.leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmdiff u]
  exact leviCivitaConnection_eq_fderiv_model_space (x := x) hW (NormedSpace.fromTangentSpace x u)
theorem isHomotheticFieldWith_minkowskiMetric4_id :
    TauCeti.Manifold.minkowskiMetric4.IsHomotheticFieldWith 1
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        (x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)) := by
  let X : (y : EuclideanSpace ℝ (Fin 4)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun x ↦ x
  refine (TauCeti.Manifold.minkowskiMetric4.isHomotheticFieldWith_iff 1 X).2
    ((TauCeti.Manifold.minkowskiMetric4.isConformalKillingFieldWith_iff_self _ X).2
      ⟨contMDiff_vectorSpace_iff_contDiff.2 contDiff_id, fun x u ↦ ?_⟩)
  have hcov := leviCivitaConnection_minkowskiMetric4_eq_fderiv (W := X) differentiableAt_id u
  have hid : fderiv ℝ (X : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := (hasFDerivAt_id x).fderiv
  rw [hcov, hid, ContinuousLinearMap.id_apply, one_mul]; rfl
theorem isConformalKillingFieldWith_minkowskiMetric4_const (w : EuclideanSpace ℝ (Fin 4)) :
    TauCeti.Manifold.minkowskiMetric4.IsConformalKillingFieldWith 0
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)) := by
  let X : (y : EuclideanSpace ℝ (Fin 4)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun _ ↦ w
  have hX_eq : (X : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = Function.const _ w :=
    rfl
  refine (TauCeti.Manifold.minkowskiMetric4.isConformalKillingFieldWith_iff_self 0 X).2
    ⟨contMDiff_vectorSpace_iff_contDiff.2 contDiff_const, fun x u ↦ ?_⟩
  have hcov := leviCivitaConnection_minkowskiMetric4_eq_fderiv (W := X)
    (hX_eq ▸ differentiableAt_const w) u
  have hf : fderiv ℝ (X : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x = 0 := by
    rw [hX_eq]; exact congrFun (fderiv_const w) x
  rw [hcov, hf]; simp only [_root_.zero_apply, Pi.zero_apply, zero_mul]
  exact DFunLike.congr_fun (map_zero (TauCeti.Manifold.minkowskiMetric4 x)) u
theorem isProperConformalKillingTensor2_minkowskiMetric4_symmProduct :
    let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
    TauCeti.Manifold.minkowskiMetric4.IsProperConformalKillingTensor2
      (symmProductOneForm
        (fun y ↦ TauCeti.Manifold.minkowskiMetric4 y
          (y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y))
        (fun y ↦ TauCeti.Manifold.minkowskiMetric4 y
          (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y))) := by
  intro e0
  have hckt := TauCeti.Manifold.minkowskiMetric4.isConformalKillingTensor2With_symmProductOneForm
    isHomotheticFieldWith_minkowskiMetric4_id.isConformalKillingFieldWith
    (isConformalKillingFieldWith_minkowskiMetric4_const e0)
  rw [TauCeti.Manifold.minkowskiMetric4.isProperConformalKillingTensor2_iff]
  refine ⟨_, hckt, fun hu0 ↦ ?_⟩
  let x0 : EuclideanSpace ℝ (Fin 4) := 0
  let v0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0 := e0
  have hval : ((1 : ℝ) • TauCeti.Manifold.minkowskiMetric4 x0
      (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0) +
      (0 : EuclideanSpace ℝ (Fin 4) → ℝ) x0 • TauCeti.Manifold.minkowskiMetric4 x0
        (x0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0)) v0 = 0 :=
    congr($(congrFun hu0 x0) v0)
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, one_smul, Pi.zero_apply, zero_smul,
    add_zero] at hval
  change TauCeti.Manifold.minkowskiMetric4 x0 v0 v0 = 0 at hval
  rw [TauCeti.Manifold.minkowskiMetric4_apply, TauCeti.Manifold.minkowskiBilin4CLM_apply] at hval
  have hv0 : NormedSpace.fromTangentSpace x0 v0 = e0 := rfl
  rw [hv0] at hval; simp [e0] at hval
theorem isProperConformalKillingTensor2_minkowskiMetric4_smul_time :
    TauCeti.Manifold.minkowskiMetric4.IsProperConformalKillingTensor2
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 • TauCeti.Manifold.minkowskiMetric4 x) := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contMDiff
  have hckt := TauCeti.Manifold.minkowskiMetric4.isConformalKillingTensor2With_smul_metric hf
  rw [TauCeti.Manifold.minkowskiMetric4.isProperConformalKillingTensor2_iff]
  refine ⟨_, hckt, fun hu0 ↦ ?_⟩
  let x0 : EuclideanSpace ℝ (Fin 4) := 0
  let v0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x0 := EuclideanSpace.basisFun (Fin 4) ℝ 0
  have hval : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0)
      x0 v0 = 0 := congr($(congrFun hu0 x0) v0)
  have hproj : (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) := rfl
  rw [mvfderiv_eq_fderiv, hproj, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.fderiv]
    at hval
  have hv0 : NormedSpace.fromTangentSpace x0 v0 = EuclideanSpace.basisFun (Fin 4) ℝ 0 := rfl
  change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (NormedSpace.fromTangentSpace x0 v0) = 0
    at hval
  rw [hv0] at hval; simp [EuclideanSpace.proj] at hval
theorem exists_isProperConformalKillingTensor2_minkowskiMetric4 :
    ∃ U, TauCeti.Manifold.minkowskiMetric4.IsProperConformalKillingTensor2 U :=
  ⟨_, isProperConformalKillingTensor2_minkowskiMetric4_symmProduct⟩

end MinkowskiWitnesses

end TauCeti.Manifold.ContMDiffNondegenerateMetric
