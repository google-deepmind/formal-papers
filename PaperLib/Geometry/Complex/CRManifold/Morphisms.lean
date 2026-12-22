module

public import PaperLib.Geometry.Complex.CRManifold.Defs
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Legendrian Curves, Complexified Differentials, and CR Morphisms

Morphism and curve theory for Cauchy–Riemann (CR) manifolds: conjugate `(0, 1)`-distributions
`CRStructure.conjDist`, Legendrian curves `IsLegendrianCurveOn`, complexified differentials
`complexMfderiv` and their chain rule and conjugation symmetry, complexified differential
equivalences and inverse formulas for local, global, and partial diffeomorphisms, CR maps
`IsCRMapOn` and `IsCRMap`, preservation of conjugate and real distributions and Legendrian curves,
automatic CR inverse theorems in equal CR dimension, and bundled `C^m` CR diffeomorphisms
`CRDiffeomorph`.

## Main declarations

- `CRManifold.CRStructure.conjDist`, `CRManifold.CRStructure.finrank_conjDist`,
  `CRManifold.IsLegendrianCurveOn`, `CRManifold.IsLegendrianCurveOn.mono`,
  `CRManifold.isLegendrianCurveOn_const`.
- `CRManifold.complexMfderiv`, `CRManifold.complexMfderiv_tmul`, `CRManifold.complexMfderiv_id`,
  `CRManifold.complexMfderiv_comp`, `CRManifold.tmulConj_complexMfderiv`,
  `CRManifold.complexDirDeriv_comp`.
- `IsLocalDiffeomorphAt.complexMfderivLinearEquiv`,
  `IsLocalDiffeomorphAt.bijective_complexMfderiv`, `Diffeomorph.complexMfderivLinearEquiv`,
  `Diffeomorph.bijective_complexMfderiv`,
  `Diffeomorph.complexMfderiv_symm_apply_complexMfderiv_apply`,
  `PartialDiffeomorph.bijective_complexMfderiv`,
  `PartialDiffeomorph.complexMfderiv_symm_apply_complexMfderiv_apply`.
- `CRManifold.IsCRMapOn`, `CRManifold.IsCRMap`, `CRManifold.isCRMap_id`,
  `CRManifold.IsCRMapOn.comp`, `CRManifold.IsCRMap.comp`, `CRManifold.IsCRMapOn.map_conjDist_le`,
  `CRManifold.IsCRMapOn.map_realDistribution_le`,
  `CRManifold.IsCRMapOn.isLegendrianCurveOn_comp`.
- `Diffeomorph.map_dist_eq_of_isCRMap`, `Diffeomorph.isCRMap_symm`,
  `PartialDiffeomorph.map_dist_eq_of_isCRMapOn`, `PartialDiffeomorph.isCRMapOn_symm`,
  `CRManifold.CRDiffeomorph`, `CRManifold.CRDiffeomorph.ofIsCRMap`.

## References

* Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the Heisenberg
  group*, arXiv:2012.02694 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold TensorProduct Topology

namespace CRManifold

/-! ### 1. Conjugate CR distribution and Legendrian curves -/

section Legendrian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {k : ℕ∞ω} {n : ℕ}

namespace CRStructure

/-- Every fiber `V.dist x` of a CR structure is finite-dimensional over `ℂ`. -/
instance instModuleFiniteDist (V : CRStructure I M k n) (x : M) : Module.Finite ℂ (V.dist x) := by
  obtain ⟨U, -, hx, Z, -, -, hli, hspan⟩ := V.exists_local_frame x
  exact Module.Finite.of_basis
    ((Module.Basis.span (hli x hx)).map (LinearEquiv.ofEq _ _ (hspan x hx)))

/-- The **conjugate `(0, 1)`-distribution** `V̄_x = conjSubmodule (V.dist x)` of a CR structure. -/
def conjDist (V : CRStructure I M k n) (x : M) : Submodule ℂ (ℂ ⊗[ℝ] TangentSpace I x) :=
  conjSubmodule (V.dist x)

/-- Definitional formula for `CRManifold.CRStructure.conjDist`. -/
theorem conjDist_def (V : CRStructure I M k n) (x : M) : V.conjDist x = conjSubmodule (V.dist x) :=
  (rfl)

@[simp, grind =]
theorem mem_conjDist_iff {V : CRStructure I M k n} {x : M} {z : ℂ ⊗[ℝ] TangentSpace I x} :
    z ∈ V.conjDist x ↔ tmulConj (TangentSpace I x) z ∈ V.dist x := by
  rw [conjDist_def, mem_conjSubmodule_iff]

@[simp]
theorem finrank_conjDist (V : CRStructure I M k n) (x : M) : Module.finrank ℂ (V.conjDist x) = n :=
  by rw [conjDist_def, finrank_conjSubmodule, V.finrank_eq x]

@[simp]
theorem conjSubmodule_conjDist (V : CRStructure I M k n) (x : M) :
    conjSubmodule (V.conjDist x) = V.dist x := by rw [conjDist_def, conjSubmodule_conjSubmodule]

/-- Pointwise CR transversality `V_x ∩ V̄_x = {0}` written with `V.conjDist`. -/
theorem disjoint_dist_conjDist (V : CRStructure I M k n) (x : M) :
    Disjoint (V.dist x) (V.conjDist x) := V.disjoint_conj x

/-- Every conjugate fiber `V.conjDist x` of a CR structure is finite-dimensional over `ℂ`. -/
instance instModuleFiniteConjDist (V : CRStructure I M k n) (x : M) :
    Module.Finite ℂ (V.conjDist x) := by rw [conjDist_def]; infer_instance

end CRStructure

variable (I) in
/-- A curve `γ : ℝ → M` is **Legendrian on `s ⊆ ℝ`** with respect to `V` when `γ` is `C^1` on `s`
and `dγ_t(1) ∈ V.realDistribution (γ t)` for every `t ∈ s`. -/
def IsLegendrianCurveOn (V : CRStructure I M k n) (s : Set ℝ) (γ : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s ∧ ∀ t ∈ s, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ∈ V.realDistribution (γ t)

/-- Definitional formula for `CRManifold.IsLegendrianCurveOn`. -/
theorem isLegendrianCurveOn_def (V : CRStructure I M k n) (s : Set ℝ) (γ : ℝ → M) :
    IsLegendrianCurveOn I V s γ = (ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s ∧
      ∀ t ∈ s, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ∈ V.realDistribution (γ t)) := (rfl)

@[simp, grind =]
theorem isLegendrianCurveOn_iff {V : CRStructure I M k n} {s : Set ℝ} {γ : ℝ → M} :
    IsLegendrianCurveOn I V s γ ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s ∧
      ∀ t ∈ s, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ∈ V.realDistribution (γ t) := Iff.rfl

/-- Subset monotonicity of `IsLegendrianCurveOn`. -/
theorem IsLegendrianCurveOn.mono {V : CRStructure I M k n} {s₁ s₂ : Set ℝ} {γ : ℝ → M}
    (hγ : IsLegendrianCurveOn I V s₂ γ) (hs : s₁ ⊆ s₂) : IsLegendrianCurveOn I V s₁ γ :=
  ⟨hγ.1.mono hs, fun t ht ↦ hγ.2 t (hs ht)⟩

/-- Constant curves are Legendrian on every subset `s ⊆ ℝ`. -/
theorem isLegendrianCurveOn_const (V : CRStructure I M k n) (s : Set ℝ) (x₀ : M) :
    IsLegendrianCurveOn I V s (fun _ ↦ x₀) :=
  ⟨contMDiffOn_const, fun _ _ ↦ by rw [mfderiv_const]; exact (V.realDistribution x₀).zero_mem⟩

end Legendrian

/-! ### 2. Complexified differential `complexMfderiv` -/

section ComplexMfderiv

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] [TopologicalSpace M''] [ChartedSpace H'' M'']

/-- The **complexified differential**
`df_{ℂ,x} = id_ℂ ⊗ df_x : ℂ ⊗[ℝ] TangentSpace I x →ₗ[ℂ] ℂ ⊗[ℝ] TangentSpace I' (f x)`. -/
def complexMfderiv (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (x : M) : (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I' (f x)) :=
  (mfderiv I I' f x).toLinearMap.baseChange ℂ

/-- Definitional formula for `CRManifold.complexMfderiv`. -/
theorem complexMfderiv_def (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (x : M) :
    complexMfderiv I I' f x = (mfderiv I I' f x).toLinearMap.baseChange ℂ := (rfl)

@[simp, grind =]
theorem complexMfderiv_tmul (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (x : M) (c : ℂ) (v : TangentSpace I x) :
    complexMfderiv I I' f x (c ⊗ₜ[ℝ] v) = c ⊗ₜ[ℝ] mfderiv I I' f x v := (rfl)

/-- The complexified differential of the identity map is the identity `ℂ`-linear map. -/
@[simp]
theorem complexMfderiv_id (I : ModelWithCorners ℝ E H) (x : M) :
    complexMfderiv I I (@id M) x = LinearMap.id := by
  rw [complexMfderiv_def, mfderiv_id]; exact LinearMap.baseChange_id

/-- Chain rule `d(g ∘ f)_{ℂ,x} = dg_{ℂ,f(x)} ∘ df_{ℂ,x}` for complexified differentials. -/
theorem complexMfderiv_comp (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (I'' : ModelWithCorners ℝ E'' H'') {g : M' → M''} {f : M → M'} {x : M}
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x) :
    complexMfderiv I I'' (g ∘ f) x =
      (complexMfderiv I' I'' g (f x)).comp (complexMfderiv I I' f x) := by
  rw [complexMfderiv_def, complexMfderiv_def, complexMfderiv_def, mfderiv_comp x hg hf,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.baseChange_comp]

/-- The complexified differential commutes with tensor conjugation `TauCeti.tmulConj`. -/
theorem tmulConj_complexMfderiv (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (x : M) (w : ℂ ⊗[ℝ] TangentSpace I x) :
    tmulConj (TangentSpace I' (f x)) (complexMfderiv I I' f x w) =
      complexMfderiv I I' f x (tmulConj (TangentSpace I x) w) := by
  rw [complexMfderiv_def]; exact tmulConj_baseChange (mfderiv I I' f x).toLinearMap w

@[simp]
theorem realPart_complexMfderiv (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (x : M) (w : ℂ ⊗[ℝ] TangentSpace I x) :
    realPart (TangentSpace I' (f x)) (complexMfderiv I I' f x w) =
      mfderiv I I' f x (realPart (TangentSpace I x) w) := by
  rw [complexMfderiv_def, realPart_baseChange, ContinuousLinearMap.coe_coe]

@[simp]
theorem imaginaryPart_complexMfderiv (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (x : M) (w : ℂ ⊗[ℝ] TangentSpace I x) :
    imaginaryPart (TangentSpace I' (f x)) (complexMfderiv I I' f x w) =
      mfderiv I I' f x (imaginaryPart (TangentSpace I x) w) := by
  rw [complexMfderiv_def, imaginaryPart_baseChange, ContinuousLinearMap.coe_coe]

/-- Chain rule `(w · (h ∘ f))(x) = (df_{ℂ,x}(w) · h)(f(x))` relating `complexDirDeriv` and
`complexMfderiv`. -/
theorem complexDirDeriv_comp (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    {f : M → M'} {h : M' → ℂ} {x : M} (hh : MDifferentiableAt I' 𝓘(ℝ, ℂ) h (f x))
    (hf : MDifferentiableAt I I' f x) (w : ℂ ⊗[ℝ] TangentSpace I x) :
    complexDirDeriv I w (h ∘ f) = complexDirDeriv I' (complexMfderiv I I' f x w) h := by
  induction w using TensorProduct.inductionOn with
  | tmul c v =>
    rw [complexMfderiv_tmul, complexDirDeriv_tmul, complexDirDeriv_tmul,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mfderiv_comp_apply x hh hf v]
    rfl
  | add w₁ w₂ ih₁ ih₂ => rw [map_add, complexDirDeriv_add_left, complexDirDeriv_add_left, ih₁, ih₂]

end ComplexMfderiv

end CRManifold

section ComplexMfderivEquiv

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M']

namespace IsLocalDiffeomorphAt

open CRManifold

/-- For a `C^m` local diffeomorphism (`m ≠ 0`) at `x`, `complexMfderiv` as a `ℂ`-linear
equivalence. -/
def complexMfderivLinearEquiv
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {m : ℕ∞ω} {f : M → M'} {x : M}
    (hf : IsLocalDiffeomorphAt I I' m f x) (hm : m ≠ 0) :
    (ℂ ⊗[ℝ] TangentSpace I x) ≃ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I' (f x)) :=
  (hf.mfderivToContinuousLinearEquiv hm).toLinearEquiv.baseChange ℝ ℂ _ _

@[simp]
theorem coe_complexMfderivLinearEquiv
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {m : ℕ∞ω} {f : M → M'} {x : M}
    (hf : IsLocalDiffeomorphAt I I' m f x) (hm : m ≠ 0) :
    (hf.complexMfderivLinearEquiv hm :
      (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I' (f x))) =
      complexMfderiv I I' f x := (rfl)

/-- The complexified differential of a `C^m` local diffeomorphism (`m ≠ 0`) at `x` is bijective. -/
theorem bijective_complexMfderiv
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {m : ℕ∞ω} {f : M → M'} {x : M}
    (hf : IsLocalDiffeomorphAt I I' m f x) (hm : m ≠ 0) :
    Function.Bijective (complexMfderiv I I' f x) := (hf.complexMfderivLinearEquiv hm).bijective

end IsLocalDiffeomorphAt

namespace Diffeomorph

open CRManifold

/-- For a `C^m` diffeomorphism `φ` (`m ≠ 0`), `complexMfderiv I I' φ x` as a `ℂ`-linear
equivalence. -/
def complexMfderivLinearEquiv
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {m : ℕ∞ω}
    (φ : M ≃ₘ^m⟮I, I'⟯ M') (hm : m ≠ 0) (x : M) :
    (ℂ ⊗[ℝ] TangentSpace I x) ≃ₗ[ℂ] (ℂ ⊗[ℝ] TangentSpace I' (φ x)) :=
  (φ.isLocalDiffeomorph x).complexMfderivLinearEquiv hm

/-- The complexified differential of a `C^m` diffeomorphism (`m ≠ 0`) is bijective at every
point. -/
theorem bijective_complexMfderiv
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {m : ℕ∞ω}
    (φ : M ≃ₘ^m⟮I, I'⟯ M') (hm : m ≠ 0) (x : M) :
    Function.Bijective (complexMfderiv I I' φ x) := (φ.complexMfderivLinearEquiv hm x).bijective

/-- For `φ : M ≃ₘ^m⟮I, I'⟯ M'` (`m ≠ 0`), `d(φ⁻¹)_{ℂ,φ(x)}` undoes `dφ_{ℂ,x}` in `ℂ ⊗[ℝ] E`. -/
theorem complexMfderiv_symm_apply_complexMfderiv_apply
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {m : ℕ∞ω}
    (φ : M ≃ₘ^m⟮I, I'⟯ M') (hm : m ≠ 0) (x : M) (u : ℂ ⊗[ℝ] TangentSpace I x) :
    (complexMfderiv I' I φ.symm (φ x) (complexMfderiv I I' φ x u) : ℂ ⊗[ℝ] E) = u := by
  induction u using TensorProduct.inductionOn with
  | tmul c v =>
    simp only [complexMfderiv_tmul]
    exact congrArg (fun a : E ↦ (c ⊗ₜ[ℝ] a : ℂ ⊗[ℝ] E)) (φ.mfderiv_symm_apply_mfderiv_apply hm x v)
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂

end Diffeomorph

namespace PartialDiffeomorph

open CRManifold

/-- The complexified differential of a `C^m` partial diffeomorphism (`m ≠ 0`) is bijective on its
source. -/
theorem bijective_complexMfderiv
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {m : ℕ∞ω}
    (φ : PartialDiffeomorph I I' M M' m) (hm : m ≠ 0) {x : M} (hx : x ∈ φ.source) :
    Function.Bijective (complexMfderiv I I' φ x) :=
  (φ.isLocalDiffeomorphAt I I' m hx).bijective_complexMfderiv hm

/-- On `x ∈ φ.source`, `d(φ⁻¹)_{ℂ,φ(x)}` undoes `dφ_{ℂ,x}` in `ℂ ⊗[ℝ] E`. -/
theorem complexMfderiv_symm_apply_complexMfderiv_apply
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {m : ℕ∞ω}
    (φ : PartialDiffeomorph I I' M M' m) (hm : m ≠ 0) {x : M} (hx : x ∈ φ.source)
    (u : ℂ ⊗[ℝ] TangentSpace I x) :
    (complexMfderiv I' I φ.symm (φ x) (complexMfderiv I I' φ x u) : ℂ ⊗[ℝ] E) = u := by
  have hev : (φ.symm ∘ φ) =ᶠ[𝓝 x] (@id M) :=
    Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hx) fun z hz ↦ φ.left_inv hz
  have hmf : ∀ v : TangentSpace I x,
      (mfderiv I' I φ.symm (φ x) (mfderiv I I' φ x v) : E) = v := fun v ↦ by
    have hcomp := mfderiv_comp_apply x (φ.symm.mdifferentiableAt hm (φ.map_source hx))
      (φ.mdifferentiableAt hm hx) v
    have hid : (mfderiv I I (φ.symm ∘ φ) x v : E) = v := by rw [hev.mfderiv_eq, mfderiv_id]; rfl
    exact hcomp.symm.trans hid
  induction u using TensorProduct.inductionOn with
  | tmul c v =>
    simp only [complexMfderiv_tmul]; exact congrArg (fun a : E ↦ (c ⊗ₜ[ℝ] a : ℂ ⊗[ℝ] E)) (hmf v)
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂

end PartialDiffeomorph

end ComplexMfderivEquiv

/-! ### 3. CR maps, equal-rank inverse theorems, and `CRDiffeomorph` -/

namespace CRManifold

section CRMaps

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' 1 M''] {k k' k'' : ℕ∞ω} {n n' n'' : ℕ}

variable (I I') in
/-- A map `f : M → M'` is a **CR map on `U ⊆ M`** from `(M, V)` to `(M', V')` when `f` is `C^1` on
`U` and `df_{ℂ,x}(V_x) ⊆ V'_{f(x)}` for every `x ∈ U`. -/
def IsCRMapOn (V : CRStructure I M k n) (V' : CRStructure I' M' k' n')
    (U : Set M) (f : M → M') : Prop :=
  ContMDiffOn I I' 1 f U ∧ ∀ x ∈ U, (V.dist x).map (complexMfderiv I I' f x) ≤ V'.dist (f x)

/-- Definitional formula for `CRManifold.IsCRMapOn`. -/
theorem isCRMapOn_def (V : CRStructure I M k n) (V' : CRStructure I' M' k' n')
    (U : Set M) (f : M → M') :
    IsCRMapOn I I' V V' U f = (ContMDiffOn I I' 1 f U ∧
      ∀ x ∈ U, (V.dist x).map (complexMfderiv I I' f x) ≤ V'.dist (f x)) := (rfl)

@[simp, grind =]
theorem isCRMapOn_iff {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {U : Set M} {f : M → M'} :
    IsCRMapOn I I' V V' U f ↔ ContMDiffOn I I' 1 f U ∧
      ∀ x ∈ U, (V.dist x).map (complexMfderiv I I' f x) ≤ V'.dist (f x) := Iff.rfl

variable (I I') in
/-- A map `f : M → M'` is a **global CR map** from `(M, V)` to `(M', V')` when `f` is `C^1` and
`df_{ℂ,x}(V_x) ⊆ V'_{f(x)}` at every `x : M`. -/
def IsCRMap (V : CRStructure I M k n) (V' : CRStructure I' M' k' n') (f : M → M') : Prop :=
  ContMDiff I I' 1 f ∧ ∀ x : M, (V.dist x).map (complexMfderiv I I' f x) ≤ V'.dist (f x)

/-- Definitional formula for `CRManifold.IsCRMap`. -/
theorem isCRMap_def (V : CRStructure I M k n) (V' : CRStructure I' M' k' n') (f : M → M') :
    IsCRMap I I' V V' f =
      (ContMDiff I I' 1 f ∧ ∀ x : M, (V.dist x).map (complexMfderiv I I' f x) ≤ V'.dist (f x)) :=
  (rfl)

@[simp, grind =]
theorem isCRMap_iff {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'} {f : M → M'} :
    IsCRMap I I' V V' f ↔
      ContMDiff I I' 1 f ∧ ∀ x : M, (V.dist x).map (complexMfderiv I I' f x) ≤ V'.dist (f x) :=
  Iff.rfl

/-- `IsCRMapOn` on `Set.univ` is equivalent to `IsCRMap`. -/
theorem isCRMapOn_univ {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'} {f : M → M'} :
    IsCRMapOn I I' V V' Set.univ f ↔ IsCRMap I I' V V' f := by
  simp [isCRMapOn_iff, isCRMap_iff, contMDiffOn_univ]

/-- The identity map is a global CR map. -/
theorem isCRMap_id (V : CRStructure I M k n) : IsCRMap I I V V (@id M) :=
  ⟨contMDiff_id, fun _ ↦ by simp⟩

/-- The identity map is a CR map on every subset `U ⊆ M`. -/
theorem isCRMapOn_id (V : CRStructure I M k n) (U : Set M) : IsCRMapOn I I V V U (@id M) :=
  ⟨contMDiffOn_id, fun _ _ ↦ by simp⟩

/-- Subset monotonicity of `IsCRMapOn`. -/
theorem IsCRMapOn.mono {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {U₁ U₂ : Set M} {f : M → M'} (hf : IsCRMapOn I I' V V' U₂ f) (hU : U₁ ⊆ U₂) :
    IsCRMapOn I I' V V' U₁ f := ⟨hf.1.mono hU, fun x hx ↦ hf.2 x (hU hx)⟩

/-- Every global CR map is a CR map on any subset `U ⊆ M`. -/
theorem IsCRMap.isCRMapOn {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'} {f : M → M'}
    (hf : IsCRMap I I' V V' f) (U : Set M) : IsCRMapOn I I' V V' U f :=
  (isCRMapOn_univ.mpr hf).mono (subset_univ U)

/-- Composition of CR maps on open sets is a CR map. -/
theorem IsCRMapOn.comp {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {V'' : CRStructure I'' M'' k'' n''} {U : Set M} {U' : Set M'} {f : M → M'} {g : M' → M''}
    (hg : IsCRMapOn I' I'' V' V'' U' g) (hf : IsCRMapOn I I' V V' U f)
    (hU : IsOpen U) (hU' : IsOpen U') (hmaps : MapsTo f U U') :
    IsCRMapOn I I'' V V'' U (g ∘ f) := by
  refine ⟨hg.1.comp hf.1 hmaps, fun x hx ↦ ?_⟩
  have hfd := ((hf.1 x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have hgd := ((hg.1 (f x) (hmaps hx)).contMDiffAt (hU'.mem_nhds (hmaps hx))).mdifferentiableAt
    one_ne_zero
  rw [complexMfderiv_comp I I' I'' hgd hfd, Submodule.map_comp]
  exact (Submodule.map_mono (hf.2 x hx)).trans (hg.2 (f x) (hmaps hx))

/-- Composition of global CR maps is a global CR map. -/
theorem IsCRMap.comp {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {V'' : CRStructure I'' M'' k'' n''} {f : M → M'} {g : M' → M''}
    (hg : IsCRMap I' I'' V' V'' g) (hf : IsCRMap I I' V V' f) : IsCRMap I I'' V V'' (g ∘ f) :=
  isCRMapOn_univ.mp ((hg.isCRMapOn Set.univ).comp (hf.isCRMapOn Set.univ) isOpen_univ isOpen_univ
    (mapsTo_univ f Set.univ))

/-- Every CR map on `U` maps `V.conjDist x` into `V'.conjDist (f x)`. -/
theorem IsCRMapOn.map_conjDist_le {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {U : Set M} {f : M → M'} (hf : IsCRMapOn I I' V V' U f) {x : M} (hx : x ∈ U) :
    (V.conjDist x).map (complexMfderiv I I' f x) ≤ V'.conjDist (f x) := by
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, CRStructure.mem_conjDist_iff] at hw
  rw [CRStructure.mem_conjDist_iff, tmulConj_complexMfderiv]
  exact hf.2 x hx (Submodule.mem_map_of_mem hw)

/-- Every CR map on `U` maps `V.realDistribution x` into `V'.realDistribution (f x)`. -/
theorem IsCRMapOn.map_realDistribution_le {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {U : Set M} {f : M → M'} (hf : IsCRMapOn I I' V V' U f) {x : M} (hx : x ∈ U) :
    (V.realDistribution x).map (mfderiv I I' f x).toLinearMap ≤ V'.realDistribution (f x) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, CRStructure.realDistribution_def, mem_realDistributionSubmodule_iff,
    ← CRStructure.conjDist_def] at hv
  rw [CRStructure.realDistribution_def, mem_realDistributionSubmodule_iff,
    ← CRStructure.conjDist_def]
  have hmap : complexMfderiv I I' f x ((1 : ℂ) ⊗ₜ[ℝ] v) ∈
      (V.dist x ⊔ V.conjDist x).map (complexMfderiv I I' f x) := Submodule.mem_map_of_mem hv
  rw [Submodule.map_sup, complexMfderiv_tmul] at hmap
  exact sup_le_sup (hf.2 x hx) (hf.map_conjDist_le hx) hmap

/-- A CR map on an open set `U` carries any Legendrian curve `γ` on `s` mapping into `U` and
differentiable at each point of `s` to a Legendrian curve `f ∘ γ` on `s`. -/
theorem IsCRMapOn.isLegendrianCurveOn_comp_of_mdifferentiableAt {V : CRStructure I M k n}
    {V' : CRStructure I' M' k' n'} {U : Set M} {f : M → M'} {s : Set ℝ} {γ : ℝ → M}
    (hf : IsCRMapOn I I' V V' U f) (hU : IsOpen U) (hγ : IsLegendrianCurveOn I V s γ)
    (hmaps : MapsTo γ s U) (hγd : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    IsLegendrianCurveOn I' V' s (f ∘ γ) := by
  refine ⟨hf.1.comp hγ.1 hmaps, fun t ht ↦ ?_⟩
  have hfd := ((hf.1 (γ t) (hmaps ht)).contMDiffAt (hU.mem_nhds (hmaps ht))).mdifferentiableAt
    one_ne_zero
  rw [mfderiv_comp_apply t hfd (hγd t ht) (1 : ℝ)]
  exact hf.map_realDistribution_le (hmaps ht) (Submodule.mem_map_of_mem (hγ.2 t ht))

/-- A CR map on an open set `U` carries Legendrian curves on an open set `s ⊆ ℝ` mapping into `U`
to Legendrian curves on `s`. -/
theorem IsCRMapOn.isLegendrianCurveOn_comp {V : CRStructure I M k n}
    {V' : CRStructure I' M' k' n'} {U : Set M} {f : M → M'} {s : Set ℝ} {γ : ℝ → M}
    (hf : IsCRMapOn I I' V V' U f) (hU : IsOpen U) (hs : IsOpen s)
    (hγ : IsLegendrianCurveOn I V s γ) (hmaps : MapsTo γ s U) :
    IsLegendrianCurveOn I' V' s (f ∘ γ) :=
  hf.isLegendrianCurveOn_comp_of_mdifferentiableAt hU hγ hmaps fun t ht ↦
    ((hγ.1 t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt one_ne_zero

private theorem submodule_map_eq_of_injective_of_finrank_eq {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {S : Submodule ℂ A} {T : Submodule ℂ B} [Module.Finite ℂ T] {L : A →ₗ[ℂ] B}
    (hL : Function.Injective L) (hle : S.map L ≤ T)
    (hrank : Module.finrank ℂ S = Module.finrank ℂ T) : S.map L = T :=
  Submodule.eq_of_le_of_finrank_eq hle
    ((Submodule.equivMapOfInjective L hL S).symm.finrank_eq.trans hrank)

end CRMaps

end CRManifold

section CRInverse

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {k k' m : ℕ∞ω} {n : ℕ}

namespace Diffeomorph

open CRManifold

/-- **Equal-rank CR diffeomorphism property (pointwise)**: if `φ : M ≃ₘ^m⟮I, I'⟯ M'` (`m ≠ 0`) is a
CR map between CR manifolds of equal CR dimension `n`, then `dφ_{ℂ,x}(V_x) = V'_{φ(x)}`. -/
theorem map_dist_eq_of_isCRMap {V : CRStructure I M k n}
    {V' : CRStructure I' M' k' n} (φ : M ≃ₘ^m⟮I, I'⟯ M') (hm : m ≠ 0)
    (hφ : IsCRMap I I' V V' φ) (x : M) :
    (V.dist x).map (complexMfderiv I I' φ x) = V'.dist (φ x) :=
  CRManifold.submodule_map_eq_of_injective_of_finrank_eq (φ.bijective_complexMfderiv hm x).injective
    (hφ.2 x) ((V.finrank_eq x).trans (V'.finrank_eq (φ x)).symm)

/-- **Automatic CR inverse for diffeomorphisms**: if `φ : M ≃ₘ^m⟮I, I'⟯ M'` (`m ≠ 0`) is a CR map
between CR manifolds of equal CR dimension `n`, then `φ.symm` is automatically a CR map. -/
theorem isCRMap_symm {V : CRStructure I M k n}
    {V' : CRStructure I' M' k' n} (φ : M ≃ₘ^m⟮I, I'⟯ M') (hm : m ≠ 0)
    (hφ : IsCRMap I I' V V' φ) : IsCRMap I' I V' V φ.symm := by
  refine ⟨φ.symm.contMDiff.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hm), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := EquivLike.surjective φ y; rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, ← φ.map_dist_eq_of_isCRMap hm hφ x] at hw; obtain ⟨z, hz, rfl⟩ := hw
  let memDist (q : M) (u : ℂ ⊗[ℝ] E) : Prop := u ∈ V.dist q
  exact (congrArg₂ memDist (φ.symm_apply_apply x)
    (φ.complexMfderiv_symm_apply_complexMfderiv_apply hm x z)).mpr hz

end Diffeomorph

namespace PartialDiffeomorph

open CRManifold

/-- **Equal-rank partial CR diffeomorphism property (pointwise)**: if
`φ : PartialDiffeomorph I I' M M' m` (`m ≠ 0`) is a CR map on `φ.source` between CR manifolds of
equal CR dimension `n`, then `dφ_{ℂ,x}(V_x) = V'_{φ(x)}` for every `x ∈ φ.source`. -/
theorem map_dist_eq_of_isCRMapOn {V : CRStructure I M k n}
    {V' : CRStructure I' M' k' n} (φ : PartialDiffeomorph I I' M M' m) (hm : m ≠ 0)
    (hφ : IsCRMapOn I I' V V' φ.source φ) {x : M} (hx : x ∈ φ.source) :
    (V.dist x).map (complexMfderiv I I' φ x) = V'.dist (φ x) :=
  CRManifold.submodule_map_eq_of_injective_of_finrank_eq
    (φ.bijective_complexMfderiv hm hx).injective
    (hφ.2 x hx) ((V.finrank_eq x).trans (V'.finrank_eq (φ x)).symm)

/-- **Automatic CR inverse for partial diffeomorphisms**: if `φ : PartialDiffeomorph I I' M M' m`
(`m ≠ 0`) is a CR map on `φ.source` between CR manifolds of equal CR dimension `n`, then `φ.symm`
is automatically a CR map on `φ.target`. -/
theorem isCRMapOn_symm {V : CRStructure I M k n}
    {V' : CRStructure I' M' k' n} (φ : PartialDiffeomorph I I' M M' m) (hm : m ≠ 0)
    (hφ : IsCRMapOn I I' V V' φ.source φ) : IsCRMapOn I' I V' V φ.target φ.symm := by
  refine ⟨φ.contMDiffOn_invFun.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hm), fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ φ.source, φ x = y := ⟨φ.symm y, φ.map_target hy, φ.right_inv hy⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, ← φ.map_dist_eq_of_isCRMapOn hm hφ hx] at hw; obtain ⟨z, hz, rfl⟩ := hw
  let memDist (q : M) (u : ℂ ⊗[ℝ] E) : Prop := u ∈ V.dist q
  have hleft : φ.symm (φ x) = x := φ.left_inv hx
  exact (congrArg₂ memDist hleft
    (φ.complexMfderiv_symm_apply_complexMfderiv_apply hm hx z)).mpr hz

end PartialDiffeomorph

end CRInverse

namespace CRManifold

section CRDiffeomorph

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' 1 M''] {k k' k'' m : ℕ∞ω} {n n' n'' : ℕ}

variable (I I') in
/-- A **$C^m$ CR diffeomorphism** between CR manifolds `(M, V)` and `(M', V')`: a `C^m`
diffeomorphism `φ : M ≃ₘ^m⟮I, I'⟯ M'` such that both `φ` and `φ.symm` are global CR maps. -/
structure CRDiffeomorph (V : CRStructure I M k n) (V' : CRStructure I' M' k' n') (m : ℕ∞ω)
    extends M ≃ₘ^m⟮I, I'⟯ M' where
  /-- The forward diffeomorphism is a global CR map. -/
  isCRMap_toFun : IsCRMap I I' V V' toDiffeomorph
  /-- The inverse diffeomorphism is a global CR map. -/
  isCRMap_invFun : IsCRMap I' I V' V toDiffeomorph.symm

namespace CRDiffeomorph

/-- Injection of `CRDiffeomorph` into underlying `Diffeomorph`. -/
theorem toDiffeomorph_injective {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'} :
    Function.Injective (CRDiffeomorph.toDiffeomorph :
      CRDiffeomorph I I' V V' m → M ≃ₘ^m⟮I, I'⟯ M') | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `EquivLike` instance on `CRDiffeomorph`. -/
instance instEquivLike {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'} :
    EquivLike (CRDiffeomorph I I' V V' m) M M' where
  coe φ := φ.toDiffeomorph
  inv φ := φ.toDiffeomorph.symm
  left_inv φ := φ.left_inv
  right_inv φ := φ.right_inv
  coe_injective' _ _ h _ := toDiffeomorph_injective (Diffeomorph.coeFn_injective h)

@[simp] theorem coe_toDiffeomorph {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    (φ : CRDiffeomorph I I' V V' m) : ⇑φ.toDiffeomorph = ⇑φ := (rfl)

@[ext] theorem ext {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {φ ψ : CRDiffeomorph I I' V V' m} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

/-- Identity CR diffeomorphism on `(M, V)`. -/
def refl (V : CRStructure I M k n) (m : ℕ∞ω) : CRDiffeomorph I I V V m :=
  ⟨Diffeomorph.refl I M m, isCRMap_id V, isCRMap_id V⟩

@[simp] theorem refl_apply (V : CRStructure I M k n) (m : ℕ∞ω) (x : M) : refl V m x = x := (rfl)

/-- Inverse of a CR diffeomorphism. -/
@[symm] def symm {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    (φ : CRDiffeomorph I I' V V' m) : CRDiffeomorph I' I V' V m :=
  ⟨φ.toDiffeomorph.symm, φ.isCRMap_invFun, φ.isCRMap_toFun⟩

@[simp] theorem coe_symm_toDiffeomorph {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    (φ : CRDiffeomorph I I' V V' m) : ⇑φ.toDiffeomorph.symm = ⇑φ.symm := (rfl)

@[simp] theorem symm_apply_apply {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    (φ : CRDiffeomorph I I' V V' m) (x : M) : φ.symm (φ x) = x :=
  φ.toDiffeomorph.symm_apply_apply x

@[simp] theorem apply_symm_apply {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    (φ : CRDiffeomorph I I' V V' m) (y : M') : φ (φ.symm y) = y :=
  φ.toDiffeomorph.apply_symm_apply y

@[simp] theorem symm_symm {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    (φ : CRDiffeomorph I I' V V' m) : φ.symm.symm = φ := ext fun _ ↦ rfl

/-- Composition of CR diffeomorphisms. -/
@[trans] def trans {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {V'' : CRStructure I'' M'' k'' n''}
    (φ : CRDiffeomorph I I' V V' m) (ψ : CRDiffeomorph I' I'' V' V'' m) :
    CRDiffeomorph I I'' V V'' m :=
  ⟨φ.toDiffeomorph.trans ψ.toDiffeomorph, ψ.isCRMap_toFun.comp φ.isCRMap_toFun,
    φ.isCRMap_invFun.comp ψ.isCRMap_invFun⟩

@[simp] theorem trans_apply {V : CRStructure I M k n} {V' : CRStructure I' M' k' n'}
    {V'' : CRStructure I'' M'' k'' n''}
    (φ : CRDiffeomorph I I' V V' m) (ψ : CRDiffeomorph I' I'' V' V'' m) (x : M) :
    φ.trans ψ x = ψ (φ x) := (rfl)

/-- **Equal-rank constructor for `CRDiffeomorph`**: any `C^m` diffeomorphism (`m ≠ 0`) between CR
manifolds of equal CR dimension `n` that is a forward CR map is automatically a CR
diffeomorphism. -/
def ofIsCRMap {V : CRStructure I M k n} {V' : CRStructure I' M' k' n}
    (φ : M ≃ₘ^m⟮I, I'⟯ M') (hm : m ≠ 0) (hφ : IsCRMap I I' V V' φ) :
    CRDiffeomorph I I' V V' m := ⟨φ, hφ, φ.isCRMap_symm hm hφ⟩

@[simp] theorem ofIsCRMap_apply {V : CRStructure I M k n} {V' : CRStructure I' M' k' n}
    (φ : M ≃ₘ^m⟮I, I'⟯ M') (hm : m ≠ 0) (hφ : IsCRMap I I' V V' φ) (x : M) :
    ofIsCRMap φ hm hφ x = φ x := (rfl)

end CRDiffeomorph

end CRDiffeomorph

end CRManifold
