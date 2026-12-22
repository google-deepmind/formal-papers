module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.RCLike.Basic

import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Global $C^n$ Diffeomorphisms and Lipschitz Perturbations

This module defines global $C^n$ diffeomorphisms between normed vector spaces (both as the
unbundled predicate `IsContDiffDiffeomorph` and the bundled structure `ContDiffDiffeomorph`),
establishes their groupoid structure, Fréchet-derivative invertibility, and local-to-global inverse
regularity, and proves the global Lipschitz perturbation and uniform derivative-ball criteria.

## Main declarations

- `IsContDiffDiffeomorph`, `ContDiffDiffeomorph`: global $C^n$ diffeomorphism predicate and bundled
  structure extending `Homeomorph E F`.
- `ContDiffDiffeomorph.fderivEquiv`, `Homeomorph.contDiff_symm_of_isInvertible_fderiv`,
  `Homeomorph.isContDiffDiffeomorph_of_isInvertible_fderiv`: groupoid closure, invertible Fréchet
  derivatives $(Df(x))^{-1} = D(f^{-1})(f(x))$, and local-to-global inverse regularity.
- `ContinuousLinearEquiv.homeomorphAddLipschitz`,
  `ContinuousLinearEquiv.isContDiffDiffeomorph_add_lipschitz`,
  `ContinuousLinearEquiv.isContDiffDiffeomorph_of_norm_fderiv_sub_le`: global bi-Lipschitz
  homeomorphisms and $C^n$ diffeomorphisms for $L + g$ and the uniform derivative-ball criterion.

## References

* Benjamin Doyon, Friedrich Hübner, Takato Yoshimura, *Generalised $T\bar{T}$-deformations of
  classical free particles*, arXiv:2312.14855 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped ContDiff NNReal Topology

/-! ### Global $C^n$ Diffeomorphisms and Bundled Structure -/

section Defs

/-- A map $f : E \to F$ between normed spaces over $\mathbb{K}$ is a global $C^n$ diffeomorphism
if $f$ is of class $C^n$ on $E$ and admits a two-sided $C^n$ inverse $g : F \to E$. -/
def IsContDiffDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) (f : E → F) : Prop :=
  ContDiff 𝕜 n f ∧ ∃ g : F → E, LeftInverse g f ∧ RightInverse g f ∧ ContDiff 𝕜 n g

/-- Bundled global $C^n$ diffeomorphisms between normed spaces $E$ and $F$ over $\mathbb{K}$,
extending `E ≃ₜ F` with global $C^n$ regularity of both directions. -/
structure ContDiffDiffeomorph (𝕜 : Type*) [NontriviallyNormedField 𝕜] (n : ℕ∞ω)
    (E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] extends E ≃ₜ F where
  /-- The forward map of a bundled global $C^n$ diffeomorphism is of class $C^n$. -/
  contDiff_toFun : ContDiff 𝕜 n toFun
  /-- The inverse map of a bundled global $C^n$ diffeomorphism is of class $C^n$. -/
  contDiff_invFun : ContDiff 𝕜 n invFun

/-- Underlying homeomorphism of a bundled global $C^n$ diffeomorphism. -/
add_decl_doc ContDiffDiffeomorph.toHomeomorph

/-- Identity map on $E$ as a bundled global $C^n$ diffeomorphism. -/
protected def ContDiffDiffeomorph.refl (𝕜 : Type*) [NontriviallyNormedField 𝕜] (n : ℕ∞ω)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : ContDiffDiffeomorph 𝕜 n E E where
  toHomeomorph := Homeomorph.refl E
  contDiff_toFun := contDiff_id
  contDiff_invFun := contDiff_id

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {m n : ℕ∞ω}

/-- Defining characterization of `IsContDiffDiffeomorph`. -/
@[simp, grind =] lemma isContDiffDiffeomorph_iff {f : E → F} :
    IsContDiffDiffeomorph 𝕜 n f ↔
      ContDiff 𝕜 n f ∧ ∃ g : F → E, LeftInverse g f ∧ RightInverse g f ∧ ContDiff 𝕜 n g :=
  Iff.rfl

/-- Characterization of `IsContDiffDiffeomorph` via a bundled homeomorphism $e : E \simeqₜ F$. -/
theorem isContDiffDiffeomorph_iff_exists_homeomorph {f : E → F} :
    IsContDiffDiffeomorph 𝕜 n f ↔
      ∃ e : E ≃ₜ F, (e : E → F) = f ∧ ContDiff 𝕜 n e ∧ ContDiff 𝕜 n e.symm := by
  refine ⟨fun ⟨hf, g, hleft, hright, hg⟩ ↦ ?_, fun ⟨e, hfe, he, he_symm⟩ ↦ ?_⟩
  · exact ⟨{ toFun := f, invFun := g, left_inv := hleft, right_inv := hright,
             continuous_toFun := hf.continuous, continuous_invFun := hg.continuous }, rfl, hf, hg⟩
  · subst hfe; exact ⟨he, e.symm, e.left_inv, e.right_inv, he_symm⟩

namespace ContDiffDiffeomorph

/-- The forgetful map `ContDiffDiffeomorph.toHomeomorph` is injective. -/
lemma toHomeomorph_injective : Injective (toHomeomorph : ContDiffDiffeomorph 𝕜 n E F → E ≃ₜ F)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `FunLike` instance for bundled global $C^n$ diffeomorphisms. -/
instance instFunLike : FunLike (ContDiffDiffeomorph 𝕜 n E F) E F where
  coe e := e.toHomeomorph
  coe_injective := DFunLike.coe_injective.comp toHomeomorph_injective

/-- `EquivLike` instance for bundled global $C^n$ diffeomorphisms. -/
instance instEquivLike : EquivLike (ContDiffDiffeomorph 𝕜 n E F) E F where
  coe e := e.toHomeomorph
  inv e := e.toHomeomorph.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toHomeomorph_injective (DFunLike.ext' h)

/-- `HomeomorphClass` instance for bundled global $C^n$ diffeomorphisms. -/
instance instHomeomorphClass : HomeomorphClass (ContDiffDiffeomorph 𝕜 n E F) E F where
  map_continuous e := e.continuous_toFun
  inv_continuous e := e.continuous_invFun

/-- Coercing `e.toHomeomorph` to a function agrees with coercing `e`. -/
@[simp, grind =] lemma coe_toHomeomorph (e : ContDiffDiffeomorph 𝕜 n E F) : ⇑e.toHomeomorph = e :=
  rfl

/-- Coercing `ContDiffDiffeomorph.mk e h₁ h₂` to a function returns `e`. -/
@[simp, grind =] lemma coe_mk (e : E ≃ₜ F) (h₁ : ContDiff 𝕜 n e) (h₂ : ContDiff 𝕜 n e.symm) :
    ⇑(ContDiffDiffeomorph.mk e h₁ h₂) = e := rfl

/-- Two bundled global $C^n$ diffeomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : ContDiffDiffeomorph 𝕜 n E F} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The forward map of `e : ContDiffDiffeomorph 𝕜 n E F` is of class $C^n$. -/
protected theorem contDiff (e : ContDiffDiffeomorph 𝕜 n E F) : ContDiff 𝕜 n e := e.contDiff_toFun

/-- Every bundled global $C^n$ diffeomorphism is bijective. -/
protected theorem bijective (e : ContDiffDiffeomorph 𝕜 n E F) : Bijective e :=
  e.toHomeomorph.bijective

/-- Every bundled global $C^n$ diffeomorphism is injective. -/
protected theorem injective (e : ContDiffDiffeomorph 𝕜 n E F) : Injective e :=
  e.toHomeomorph.injective

/-- Every bundled global $C^n$ diffeomorphism is surjective. -/
protected theorem surjective (e : ContDiffDiffeomorph 𝕜 n E F) : Surjective e :=
  e.toHomeomorph.surjective

/-- Coercing `ContDiffDiffeomorph.refl` to a function yields `id`. -/
@[simp, grind =] lemma coe_refl : ⇑(ContDiffDiffeomorph.refl 𝕜 n E) = id := rfl

/-- Applying `ContDiffDiffeomorph.refl` to `x` returns `x`. -/
@[simp, grind =] lemma refl_apply (x : E) : ContDiffDiffeomorph.refl 𝕜 n E x = x := rfl

/-- The underlying homeomorphism of `ContDiffDiffeomorph.refl` is `Homeomorph.refl`. -/
@[simp, grind =] lemma refl_toHomeomorph :
    (ContDiffDiffeomorph.refl 𝕜 n E).toHomeomorph = Homeomorph.refl E := rfl

/-- Inverse of a bundled global $C^n$ diffeomorphism. -/
@[symm] protected def symm (e : ContDiffDiffeomorph 𝕜 n E F) : ContDiffDiffeomorph 𝕜 n F E where
  toHomeomorph := e.toHomeomorph.symm
  contDiff_toFun := e.contDiff_invFun
  contDiff_invFun := e.contDiff_toFun

/-- Taking the inverse of a bundled global $C^n$ diffeomorphism twice returns the original map. -/
@[simp, grind =] lemma symm_symm (e : ContDiffDiffeomorph 𝕜 n E F) : e.symm.symm = e := rfl

/-- The underlying homeomorphism of `e.symm` is `e.toHomeomorph.symm`. -/
@[simp, grind =] lemma symm_toHomeomorph (e : ContDiffDiffeomorph 𝕜 n E F) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

/-- Coercing `e.toHomeomorph.symm` to a function agrees with coercing `e.symm`. -/
@[simp, grind =] lemma coe_symm_toHomeomorph (e : ContDiffDiffeomorph 𝕜 n E F) :
    ⇑e.toHomeomorph.symm = e.symm := rfl

/-- The inverse map `e.symm` of a bundled global $C^n$ diffeomorphism is of class $C^n$. -/
protected theorem contDiff_symm (e : ContDiffDiffeomorph 𝕜 n E F) : ContDiff 𝕜 n e.symm :=
  e.contDiff_invFun

/-- Right-inverse identity `e (e.symm y) = y`. -/
@[simp, grind =] lemma apply_symm_apply (e : ContDiffDiffeomorph 𝕜 n E F) (y : F) :
    e (e.symm y) = y := e.toHomeomorph.apply_symm_apply y

/-- Left-inverse identity `e.symm (e x) = x`. -/
@[simp, grind =] lemma symm_apply_apply (e : ContDiffDiffeomorph 𝕜 n E F) (x : E) :
    e.symm (e x) = x := e.toHomeomorph.symm_apply_apply x

/-- The inverse of `ContDiffDiffeomorph.refl` is itself. -/
@[simp, grind =] lemma symm_refl :
    (ContDiffDiffeomorph.refl 𝕜 n E).symm = ContDiffDiffeomorph.refl 𝕜 n E := rfl

/-- Composition of two bundled global $C^n$ diffeomorphisms. -/
@[trans] protected def trans (e₁ : ContDiffDiffeomorph 𝕜 n E F) (e₂ : ContDiffDiffeomorph 𝕜 n F G) :
    ContDiffDiffeomorph 𝕜 n E G where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  contDiff_toFun := e₂.contDiff.comp e₁.contDiff
  contDiff_invFun := e₁.contDiff_symm.comp e₂.contDiff_symm

/-- Coercing `e₁.trans e₂` to a function yields `e₂ ∘ e₁`. -/
@[simp, grind =] lemma coe_trans (e₁ : ContDiffDiffeomorph 𝕜 n E F)
    (e₂ : ContDiffDiffeomorph 𝕜 n F G) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp, grind =] lemma trans_apply (e₁ : ContDiffDiffeomorph 𝕜 n E F)
    (e₂ : ContDiffDiffeomorph 𝕜 n F G) (x : E) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Pointwise evaluation of `(e₁.trans e₂).symm`. -/
@[simp, grind =] lemma symm_trans_apply (e₁ : ContDiffDiffeomorph 𝕜 n E F)
    (e₂ : ContDiffDiffeomorph 𝕜 n F G) (z : G) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Composing `e` with `e.symm` yields `ContDiffDiffeomorph.refl`. -/
@[simp, grind =] lemma self_trans_symm (e : ContDiffDiffeomorph 𝕜 n E F) :
    e.trans e.symm = ContDiffDiffeomorph.refl 𝕜 n E := by ext x; exact e.symm_apply_apply x

/-- Composing `e.symm` with `e` yields `ContDiffDiffeomorph.refl`. -/
@[simp, grind =] lemma symm_trans_self (e : ContDiffDiffeomorph 𝕜 n E F) :
    e.symm.trans e = ContDiffDiffeomorph.refl 𝕜 n F := by ext y; exact e.apply_symm_apply y

/-- Every continuous linear isomorphism $L : E \simeq_L F$ is a global $C^n$ diffeomorphism. -/
def ofContinuousLinearEquiv (n : ℕ∞ω) (L : E ≃L[𝕜] F) : ContDiffDiffeomorph 𝕜 n E F where
  toHomeomorph := L.toHomeomorph
  contDiff_toFun := L.contDiff
  contDiff_invFun := L.symm.contDiff

/-- Coercing `ofContinuousLinearEquiv n L` to a function returns `L`. -/
@[simp, grind =] lemma coe_ofContinuousLinearEquiv (L : E ≃L[𝕜] F) :
    ⇑(ofContinuousLinearEquiv n L) = L := rfl

/-- Pointwise evaluation of `ofContinuousLinearEquiv n L`. -/
@[simp] lemma ofContinuousLinearEquiv_apply (L : E ≃L[𝕜] F) (x : E) :
    ofContinuousLinearEquiv n L x = L x := rfl

/-- Pointwise evaluation of `(ofContinuousLinearEquiv n L).symm`. -/
@[simp, grind =] lemma ofContinuousLinearEquiv_symm_apply (L : E ≃L[𝕜] F) (y : F) :
    (ofContinuousLinearEquiv n L).symm y = L.symm y := rfl

/-- Inverting `ofContinuousLinearEquiv n L` agrees with `ofContinuousLinearEquiv n L.symm`. -/
@[simp, grind =] lemma symm_ofContinuousLinearEquiv (L : E ≃L[𝕜] F) :
    (ofContinuousLinearEquiv n L).symm = ofContinuousLinearEquiv n L.symm := rfl

/-- Weaken the smoothness order of a bundled global $C^n$ diffeomorphism from $n$ to $m \le n$. -/
def ofLe (hmn : m ≤ n) (e : ContDiffDiffeomorph 𝕜 n E F) : ContDiffDiffeomorph 𝕜 m E F where
  toHomeomorph := e.toHomeomorph
  contDiff_toFun := e.contDiff.of_le hmn
  contDiff_invFun := e.contDiff_symm.of_le hmn

/-- Coercing `e.ofLe hmn` to a function returns `e`. -/
@[simp, grind =] lemma coe_ofLe (hmn : m ≤ n) (e : ContDiffDiffeomorph 𝕜 n E F) :
    ⇑(e.ofLe hmn) = e := rfl

/-- Pointwise evaluation of `e.ofLe hmn`. -/
@[simp] lemma ofLe_apply (hmn : m ≤ n) (e : ContDiffDiffeomorph 𝕜 n E F) (x : E) :
    e.ofLe hmn x = e x := rfl

/-- Pointwise evaluation of `(e.ofLe hmn).symm`. -/
@[simp, grind =] lemma ofLe_symm_apply (hmn : m ≤ n) (e : ContDiffDiffeomorph 𝕜 n E F) (y : F) :
    (e.ofLe hmn).symm y = e.symm y := rfl

/-- The underlying map of any bundled `ContDiffDiffeomorph` satisfies `IsContDiffDiffeomorph`. -/
protected theorem isContDiffDiffeomorph (e : ContDiffDiffeomorph 𝕜 n E F) :
    IsContDiffDiffeomorph 𝕜 n e :=
  ⟨e.contDiff, e.symm, e.left_inv, e.right_inv, e.contDiff_symm⟩

end ContDiffDiffeomorph

/-- Promote `IsContDiffDiffeomorph 𝕜 n f` to a bundled `ContDiffDiffeomorph 𝕜 n E F`. -/
def IsContDiffDiffeomorph.toContDiffDiffeomorph {f : E → F} (hf : IsContDiffDiffeomorph 𝕜 n f) :
    ContDiffDiffeomorph 𝕜 n E F where
  toFun := f
  invFun := hf.2.choose
  left_inv := hf.2.choose_spec.1
  right_inv := hf.2.choose_spec.2.1
  continuous_toFun := hf.1.continuous
  continuous_invFun := hf.2.choose_spec.2.2.continuous
  contDiff_toFun := hf.1
  contDiff_invFun := hf.2.choose_spec.2.2

/-- Coercing `hf.toContDiffDiffeomorph` to a function recovers `f`. -/
@[simp, grind =] lemma IsContDiffDiffeomorph.coe_toContDiffDiffeomorph {f : E → F}
    (hf : IsContDiffDiffeomorph 𝕜 n f) : ⇑hf.toContDiffDiffeomorph = f := rfl

/-- Pointwise evaluation of `hf.toContDiffDiffeomorph` recovers `f x`. -/
lemma IsContDiffDiffeomorph.toContDiffDiffeomorph_apply {f : E → F}
    (hf : IsContDiffDiffeomorph 𝕜 n f) (x : E) : hf.toContDiffDiffeomorph x = f x := rfl

/-- Right-inverse identity for `hf.toContDiffDiffeomorph.symm`. -/
lemma IsContDiffDiffeomorph.apply_toContDiffDiffeomorph_symm {f : E → F}
    (hf : IsContDiffDiffeomorph 𝕜 n f) (y : F) : f (hf.toContDiffDiffeomorph.symm y) = y :=
  hf.toContDiffDiffeomorph.apply_symm_apply y

/-- Left-inverse identity for `hf.toContDiffDiffeomorph.symm`. -/
lemma IsContDiffDiffeomorph.toContDiffDiffeomorph_symm_apply {f : E → F}
    (hf : IsContDiffDiffeomorph 𝕜 n f) (x : E) : hf.toContDiffDiffeomorph.symm (f x) = x :=
  hf.toContDiffDiffeomorph.symm_apply_apply x

end Defs

/-! ### Groupoid Closure, Differential Characterization, and Local-to-Global Inverse Regularity -/

section GroupoidAndDifferential

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {m n : ℕ∞ω}

/-- The identity map on a normed vector space is a global $C^n$ diffeomorphism. -/
theorem isContDiffDiffeomorph_id : IsContDiffDiffeomorph 𝕜 n (id : E → E) :=
  (ContDiffDiffeomorph.refl 𝕜 n E).isContDiffDiffeomorph

/-- Every continuous linear isomorphism $L : E \simeq_L F$ is a global $C^n$ diffeomorphism. -/
theorem ContinuousLinearEquiv.isContDiffDiffeomorph (L : E ≃L[𝕜] F) :
    IsContDiffDiffeomorph 𝕜 n L :=
  (ContDiffDiffeomorph.ofContinuousLinearEquiv n L).isContDiffDiffeomorph

/-- Every global $C^n$ diffeomorphism is bijective. -/
theorem IsContDiffDiffeomorph.bijective {f : E → F} (hf : IsContDiffDiffeomorph 𝕜 n f) :
    Bijective f := hf.toContDiffDiffeomorph.bijective

/-- Every global $C^n$ diffeomorphism is injective. -/
theorem IsContDiffDiffeomorph.injective {f : E → F} (hf : IsContDiffDiffeomorph 𝕜 n f) :
    Injective f := hf.toContDiffDiffeomorph.injective

/-- Every global $C^n$ diffeomorphism is surjective. -/
theorem IsContDiffDiffeomorph.surjective {f : E → F} (hf : IsContDiffDiffeomorph 𝕜 n f) :
    Surjective f := hf.toContDiffDiffeomorph.surjective

/-- Every global $C^n$ diffeomorphism is of class $C^n$. -/
theorem IsContDiffDiffeomorph.contDiff {f : E → F} (hf : IsContDiffDiffeomorph 𝕜 n f) :
    ContDiff 𝕜 n f := hf.1

/-- Monotonicity of `IsContDiffDiffeomorph` in the smoothness exponent $m \le n$. -/
theorem IsContDiffDiffeomorph.of_le {f : E → F} (hmn : m ≤ n) (hf : IsContDiffDiffeomorph 𝕜 n f) :
    IsContDiffDiffeomorph 𝕜 m f :=
  (hf.toContDiffDiffeomorph.ofLe hmn).isContDiffDiffeomorph

/-- Symmetry: any two-sided inverse of a global $C^n$ diffeomorphism is a global $C^n$
diffeomorphism. -/
theorem IsContDiffDiffeomorph.symm {f : E → F} {g : F → E} (hf : IsContDiffDiffeomorph 𝕜 n f)
    (hleft : LeftInverse g f) (hright : RightInverse g f) :
    IsContDiffDiffeomorph 𝕜 n g := by
  obtain ⟨hfc, g', hleft', _, hg'⟩ := hf
  have hgg' : g = g' := funext fun y ↦ by rw [← hright y, hleft (g y), hleft' (g y)]
  exact ⟨hgg' ▸ hg', f, hright, hleft, hfc⟩

/-- Composition closure: if $g : F \to G$ and $f : E \to F$ are global $C^n$ diffeomorphisms, then
$g \circ f : E \to G$ is a global $C^n$ diffeomorphism. -/
theorem IsContDiffDiffeomorph.comp {g : F → G} {f : E → F}
    (hg : IsContDiffDiffeomorph 𝕜 n g) (hf : IsContDiffDiffeomorph 𝕜 n f) :
    IsContDiffDiffeomorph 𝕜 n (g ∘ f) :=
  (hf.toContDiffDiffeomorph.trans hg.toContDiffDiffeomorph).isContDiffDiffeomorph

namespace ContDiffDiffeomorph

/-- A global $C^n$ diffeomorphism with $1 \le n$ is differentiable everywhere. -/
protected theorem differentiable (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) :
    Differentiable 𝕜 e :=
  e.contDiff.differentiable (ENat.one_le_iff_ne_zero_withTop.1 hn)

/-- For $1 \le n$, $(D(e^{-1})(e(x))) \circ De(x) = \mathrm{id}_E$ at every $x \in E$. -/
theorem fderiv_symm_comp_fderiv (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) (x : E) :
    (fderiv 𝕜 e.symm (e x)).comp (fderiv 𝕜 e x) = ContinuousLinearMap.id 𝕜 E := by
  simpa using e.toHomeomorph.toOpenPartialHomeomorph.fderiv_symm_comp_fderiv (p := e x) (mem_univ _)
    (by simpa using e.differentiable hn x) (e.symm.differentiable hn (e x))

/-- For $1 \le n$, $De(x) \circ D(e^{-1})(e(x)) = \mathrm{id}_F$ at every $x \in E$. -/
theorem fderiv_comp_fderiv_symm (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) (x : E) :
    (fderiv 𝕜 e x).comp (fderiv 𝕜 e.symm (e x)) = ContinuousLinearMap.id 𝕜 F := by
  simpa using e.toHomeomorph.toOpenPartialHomeomorph.fderiv_comp_fderiv_symm (p := e x) (mem_univ _)
    (by simpa using e.differentiable hn x) (e.symm.differentiable hn (e x))

/-- When $1 \le n$, the Fréchet derivative of $e$ at $x \in E$ is a continuous linear isomorphism
$E \simeq_L F$ with inverse $D(e^{-1})(e(x))$. -/
def fderivEquiv (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) (x : E) : E ≃L[𝕜] F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (fderiv 𝕜 e x) (fderiv 𝕜 e.symm (e x))
    (e.fderiv_comp_fderiv_symm hn x) (e.fderiv_symm_comp_fderiv hn x)

/-- Coercing `e.fderivEquiv hn x` to a continuous linear map yields `fderiv 𝕜 e x`. -/
@[simp, grind =] lemma coe_fderivEquiv (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) (x : E) :
    (e.fderivEquiv hn x : E →L[𝕜] F) = fderiv 𝕜 e x := rfl

/-- Pointwise evaluation of `e.fderivEquiv hn x`. -/
lemma fderivEquiv_apply (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) (x v : E) :
    e.fderivEquiv hn x v = fderiv 𝕜 e x v := rfl

/-- Coercing `(e.fderivEquiv hn x).symm` to a continuous linear map yields `fderiv 𝕜 e.symm (e x)`.
-/
@[simp, grind =] lemma coe_fderivEquiv_symm (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) (x : E) :
    ((e.fderivEquiv hn x).symm : F →L[𝕜] E) = fderiv 𝕜 e.symm (e x) := rfl

/-- Pointwise evaluation of `(e.fderivEquiv hn x).symm`. -/
lemma fderivEquiv_symm_apply (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) (x : E) (w : F) :
    (e.fderivEquiv hn x).symm w = fderiv 𝕜 e.symm (e x) w := rfl

/-- When $1 \le n$, `fderiv 𝕜 e x` is invertible at every $x \in E$. -/
theorem isInvertible_fderiv (e : ContDiffDiffeomorph 𝕜 n E F) (hn : 1 ≤ n) (x : E) :
    (fderiv 𝕜 e x).IsInvertible := ⟨e.fderivEquiv hn x, rfl⟩

end ContDiffDiffeomorph

/-- When $1 \le n$, every global $C^n$ diffeomorphism has an invertible derivative everywhere. -/
theorem IsContDiffDiffeomorph.isInvertible_fderiv {f : E → F}
    (hf : IsContDiffDiffeomorph 𝕜 n f) (hn : 1 ≤ n) (x : E) :
    (fderiv 𝕜 f x).IsInvertible :=
  hf.toContDiffDiffeomorph.isInvertible_fderiv hn x

/-- Local-to-global inverse regularity: if $E$ is complete and $e : E \simeqₜ F$ is of class $C^n$
with invertible Fréchet derivative everywhere on $E$, then $e^{-1}$ is of class $C^n$ on $F$. -/
theorem Homeomorph.contDiff_symm_of_isInvertible_fderiv [CompleteSpace E]
    (e : E ≃ₜ F) (he : ContDiff 𝕜 n e) (hinv : ∀ x : E, (fderiv 𝕜 e x).IsInvertible) :
    ContDiff 𝕜 n e.symm := by
  rw [← contDiffOn_univ]
  exact e.toOpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv he.contDiffOn
    fun x _ ↦ hinv x

/-- Local-to-global diffeomorphism criterion: if $E$ is complete and $e : E \simeqₜ F$ is of class
$C^n$ with invertible Fréchet derivative everywhere on $E$, then $e$ is a global $C^n$
diffeomorphism. -/
theorem Homeomorph.isContDiffDiffeomorph_of_isInvertible_fderiv [CompleteSpace E]
    (e : E ≃ₜ F) (he : ContDiff 𝕜 n e) (hinv : ∀ x : E, (fderiv 𝕜 e x).IsInvertible) :
    IsContDiffDiffeomorph 𝕜 n e :=
  ⟨he, e.symm, e.left_inv, e.right_inv, e.contDiff_symm_of_isInvertible_fderiv he hinv⟩

end GroupoidAndDifferential

/-! ### Global Lipschitz Perturbations and Uniform Derivative-Ball Criterion -/

section LipschitzPerturbation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω}

namespace ContinuousLinearEquiv

/-- Adding a $K$-Lipschitz map $g : E \to F$ to $L : E \simeq_L F$ approximates $L$ on `Set.univ`
with constant $K$. -/
theorem approximatesLinearOn_add_lipschitz (L : E ≃L[𝕜] F) {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    ApproximatesLinearOn (fun x ↦ L x + g x) (L : E →L[𝕜] F) univ K := by
  have hsub : (fun x ↦ L x + g x) - ⇑(L : E →L[𝕜] F) = g := by ext x; simp
  exact (hsub ▸ hg.lipschitzOnWith (s := univ)).approximatesLinearOn

/-- Equivalence between $K \|L^{-1}\| < 1$ and `Subsingleton E ∨ K < ‖L.symm‖₊⁻¹`. -/
theorem subsingleton_or_lt_inv_nnnorm_symm_iff (L : E ≃L[𝕜] F) {K : ℝ≥0} :
    (Subsingleton E ∨ K < ‖(L.symm : F →L[𝕜] E)‖₊⁻¹) ↔
      (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1 := by
  rcases L.subsingleton_or_nnNorm_symm_pos with hE | hpos
  · simp [hE, norm_of_subsingleton (L.symm : F →L[𝕜] E)]
  · have hnot : ¬ Subsingleton E := fun _ ↦
      hpos.ne' (NNReal.eq (norm_of_subsingleton (L.symm : F →L[𝕜] E)))
    rw [or_iff_right hnot, NNReal.lt_inv_iff_mul_lt hpos.ne', ← NNReal.coe_lt_coe]
    simp [coe_nnNorm]

/-- Upper Lipschitz bound
$\|(L(x_1) + g(x_1)) - (L(x_2) + g(x_2))\| \le (\|L\| + K)\,\|x_1 - x_2\|$. -/
theorem norm_add_lipschitz_sub_le (L : E ≃L[𝕜] F) {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) (x₁ x₂ : E) :
    ‖(L x₁ + g x₁) - (L x₂ + g x₂)‖ ≤ (‖(L : E →L[𝕜] F)‖ + K) * ‖x₁ - x₂‖ := by
  have hrew : (L x₁ + g x₁) - (L x₂ + g x₂) = L (x₁ - x₂) + (g x₁ - g x₂) := by rw [map_sub]; abel
  calc
    ‖(L x₁ + g x₁) - (L x₂ + g x₂)‖ = ‖L (x₁ - x₂) + (g x₁ - g x₂)‖ := by rw [hrew]
    _ ≤ ‖L (x₁ - x₂)‖ + ‖g x₁ - g x₂‖ := norm_add_le _ _
    _ ≤ ‖(L : E →L[𝕜] F)‖ * ‖x₁ - x₂‖ + K * ‖x₁ - x₂‖ :=
      add_le_add ((L : E →L[𝕜] F).le_opNorm (x₁ - x₂)) (hg.norm_sub_le x₁ x₂)
    _ = (‖(L : E →L[𝕜] F)‖ + K) * ‖x₁ - x₂‖ := by ring

/-- Lower anti-Lipschitz bound $(1 - K \|L^{-1}\|)\,\|x_1 - x_2\| \le
\|L^{-1}\|\,\|(L(x_1) + g(x_1)) - (L(x_2) + g(x_2))\|$. -/
theorem one_sub_mul_norm_sub_le_add_lipschitz (L : E ≃L[𝕜] F) {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) (x₁ x₂ : E) :
    (1 - (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖) * ‖x₁ - x₂‖ ≤
      ‖(L.symm : F →L[𝕜] E)‖ * ‖(L x₁ + g x₁) - (L x₂ + g x₂)‖ := by
  set df := (L x₁ + g x₁) - (L x₂ + g x₂)
  have hid : x₁ - x₂ = L.symm (df - (g x₁ - g x₂)) := by
    have hL : L (x₁ - x₂) = df - (g x₁ - g x₂) := by simp only [df, map_sub]; abel
    rw [← hL, L.symm_apply_apply]
  have h1 : ‖x₁ - x₂‖ ≤ ‖(L.symm : F →L[𝕜] E)‖ * (‖df‖ + K * ‖x₁ - x₂‖) :=
    calc
      ‖x₁ - x₂‖ = ‖(L.symm : F →L[𝕜] E) (df - (g x₁ - g x₂))‖ := congrArg norm hid
      _ ≤ ‖(L.symm : F →L[𝕜] E)‖ * ‖df - (g x₁ - g x₂)‖ := (L.symm : F →L[𝕜] E).le_opNorm _
      _ ≤ ‖(L.symm : F →L[𝕜] E)‖ * (‖df‖ + ‖g x₁ - g x₂‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖(L.symm : F →L[𝕜] E)‖ * (‖df‖ + K * ‖x₁ - x₂‖) := by gcongr; exact hg.norm_sub_le x₁ x₂
  linarith

/-- Global homeomorphism $E \simeq_{\mathrm{top}} F$ induced by $x \mapsto L(x) + g(x)$ when
$K \|L^{-1}\| < 1$. -/
def homeomorphAddLipschitz [CompleteSpace E] (L : E ≃L[𝕜] F) {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hK : (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1) : E ≃ₜ F :=
  (L.approximatesLinearOn_add_lipschitz hg).toHomeomorph (fun x ↦ L x + g x)
    ((L.subsingleton_or_lt_inv_nnnorm_symm_iff).2 hK)

/-- Explicit unfolding of `ContinuousLinearEquiv.homeomorphAddLipschitz`. -/
lemma homeomorphAddLipschitz_def [CompleteSpace E] (L : E ≃L[𝕜] F) {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hK : (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1) :
    L.homeomorphAddLipschitz hg hK =
      (L.approximatesLinearOn_add_lipschitz hg).toHomeomorph (fun x ↦ L x + g x)
        ((L.subsingleton_or_lt_inv_nnnorm_symm_iff).2 hK) :=
  rfl

/-- Coercing `L.homeomorphAddLipschitz hg hK` to a function yields `fun x ↦ L x + g x`. -/
@[simp, grind =] lemma coe_homeomorphAddLipschitz [CompleteSpace E] (L : E ≃L[𝕜] F) {g : E → F}
    {K : ℝ≥0} (hg : LipschitzWith K g) (hK : (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1) :
    ⇑(L.homeomorphAddLipschitz hg hK) = fun x ↦ L x + g x := rfl

/-- Pointwise evaluation of `L.homeomorphAddLipschitz hg hK`. -/
lemma homeomorphAddLipschitz_apply [CompleteSpace E] (L : E ≃L[𝕜] F) {g : E → F} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hK : (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1) (x : E) :
    L.homeomorphAddLipschitz hg hK x = L x + g x := rfl

/-- Left-inverse identity for `(L.homeomorphAddLipschitz hg hK).symm`. -/
@[simp, grind =] lemma homeomorphAddLipschitz_symm_apply_add [CompleteSpace E] (L : E ≃L[𝕜] F)
    {g : E → F} {K : ℝ≥0} (hg : LipschitzWith K g) (hK : (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1)
    (x : E) : (L.homeomorphAddLipschitz hg hK).symm (L x + g x) = x :=
  (L.homeomorphAddLipschitz hg hK).symm_apply_apply x

/-- Inverse Lipschitz bound $(1 - K \|L^{-1}\|)\,\|e^{-1}(y_1) - e^{-1}(y_2)\| \le
\|L^{-1}\|\,\|y_1 - y_2\|$ for `L.homeomorphAddLipschitz hg hK`. -/
theorem one_sub_mul_norm_homeomorphAddLipschitz_symm_sub_le [CompleteSpace E] (L : E ≃L[𝕜] F)
    {g : E → F} {K : ℝ≥0} (hg : LipschitzWith K g) (hK : (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1)
    (y₁ y₂ : F) :
    (1 - (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖) *
        ‖(L.homeomorphAddLipschitz hg hK).symm y₁ - (L.homeomorphAddLipschitz hg hK).symm y₂‖ ≤
      ‖(L.symm : F →L[𝕜] E)‖ * ‖y₁ - y₂‖ := by
  set e := L.homeomorphAddLipschitz hg hK
  have h := L.one_sub_mul_norm_sub_le_add_lipschitz hg (e.symm y₁) (e.symm y₂)
  have hy1 : L (e.symm y₁) + g (e.symm y₁) = y₁ := e.apply_symm_apply y₁
  have hy2 : L (e.symm y₂) + g (e.symm y₂) = y₂ := e.apply_symm_apply y₂
  rwa [hy1, hy2] at h

/-- Global $C^n$ diffeomorphism theorem for Lipschitz perturbations: over any nontrivially normed
field $\mathbb{K}$ with $E$ complete, if $1 \le n$, $L : E \simeq_L F$, and $g \in C^n(E, F)$ is
$K$-Lipschitz with $K \|L^{-1}\| < 1$, then $x \mapsto L(x) + g(x)$ is a global $C^n$
diffeomorphism. -/
theorem isContDiffDiffeomorph_add_lipschitz [CompleteSpace E] (L : E ≃L[𝕜] F) {g : E → F}
    {K : ℝ≥0} (hn : 1 ≤ n) (hg_lip : LipschitzWith K g) (hg_diff : ContDiff 𝕜 n g)
    (hK : (K : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1) :
    IsContDiffDiffeomorph 𝕜 n (fun x ↦ L x + g x) := by
  let e := L.homeomorphAddLipschitz hg_lip hK
  have he : ContDiff 𝕜 n e := L.contDiff.add hg_diff
  refine e.isContDiffDiffeomorph_of_isInvertible_fderiv he fun x ↦ ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (ContinuousLinearMap.ext fun v ↦ Subsingleton.elim v 0 ▸ by simp :
      fderiv 𝕜 e x = (L : E →L[𝕜] F)) ▸ ⟨L, rfl⟩
  · have hK_lt : K < ‖(L.symm : F →L[𝕜] E)‖₊⁻¹ :=
      ((L.subsingleton_or_lt_inv_nnnorm_symm_iff).2 hK).resolve_left (not_subsingleton E)
    have hfderiv : HasFDerivAt e (fderiv 𝕜 e x) x :=
      (he.differentiable (ENat.one_le_iff_ne_zero_withTop.1 hn) x).hasFDerivAt
    have hnorm_le : ‖fderiv 𝕜 e x - (L : E →L[𝕜] F)‖ ≤ K :=
      (L.approximatesLinearOn_add_lipschitz hg_lip).norm_sub_le_of_hasFDerivAt univ_mem hfderiv
    exact ContinuousLinearMap.isInvertible_of_norm_sub_lt L
      ((NNReal.coe_le_coe.1 (by simpa [coe_nnNorm] using hnorm_le)).trans_lt hK_lt)

end ContinuousLinearEquiv

end LipschitzPerturbation

section DerivativeBall

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω}

/-- Uniform derivative-ball criterion: over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with $E$
complete and $1 \le n$, if $L : E \simeq_L F$, $f \in C^n(E, F)$, $c \|L^{-1}\| < 1$, and
$\|Df(x) - L\| \le c$ for all $x \in E$, then $f$ is a global $C^n$ diffeomorphism. -/
theorem ContinuousLinearEquiv.isContDiffDiffeomorph_of_norm_fderiv_sub_le (L : E ≃L[𝕜] F)
    {f : E → F} {c : ℝ≥0} (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f)
    (hc : (c : ℝ) * ‖(L.symm : F →L[𝕜] E)‖ < 1)
    (hderiv : ∀ x : E, ‖fderiv 𝕜 f x - (L : E →L[𝕜] F)‖ ≤ c) :
    IsContDiffDiffeomorph 𝕜 n f := by
  let g : E → F := fun x ↦ f x - L x
  have hfd : Differentiable 𝕜 f := hf.differentiable (ENat.one_le_iff_ne_zero_withTop.1 hn)
  have hg_lip : LipschitzWith c g := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hfd.sub L.differentiable) fun x ↦ ?_
    have hsub : fderiv 𝕜 g x = fderiv 𝕜 f x - (L : E →L[𝕜] F) :=
      ((hfd x).hasFDerivAt.sub (L : E →L[𝕜] F).hasFDerivAt).fderiv
    rw [← NNReal.coe_le_coe, coe_nnNorm, hsub]
    exact hderiv x
  have hfg : (fun x ↦ L x + g x) = f := by ext x; simp [g]
  exact hfg ▸ L.isContDiffDiffeomorph_add_lipschitz hn hg_lip (hf.sub L.contDiff) hc

end DerivativeBall

end

end
