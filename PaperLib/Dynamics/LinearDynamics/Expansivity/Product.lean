module

public import PaperLib.Dynamics.LinearDynamics.Expansivity.Permanence
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear Dynamics: Products, External Direct Sums, and Finite Topological Direct Sums

This module establishes permanence of linear expansivity under arbitrary topological products,
external direct sums endowed with the subspace topology of the product, and finite topological
direct sums:

1. **Arbitrary products and external direct sums**: for any family $(X_\ell)_{\ell \in L}$ of
   topological $\mathbb{K}$-modules and coordinatewise automorphisms
   $T_\ell : X_\ell \simeq_L X_\ell$, the product operator $\prod_{\ell \in L} T_\ell$
   (`Dynamics.piCLE T`), its restriction to the finitely supported external direct sum
   $\bigoplus_{\ell \in L} X_\ell$ (`Dynamics.directSumCLE T`), and the family
   $(T_\ell)_{\ell \in L}$ are simultaneously expansive, average expansive, and (on polynormable
   spaces over `RCLike` fields) uniformly expansive. The analogous three-way equivalences hold for
   forward positive, average positive, and uniform positive expansivity of coordinatewise
   endomorphisms `ContinuousLinearMap.piMap S` and `Dynamics.directSumCLM S`.
2. **Finite topological direct sums**: if $X = Y_1 \oplus \cdots \oplus Y_m$ is a finite topological
   direct sum (`Dynamics.IsTopologicalDirectSum Y`) and $T : X \simeq_L X$ satisfies
   $T(Y_i) \subseteq Y_i$ for every $i$, then automatically $T^{-1}(Y_i) \subseteq Y_i$ (hence
   $T(Y_i) = Y_i$) for every $i$, and $T$ has any of the expansivity properties if and only if each
   restriction $T|_{Y_i}$ does. The analogous equivalences hold for forward-invariant endomorphisms
   $S : X \to_L X$ and the three positive expansivity properties.

## Main declarations

- `Dynamics.piCLE`, `Dynamics.piCLE_def`, `Dynamics.piCLE_apply`, `Dynamics.piCLE_symm_apply`,
  `Dynamics.piCLE_pow_apply`, `Dynamics.piCLE_symm_pow_apply`, `Dynamics.piCLE_zpow_apply`:
  coordinatewise product automorphism $\prod_{\ell \in L} T_\ell$ and `@[simp]` iterate API.
- `Dynamics.finiteSupportSubmodule`, `Dynamics.finiteSupportSubmodule_def`,
  `Dynamics.mem_finiteSupportSubmodule_iff`: the external direct sum $\bigoplus_{\ell \in L} X_\ell$
  realized as a submodule of $\prod_{\ell \in L} X_\ell$ with the induced product topology.
- `Dynamics.directSumCLE`, `Dynamics.directSumCLE_def`, `Dynamics.coe_directSumCLE_apply`,
  `Dynamics.coe_directSumCLE_symm_apply`, `Dynamics.coe_directSumCLE_pow_apply`,
  `Dynamics.coe_directSumCLE_symm_pow_apply`, `Dynamics.coe_directSumCLE_zpow_apply`,
  `Dynamics.directSumCLM`, `Dynamics.coe_directSumCLM_apply`: coordinatewise automorphisms and
  endomorphisms on the finitely supported external direct sum.
- `Dynamics.isExpansiveCLM_piCLE_tfae`, `Dynamics.isExpansiveCLM_piCLE_iff`,
  `Dynamics.isExpansiveCLM_directSumCLE_iff`, `Dynamics.isAverageExpansiveCLM_piCLE_tfae`,
  `Dynamics.isAverageExpansiveCLM_piCLE_iff`,
  `Dynamics.isAverageExpansiveCLM_directSumCLE_iff`,
  `Dynamics.isUniformlyExpansiveCLM_piCLE_tfae`,
  `Dynamics.isUniformlyExpansiveCLM_piCLE_iff`,
  `Dynamics.isUniformlyExpansiveCLM_directSumCLE_iff`,
  `WithSeminorms.isUniformlyExpansiveCLM_piCLE_tfae`.
- `Dynamics.isPositivelyExpansiveCLM_piMap_tfae`, `Dynamics.isPositivelyExpansiveCLM_piMap_iff`,
  `Dynamics.isAveragePositivelyExpansiveCLM_piMap_tfae`,
  `Dynamics.isAveragePositivelyExpansiveCLM_piMap_iff`,
  `Dynamics.isUniformlyPositivelyExpansiveCLM_piMap_tfae`,
  `Dynamics.isUniformlyPositivelyExpansiveCLM_piMap_iff`.
- `Dynamics.IsTopologicalDirectSum`, `Dynamics.IsTopologicalDirectSum.equiv`,
  `Dynamics.IsTopologicalDirectSum.symm_mem_of_mem`,
  `Dynamics.IsTopologicalDirectSum.image_coe_eq`,
  `Dynamics.IsTopologicalDirectSum.isExpansiveCLM_iff`,
  `Dynamics.IsTopologicalDirectSum.isAverageExpansiveCLM_iff`,
  `Dynamics.IsTopologicalDirectSum.isUniformlyExpansiveCLM_iff`,
  `Dynamics.IsTopologicalDirectSum.isPositivelyExpansiveCLM_iff`,
  `Dynamics.IsTopologicalDirectSum.isAveragePositivelyExpansiveCLM_iff`,
  `Dynamics.IsTopologicalDirectSum.isUniformlyPositivelyExpansiveCLM_iff`.

## References

* Nilson C. Bernardes Jr., Félix Martínez-Giménez, Francisco Rodenas, *On Notions of Expansivity
  for Operators on Locally Convex Spaces*, arXiv:2509.12410 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics

section ProductAndDirectSumDefs

/-- The external direct sum $\bigoplus_{\ell \in L} X_\ell$ realized as the submodule of
$\prod_{\ell \in L} X_\ell$ consisting of families with finite support, carrying the subspace
topology induced from the product topology. -/
def finiteSupportSubmodule (𝕜 : Type*) {L : Type*} (X : L → Type*)
    [Semiring 𝕜] [∀ l, AddCommMonoid (X l)] [∀ l, Module 𝕜 (X l)] :
    Submodule 𝕜 (∀ l, X l) where
  carrier := {x | Set.Finite {l | x l ≠ 0}}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).subset fun l hl ↦ by
    by_contra hnot
    have hx0 : x l = 0 := not_not.mp fun hxl ↦ hnot (Or.inl hxl)
    have hy0 : y l = 0 := not_not.mp fun hyl ↦ hnot (Or.inr hyl)
    exact hl (by simp [hx0, hy0])
  smul_mem' c {x} hx := hx.subset fun l hl h0 ↦ hl (by simp [h0])

/-- Definitional equality for the carrier of `Dynamics.finiteSupportSubmodule`. -/
lemma finiteSupportSubmodule_def (𝕜 : Type*) {L : Type*} (X : L → Type*)
    [Semiring 𝕜] [∀ l, AddCommMonoid (X l)] [∀ l, Module 𝕜 (X l)] :
    (finiteSupportSubmodule 𝕜 X : Set (∀ l, X l)) = {x | Set.Finite {l | x l ≠ 0}} :=
  rfl

/-- Membership characterization for `Dynamics.finiteSupportSubmodule`. -/
@[simp, grind =]
lemma mem_finiteSupportSubmodule_iff {𝕜 L : Type*} {X : L → Type*}
    [Semiring 𝕜] [∀ l, AddCommMonoid (X l)] [∀ l, Module 𝕜 (X l)] {x : ∀ l, X l} :
    x ∈ finiteSupportSubmodule 𝕜 X ↔ Set.Finite {l | x l ≠ 0} :=
  Iff.rfl

section CoordinateMaps

variable {𝕜 L : Type*} {X : L → Type*} [Semiring 𝕜]
  [∀ l, AddCommMonoid (X l)] [∀ l, Module 𝕜 (X l)] [∀ l, TopologicalSpace (X l)]

private lemma cle_one_apply {M : Type*} [AddCommMonoid M] [Module 𝕜 M] [TopologicalSpace M]
    (x : M) : (1 : M ≃L[𝕜] M) x = x := rfl

private lemma cle_mul_apply {M : Type*} [AddCommMonoid M] [Module 𝕜 M] [TopologicalSpace M]
    (U V : M ≃L[𝕜] M) (x : M) : (U * V) x = U (V x) := rfl

private lemma clm_mul_apply {M : Type*} [AddCommMonoid M] [Module 𝕜 M] [TopologicalSpace M]
    (U V : M →L[𝕜] M) (x : M) : (U * V) x = U (V x) := rfl

/-- Coordinatewise continuous linear automorphism $\prod_{\ell \in L} T_\ell$ on the topological
product $\prod_{\ell \in L} X_\ell$. -/
def piCLE (T : ∀ l : L, X l ≃L[𝕜] X l) : (∀ l, X l) ≃L[𝕜] (∀ l, X l) :=
  ContinuousLinearEquiv.piCongrRight T

/-- Definitional equality identifying `Dynamics.piCLE` with
`ContinuousLinearEquiv.piCongrRight`. -/
lemma piCLE_def (T : ∀ l : L, X l ≃L[𝕜] X l) :
    piCLE T = ContinuousLinearEquiv.piCongrRight T := rfl

@[simp, grind =]
lemma piCLE_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (x : ∀ l, X l) (l : L) :
    piCLE T x l = T l (x l) := rfl

@[simp, grind =]
lemma piCLE_symm_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (x : ∀ l, X l) (l : L) :
    (piCLE T).symm x l = (T l).symm (x l) := rfl

@[simp, grind =]
lemma piCLE_pow_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (n : ℕ) (x : ∀ l, X l) (l : L) :
    ((piCLE T ^ n) x) l = (T l ^ n) (x l) := by
  induction n generalizing x with
  | zero => simp [cle_one_apply]
  | succ n ih => rw [pow_succ, cle_mul_apply, ih, piCLE_apply, ← cle_mul_apply, ← pow_succ]

@[simp, grind =]
lemma piCLE_symm_pow_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (n : ℕ) (x : ∀ l, X l) (l : L) :
    (((piCLE T).symm ^ n) x) l = ((T l).symm ^ n) (x l) := by
  induction n generalizing x with
  | zero => simp [cle_one_apply]
  | succ n ih => rw [pow_succ, cle_mul_apply, ih, piCLE_symm_apply, ← cle_mul_apply, ← pow_succ]

@[simp, grind =]
lemma piCLE_zpow_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (k : ℤ) (x : ∀ l, X l) (l : L) :
    ((piCLE T ^ k) x) l = (T l ^ k) (x l) := by
  cases k with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast, piCLE_pow_apply]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]; exact piCLE_symm_pow_apply T (n + 1) x l

private lemma piMap_pow_apply (S : ∀ l : L, X l →L[𝕜] X l) (n : ℕ) (x : ∀ l, X l) (l : L) :
    ((ContinuousLinearMap.piMap S ^ n) x) l = (S l ^ n) (x l) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, clm_mul_apply, ih]
    change (S l ^ n) (S l (x l)) = (S l ^ (n + 1)) (x l)
    rw [← clm_mul_apply, ← pow_succ]

/-- Forward invariance of `Dynamics.finiteSupportSubmodule` under `Dynamics.piCLE T`. -/
lemma finiteSupport_mem_piCLE (T : ∀ l : L, X l ≃L[𝕜] X l)
    (x : ∀ l, X l) (hx : x ∈ finiteSupportSubmodule 𝕜 X) :
    piCLE T x ∈ finiteSupportSubmodule 𝕜 X :=
  (mem_finiteSupportSubmodule_iff.mp hx).subset fun _ hl h0 ↦ hl (by simp [h0])

/-- Backward invariance of `Dynamics.finiteSupportSubmodule` under `(Dynamics.piCLE T).symm`. -/
lemma finiteSupport_mem_piCLE_symm (T : ∀ l : L, X l ≃L[𝕜] X l)
    (x : ∀ l, X l) (hx : x ∈ finiteSupportSubmodule 𝕜 X) :
    (piCLE T).symm x ∈ finiteSupportSubmodule 𝕜 X :=
  (mem_finiteSupportSubmodule_iff.mp hx).subset fun _ hl h0 ↦ hl (by simp [h0])

/-- Forward invariance of `Dynamics.finiteSupportSubmodule` under `ContinuousLinearMap.piMap S`. -/
lemma finiteSupport_mem_piMap (S : ∀ l : L, X l →L[𝕜] X l)
    (x : ∀ l, X l) (hx : x ∈ finiteSupportSubmodule 𝕜 X) :
    ContinuousLinearMap.piMap S x ∈ finiteSupportSubmodule 𝕜 X :=
  (mem_finiteSupportSubmodule_iff.mp hx).subset fun _ hl h0 ↦ hl (by simp [Pi.map, h0])

/-- Restriction of `Dynamics.piCLE T` to `Dynamics.finiteSupportSubmodule`. -/
def directSumCLE (T : ∀ l : L, X l ≃L[𝕜] X l) :
    finiteSupportSubmodule 𝕜 X ≃L[𝕜] finiteSupportSubmodule 𝕜 X :=
  invariantSubmoduleCLE (piCLE T) (finiteSupportSubmodule 𝕜 X)
    (finiteSupport_mem_piCLE T) (finiteSupport_mem_piCLE_symm T)

/-- Definitional equality expressing `Dynamics.directSumCLE` via `Dynamics.invariantSubmoduleCLE`.
-/
lemma directSumCLE_def (T : ∀ l : L, X l ≃L[𝕜] X l) :
    directSumCLE T = invariantSubmoduleCLE (piCLE T) (finiteSupportSubmodule 𝕜 X)
      (finiteSupport_mem_piCLE T) (finiteSupport_mem_piCLE_symm T) := rfl

@[simp, grind =]
lemma coe_directSumCLE_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (y : finiteSupportSubmodule 𝕜 X)
    (l : L) : ((directSumCLE T y : finiteSupportSubmodule 𝕜 X) : ∀ i, X i) l = T l (y.val l) := rfl

@[simp, grind =]
lemma coe_directSumCLE_symm_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (y : finiteSupportSubmodule 𝕜 X)
    (l : L) :
    (((directSumCLE T).symm y : finiteSupportSubmodule 𝕜 X) : ∀ i, X i) l = (T l).symm (y.val l) :=
  rfl

@[simp, grind =]
lemma coe_directSumCLE_pow_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (n : ℕ)
    (y : finiteSupportSubmodule 𝕜 X) (l : L) :
    (((directSumCLE T ^ n) y : finiteSupportSubmodule 𝕜 X) : ∀ i, X i) l = (T l ^ n) (y.val l) := by
  rw [directSumCLE, coe_invariantSubmoduleCLE_pow_apply, piCLE_pow_apply]

@[simp, grind =]
lemma coe_directSumCLE_symm_pow_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (n : ℕ)
    (y : finiteSupportSubmodule 𝕜 X) (l : L) :
    ((((directSumCLE T).symm ^ n) y : finiteSupportSubmodule 𝕜 X) : ∀ i, X i) l =
      ((T l).symm ^ n) (y.val l) := by
  rw [directSumCLE, coe_invariantSubmoduleCLE_symm_pow_apply, piCLE_symm_pow_apply]

@[simp, grind =]
lemma coe_directSumCLE_zpow_apply (T : ∀ l : L, X l ≃L[𝕜] X l) (k : ℤ)
    (y : finiteSupportSubmodule 𝕜 X) (l : L) :
    (((directSumCLE T ^ k) y : finiteSupportSubmodule 𝕜 X) : ∀ i, X i) l = (T l ^ k) (y.val l) := by
  rw [directSumCLE, coe_invariantSubmoduleCLE_zpow_apply, piCLE_zpow_apply]

/-- Restriction of `ContinuousLinearMap.piMap S` to `Dynamics.finiteSupportSubmodule`. -/
def directSumCLM (S : ∀ l : L, X l →L[𝕜] X l) :
    finiteSupportSubmodule 𝕜 X →L[𝕜] finiteSupportSubmodule 𝕜 X :=
  (ContinuousLinearMap.piMap S).restrict (finiteSupport_mem_piMap S)

@[simp, grind =]
lemma coe_directSumCLM_apply (S : ∀ l : L, X l →L[𝕜] X l) (y : finiteSupportSubmodule 𝕜 X)
    (l : L) : ((directSumCLM S y : finiteSupportSubmodule 𝕜 X) : ∀ i, X i) l = S l (y.val l) := rfl

private lemma coe_directSumCLM_pow_apply (S : ∀ l : L, X l →L[𝕜] X l) (n : ℕ)
    (y : finiteSupportSubmodule 𝕜 X) (l : L) :
    (((directSumCLM S ^ n) y : finiteSupportSubmodule 𝕜 X) : ∀ i, X i) l = (S l ^ n) (y.val l) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, clm_mul_apply, ih, coe_directSumCLM_apply, ← clm_mul_apply, ← pow_succ]

private def coordEmbedL [DecidableEq L] (l₀ : L) :
    X l₀ →L[𝕜] finiteSupportSubmodule 𝕜 X where
  toFun z := ⟨Function.update 0 l₀ z,
    mem_finiteSupportSubmodule_iff.mpr <| (Set.finite_singleton l₀).subset fun l hl ↦ by
      by_contra hne
      exact hl (by simp [Function.update_of_ne hne])⟩
  map_add' z₁ z₂ := Subtype.ext <| funext fun l ↦ by
    by_cases h : l = l₀
    · subst h; simp
    · simp [Function.update_of_ne h]
  map_smul' c z := Subtype.ext <| funext fun l ↦ by
    by_cases h : l = l₀
    · subst h; simp
    · simp [Function.update_of_ne h]
  cont := Continuous.subtype_mk (continuous_pi fun l ↦ by
    by_cases h : l = l₀
    · subst h
      have : (fun z : X l ↦ Function.update (0 : ∀ i, X i) l z l) = fun z ↦ z :=
        funext fun z ↦ Function.update_self l z 0
      rw [this]; exact continuous_id'
    · have : (fun z : X l₀ ↦ Function.update (0 : ∀ i, X i) l₀ z l) = fun _ ↦ 0 :=
        funext fun z ↦ Function.update_of_ne h z 0
      rw [this]; exact continuous_const) _

private lemma coe_coordEmbedL_apply [DecidableEq L] (l₀ : L) (z : X l₀) :
    ((coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z : finiteSupportSubmodule 𝕜 X) : ∀ l, X l) =
      Function.update (0 : ∀ l, X l) l₀ z := rfl

private def coordProjL (l₀ : L) : finiteSupportSubmodule 𝕜 X →L[𝕜] X l₀ :=
  (ContinuousLinearMap.proj (R := 𝕜) (φ := X) l₀).comp (finiteSupportSubmodule 𝕜 X).subtypeL

private lemma coordProjL_coordEmbedL [DecidableEq L] (l₀ : L) (z : X l₀) :
    coordProjL (𝕜 := 𝕜) (X := X) l₀ (coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z) = z := by
  change ((coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z : finiteSupportSubmodule 𝕜 X) : ∀ l, X l) l₀ = z
  rw [coe_coordEmbedL_apply, Function.update_self]

private lemma directSumCLE_zpow_coordEmbedL [DecidableEq L] (T : ∀ l : L, X l ≃L[𝕜] X l)
    (l₀ : L) (k : ℤ) (z : X l₀) :
    (directSumCLE T ^ k) (coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z) =
      coordEmbedL (𝕜 := 𝕜) (X := X) l₀ ((T l₀ ^ k) z) := by
  ext l
  rw [coe_directSumCLE_zpow_apply, coe_coordEmbedL_apply, coe_coordEmbedL_apply]
  by_cases h : l = l₀
  · subst h; simp
  · simp [Function.update_of_ne h]

private lemma directSumCLE_pow_coordEmbedL [DecidableEq L] (T : ∀ l : L, X l ≃L[𝕜] X l)
    (l₀ : L) (n : ℕ) (z : X l₀) :
    (directSumCLE T ^ n) (coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z) =
      coordEmbedL (𝕜 := 𝕜) (X := X) l₀ ((T l₀ ^ n) z) := by
  simpa only [zpow_natCast] using directSumCLE_zpow_coordEmbedL T l₀ (n : ℤ) z

private lemma directSumCLE_symm_pow_coordEmbedL [DecidableEq L] (T : ∀ l : L, X l ≃L[𝕜] X l)
    (l₀ : L) (n : ℕ) (z : X l₀) :
    ((directSumCLE T).symm ^ n) (coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z) =
      coordEmbedL (𝕜 := 𝕜) (X := X) l₀ (((T l₀).symm ^ n) z) := by
  ext l
  rw [coe_directSumCLE_symm_pow_apply, coe_coordEmbedL_apply, coe_coordEmbedL_apply]
  by_cases h : l = l₀
  · subst h; simp
  · simp [Function.update_of_ne h]

private lemma directSumCLM_pow_coordEmbedL [DecidableEq L] (S : ∀ l : L, X l →L[𝕜] X l)
    (l₀ : L) (n : ℕ) (z : X l₀) :
    (directSumCLM S ^ n) (coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z) =
      coordEmbedL (𝕜 := 𝕜) (X := X) l₀ ((S l₀ ^ n) z) := by
  ext l
  rw [coe_directSumCLM_pow_apply, coe_coordEmbedL_apply, coe_coordEmbedL_apply]
  by_cases h : l = l₀
  · subst h; simp
  · simp [Function.update_of_ne h]

end CoordinateMaps

end ProductAndDirectSumDefs

section ProductExpansivity

section GeneralRing

variable {𝕜 L : Type*} {X : L → Type*} [SeminormedRing 𝕜]
  [∀ l, AddCommGroup (X l)] [∀ l, Module 𝕜 (X l)] [∀ l, TopologicalSpace (X l)]

private lemma coordEmbedL_ne_zero [DecidableEq L] (l₀ : L) {z : X l₀} (hz : z ≠ 0) :
    coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z ≠ 0 := fun h0 ↦
  hz (by simpa [h0] using (coordProjL_coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z).symm)

private lemma piCLE_tfae_of_pred (P : (ℤ → ℝ) → Prop) (T : ∀ l : L, X l ≃L[𝕜] X l) :
    List.TFAE
      [∀ x : ∀ l, X l, x ≠ 0 → ∃ q : Seminorm 𝕜 (∀ l, X l), Continuous q ∧
          P fun k ↦ q ((piCLE T ^ k) x),
       ∀ y : finiteSupportSubmodule 𝕜 X, y ≠ 0 →
          ∃ q : Seminorm 𝕜 (finiteSupportSubmodule 𝕜 X), Continuous q ∧
            P fun k ↦ q ((directSumCLE T ^ k) y),
       ∀ l : L, ∀ z : X l, z ≠ 0 → ∃ q : Seminorm 𝕜 (X l), Continuous q ∧
          P fun k ↦ q ((T l ^ k) z)] := by
  classical
  tfae_have 1 → 2 := fun h y hy ↦ by
    obtain ⟨q, hq, hP⟩ := h y.val (by simpa only [ne_eq, Submodule.coe_eq_zero] using hy)
    refine ⟨q.comp (finiteSupportSubmodule 𝕜 X).subtype, hq.comp continuous_subtypeVal, ?_⟩
    have heq : ∀ k : ℤ, (q.comp (finiteSupportSubmodule 𝕜 X).subtype) ((directSumCLE T ^ k) y) =
        q ((piCLE T ^ k) y.val) := fun k ↦ by
      change q ((directSumCLE T ^ k) y : ∀ l, X l) = _; congr 1; ext l
      rw [coe_directSumCLE_zpow_apply, piCLE_zpow_apply]
    simpa only [heq] using hP
  tfae_have 2 → 3 := fun h l₀ z hz ↦ by
    obtain ⟨q, hq, hP⟩ := h (coordEmbedL l₀ z) (coordEmbedL_ne_zero l₀ hz)
    refine ⟨q.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).toLinearMap,
      hq.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).continuous, ?_⟩
    have heq : ∀ k : ℤ, (q.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).toLinearMap) ((T l₀ ^ k) z) =
        q ((directSumCLE T ^ k) (coordEmbedL l₀ z)) := fun k ↦ by
      change q (coordEmbedL l₀ ((T l₀ ^ k) z)) = _; rw [directSumCLE_zpow_coordEmbedL]
    simpa only [heq] using hP
  tfae_have 3 → 1 := fun h x hx ↦ by
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hx
    obtain ⟨q, hq, hP⟩ := h l₀ (x l₀) hl₀
    refine ⟨q.comp (LinearMap.proj l₀), hq.comp (continuous_apply l₀), ?_⟩
    simpa only [Seminorm.comp_apply, LinearMap.proj_apply, piCLE_zpow_apply] using hP
  tfae_finish

private lemma piMap_tfae_of_pred (P : (ℕ → ℝ) → Prop) (S : ∀ l : L, X l →L[𝕜] X l) :
    List.TFAE
      [∀ x : ∀ l, X l, x ≠ 0 → ∃ q : Seminorm 𝕜 (∀ l, X l), Continuous q ∧
          P fun k ↦ q ((ContinuousLinearMap.piMap S ^ k) x),
       ∀ y : finiteSupportSubmodule 𝕜 X, y ≠ 0 →
          ∃ q : Seminorm 𝕜 (finiteSupportSubmodule 𝕜 X), Continuous q ∧
            P fun k ↦ q ((directSumCLM S ^ k) y),
       ∀ l : L, ∀ z : X l, z ≠ 0 → ∃ q : Seminorm 𝕜 (X l), Continuous q ∧
          P fun k ↦ q ((S l ^ k) z)] := by
  classical
  tfae_have 1 → 2 := fun h y hy ↦ by
    obtain ⟨q, hq, hP⟩ := h y.val (by simpa only [ne_eq, Submodule.coe_eq_zero] using hy)
    refine ⟨q.comp (finiteSupportSubmodule 𝕜 X).subtype, hq.comp continuous_subtypeVal, ?_⟩
    have heq : ∀ k : ℕ, (q.comp (finiteSupportSubmodule 𝕜 X).subtype) ((directSumCLM S ^ k) y) =
        q ((ContinuousLinearMap.piMap S ^ k) y.val) := fun k ↦ by
      change q ((directSumCLM S ^ k) y : ∀ l, X l) = _; congr 1; ext l
      rw [coe_directSumCLM_pow_apply, piMap_pow_apply]
    simpa only [heq] using hP
  tfae_have 2 → 3 := fun h l₀ z hz ↦ by
    obtain ⟨q, hq, hP⟩ := h (coordEmbedL l₀ z) (coordEmbedL_ne_zero l₀ hz)
    refine ⟨q.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).toLinearMap,
      hq.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).continuous, ?_⟩
    have heq : ∀ k : ℕ, (q.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).toLinearMap) ((S l₀ ^ k) z) =
        q ((directSumCLM S ^ k) (coordEmbedL l₀ z)) := fun k ↦ by
      change q (coordEmbedL l₀ ((S l₀ ^ k) z)) = _; rw [directSumCLM_pow_coordEmbedL]
    simpa only [heq] using hP
  tfae_have 3 → 1 := fun h x hx ↦ by
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hx
    obtain ⟨q, hq, hP⟩ := h l₀ (x l₀) hl₀
    refine ⟨q.comp (LinearMap.proj l₀), hq.comp (continuous_apply l₀), ?_⟩
    simpa only [Seminorm.comp_apply, LinearMap.proj_apply, piMap_pow_apply] using hP
  tfae_finish

/-- Three-way equivalence for intrinsic expansivity of an arbitrary product operator, its
restriction to the finitely supported external direct sum, and its coordinate factors. -/
theorem isExpansiveCLM_piCLE_tfae (T : ∀ l : L, X l ≃L[𝕜] X l) :
    List.TFAE [IsExpansiveCLM (piCLE T), IsExpansiveCLM (directSumCLE T),
      ∀ l : L, IsExpansiveCLM (T l)] :=
  piCLE_tfae_of_pred (fun g ↦ ¬ BddAbove (Set.range g)) T

/-- Intrinsic expansivity of a product automorphism holds iff every coordinate is expansive. -/
theorem isExpansiveCLM_piCLE_iff (T : ∀ l : L, X l ≃L[𝕜] X l) :
    IsExpansiveCLM (piCLE T) ↔ ∀ l : L, IsExpansiveCLM (T l) :=
  (isExpansiveCLM_piCLE_tfae T).out 1 3

/-- Intrinsic expansivity of a direct-sum automorphism holds iff every coordinate is expansive. -/
theorem isExpansiveCLM_directSumCLE_iff (T : ∀ l : L, X l ≃L[𝕜] X l) :
    IsExpansiveCLM (directSumCLE T) ↔ ∀ l : L, IsExpansiveCLM (T l) :=
  (isExpansiveCLM_piCLE_tfae T).out 2 3

/-- Three-way equivalence for intrinsic average expansivity of an arbitrary product operator, its
restriction to the finitely supported external direct sum, and its coordinate factors. -/
theorem isAverageExpansiveCLM_piCLE_tfae (T : ∀ l : L, X l ≃L[𝕜] X l) :
    List.TFAE [IsAverageExpansiveCLM (piCLE T), IsAverageExpansiveCLM (directSumCLE T),
      ∀ l : L, IsAverageExpansiveCLM (T l)] := by
  simpa only [← isAverageExpansiveCLM_iff] using
    piCLE_tfae_of_pred (fun g ↦ ¬ BddAbove (Set.range fun n : ℕ ↦
      (1 / (2 * (n : ℝ) + 1)) * ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g j)) T

/-- Intrinsic average expansivity of a product automorphism holds iff every coordinate is average
expansive. -/
theorem isAverageExpansiveCLM_piCLE_iff (T : ∀ l : L, X l ≃L[𝕜] X l) :
    IsAverageExpansiveCLM (piCLE T) ↔ ∀ l : L, IsAverageExpansiveCLM (T l) :=
  (isAverageExpansiveCLM_piCLE_tfae T).out 1 3

/-- Intrinsic average expansivity of a direct-sum automorphism holds iff every coordinate is
average expansive. -/
theorem isAverageExpansiveCLM_directSumCLE_iff (T : ∀ l : L, X l ≃L[𝕜] X l) :
    IsAverageExpansiveCLM (directSumCLE T) ↔ ∀ l : L, IsAverageExpansiveCLM (T l) :=
  (isAverageExpansiveCLM_piCLE_tfae T).out 2 3

/-- Three-way equivalence for intrinsic positive expansivity of an arbitrary product endomorphism,
its restriction to the finitely supported external direct sum, and its coordinate factors. -/
theorem isPositivelyExpansiveCLM_piMap_tfae (S : ∀ l : L, X l →L[𝕜] X l) :
    List.TFAE [IsPositivelyExpansiveCLM (ContinuousLinearMap.piMap S),
      IsPositivelyExpansiveCLM (directSumCLM S), ∀ l : L, IsPositivelyExpansiveCLM (S l)] :=
  piMap_tfae_of_pred (fun g ↦ ¬ BddAbove (Set.range g)) S

/-- Intrinsic positive expansivity of a product endomorphism holds iff every coordinate is
positively expansive. -/
theorem isPositivelyExpansiveCLM_piMap_iff (S : ∀ l : L, X l →L[𝕜] X l) :
    IsPositivelyExpansiveCLM (ContinuousLinearMap.piMap S) ↔
      ∀ l : L, IsPositivelyExpansiveCLM (S l) :=
  (isPositivelyExpansiveCLM_piMap_tfae S).out 1 3

/-- Three-way equivalence for intrinsic average positive expansivity of an arbitrary product
endomorphism, its restriction to the finitely supported external direct sum, and its coordinate
factors. -/
theorem isAveragePositivelyExpansiveCLM_piMap_tfae (S : ∀ l : L, X l →L[𝕜] X l) :
    List.TFAE [IsAveragePositivelyExpansiveCLM (ContinuousLinearMap.piMap S),
      IsAveragePositivelyExpansiveCLM (directSumCLM S),
      ∀ l : L, IsAveragePositivelyExpansiveCLM (S l)] := by
  simpa only [← isAveragePositivelyExpansiveCLM_iff] using
    piMap_tfae_of_pred (fun g ↦ ¬ BddAbove (Set.range fun n : ℕ ↦
      (1 / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range (n + 1), g j)) S

/-- Intrinsic average positive expansivity of a product endomorphism holds iff every coordinate is
average positively expansive. -/
theorem isAveragePositivelyExpansiveCLM_piMap_iff (S : ∀ l : L, X l →L[𝕜] X l) :
    IsAveragePositivelyExpansiveCLM (ContinuousLinearMap.piMap S) ↔
      ∀ l : L, IsAveragePositivelyExpansiveCLM (S l) :=
  (isAveragePositivelyExpansiveCLM_piMap_tfae S).out 1 3

private lemma isUniformlyExpansiveCLM_coord_of_directSumCLE {T : ∀ l : L, X l ≃L[𝕜] X l}
    (h : IsUniformlyExpansiveCLM (directSumCLE T)) (l₀ : L) :
    IsUniformlyExpansiveCLM (T l₀) := by
  classical
  intro q hq
  obtain ⟨r₀, hr₀, Spos₀, Sneg₀, hcov₀, hpos₀, hneg₀⟩ :=
    h (q.comp (coordProjL (𝕜 := 𝕜) (X := X) l₀).toLinearMap)
      (hq.comp (coordProjL (𝕜 := 𝕜) (X := X) l₀).continuous)
  refine ⟨r₀.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).toLinearMap,
    hr₀.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).continuous,
    coordEmbedL (𝕜 := 𝕜) (X := X) l₀ ⁻¹' Spos₀, coordEmbedL (𝕜 := 𝕜) (X := X) l₀ ⁻¹' Sneg₀,
    ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · ext z
    have hmem : z ∈ q.unitSphere ↔
        coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z ∈
          (q.comp (coordProjL (𝕜 := 𝕜) (X := X) l₀).toLinearMap).unitSphere := by
      simp only [Seminorm.mem_unitSphere_iff, Seminorm.comp_apply, ContinuousLinearMap.coe_coe,
        coordProjL_coordEmbedL]
    rw [hmem, hcov₀]; rfl
  · filter_upwards [hpos₀ M] with n hn z hz
    change M ≤ r₀ (coordEmbedL (𝕜 := 𝕜) (X := X) l₀ ((T l₀ ^ n) z))
    rw [← directSumCLE_pow_coordEmbedL]; exact hn _ hz
  · filter_upwards [hneg₀ M] with n hn z hz
    change M ≤ r₀ (coordEmbedL (𝕜 := 𝕜) (X := X) l₀ (((T l₀).symm ^ n) z))
    rw [← directSumCLE_symm_pow_coordEmbedL]; exact hn _ hz

private lemma isUniformlyPositivelyExpansiveCLM_coord_of_directSumCLM
    {S : ∀ l : L, X l →L[𝕜] X l} (h : IsUniformlyPositivelyExpansiveCLM (directSumCLM S))
    (l₀ : L) : IsUniformlyPositivelyExpansiveCLM (S l₀) := by
  classical
  intro q hq
  obtain ⟨r₀, hr₀, hpos₀⟩ :=
    h (q.comp (coordProjL (𝕜 := 𝕜) (X := X) l₀).toLinearMap)
      (hq.comp (coordProjL (𝕜 := 𝕜) (X := X) l₀).continuous)
  refine ⟨r₀.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).toLinearMap,
    hr₀.comp (coordEmbedL (𝕜 := 𝕜) (X := X) l₀).continuous, fun M ↦ ?_⟩
  filter_upwards [hpos₀ M] with n hn z hz
  have hz' : coordEmbedL (𝕜 := 𝕜) (X := X) l₀ z ∈
      (q.comp (coordProjL (𝕜 := 𝕜) (X := X) l₀).toLinearMap).unitSphere := by
    simpa only [Seminorm.mem_unitSphere_iff, Seminorm.comp_apply, ContinuousLinearMap.coe_coe,
      coordProjL_coordEmbedL] using hz
  change M ≤ r₀ (coordEmbedL (𝕜 := 𝕜) (X := X) l₀ ((S l₀ ^ n) z))
  rw [← directSumCLM_pow_coordEmbedL]; exact hn _ hz'

end GeneralRing

section Polynormable

variable {𝕜 L : Type*} {X : L → Type*} [RCLike 𝕜]
  [∀ l, AddCommGroup (X l)] [∀ l, Module 𝕜 (X l)] [∀ l, TopologicalSpace (X l)]

private def contSeminormFamily (l : L) :
    SeminormFamily 𝕜 (X l) {q : Seminorm 𝕜 (X l) // Continuous q} :=
  fun q ↦ q.val

/-- Three-way equivalence for intrinsic uniform expansivity of an arbitrary product automorphism,
its restriction to the finitely supported external direct sum, and its coordinate factors over
polynormable spaces. -/
theorem isUniformlyExpansiveCLM_piCLE_tfae [∀ l, PolynormableSpace 𝕜 (X l)]
    (T : ∀ l : L, X l ≃L[𝕜] X l) :
    List.TFAE [IsUniformlyExpansiveCLM (piCLE T),
      IsUniformlyExpansiveCLM (directSumCLE T),
      ∀ l : L, IsUniformlyExpansiveCLM (T l)] := by
  tfae_have 1 → 2 := fun h ↦ h.invariantSubmoduleCLE (finiteSupportSubmodule 𝕜 X) _ _
  tfae_have 2 → 3 := fun h l₀ ↦ isUniformlyExpansiveCLM_coord_of_directSumCLE h l₀
  tfae_have 3 → 1 := fun h ↦ by
    let P := SeminormFamily.sigma fun l : L ↦
      (contSeminormFamily (𝕜 := 𝕜) (X := X) l).comp (LinearMap.proj (R := 𝕜) (φ := X) l)
    have hP : WithSeminorms P :=
      withSeminorms_pi fun l ↦ PolynormableSpace.withSeminorms 𝕜 (X l)
    refine hP.isUniformlyExpansiveCLM_of_seminorms ?_
    rintro ⟨l, ⟨q, hq⟩⟩
    obtain ⟨r, hr, Spos₀, Sneg₀, hcov₀, hpos₀, hneg₀⟩ := h l q hq
    refine ⟨⟨l, ⟨r, hr⟩⟩, {x | x l ∈ Spos₀}, {x | x l ∈ Sneg₀}, ?_, fun M ↦ ?_, fun M ↦ ?_⟩
    · ext x
      change q (x l) = 1 ↔ x l ∈ Spos₀ ∨ x l ∈ Sneg₀
      rw [← Seminorm.mem_unitSphere_iff, hcov₀]; rfl
    · filter_upwards [hpos₀ M] with n hn x hx
      change M ≤ r (((piCLE T ^ n) x) l)
      rw [piCLE_pow_apply]; exact hn (x l) hx
    · filter_upwards [hneg₀ M] with n hn x hx
      change M ≤ r ((((piCLE T).symm ^ n) x) l)
      rw [piCLE_symm_pow_apply]; exact hn (x l) hx
  tfae_finish

/-- Intrinsic uniform expansivity of a product automorphism holds iff every coordinate is uniformly
expansive. -/
theorem isUniformlyExpansiveCLM_piCLE_iff [∀ l, PolynormableSpace 𝕜 (X l)]
    (T : ∀ l : L, X l ≃L[𝕜] X l) :
    IsUniformlyExpansiveCLM (piCLE T) ↔ ∀ l : L, IsUniformlyExpansiveCLM (T l) :=
  (isUniformlyExpansiveCLM_piCLE_tfae T).out 1 3

/-- Intrinsic uniform expansivity of a direct-sum automorphism holds iff every coordinate is
uniformly expansive. -/
theorem isUniformlyExpansiveCLM_directSumCLE_iff [∀ l, PolynormableSpace 𝕜 (X l)]
    (T : ∀ l : L, X l ≃L[𝕜] X l) :
    IsUniformlyExpansiveCLM (directSumCLE T) ↔ ∀ l : L, IsUniformlyExpansiveCLM (T l) :=
  (isUniformlyExpansiveCLM_piCLE_tfae T).out 2 3

/-- Seminorm-family wrapper for `Dynamics.isUniformlyExpansiveCLM_piCLE_tfae`. -/
theorem _root_.WithSeminorms.isUniformlyExpansiveCLM_piCLE_tfae {κ : L → Type*}
    {p : ∀ l : L, SeminormFamily 𝕜 (X l) (κ l)} (hp : ∀ l : L, WithSeminorms (p l))
    (T : ∀ l : L, X l ≃L[𝕜] X l) :
    List.TFAE [IsUniformlyExpansiveCLM (piCLE T),
      IsUniformlyExpansiveCLM (directSumCLE T),
      ∀ l : L, IsUniformlyExpansiveCLM (T l)] := by
  have : ∀ l : L, PolynormableSpace 𝕜 (X l) := fun l ↦ (hp l).toPolynormableSpace
  exact Dynamics.isUniformlyExpansiveCLM_piCLE_tfae T

/-- Three-way equivalence for intrinsic uniform positive expansivity of an arbitrary product
endomorphism, its restriction to the finitely supported external direct sum, and its coordinate
factors over polynormable spaces. -/
theorem isUniformlyPositivelyExpansiveCLM_piMap_tfae [∀ l, PolynormableSpace 𝕜 (X l)]
    (S : ∀ l : L, X l →L[𝕜] X l) :
    List.TFAE [IsUniformlyPositivelyExpansiveCLM (ContinuousLinearMap.piMap S),
      IsUniformlyPositivelyExpansiveCLM (directSumCLM S),
      ∀ l : L, IsUniformlyPositivelyExpansiveCLM (S l)] := by
  tfae_have 1 → 2 := fun h ↦ h.restrict (finiteSupportSubmodule 𝕜 X) _
  tfae_have 2 → 3 := fun h l₀ ↦ isUniformlyPositivelyExpansiveCLM_coord_of_directSumCLM h l₀
  tfae_have 3 → 1 := fun h ↦ by
    let P := SeminormFamily.sigma fun l : L ↦
      (contSeminormFamily (𝕜 := 𝕜) (X := X) l).comp (LinearMap.proj (R := 𝕜) (φ := X) l)
    have hP : WithSeminorms P :=
      withSeminorms_pi fun l ↦ PolynormableSpace.withSeminorms 𝕜 (X l)
    refine hP.isUniformlyPositivelyExpansiveCLM_of_seminorms ?_
    rintro ⟨l, ⟨q, hq⟩⟩
    obtain ⟨r, hr, hpos₀⟩ := h l q hq
    refine ⟨⟨l, ⟨r, hr⟩⟩, fun M ↦ ?_⟩
    filter_upwards [hpos₀ M] with n hn x hx
    have hx' : x l ∈ q.unitSphere := hx
    change M ≤ r (((ContinuousLinearMap.piMap S ^ n) x) l)
    rw [piMap_pow_apply]; exact hn (x l) hx'
  tfae_finish

/-- Intrinsic uniform positive expansivity of a product endomorphism holds iff every coordinate is
uniformly positively expansive. -/
theorem isUniformlyPositivelyExpansiveCLM_piMap_iff [∀ l, PolynormableSpace 𝕜 (X l)]
    (S : ∀ l : L, X l →L[𝕜] X l) :
    IsUniformlyPositivelyExpansiveCLM (ContinuousLinearMap.piMap S) ↔
      ∀ l : L, IsUniformlyPositivelyExpansiveCLM (S l) :=
  (isUniformlyPositivelyExpansiveCLM_piMap_tfae S).out 1 3

end Polynormable

end ProductExpansivity

section TopologicalDirectSum

section Defs

variable {𝕜 X ι : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [Fintype ι]

/-- A finite family of submodules `Y : ι → Submodule 𝕜 X` forms a topological direct sum
decomposition of `X` if the canonical summation map `(y : ∀ i, Y i) ↦ ∑ i, (y i : X)` is a
continuous linear equivalence `(∀ i, Y i) ≃L[𝕜] X`. -/
def IsTopologicalDirectSum (Y : ι → Submodule 𝕜 X) : Prop :=
  ∃ e : (∀ i : ι, Y i) ≃L[𝕜] X, ∀ y : ∀ i : ι, Y i, e y = ∑ i : ι, (y i : X)

/-- Propositional equality unfolding `Dynamics.IsTopologicalDirectSum`. -/
lemma isTopologicalDirectSum_def (Y : ι → Submodule 𝕜 X) :
    IsTopologicalDirectSum Y =
      (∃ e : (∀ i : ι, Y i) ≃L[𝕜] X, ∀ y : ∀ i : ι, Y i, e y = ∑ i : ι, (y i : X)) :=
  rfl

/-- Characterization of `Dynamics.IsTopologicalDirectSum`. -/
@[simp, grind =]
lemma isTopologicalDirectSum_iff {Y : ι → Submodule 𝕜 X} :
    IsTopologicalDirectSum Y ↔
      ∃ e : (∀ i : ι, Y i) ≃L[𝕜] X, ∀ y : ∀ i : ι, Y i, e y = ∑ i : ι, (y i : X) :=
  Iff.rfl

/-- The canonical continuous linear equivalence `(∀ i, Y i) ≃L[𝕜] X` associated to a finite
topological direct sum decomposition `h : Dynamics.IsTopologicalDirectSum Y`. -/
noncomputable def IsTopologicalDirectSum.equiv {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) : (∀ i : ι, Y i) ≃L[𝕜] X :=
  Classical.choose h

@[simp, grind =]
lemma IsTopologicalDirectSum.equiv_apply {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (y : ∀ i : ι, Y i) :
    h.equiv y = ∑ i : ι, (y i : X) :=
  Classical.choose_spec h y

lemma IsTopologicalDirectSum.sum_equiv_symm {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (x : X) :
    ∑ i : ι, (h.equiv.symm x i : X) = x := by
  simpa only [h.equiv_apply] using h.equiv.apply_symm_apply x

private lemma IsTopologicalDirectSum.equiv_symm_coe_eq [DecidableEq ι] {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (i : ι) (y : Y i) (j : ι) :
    (h.equiv.symm (y : X) j : X) = if j = i then (y : X) else 0 := by
  let z : ∀ k : ι, Y k := fun k ↦ if hk : k = i then hk ▸ y else 0
  have hz : h.equiv z = (y : X) := by
    rw [h.equiv_apply, Finset.sum_eq_single i]
    · simp [z]
    · intro k _ hki; simp [z, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have heq : h.equiv.symm (y : X) = z := by
    rw [← hz, ContinuousLinearEquiv.symm_apply_apply]
  rw [heq]
  by_cases hj : j = i
  · subst hj; simp [z]
  · simp [z, hj]

/-- For `y : Y i`, the `i`-th coordinate of `h.equiv.symm (y : X)` is `y`. -/
@[simp]
lemma IsTopologicalDirectSum.equiv_symm_coe_self {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (i : ι) (y : Y i) :
    h.equiv.symm (y : X) i = y := by
  classical
  apply Subtype.ext
  simpa only [↓reduceIte] using h.equiv_symm_coe_eq i y i

/-- For `y : Y i` and `j ≠ i`, the `j`-th coordinate of `h.equiv.symm (y : X)` is `0`. -/
lemma IsTopologicalDirectSum.equiv_symm_coe_of_ne {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) {i j : ι} (hji : j ≠ i) (y : Y i) :
    h.equiv.symm (y : X) j = 0 := by
  classical
  apply Subtype.ext
  simpa only [hji, ↓reduceIte, ZeroMemClass.coe_zero] using h.equiv_symm_coe_eq i y j

/-- Automatic two-sided invariance on a finite topological direct sum: if an automorphism
`T : X ≃L[𝕜] X` maps every summand `Y i` into itself, then `T.symm` also maps every `Y i` into
itself. -/
theorem IsTopologicalDirectSum.symm_mem_of_mem {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (T : X ≃L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, T y ∈ Y i)
    (i : ι) {y : X} (hy : y ∈ Y i) : T.symm y ∈ Y i := by
  let z : ∀ j : ι, Y j := h.equiv.symm (T.symm y)
  let w : ∀ j : ι, Y j := fun j ↦ ⟨T (z j : X), hY j (z j : X) (z j).property⟩
  have hw : h.equiv w = y := by
    rw [h.equiv_apply]
    calc ∑ j : ι, (w j : X) = ∑ j : ι, T (z j : X) := rfl
      _ = T (∑ j : ι, (z j : X)) := (map_sum T _ _).symm
      _ = T (T.symm y) := by rw [h.sum_equiv_symm]
      _ = y := T.apply_symm_apply y
  have hw_eq : w = h.equiv.symm y := by rw [← hw, ContinuousLinearEquiv.symm_apply_apply]
  have hz_zero : ∀ j : ι, j ≠ i → (z j : X) = 0 := fun j hji ↦ by
    have hTj : T (z j : X) = 0 := by
      have hcomp := congrArg (fun f : ∀ k : ι, Y k ↦ (f j : X)) hw_eq
      change T (z j : X) = (h.equiv.symm (⟨y, hy⟩ : Y i) j : X) at hcomp
      rw [hcomp, h.equiv_symm_coe_of_ne hji]; rfl
    exact T.injective (by simpa only [map_zero] using hTj)
  have hsum : T.symm y = (z i : X) := by
    rw [← h.sum_equiv_symm (T.symm y), Finset.sum_eq_single i]
    · intro j _ hji; exact hz_zero j hji
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]; exact (z i).property

/-- Consequently, forward invariance of every summand under `T : X ≃L[𝕜] X` implies bijective
invariance `T '' (Y i : Set X) = Y i` for every `i`. -/
theorem IsTopologicalDirectSum.image_coe_eq {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (T : X ≃L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, T y ∈ Y i)
    (i : ι) : T '' (Y i : Set X) = (Y i : Set X) :=
  (image_coe_eq_iff_mem_and_symm_mem T (Y i)).mpr
    ⟨hY i, fun _ hy ↦ h.symm_mem_of_mem T hY i hy⟩

end Defs

section ExpansivityEquivalences

variable {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [Fintype ι]

private lemma IsTopologicalDirectSum.equiv_conj_piCLE {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (T : X ≃L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, T y ∈ Y i)
    (z : ∀ i : ι, Y i) :
    h.equiv (piCLE (fun i ↦ invariantSubmoduleCLE T (Y i) (hY i)
      (fun _ hy ↦ h.symm_mem_of_mem T hY i hy)) z) = T (h.equiv z) := by
  rw [h.equiv_apply, h.equiv_apply, map_sum]; rfl

private lemma IsTopologicalDirectSum.equiv_conj_piMap {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (S : X →L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, S y ∈ Y i)
    (z : ∀ i : ι, Y i) :
    h.equiv (ContinuousLinearMap.piMap (fun i ↦ S.restrict (hY i)) z) = S (h.equiv z) := by
  rw [h.equiv_apply, h.equiv_apply, map_sum]; rfl

/-- Finite topological direct sum characterization of intrinsic expansivity. -/
theorem IsTopologicalDirectSum.isExpansiveCLM_iff {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (T : X ≃L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, T y ∈ Y i) :
    IsExpansiveCLM T ↔
      ∀ i : ι, IsExpansiveCLM
        (invariantSubmoduleCLE T (Y i) (hY i) (fun _ hy ↦ h.symm_mem_of_mem T hY i hy)) := by
  rw [← isExpansiveCLM_iff_of_conjugate (h.equiv_conj_piCLE T hY), isExpansiveCLM_piCLE_iff]

/-- Finite topological direct sum characterization of intrinsic average expansivity. -/
theorem IsTopologicalDirectSum.isAverageExpansiveCLM_iff {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (T : X ≃L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, T y ∈ Y i) :
    IsAverageExpansiveCLM T ↔
      ∀ i : ι, IsAverageExpansiveCLM
        (invariantSubmoduleCLE T (Y i) (hY i) (fun _ hy ↦ h.symm_mem_of_mem T hY i hy)) := by
  rw [← isAverageExpansiveCLM_iff_of_conjugate (h.equiv_conj_piCLE T hY),
    isAverageExpansiveCLM_piCLE_iff]

/-- Finite topological direct sum characterization of intrinsic positive expansivity. -/
theorem IsTopologicalDirectSum.isPositivelyExpansiveCLM_iff {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (S : X →L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, S y ∈ Y i) :
    IsPositivelyExpansiveCLM S ↔ ∀ i : ι, IsPositivelyExpansiveCLM (S.restrict (hY i)) := by
  rw [← isPositivelyExpansiveCLM_iff_of_conjugate (h.equiv_conj_piMap S hY),
    isPositivelyExpansiveCLM_piMap_iff]

/-- Finite topological direct sum characterization of intrinsic average positive expansivity. -/
theorem IsTopologicalDirectSum.isAveragePositivelyExpansiveCLM_iff {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (S : X →L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, S y ∈ Y i) :
    IsAveragePositivelyExpansiveCLM S ↔
      ∀ i : ι, IsAveragePositivelyExpansiveCLM (S.restrict (hY i)) := by
  rw [← isAveragePositivelyExpansiveCLM_iff_of_conjugate (h.equiv_conj_piMap S hY),
    isAveragePositivelyExpansiveCLM_piMap_iff]

end ExpansivityEquivalences

section UniformDirectSum

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [Fintype ι] [PolynormableSpace 𝕜 X]

/-- Finite topological direct sum characterization of intrinsic uniform expansivity on a
polynormable space over an `RCLike` field. -/
theorem IsTopologicalDirectSum.isUniformlyExpansiveCLM_iff {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (T : X ≃L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, T y ∈ Y i) :
    IsUniformlyExpansiveCLM T ↔
      ∀ i : ι, IsUniformlyExpansiveCLM
        (invariantSubmoduleCLE T (Y i) (hY i) (fun _ hy ↦ h.symm_mem_of_mem T hY i hy)) := by
  rw [← isUniformlyExpansiveCLM_iff_of_conjugate (h.equiv_conj_piCLE T hY),
    isUniformlyExpansiveCLM_piCLE_iff]

/-- Finite topological direct sum characterization of intrinsic uniform positive expansivity on a
polynormable space over an `RCLike` field. -/
theorem IsTopologicalDirectSum.isUniformlyPositivelyExpansiveCLM_iff {Y : ι → Submodule 𝕜 X}
    (h : IsTopologicalDirectSum Y) (S : X →L[𝕜] X) (hY : ∀ i : ι, ∀ y ∈ Y i, S y ∈ Y i) :
    IsUniformlyPositivelyExpansiveCLM S ↔
      ∀ i : ι, IsUniformlyPositivelyExpansiveCLM (S.restrict (hY i)) := by
  rw [← isUniformlyPositivelyExpansiveCLM_iff_of_conjugate (h.equiv_conj_piMap S hY),
    isUniformlyPositivelyExpansiveCLM_piMap_iff]

end UniformDirectSum

end TopologicalDirectSum

section ProductWitnesses

/-- The two coordinate axes of `ℝ × ℝ` as a `Fin 2`-indexed family of submodules. -/
def planeAxes : Fin 2 → Submodule ℝ (ℝ × ℝ)
  | ⟨0, _⟩ => LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  | ⟨1, _⟩ => LinearMap.ker (LinearMap.fst ℝ ℝ ℝ)

/-- `ℝ × ℝ` is the finite topological direct sum of `Dynamics.planeAxes`. -/
theorem isTopologicalDirectSum_planeAxes : IsTopologicalDirectSum planeAxes := by
  let e : (∀ i : Fin 2, planeAxes i) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y ↦ (y 0).val + (y 1).val
      invFun := fun x i ↦ match i with
        | ⟨0, _⟩ => ⟨(x.1, 0), rfl⟩
        | ⟨1, _⟩ => ⟨(0, x.2), rfl⟩
      left_inv := fun y ↦ funext fun i ↦ by
        have hy0 : (y 0).val.2 = 0 := (y 0).property
        have hy1 : (y 1).val.1 = 0 := (y 1).property
        fin_cases i <;> apply Subtype.ext <;> ext <;> simp [hy0, hy1]
      right_inv := fun x ↦ by ext <;> simp
      map_add' := fun y₁ y₂ ↦ by ext <;> simp <;> ring
      map_smul' := fun c y ↦ by ext <;> simp
      continuous_toFun :=
        (continuous_subtypeVal.comp (continuous_apply 0)).add
          (continuous_subtypeVal.comp (continuous_apply 1))
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i
        · exact (continuous_fst.prodMk continuous_const).subtype_mk _
        · exact (continuous_const.prodMk continuous_snd).subtype_mk _ }
  exact ⟨e, fun y ↦ by simp [e, Fin.sum_univ_two]⟩

/-- Nontrivial witness for `Dynamics.IsTopologicalDirectSum` on `ℝ × ℝ`, together with a negative
witness showing that repeating the first axis is not a topological direct sum. -/
theorem exists_nontrivial_topologicalDirectSum_witness :
    ∃ (X : Type) (_ : Nontrivial X) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (Y : Fin 2 → Submodule ℝ X) (h : IsTopologicalDirectSum Y) (T : X ≃L[ℝ] X)
      (hY : ∀ i, ∀ y ∈ Y i, T y ∈ Y i),
      IsUniformlyExpansiveCLM T ∧
        (∀ i, IsUniformlyExpansiveCLM
          (invariantSubmoduleCLE T (Y i) (hY i) (fun _ hy ↦ h.symm_mem_of_mem T hY i hy))) ∧
        ¬ IsTopologicalDirectSum (fun _ : Fin 2 ↦ Y 0) := by
  have hY : ∀ i : Fin 2, ∀ y ∈ planeAxes i, hyperbolicDiagEquiv y ∈ planeAxes i := by
    intro i y hy
    fin_cases i
    · change (2⁻¹ : ℝ) * y.2 = 0; have hy2 : y.2 = 0 := hy; rw [hy2, mul_zero]
    · change (2 : ℝ) * y.1 = 0; have hy1 : y.1 = 0 := hy; rw [hy1, mul_zero]
  have hnot : ¬ IsTopologicalDirectSum (fun _ : Fin 2 ↦ planeAxes 0) := by
    rintro ⟨e, he⟩
    obtain ⟨y, hy⟩ := e.surjective (0, 1)
    have h2 : (e y).2 = 0 := by
      rw [he, Fin.sum_univ_two]
      have h0 : (y 0).val.2 = 0 := (y 0).property
      have h1 : (y 1).val.2 = 0 := (y 1).property
      simp [h0, h1]
    rw [hy] at h2; norm_num at h2
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, planeAxes,
    isTopologicalDirectSum_planeAxes, hyperbolicDiagEquiv, hY,
    isUniformlyExpansiveCLM_hyperbolicDiagEquiv,
    (isTopologicalDirectSum_planeAxes.isUniformlyExpansiveCLM_iff hyperbolicDiagEquiv hY).mp
      isUniformlyExpansiveCLM_hyperbolicDiagEquiv,
    hnot⟩

/-- Nontrivial infinite-product witness on `ℕ → ℝ` and its finitely supported direct sum. -/
theorem exists_infinite_product_uniformlyExpansive_witness :
    ∃ (T : ∀ _ : ℕ, ℝ ≃L[ℝ] ℝ),
      IsUniformlyExpansiveCLM (piCLE T) ∧ IsUniformlyExpansiveCLM (directSumCLE T) := by
  let D : ℝ ≃L[ℝ] ℝ :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num)
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have hD_pow : ∀ (n : ℕ) (x : ℝ), (D ^ n) x = (2 : ℝ) ^ n * x := by
    intro n x
    induction n generalizing x with
    | zero => simp [cle_one_apply]
    | succ n ih =>
      rw [pow_succ, cle_mul_apply, ih]
      change (2 : ℝ) ^ n * (2 * x) = (2 : ℝ) ^ (n + 1) * x; ring
  have hD : IsUniformlyExpansiveCLM D := by
    rw [isUniformlyExpansiveCLM_normed_iff]
    refine ⟨Metric.sphere (0 : ℝ) 1, ∅, by simp, fun M ↦ ?_,
      fun _ ↦ Filter.Eventually.of_forall fun _ _ hx ↦ False.elim hx⟩
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [Filter.tendsto_atTop.mp hlim M] with n hn x hx
    have hx1 : |x| = 1 := by simpa only [mem_sphere_zero_iff_norm, Real.norm_eq_abs] using hx
    rw [hD_pow, Real.norm_eq_abs, abs_mul, hx1, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n)]
    exact hn
  exact ⟨fun _ ↦ D,
    (isUniformlyExpansiveCLM_piCLE_iff (fun _ : ℕ ↦ D)).mpr (fun _ ↦ hD),
    (isUniformlyExpansiveCLM_directSumCLE_iff (fun _ : ℕ ↦ D)).mpr (fun _ ↦ hD)⟩

end ProductWitnesses

end Dynamics
