/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.OneParamSubgroup
public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition

/-!
# Global Adelic Schwartz--Bruhat Space and Euler Directional Derivative

For a number field $F$, this module defines the global adelic Schwartz--Bruhat space
$\mathcal{S}(\mathbb{A}_F)$ as the $\mathbb{C}$-linear span of pure tensors
$f_\infty \otimes f_f$, where $f_\infty \in \mathcal{S}(F_\infty, \mathbb{C})$ is an archimedean
Schwartz function on the Minkowski mixed space and $f_f \in C_c^\infty(\mathbb{A}_{F,f})$ is a
locally constant compactly supported function on the finite adeles.

It develops elementary finite-place products supported in $\prod_{v \notin S} \mathcal{O}_v$,
multiplicative translation by global ideles $g \in \mathbb{A}_F^\times$, and the archimedean
Euler directional derivative operator $f \mapsto (x \mapsto Df(x)(a \cdot x))$ on
$\mathcal{S}(F_\infty, \mathbb{C})$, together with a concrete Gaussian witness on every number
field $F$.

## Main declarations

* `TauCeti.GlobalNumberFields.pureTensor`: pure tensor $f_\infty \otimes f_f$ on $\mathbb{A}_F$,
  with evaluation, bilinearity, and continuity API.
* `TauCeti.GlobalNumberFields.AdelicSchwartz`: the global Schwartz--Bruhat $\mathbb{C}$-submodule
  $\mathcal{S}(\mathbb{A}_F) \subseteq (\mathbb{A}_F \to \mathbb{C})$, with
  `exists_finset_sum_pureTensor`, `continuous_of_mem_adelicSchwartz`, and
  `exists_isCompact_finiteSupport_of_mem_adelicSchwartz`.
* `TauCeti.GlobalNumberFields.finitePlaceProd`,
  `TauCeti.GlobalNumberFields.indicator_integralAdeles_mem_localSchwartz`,
  `TauCeti.GlobalNumberFields.finitePlaceProd_mem_localSchwartz`,
  `TauCeti.GlobalNumberFields.pureTensor_finitePlaceProd_mem_adelicSchwartz`: elementary
  finite-place products and their membership in $C_c^\infty(\mathbb{A}_{F,f})$ and
  $\mathcal{S}(\mathbb{A}_F)$.
* `TauCeti.GlobalNumberFields.mixedMulCLE`, `TauCeti.GlobalNumberFields.mulTranslateFun`,
  `TauCeti.GlobalNumberFields.mulTranslateFun_mem_adelicSchwartz`,
  `TauCeti.GlobalNumberFields.mulTranslate`: idelic multiplicative translation on
  $\mathcal{S}(\mathbb{A}_F)$.
* `TauCeti.GlobalNumberFields.mixedDirDerivCLM`,
  `TauCeti.GlobalNumberFields.mixedDirDerivCLM_apply`,
  `TauCeti.GlobalNumberFields.tsupport_mixedDirDerivCLM_subset`,
  `TauCeti.GlobalNumberFields.hasCompactSupport_mixedDirDerivCLM`,
  `TauCeti.GlobalNumberFields.hasDerivAt_schwartz_comp_curve`: archimedean Euler directional
  derivative on $\mathcal{S}(F_\infty, \mathbb{C})$.
* `TauCeti.GlobalNumberFields.dirDerivFun`, `TauCeti.GlobalNumberFields.dirDeriv`,
  `TauCeti.GlobalNumberFields.dirDerivFun_mem_adelicSchwartz`,
  `TauCeti.GlobalNumberFields.hasDerivAt_mulTranslate_one`,
  `TauCeti.GlobalNumberFields.dirDeriv_apply_zero`: global directional derivative
  $\partial_\gamma : \mathcal{S}(\mathbb{A}_F) \to \mathcal{S}(\mathbb{A}_F)$ along a continuous
  one-parameter subgroup $\gamma : \mathbb{R}_{>0} \to \mathbb{A}_F^\times$ (Lemma 2.2.4.1).
* `TauCeti.GlobalNumberFields.stdGaussianAdelicSchwartz`: canonical global Gaussian witness in
  $\mathcal{S}(\mathbb{A}_F)$ taking value $1$ at $0$.

## Source correspondence

Global adelic Schwartz--Bruhat infrastructure for Section 2.2.4 Part 2 (adelic theta series and
global idelic Schwartz calculus).
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped SchwartzMap

namespace TauCeti.GlobalNumberFields

attribute [local instance] Classical.propDecidable

/-! ### Pure Tensors and the Global Schwartz--Bruhat Space -/

section AdelicSchwartz

variable (F : Type*) [Field F] [NumberField F]

/-- The pure tensor $f_\infty \otimes f_f$ on $\mathbb{A}_F$, sending $(a_\infty, a_f)$ to
$f_\infty(\iota_\infty(a_\infty)) \cdot f_f(a_f)$ via the canonical homeomorphism
$\iota_\infty : F_\infty \xrightarrow{\sim} \mathrm{mixedSpace}(F)$. -/
def pureTensor (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) (a : AdeleRing (𝓞 F) F) : ℂ :=
  f_inf (InfiniteAdeleRing.homeomorphMixedSpace F a.1) * f_f a.2

/-- Definitional expansion of `pureTensor`. -/
theorem pureTensor_def (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    pureTensor F f_inf f_f = fun a ↦
      f_inf (InfiniteAdeleRing.homeomorphMixedSpace F a.1) * f_f a.2 := by
  rfl

@[simp, grind =]
theorem pureTensor_apply (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) (a : AdeleRing (𝓞 F) F) :
    pureTensor F f_inf f_f a =
      f_inf (InfiniteAdeleRing.homeomorphMixedSpace F a.1) * f_f a.2 := by
  rfl

@[simp, grind =]
theorem pureTensor_zero_left (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    pureTensor F (0 : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) f_f = 0 := by
  ext a
  simp

@[simp, grind =]
theorem pureTensor_zero_right (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) :
    pureTensor F f_inf (0 : FiniteAdeleRing (𝓞 F) F → ℂ) = 0 := by
  ext a
  simp

@[simp, grind =]
theorem pureTensor_add_left (f_inf g_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    pureTensor F (f_inf + g_inf) f_f = pureTensor F f_inf f_f + pureTensor F g_inf f_f := by
  ext a
  simp [add_mul]

@[simp, grind =]
theorem pureTensor_add_right (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f g_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    pureTensor F f_inf (f_f + g_f) = pureTensor F f_inf f_f + pureTensor F f_inf g_f := by
  ext a
  simp [mul_add]

@[simp, grind =]
theorem pureTensor_smul_left (c : ℂ) (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    pureTensor F (c • f_inf) f_f = c • pureTensor F f_inf f_f := by
  ext a
  simp [mul_assoc]

@[simp, grind =]
theorem pureTensor_smul_right (c : ℂ) (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    pureTensor F f_inf (c • f_f) = c • pureTensor F f_inf f_f := by
  ext a
  simp only [pureTensor_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Evaluating a pure tensor at `0 : 𝔸_F` yields `f_inf 0 * f_f 0`. -/
theorem pureTensor_zero_arg (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    pureTensor F f_inf f_f 0 = f_inf 0 * f_f 0 := by
  have h0 : InfiniteAdeleRing.homeomorphMixedSpace F (0 : AdeleRing (𝓞 F) F).1 = 0 := by
    rw [InfiniteAdeleRing.homeomorphMixedSpace_apply]
    exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  rw [pureTensor_apply, h0]
  rfl

/-- A pure tensor `pureTensor F f_inf f_f` is continuous whenever its finite part `f_f` is locally
constant. -/
theorem continuous_pureTensor (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {f_f : FiniteAdeleRing (𝓞 F) F → ℂ} (hf_f : IsLocallyConstant f_f) :
    Continuous (pureTensor F f_inf f_f) := by
  have h1 : Continuous fun a : AdeleRing (𝓞 F) F ↦
      f_inf (InfiniteAdeleRing.homeomorphMixedSpace F a.1) :=
    f_inf.continuous.comp
      ((InfiniteAdeleRing.homeomorphMixedSpace F).continuous.comp continuous_fst)
  have h2 : Continuous fun a : AdeleRing (𝓞 F) F ↦ f_f a.2 :=
    hf_f.continuous.comp continuous_snd
  exact h1.mul h2

/-- The global adelic Schwartz--Bruhat space $\mathcal{S}(\mathbb{A}_F)$, defined as the
$\mathbb{C}$-linear span of pure tensors $f_\infty \otimes f_f$ with
$f_\infty \in \mathcal{S}(\mathrm{mixedSpace}(F), \mathbb{C})$ and
$f_f \in C_c^\infty(\mathbb{A}_{F,f})$. -/
def AdelicSchwartz : Submodule ℂ (AdeleRing (𝓞 F) F → ℂ) :=
  Submodule.span ℂ {g | ∃ (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (f_f : FiniteAdeleRing (𝓞 F) F → ℂ),
      f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F) ∧ g = pureTensor F f_inf f_f}

/-- Definitional expansion of `AdelicSchwartz`. -/
theorem AdelicSchwartz_def :
    AdelicSchwartz F = Submodule.span ℂ {g | ∃ (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
      (f_f : FiniteAdeleRing (𝓞 F) F → ℂ),
        f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F) ∧ g = pureTensor F f_inf f_f} := by
  rfl

/-- Every pure tensor whose finite component lies in `TauCeti.localSchwartz` belongs to
`AdelicSchwartz F`. -/
theorem pureTensor_mem_adelicSchwartz (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {f_f : FiniteAdeleRing (𝓞 F) F → ℂ}
    (hf_f : f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) :
    pureTensor F f_inf f_f ∈ AdelicSchwartz F :=
  Submodule.subset_span ⟨f_inf, f_f, hf_f, rfl⟩

/-- Every global adelic Schwartz--Bruhat function is a finite sum of pure tensors
`pureTensor F (f_inf i) (f_f i)` with each `f_f i ∈ TauCeti.localSchwartz`. -/
theorem exists_finset_sum_pureTensor {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) :
    ∃ (n : ℕ) (f_inf : Fin n → 𝓢(mixedEmbedding.mixedSpace F, ℂ))
      (f_f : Fin n → FiniteAdeleRing (𝓞 F) F → ℂ),
      (∀ i, f_f i ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) ∧
      f = ∑ i : Fin n, pureTensor F (f_inf i) (f_f i) := by
  classical
  refine Submodule.span_induction (p := fun g _ ↦
    ∃ (n : ℕ) (f_inf : Fin n → 𝓢(mixedEmbedding.mixedSpace F, ℂ))
      (f_f : Fin n → FiniteAdeleRing (𝓞 F) F → ℂ),
      (∀ i, f_f i ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) ∧
      g = ∑ i : Fin n, pureTensor F (f_inf i) (f_f i)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨f_inf, f_f, hf_f, rfl⟩
    exact ⟨1, fun _ ↦ f_inf, fun _ ↦ f_f, fun _ ↦ hf_f, by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  · rintro _ _ _ _ ⟨n₁, f_inf₁, f_f₁, hf₁, rfl⟩ ⟨n₂, f_inf₂, f_f₂, hf₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append f_inf₁ f_inf₂, Fin.append f_f₁ f_f₂, fun i ↦ ?_, ?_⟩
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa using hf₁ j
      · simpa using hf₂ j
    · rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp
  · rintro c _ _ ⟨n, f_inf, f_f, hf_f, rfl⟩
    refine ⟨n, fun i ↦ c • f_inf i, f_f, hf_f, ?_⟩
    simp only [pureTensor_smul_left, ← Finset.smul_sum]

/-- Every function in `AdelicSchwartz F` is continuous on `AdeleRing (𝓞 F) F`. -/
theorem continuous_of_mem_adelicSchwartz {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) :
    Continuous f := by
  obtain ⟨n, f_inf, f_f, hf_f, rfl⟩ := exists_finset_sum_pureTensor F hf
  have hsum : ∀ s : Finset (Fin n), Continuous (∑ i ∈ s, pureTensor F (f_inf i) (f_f i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact continuous_const
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (continuous_pureTensor F (f_inf a)
        ((TauCeti.mem_localSchwartz_iff.mp (hf_f a)).1)).add ih
  exact hsum Finset.univ

/-- Every function in `AdelicSchwartz F` vanishes outside a compact subset of the finite adele
ring. -/
theorem exists_isCompact_finiteSupport_of_mem_adelicSchwartz {f : AdeleRing (𝓞 F) F → ℂ}
    (hf : f ∈ AdelicSchwartz F) :
    ∃ K : Set (FiniteAdeleRing (𝓞 F) F), IsCompact K ∧
      ∀ a : AdeleRing (𝓞 F) F, a.2 ∉ K → f a = 0 := by
  obtain ⟨n, f_inf, f_f, hf_f, rfl⟩ := exists_finset_sum_pureTensor F hf
  refine ⟨⋃ i : Fin n, tsupport (f_f i),
    isCompact_iUnion fun i ↦ (TauCeti.mem_localSchwartz_iff.mp (hf_f i)).2, fun a ha ↦ ?_⟩
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : a.2 ∉ tsupport (f_f i) := fun h ↦ ha (Set.mem_iUnion.mpr ⟨i, h⟩)
  rw [pureTensor_apply, image_eq_zero_of_notMem_tsupport hi, mul_zero]

end AdelicSchwartz

/-! ### Elementary Finite-Place Products -/

section FinitePlaceProd

variable (F : Type*) [Field F] [NumberField F]

/-- Elementary finite-place product on $\mathbb{A}_{F,f}$: given a finite set $S$ of finite places
and local functions $\varphi_v : F_v \to \mathbb{C}$ for $v \in S$, this function evaluates to
$\prod_{v \in S} \varphi_v(x_v)$ when $x_v \in \mathcal{O}_v$ for all $v \notin S$, and $0$
otherwise. -/
def finitePlaceProd (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ) (x : FiniteAdeleRing (𝓞 F) F) : ℂ :=
  if ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F then ∏ v : S, φ v (x v.val) else 0

/-- Definitional expansion of `finitePlaceProd`. -/
theorem finitePlaceProd_def (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ) (x : FiniteAdeleRing (𝓞 F) F) :
    finitePlaceProd F S φ x =
      if ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F then ∏ v : S, φ v (x v.val) else 0 := by
  rfl

@[simp, grind =]
theorem finitePlaceProd_apply_of_mem {S : Finset (HeightOneSpectrum (𝓞 F))}
    {φ : ∀ v : S, v.val.adicCompletion F → ℂ} {x : FiniteAdeleRing (𝓞 F) F}
    (hx : ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F) :
    finitePlaceProd F S φ x = ∏ v : S, φ v (x v.val) := by
  rw [finitePlaceProd_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

@[simp, grind =]
theorem finitePlaceProd_apply_of_notMem {S : Finset (HeightOneSpectrum (𝓞 F))}
    {φ : ∀ v : S, v.val.adicCompletion F → ℂ} {x : FiniteAdeleRing (𝓞 F) F}
    (hx : ¬ ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F) :
    finitePlaceProd F S φ x = 0 := by
  rw [finitePlaceProd_def]
  simp [hx]

/-- On the empty set of places, `finitePlaceProd` is the indicator function of the integral finite
adeles `∏_v 𝒪_v`. -/
theorem finitePlaceProd_empty (φ : ∀ v : (∅ : Finset (HeightOneSpectrum (𝓞 F))),
    v.val.adicCompletion F → ℂ) :
    finitePlaceProd F ∅ φ =
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)).indicator
        (fun _ ↦ (1 : ℂ)) := by
  ext x
  by_cases hx : x ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F
  · have hx' : ∀ v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 F))), x v ∈ v.adicCompletionIntegers F :=
      fun v _ ↦ (FiniteAdeleRing.mem_integralAdeles.mp hx) v
    rw [finitePlaceProd_apply_of_mem F hx', Set.indicator_of_mem hx]
    simp
  · have hx' : ¬ ∀ v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 F))),
        x v ∈ v.adicCompletionIntegers F := fun h ↦
      hx (FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ h v (Finset.notMem_empty v))
    rw [finitePlaceProd_apply_of_notMem F hx', Set.indicator_of_notMem hx]

private lemma compactSpace_adicCompletionIntegers_of_numberField
    (v : HeightOneSpectrum (𝓞 F)) :
    CompactSpace (v.adicCompletionIntegers F) := by
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : IsNonarchimedeanLocalField (v.adicCompletion F) := inferInstance
  exact inferInstance

/-- The indicator function of the integral finite adeles belongs to
`TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)`. -/
theorem indicator_integralAdeles_mem_localSchwartz :
    ((FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)).indicator
      (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F) := by
  let _ (v : HeightOneSpectrum (𝓞 F)) : CompactSpace (v.adicCompletionIntegers F) :=
    compactSpace_adicCompletionIntegers_of_numberField F v
  exact TauCeti.localSchwartz_indicator_isCompact_isOpen
    (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 F) (K := F))
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F) (1 : ℂ)

/-- An elementary finite-place product with local Schwartz--Bruhat factors at $S$ belongs to
`TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)`. -/
theorem finitePlaceProd_mem_localSchwartz (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ)
    (hφ : ∀ v : S, φ v ∈ TauCeti.localSchwartz (v.val.adicCompletion F)) :
    finitePlaceProd F S φ ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F) := by
  let Sset : Set (HeightOneSpectrum (𝓞 F)) := (S : Set (HeightOneSpectrum (𝓞 F)))
  let U : ∀ v : HeightOneSpectrum (𝓞 F), AddSubgroup (v.adicCompletion F) :=
    fun v ↦ (v.adicCompletionIntegers F).toSubring.toAddSubgroup
  let d := TauCeti.addAwayDecomposition Sset S.finite_toSet U
  have hU_open : ∀ v : HeightOneSpectrum (𝓞 F),
      IsOpen (U v : Set (v.adicCompletion F)) :=
    fun v ↦ Valued.isOpen_valuationSubring (v.adicCompletion F)
  have hU_compact : ∀ v : HeightOneSpectrum (𝓞 F),
      IsCompact (U v : Set (v.adicCompletion F)) := fun v ↦ by
    let _ : CompactSpace (v.adicCompletionIntegers F) :=
      compactSpace_adicCompletionIntegers_of_numberField F v
    exact isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (v.adicCompletionIntegers F))
  let e : FiniteAdeleRing (𝓞 F) F ≃ₜ
      (∀ v : Sset, v.val.adicCompletion F) × TauCeti.RestrictedProductAddGroupAway Sset U :=
    { toFun := d
      invFun := d.symm
      left_inv := d.left_inv
      right_inv := d.right_inv
      continuous_toFun := TauCeti.continuous_addAwayDecomposition Sset S.finite_toSet U
      continuous_invFun :=
        TauCeti.continuous_addAwayDecomposition_symm Sset S.finite_toSet U fun v _ ↦ hU_open v }
  let K_away : Set (TauCeti.RestrictedProductAddGroupAway Sset U) :=
    (TauCeti.integralAddSubgroup (fun j : {v // v ∉ Sset} ↦ U j.val) : Set _)
  have hK_open : IsOpen K_away :=
    TauCeti.isOpen_integralAddSubgroup (fun j : {v // v ∉ Sset} ↦ U j.val) fun j ↦ hU_open j.val
  have hK_compact : IsCompact K_away :=
    TauCeti.isCompact_integralAddSubgroup
        (fun j : {v // v ∉ Sset} ↦ U j.val) fun j ↦ hU_compact j.val
  let g_S : (∀ v : Sset, v.val.adicCompletion F) → ℂ :=
    fun y ↦ ∏ v : S, φ v (y ⟨v.val, v.property⟩)
  let g_away : TauCeti.RestrictedProductAddGroupAway Sset U → ℂ :=
    K_away.indicator (fun _ ↦ (1 : ℂ))
  let g : (∀ v : Sset, v.val.adicCompletion F) × TauCeti.RestrictedProductAddGroupAway Sset U → ℂ :=
    fun p ↦ g_S p.1 * g_away p.2
  have hg_S_lc : IsLocallyConstant g_S := by
    have hprod : ∀ t : Finset S,
        IsLocallyConstant (fun y : ∀ v : Sset, v.val.adicCompletion F ↦
          ∏ v ∈ t, φ v (y ⟨v.val, v.property⟩)) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact IsLocallyConstant.const (1 : ℂ)
      | insert a s ha ih =>
        let idx : Sset := ⟨a.val, a.property⟩
        have ha_lc : IsLocallyConstant (fun y : ∀ v : Sset, v.val.adicCompletion F ↦ φ a (y idx)) :=
          (TauCeti.mem_localSchwartz_iff.mp (hφ a)).1.comp_continuous (continuous_apply idx)
        have hmul : IsLocallyConstant
            (fun y : ∀ v : Sset, v.val.adicCompletion F ↦
              φ a (y idx) * ∏ v ∈ s, φ v (y ⟨v.val, v.property⟩)) :=
          ha_lc.mul ih
        simpa [Finset.prod_insert ha, idx] using hmul
    exact hprod Finset.univ
  have hg_S_supp : HasCompactSupport g_S := by
    let K_S : Set (∀ v : Sset, v.val.adicCompletion F) :=
      Set.univ.pi fun v ↦ tsupport (φ ⟨v.val, v.property⟩)
    have hK_S : IsCompact K_S :=
      isCompact_univ_pi fun v ↦ (TauCeti.mem_localSchwartz_iff.mp (hφ ⟨v.val, v.property⟩)).2
    refine HasCompactSupport.of_support_subset_isCompact hK_S fun y hy v _ ↦ ?_
    by_contra hnot
    apply hy
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨v.val, v.property⟩ : S))
      (image_eq_zero_of_notMem_tsupport hnot)
  have hg_away_lc : IsLocallyConstant g_away := by
    have hmem : g_away ∈ TauCeti.localSchwartz (TauCeti.RestrictedProductAddGroupAway Sset U) :=
      TauCeti.localSchwartz_indicator_isCompact_isOpen hK_compact hK_open (1 : ℂ)
    exact (TauCeti.mem_localSchwartz_iff.mp hmem).1
  have hg_away_supp : HasCompactSupport g_away :=
    HasCompactSupport.of_support_subset_isCompact hK_compact fun z hz ↦ by
      by_contra hnot
      exact hz (Set.indicator_of_notMem hnot _)
  have hg_mem : g ∈ TauCeti.localSchwartz _ := by
    rw [TauCeti.mem_localSchwartz_iff]
    refine ⟨(hg_S_lc.comp_continuous continuous_fst).mul
        (hg_away_lc.comp_continuous continuous_snd),
      HasCompactSupport.of_support_subset_isCompact (hg_S_supp.prod hg_away_supp) fun p hp ↦ ?_⟩
    refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
    · intro h0
      exact hp (by simp [g, h0])
    · intro h0
      exact hp (by simp [g, h0])
  have hcomp : finitePlaceProd F S φ = g ∘ e := by
    ext x
    simp only [Function.comp_apply, g, g_S, g_away]
    have hfst : ∀ v : S, (e x).1 ⟨v.val, v.property⟩ = x v.val := fun v ↦
      TauCeti.addAwayDecomposition_fst Sset S.finite_toSet U x ⟨v.val, v.property⟩
    have hsnd_apply : ∀ j : {v // v ∉ Sset}, (e x).2 j = x j.val := fun j ↦
      TauCeti.addAwayDecomposition_snd Sset S.finite_toSet U x j
    have hsnd_iff : (e x).2 ∈ K_away ↔ ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F := by
      rw [SetLike.mem_coe, TauCeti.mem_integralAddSubgroup]
      constructor
      · intro h v hv
        have hj := h ⟨v, hv⟩
        rwa [hsnd_apply ⟨v, hv⟩] at hj
      · intro h j
        rw [hsnd_apply j]
        exact h j.val j.property
    by_cases hx : ∀ v ∉ S, x v ∈ v.adicCompletionIntegers F
    · rw [finitePlaceProd_apply_of_mem F hx, Set.indicator_of_mem (hsnd_iff.mpr hx), mul_one]
      exact Finset.prod_congr rfl fun v _ ↦ congrArg (φ v) (hfst v).symm
    · rw [finitePlaceProd_apply_of_notMem F hx,
        Set.indicator_of_notMem (fun h ↦ hx (hsnd_iff.mp h)), mul_zero]
  rw [hcomp]
  exact TauCeti.localSchwartz_comp_homeomorph hg_mem e

/-- A pure tensor whose finite part is an elementary finite-place product with local
Schwartz--Bruhat factors belongs to `AdelicSchwartz F`. -/
theorem pureTensor_finitePlaceProd_mem_adelicSchwartz
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ)
    (hφ : ∀ v : S, φ v ∈ TauCeti.localSchwartz (v.val.adicCompletion F)) :
    pureTensor F f_inf (finitePlaceProd F S φ) ∈ AdelicSchwartz F :=
  pureTensor_mem_adelicSchwartz F f_inf (finitePlaceProd_mem_localSchwartz F S φ hφ)

end FinitePlaceProd

/-! ### Multiplicative Translation by Global Ideles -/

section MulTranslate

variable (F : Type*) [Field F] [NumberField F]

/-- Left multiplication by a unit of `mixedEmbedding.mixedSpace F` as a continuous `ℝ`-linear
equivalence. -/
def mixedMulCLE (u : (mixedEmbedding.mixedSpace F)ˣ) :
    mixedEmbedding.mixedSpace F ≃L[ℝ] mixedEmbedding.mixedSpace F :=
  (u.mulLeftLinearEquiv ℝ (mixedEmbedding.mixedSpace F)).toContinuousLinearEquiv

/-- Definitional expansion of `mixedMulCLE`. -/
theorem mixedMulCLE_def (u : (mixedEmbedding.mixedSpace F)ˣ) :
    mixedMulCLE F u =
      (u.mulLeftLinearEquiv ℝ (mixedEmbedding.mixedSpace F)).toContinuousLinearEquiv := by
  rfl

@[simp, grind =]
theorem mixedMulCLE_apply (u : (mixedEmbedding.mixedSpace F)ˣ) (x : mixedEmbedding.mixedSpace F) :
    mixedMulCLE F u x = (u : mixedEmbedding.mixedSpace F) * x := by
  rfl

@[simp, grind =]
theorem mixedMulCLE_symm_apply (u : (mixedEmbedding.mixedSpace F)ˣ)
    (x : mixedEmbedding.mixedSpace F) :
    (mixedMulCLE F u).symm x = ((u⁻¹ : (mixedEmbedding.mixedSpace F)ˣ) :
      mixedEmbedding.mixedSpace F) * x := by
  rfl

/-- Multiplicative translation of a function on $\mathbb{A}_F$ by an idele
$g \in \mathbb{A}_F^\times$, sending $f$ to $x \mapsto f(g x)$. -/
def mulTranslateFun (g : IdeleGroup (𝓞 F) F) (f : AdeleRing (𝓞 F) F → ℂ)
    (x : AdeleRing (𝓞 F) F) : ℂ :=
  f ((g : AdeleRing (𝓞 F) F) * x)

/-- Definitional expansion of `mulTranslateFun`. -/
theorem mulTranslateFun_def (g : IdeleGroup (𝓞 F) F) (f : AdeleRing (𝓞 F) F → ℂ) :
    mulTranslateFun F g f = fun x ↦ f ((g : AdeleRing (𝓞 F) F) * x) := by
  rfl

@[simp, grind =]
theorem mulTranslateFun_apply (g : IdeleGroup (𝓞 F) F) (f : AdeleRing (𝓞 F) F → ℂ)
    (x : AdeleRing (𝓞 F) F) :
    mulTranslateFun F g f x = f ((g : AdeleRing (𝓞 F) F) * x) := by
  rfl

@[simp, grind =]
theorem mulTranslateFun_one (f : AdeleRing (𝓞 F) F → ℂ) :
    mulTranslateFun F 1 f = f := by
  ext x
  simp

@[simp, grind =]
theorem mulTranslateFun_mul (g h : IdeleGroup (𝓞 F) F) (f : AdeleRing (𝓞 F) F → ℂ) :
    mulTranslateFun F (g * h) f = mulTranslateFun F h (mulTranslateFun F g f) := by
  ext x
  simp [mul_assoc]

/-- The infinite component of an idele mapped to a unit of `mixedEmbedding.mixedSpace F`. -/
def ideleInfMixedUnit (g : IdeleGroup (𝓞 F) F) : (mixedEmbedding.mixedSpace F)ˣ :=
  Units.map ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toMonoidHom.comp
    (MonoidHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) g

/-- Definitional expansion of `ideleInfMixedUnit`. -/
theorem ideleInfMixedUnit_def (g : IdeleGroup (𝓞 F) F) :
    ideleInfMixedUnit F g =
      Units.map ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toMonoidHom.comp
        (MonoidHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) g := by
  rfl

@[simp, grind =]
theorem coe_ideleInfMixedUnit (g : IdeleGroup (𝓞 F) F) :
    (ideleInfMixedUnit F g : mixedEmbedding.mixedSpace F) =
      InfiniteAdeleRing.homeomorphMixedSpace F (g : AdeleRing (𝓞 F) F).1 := by
  rw [InfiniteAdeleRing.homeomorphMixedSpace_apply]
  rfl

/-- Multiplicative translation of a pure tensor factors into archimedean linear change of variables
and finite-adelic multiplication by the finite idele component. -/
theorem mulTranslateFun_pureTensor (g : IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    mulTranslateFun F g (pureTensor F f_inf f_f) =
      pureTensor F
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mixedMulCLE F (ideleInfMixedUnit F g)) f_inf)
        (fun x ↦ f_f ((g : AdeleRing (𝓞 F) F).2 * x)) := by
  ext a
  simp only [mulTranslateFun_apply, pureTensor_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, mixedMulCLE_apply,
    coe_ideleInfMixedUnit]
  have h1 : InfiniteAdeleRing.homeomorphMixedSpace F (((g : AdeleRing (𝓞 F) F) * a).1) =
      InfiniteAdeleRing.homeomorphMixedSpace F (g : AdeleRing (𝓞 F) F).1 *
        InfiniteAdeleRing.homeomorphMixedSpace F a.1 := by
    simp only [AdeleRing.fst_mul, InfiniteAdeleRing.homeomorphMixedSpace_apply, map_mul]
  rw [h1]
  rfl

/-- Multiplicative translation by a global idele preserves `AdelicSchwartz F`. -/
theorem mulTranslateFun_mem_adelicSchwartz (g : IdeleGroup (𝓞 F) F)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) :
    mulTranslateFun F g f ∈ AdelicSchwartz F := by
  obtain ⟨n, f_inf, f_f, hf_f, rfl⟩ := exists_finset_sum_pureTensor F hf
  have hsum : mulTranslateFun F g (∑ i : Fin n, pureTensor F (f_inf i) (f_f i)) =
      ∑ i : Fin n, mulTranslateFun F g (pureTensor F (f_inf i) (f_f i)) := by
    ext x
    simp [mulTranslateFun_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mulTranslateFun_pureTensor]
  refine pureTensor_mem_adelicSchwartz F _ ?_
  let u : (FiniteAdeleRing (𝓞 F) F)ˣ := IdeleGroup.toFiniteIdele (𝓞 F) F g
  let e : FiniteAdeleRing (𝓞 F) F ≃ₜ FiniteAdeleRing (𝓞 F) F :=
    { toFun := fun x ↦ (u : FiniteAdeleRing (𝓞 F) F) * x
      invFun := fun x ↦ ((u⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) * x
      left_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, Units.mul_inv, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hcomp : (fun x ↦ f_f i ((g : AdeleRing (𝓞 F) F).2 * x)) = f_f i ∘ e := by
    ext x
    change f_f i ((g : AdeleRing (𝓞 F) F).2 * x) = f_f i ((u : FiniteAdeleRing (𝓞 F) F) * x)
    rw [IdeleGroup.coe_toFiniteIdele]
  rw [hcomp]
  exact TauCeti.localSchwartz_comp_homeomorph (hf_f i) e

/-- Multiplicative translation by a global idele $g \in \mathbb{A}_F^\times$ as a
$\mathbb{C}$-linear endomorphism of `AdelicSchwartz F`. -/
def mulTranslate (g : IdeleGroup (𝓞 F) F) : AdelicSchwartz F →ₗ[ℂ] AdelicSchwartz F where
  toFun f := ⟨mulTranslateFun F g f.val, mulTranslateFun_mem_adelicSchwartz F g f.property⟩
  map_add' f₁ f₂ := by
    ext x
    simp [mulTranslateFun_apply]
  map_smul' c f := by
    ext x
    simp [mulTranslateFun_apply]

/-- Definitional expansion of `mulTranslate`. -/
theorem mulTranslate_def (g : IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) :
    (mulTranslate F g f : AdeleRing (𝓞 F) F → ℂ) = mulTranslateFun F g f.val := by
  rfl

@[simp, grind =]
theorem coe_mulTranslate (g : IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F)
    (x : AdeleRing (𝓞 F) F) :
    (mulTranslate F g f : AdeleRing (𝓞 F) F → ℂ) x =
      (f : AdeleRing (𝓞 F) F → ℂ) ((g : AdeleRing (𝓞 F) F) * x) := by
  rfl

@[simp, grind =]
theorem mulTranslate_one (f : AdelicSchwartz F) : mulTranslate F 1 f = f := by
  ext x
  simp

@[simp, grind =]
theorem mulTranslate_mul (g h : IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) :
    mulTranslate F (g * h) f = mulTranslate F h (mulTranslate F g f) := by
  ext x
  simp [mul_assoc]

end MulTranslate

/-! ### Archimedean Euler Directional Derivative -/

section MixedDirDeriv

variable (F : Type*) [Field F] [NumberField F]

/-- The `i`-th coordinate of `a * x` in `mixedEmbedding.stdBasis F`, lifted to `ℂ` as a continuous
`ℝ`-linear functional on `mixedEmbedding.mixedSpace F`. -/
private def mixedCoordMulCLM (a : mixedEmbedding.mixedSpace F)
    (i : mixedEmbedding.index F) : mixedEmbedding.mixedSpace F →L[ℝ] ℂ :=
  let L : mixedEmbedding.mixedSpace F →ₗ[ℝ] ℂ :=
    Complex.ofRealCLM.toLinearMap.comp
      (((mixedEmbedding.stdBasis F).coord i).comp
        (Algebra.lmul ℝ (mixedEmbedding.mixedSpace F) a))
  L.toContinuousLinearMap

private theorem mixedCoordMulCLM_apply (a : mixedEmbedding.mixedSpace F)
    (i : mixedEmbedding.index F) (x : mixedEmbedding.mixedSpace F) :
    mixedCoordMulCLM F a i x = (((mixedEmbedding.stdBasis F).repr (a * x) i : ℝ) : ℂ) := by
  rfl

private theorem hasTemperateGrowth_mixedCoordMul (a : mixedEmbedding.mixedSpace F)
    (i : mixedEmbedding.index F) :
    Function.HasTemperateGrowth (fun x : mixedEmbedding.mixedSpace F ↦
      (((mixedEmbedding.stdBasis F).repr (a * x) i : ℝ) : ℂ)) :=
  (mixedCoordMulCLM F a i).hasTemperateGrowth

/-- The archimedean Euler directional derivative operator on $\mathcal{S}(\mathrm{mixedSpace}(F),
\mathbb{C})$ in direction $a \in \mathrm{mixedSpace}(F)$, sending $f$ to
$x \mapsto D f(x)(a \cdot x)$. -/
def mixedDirDerivCLM (a : mixedEmbedding.mixedSpace F) :
    𝓢(mixedEmbedding.mixedSpace F, ℂ) →L[ℂ] 𝓢(mixedEmbedding.mixedSpace F, ℂ) :=
  ∑ i : mixedEmbedding.index F,
    SchwartzMap.smulLeftCLM ℂ (fun x : mixedEmbedding.mixedSpace F ↦
      (((mixedEmbedding.stdBasis F).repr (a * x) i : ℝ) : ℂ)) ∘L
      LineDeriv.lineDerivOpCLM ℂ 𝓢(mixedEmbedding.mixedSpace F, ℂ)
        (mixedEmbedding.stdBasis F i)

/-- Definitional expansion of `mixedDirDerivCLM`. -/
theorem mixedDirDerivCLM_def (a : mixedEmbedding.mixedSpace F) :
    mixedDirDerivCLM F a =
      ∑ i : mixedEmbedding.index F,
        SchwartzMap.smulLeftCLM ℂ (fun x : mixedEmbedding.mixedSpace F ↦
          (((mixedEmbedding.stdBasis F).repr (a * x) i : ℝ) : ℂ)) ∘L
          LineDeriv.lineDerivOpCLM ℂ 𝓢(mixedEmbedding.mixedSpace F, ℂ)
            (mixedEmbedding.stdBasis F i) := by
  rfl

/-- Pointwise evaluation of the archimedean Euler directional derivative:
`(mixedDirDerivCLM F a f) x = fderiv ℝ f x (a * x)`. -/
@[simp, grind =]
theorem mixedDirDerivCLM_apply (a : mixedEmbedding.mixedSpace F)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) (x : mixedEmbedding.mixedSpace F) :
    mixedDirDerivCLM F a f x = fderiv ℝ f x (a * x) := by
  let b := mixedEmbedding.stdBasis F
  have hsum : mixedDirDerivCLM F a f x =
      ∑ i : mixedEmbedding.index F,
        ((b.repr (a * x) i : ℝ) : ℂ) * fderiv ℝ f x (b i) := by
    rw [mixedDirDerivCLM_def, FunLike.coe_sum, Finset.sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_mixedCoordMul F a i),
      LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  rw [hsum]
  have hdecomp : a * x = ∑ i : mixedEmbedding.index F, b.repr (a * x) i • b i :=
    (b.sum_repr (a * x)).symm
  conv_rhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Complex.real_smul]

/-- The archimedean Euler directional derivative vanishes at `0`. -/
theorem mixedDirDerivCLM_apply_zero (a : mixedEmbedding.mixedSpace F)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) :
    mixedDirDerivCLM F a f 0 = 0 := by
  simp

@[simp, grind =]
theorem mixedDirDerivCLM_zero (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) :
    mixedDirDerivCLM F 0 f = 0 := by
  ext x
  simp

@[simp, grind =]
theorem mixedDirDerivCLM_add_dir (a b : mixedEmbedding.mixedSpace F)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) :
    mixedDirDerivCLM F (a + b) f = mixedDirDerivCLM F a f + mixedDirDerivCLM F b f := by
  ext x
  simp [add_mul, map_add]

/-- The topological support of `mixedDirDerivCLM F a f` is contained in the topological support
of `f`. -/
theorem tsupport_mixedDirDerivCLM_subset (a : mixedEmbedding.mixedSpace F)
    (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) :
    tsupport (mixedDirDerivCLM F a f : mixedEmbedding.mixedSpace F → ℂ) ⊆
      tsupport (f : mixedEmbedding.mixedSpace F → ℂ) := by
  have hsub : Function.support (mixedDirDerivCLM F a f : mixedEmbedding.mixedSpace F → ℂ) ⊆
      tsupport (f : mixedEmbedding.mixedSpace F → ℂ) := by
    intro x hx
    have hfx : fderiv ℝ (f : mixedEmbedding.mixedSpace F → ℂ) x (a * x) ≠ 0 := by
      simpa [Function.mem_support, mixedDirDerivCLM_apply] using hx
    have hfd : fderiv ℝ (f : mixedEmbedding.mixedSpace F → ℂ) x ≠ 0 := fun h0 ↦
      hfx (by simp [h0])
    exact tsupport_fderiv_subset ℝ (subset_tsupport _ hfd)
  exact closure_minimal hsub (isClosed_tsupport _)

/-- The Euler directional derivative preserves compact support of archimedean Schwartz functions. -/
theorem hasCompactSupport_mixedDirDerivCLM (a : mixedEmbedding.mixedSpace F)
    {f : 𝓢(mixedEmbedding.mixedSpace F, ℂ)}
    (hf : HasCompactSupport (f : mixedEmbedding.mixedSpace F → ℂ)) :
    HasCompactSupport (mixedDirDerivCLM F a f : mixedEmbedding.mixedSpace F → ℂ) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_mixedDirDerivCLM_subset F a f)

/-- Chain rule along a multiplicative flow curve `c : ℝ → mixedSpace F` satisfying
`c'(r) = v * c(r)`: the derivative of `u ↦ f (c u)` at `r` is `mixedDirDerivCLM F v f (c r)`. -/
theorem hasDerivAt_schwartz_comp_curve (f : 𝓢(mixedEmbedding.mixedSpace F, ℂ))
    {c : ℝ → mixedEmbedding.mixedSpace F} {v : mixedEmbedding.mixedSpace F} {r : ℝ}
    (hc : HasDerivAt c (v * c r) r) :
    HasDerivAt (fun u ↦ f (c u)) (mixedDirDerivCLM F v f (c r)) r := by
  rw [mixedDirDerivCLM_apply]
  exact (f.hasFDerivAt (c r)).comp_hasDerivAt r hc

end MixedDirDeriv

/-! ### Global Directional Derivatives Along One-Parameter Subgroups (Lemma 2.2.4.1) -/

section GlobalDirDeriv

open scoped NNReal

variable (F : Type*) [Field F] [NumberField F]

/-- Pointwise directional derivative of `f : 𝔸_F → ℂ` along a continuous one-parameter subgroup
`γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F`, defined as the derivative at `t = 1` of
`t ↦ f (γ(t) * x)` (extended by `0` for `t ≤ 0`). -/
def dirDerivFun (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdeleRing (𝓞 F) F → ℂ)
    (x : AdeleRing (𝓞 F) F) : ℂ :=
  deriv (fun r : ℝ ↦ if hr : 0 < r then f ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x) else 0) 1

/-- Definitional expansion of `dirDerivFun`. -/
theorem dirDerivFun_def (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdeleRing (𝓞 F) F → ℂ)
    (x : AdeleRing (𝓞 F) F) :
    dirDerivFun F γ f x =
      deriv (fun r : ℝ ↦ if hr : 0 < r then f ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x) else 0)
        1 := by
  rfl

/-- For a pure tensor `f_∞ ⊗ f_f`, the map `r ↦ (f_∞ ⊗ f_f)(γ(r) * x)` is differentiable at `1`
with derivative `(mixedDirDerivCLM F (oneParamGenerator γ) f_∞ ⊗ f_f)(x)`. -/
theorem hasDerivAt_mulTranslate_pureTensor (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) (f_f : FiniteAdeleRing (𝓞 F) F → ℂ)
    (x : AdeleRing (𝓞 F) F) :
    HasDerivAt
      (fun r : ℝ ↦
        if hr : 0 < r then pureTensor F f_inf f_f ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
        else 0)
      (pureTensor F (mixedDirDerivCLM F (oneParamGenerator γ) f_inf) f_f x) 1 := by
  have hcurve : HasDerivAt
      (fun r : ℝ ↦ mixedOneParamCurve γ r * InfiniteAdeleRing.homeomorphMixedSpace F x.1)
      (oneParamGenerator γ *
        (mixedOneParamCurve γ 1 * InfiniteAdeleRing.homeomorphMixedSpace F x.1)) 1 := by
    simpa [mixedOneParamCurve_one, one_mul] using
      hasDerivAt_mixedOneParamCurve_mul_one γ (InfiniteAdeleRing.homeomorphMixedSpace F x.1)
  have hinf : HasDerivAt
      (fun r : ℝ ↦ f_inf (mixedOneParamCurve γ r * InfiniteAdeleRing.homeomorphMixedSpace F x.1))
      (mixedDirDerivCLM F (oneParamGenerator γ) f_inf
        (InfiniteAdeleRing.homeomorphMixedSpace F x.1)) 1 := by
    simpa [mixedOneParamCurve_one, one_mul] using hasDerivAt_schwartz_comp_curve F f_inf hcurve
  have hmul : HasDerivAt
      (fun r : ℝ ↦
        f_inf (mixedOneParamCurve γ r * InfiniteAdeleRing.homeomorphMixedSpace F x.1) * f_f x.2)
      (mixedDirDerivCLM F (oneParamGenerator γ) f_inf
        (InfiniteAdeleRing.homeomorphMixedSpace F x.1) * f_f x.2) 1 :=
    hinf.mul_const (f_f x.2)
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with r hr
  have hrpos : 0 < r := hr
  rw [dite_eq_left_of_eq_true (eq_true hrpos), pureTensor_apply]
  have h1 : InfiniteAdeleRing.homeomorphMixedSpace F
      (((γ (mkPos r hrpos) : AdeleRing (𝓞 F) F) * x).1) =
      mixedOneParamCurve γ r * InfiniteAdeleRing.homeomorphMixedSpace F x.1 := by
    rw [AdeleRing.fst_mul, InfiniteAdeleRing.homeomorphMixedSpace_apply, map_mul,
      ← InfiniteAdeleRing.homeomorphMixedSpace_apply,
      ← InfiniteAdeleRing.homeomorphMixedSpace_apply, ← mixedOneParamVal_def,
      mixedOneParamCurve_of_pos γ hrpos]
  have h2 : (((γ (mkPos r hrpos) : AdeleRing (𝓞 F) F) * x).2) = x.2 := by
    change (γ (mkPos r hrpos) : AdeleRing (𝓞 F) F).2 * x.2 = x.2
    rw [snd_coe_oneParamSubgroup_eq_one, one_mul]
  rw [h1, h2]

/-- On a pure tensor, `dirDerivFun γ` acts by the archimedean Euler derivative on the infinite
factor and leaves the finite factor unchanged. -/
theorem dirDerivFun_pureTensor (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) (f_f : FiniteAdeleRing (𝓞 F) F → ℂ) :
    dirDerivFun F γ (pureTensor F f_inf f_f) =
      pureTensor F (mixedDirDerivCLM F (oneParamGenerator γ) f_inf) f_f := by
  ext x
  exact (hasDerivAt_mulTranslate_pureTensor F γ f_inf f_f x).deriv

/-- Every global Schwartz--Bruhat function is differentiable at `1` along `r ↦ γ(r) * x`, with
derivative `dirDerivFun F γ f x`. -/
theorem hasDerivAt_mulTranslate_of_mem_adelicSchwartz (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) (x : AdeleRing (𝓞 F) F) :
    HasDerivAt
      (fun r : ℝ ↦ if hr : 0 < r then f ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x) else 0)
      (dirDerivFun F γ f x) 1 := by
  obtain ⟨n, f_inf, f_f, _, rfl⟩ := exists_finset_sum_pureTensor F hf
  have hsum : HasDerivAt
      (fun r : ℝ ↦ ∑ i : Fin n,
        if hr : 0 < r then
          pureTensor F (f_inf i) (f_f i) ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
        else 0)
      (∑ i : Fin n, pureTensor F (mixedDirDerivCLM F (oneParamGenerator γ) (f_inf i)) (f_f i) x)
      1 :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_mulTranslate_pureTensor F γ (f_inf i) (f_f i) x
  have hfun : (fun r : ℝ ↦ if hr : 0 < r then
        (∑ i : Fin n, pureTensor F (f_inf i) (f_f i))
          ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
        else 0) =
      (fun r : ℝ ↦ ∑ i : Fin n,
        if hr : 0 < r then
          pureTensor F (f_inf i) (f_f i) ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
        else 0) := by
    ext r
    by_cases hr : 0 < r
    · simp [hr]
    · simp [hr]
  rw [hfun]
  have hd : dirDerivFun F γ (∑ i : Fin n, pureTensor F (f_inf i) (f_f i)) x =
      ∑ i : Fin n, pureTensor F (mixedDirDerivCLM F (oneParamGenerator γ) (f_inf i)) (f_f i) x := by
    rw [dirDerivFun_def, hfun]
    exact hsum.deriv
  rw [hd]
  exact hsum

/-- Closure of `AdelicSchwartz` under directional derivatives: for any continuous one-parameter
subgroup `γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F`, `dirDerivFun F γ` preserves the global
Schwartz--Bruhat space `AdelicSchwartz F`. -/
theorem dirDerivFun_mem_adelicSchwartz (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) :
    dirDerivFun F γ f ∈ AdelicSchwartz F := by
  obtain ⟨n, f_inf, f_f, hf_f, rfl⟩ := exists_finset_sum_pureTensor F hf
  have hsum : dirDerivFun F γ (∑ i : Fin n, pureTensor F (f_inf i) (f_f i)) =
      ∑ i : Fin n, pureTensor F (mixedDirDerivCLM F (oneParamGenerator γ) (f_inf i)) (f_f i) := by
    ext x
    have h1 := hasDerivAt_mulTranslate_of_mem_adelicSchwartz F γ hf x
    have h2 : HasDerivAt
        (fun r : ℝ ↦ ∑ i : Fin n,
          if hr : 0 < r then
            pureTensor F (f_inf i) (f_f i) ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
          else 0)
        (∑ i : Fin n, pureTensor F (mixedDirDerivCLM F (oneParamGenerator γ) (f_inf i)) (f_f i) x)
        1 :=
      HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_mulTranslate_pureTensor F γ (f_inf i) (f_f i) x
    have hfun : (fun r : ℝ ↦ if hr : 0 < r then
          (∑ i : Fin n, pureTensor F (f_inf i) (f_f i))
            ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
          else 0) =
        (fun r : ℝ ↦ ∑ i : Fin n,
          if hr : 0 < r then
            pureTensor F (f_inf i) (f_f i) ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
          else 0) := by
      ext r
      by_cases hr : 0 < r
      · simp [hr]
      · simp [hr]
    rw [hfun] at h1
    simpa [Finset.sum_apply] using h1.unique h2
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ pureTensor_mem_adelicSchwartz F _ (hf_f i)

/-- The directional derivative along a continuous one-parameter subgroup
`γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F` as a `ℂ`-linear endomorphism
`∂_γ : AdelicSchwartz F →ₗ[ℂ] AdelicSchwartz F`. -/
def dirDeriv (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) : AdelicSchwartz F →ₗ[ℂ] AdelicSchwartz F where
  toFun f := ⟨dirDerivFun F γ f.val, dirDerivFun_mem_adelicSchwartz F γ f.property⟩
  map_add' f₁ f₂ := by
    ext x
    have h1 := hasDerivAt_mulTranslate_of_mem_adelicSchwartz F γ f₁.property x
    have h2 := hasDerivAt_mulTranslate_of_mem_adelicSchwartz F γ f₂.property x
    have h12 := hasDerivAt_mulTranslate_of_mem_adelicSchwartz F γ (f₁ + f₂).property x
    have hsum := h1.add h2
    have hfun : (fun r : ℝ ↦ if hr : 0 < r then
          ((f₁ + f₂ : AdelicSchwartz F) : AdeleRing (𝓞 F) F → ℂ)
            ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
          else 0) =
        (fun r : ℝ ↦
          (if hr : 0 < r then (f₁ : AdeleRing (𝓞 F) F → ℂ)
            ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x) else 0) +
          (if hr : 0 < r then (f₂ : AdeleRing (𝓞 F) F → ℂ)
            ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x) else 0)) := by
      ext r
      by_cases hr : 0 < r <;> simp [hr]
    rw [hfun] at h12
    exact h12.unique hsum
  map_smul' c f := by
    ext x
    have h1 := hasDerivAt_mulTranslate_of_mem_adelicSchwartz F γ f.property x
    have hc := hasDerivAt_mulTranslate_of_mem_adelicSchwartz F γ (c • f).property x
    have hsmul := h1.const_mul c
    have hfun : (fun r : ℝ ↦ if hr : 0 < r then
          ((c • f : AdelicSchwartz F) : AdeleRing (𝓞 F) F → ℂ)
            ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x)
          else 0) =
        (fun r : ℝ ↦ c *
          (if hr : 0 < r then (f : AdeleRing (𝓞 F) F → ℂ)
            ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * x) else 0)) := by
      ext r
      by_cases hr : 0 < r <;> simp [hr]
    rw [hfun] at hc
    simpa [RingHom.id_apply, smul_eq_mul] using hc.unique hsmul

/-- Definitional expansion of `dirDeriv`. -/
theorem dirDeriv_def (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) :
    (dirDeriv F γ f : AdeleRing (𝓞 F) F → ℂ) = dirDerivFun F γ f.val := by
  rfl

/-- Evaluation of `dirDeriv F γ f` equals `dirDerivFun F γ f`. -/
@[simp, grind =]
theorem coe_dirDeriv (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F)
    (x : AdeleRing (𝓞 F) F) :
    (dirDeriv F γ f : AdeleRing (𝓞 F) F → ℂ) x = dirDerivFun F γ f.val x := by
  rfl

/-- Differentiability of `r ↦ (mulTranslate F (γ r) f) x` at `r = 1` with derivative
`(dirDeriv F γ f) x`. -/
theorem hasDerivAt_mulTranslate_one (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F)
    (x : AdeleRing (𝓞 F) F) :
    HasDerivAt
      (fun r : ℝ ↦
        if hr : 0 < r then (mulTranslate F (γ (mkPos r hr)) f : AdeleRing (𝓞 F) F → ℂ) x
        else 0)
      ((dirDeriv F γ f : AdeleRing (𝓞 F) F → ℂ) x) 1 :=
  hasDerivAt_mulTranslate_of_mem_adelicSchwartz F γ f.property x

/-- Action of `dirDeriv` on a pure tensor in `AdelicSchwartz F`. -/
theorem dirDeriv_pureTensor (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    (f_inf : 𝓢(mixedEmbedding.mixedSpace F, ℂ)) {f_f : FiniteAdeleRing (𝓞 F) F → ℂ}
    (hf_f : f_f ∈ TauCeti.localSchwartz (FiniteAdeleRing (𝓞 F) F)) :
    (dirDeriv F γ ⟨pureTensor F f_inf f_f, pureTensor_mem_adelicSchwartz F f_inf hf_f⟩ :
        AdeleRing (𝓞 F) F → ℂ) =
      pureTensor F (mixedDirDerivCLM F (oneParamGenerator γ) f_inf) f_f :=
  dirDerivFun_pureTensor F γ f_inf f_f

/-- Every directional derivative of any global Schwartz--Bruhat function vanishes at `0 : 𝔸_F`. -/
@[simp, grind =]
theorem dirDerivFun_apply_zero (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F)
    {f : AdeleRing (𝓞 F) F → ℂ} (hf : f ∈ AdelicSchwartz F) :
    dirDerivFun F γ f 0 = 0 := by
  have h1 := hasDerivAt_mulTranslate_of_mem_adelicSchwartz F γ hf 0
  have hconst : HasDerivAt (fun _ : ℝ ↦ f 0) 0 1 := hasDerivAt_const 1 _
  have heq : (fun r : ℝ ↦
      if hr : 0 < r then f ((γ (mkPos r hr) : AdeleRing (𝓞 F) F) * 0) else 0) =ᶠ[
      nhds (1 : ℝ)] (fun _ : ℝ ↦ f 0) := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with r hr
    have hrpos : 0 < r := hr
    simp [dite_eq_left_of_eq_true (eq_true hrpos)]
  exact (h1.congr_of_eventuallyEq heq.symm).unique hconst

/-- Every directional derivative of any global Schwartz--Bruhat function vanishes at `0 : 𝔸_F`. -/
theorem dirDeriv_apply_zero (γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 F) F) (f : AdelicSchwartz F) :
    (dirDeriv F γ f : AdeleRing (𝓞 F) F → ℂ) 0 = 0 :=
  dirDerivFun_apply_zero F γ f.property

end GlobalDirDeriv

/-! ### Concrete Non-Vacuity Witness -/

section Witness

variable (F : Type*) [Field F] [NumberField F]

/-- The canonical global Gaussian Schwartz--Bruhat function on $\mathbb{A}_F$, given by the
pure tensor of the standard archimedean Gaussian `TauCeti.LFunctions.archGaussianSchwartz 1` and
the indicator function of the integral finite adeles $\prod_v \mathcal{O}_v$. -/
def stdGaussianAdelicSchwartz : AdelicSchwartz F :=
  ⟨pureTensor F (TauCeti.LFunctions.archGaussianSchwartz (K := F) 1 (fun _ ↦ zero_lt_one))
      ((FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)).indicator
        (fun _ ↦ (1 : ℂ))),
    pureTensor_mem_adelicSchwartz F _ (indicator_integralAdeles_mem_localSchwartz F)⟩

/-- Definitional expansion of `stdGaussianAdelicSchwartz`. -/
theorem stdGaussianAdelicSchwartz_def :
    (stdGaussianAdelicSchwartz F : AdeleRing (𝓞 F) F → ℂ) =
      pureTensor F (TauCeti.LFunctions.archGaussianSchwartz (K := F) 1 (fun _ ↦ zero_lt_one))
        ((FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)).indicator
          (fun _ ↦ (1 : ℂ))) := by
  rfl

/-- The canonical global Gaussian Schwartz--Bruhat function evaluates to `1` at `0 : 𝔸_F`,
witnessing non-triviality of `AdelicSchwartz F` for every number field `F`. -/
@[simp, grind =]
theorem stdGaussianAdelicSchwartz_apply_zero :
    (stdGaussianAdelicSchwartz F : AdeleRing (𝓞 F) F → ℂ) 0 = 1 := by
  rw [stdGaussianAdelicSchwartz_def, pureTensor_zero_arg,
    TauCeti.LFunctions.archGaussianSchwartz_apply, TauCeti.LFunctions.archGaussian_zero,
    Set.indicator_of_mem (zero_mem (FiniteAdeleRing.integralAdeles (𝓞 F) F)), one_mul]

end Witness

end TauCeti.GlobalNumberFields
