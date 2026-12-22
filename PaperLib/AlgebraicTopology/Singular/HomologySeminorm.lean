module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.L1Norm
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.Singular.Transfer.Basic

import TauCeti.AlgebraicTopology.Singular.Transfer.Degree

/-!
# Singular Homology $\ell^1$-Seminorm, Degree-Zero Evaluation, and Covering Transfer

This file develops Gromov's singular $\ell^1$-seminorm on singular homology $H_n(X; V)$ with
coefficients in a seminormed abelian group $V$ carrying a left $k$-module structure.

We define `TopCat.singularHomologyL1Seminorm` as the simplicial $\ell^1$-seminorm on the singular
simplicial set $\mathrm{Sing}(X)$, and establish:
1. **Seminorm axioms, functorial contraction, and homotopy invariance**: nonnegativity,
   zero/negation laws, triangle inequality, integer scalar submultiplicativity (with exact integer
   homogeneity over rational normed spaces), contraction
   $\|f_*(\alpha)\|_{1, Y} \le \|\alpha\|_{1, X}$
   for continuous maps, equality on images of homotopic maps, and isometric invariance under
   `ContinuousMap.HomotopyEquiv` and `Homeomorph`.
2. **Exact degree-zero evaluation**: under the canonical path-component decomposition
   $H_0(X; V) \simeq_k (\pi_0(X) \to_0 V)$ (`TopCat.singularHomology₀LinearEquivFinsupp`, valid for
   any left $k$-module $V$),
   $\|\alpha\|_{1, X} = \sum_{C \in \pi_0(X)} \|\varepsilon_C(\alpha)\|$. In particular, vertex
   classes satisfy $\|v \cdot [x]\|_{1, X} = \|v\|$, and points in distinct path components satisfy
   $\|v \cdot [x] + w \cdot [y]\|_{1, X} = \|v\| + \|w\|$.
3. **Finite-covering transfer bounds and rational multiplicativity**: for a $d$-sheeted covering
   map $p \colon E \to B$, the chain transfer $\tau_p$ satisfies $\|\tau_p(c)\|_1 = d \|c\|_1$ on
   $n$-chains and $\|\tau_{p, n}(\beta)\|_{1, E} \le d \|\beta\|_{1, B}$ on homology, with exact
   equality $\|\tau_{p, n}(\beta)\|_{1, E} = d \|\beta\|_{1, B}$ over rational normed spaces for
   all $d \in \mathbb{N}$.

## Main declarations

* `TopCat.singularHomologyL1Seminorm`: Gromov's singular $\ell^1$-seminorm on $H_n(X; V)$.
* `ContinuousMap.HomotopyEquiv.singularHomologyL1Seminorm_map` and
  `Homeomorph.singularHomologyL1Seminorm_map`: isometric invariance under homotopy equivalences and
  homeomorphisms.
* `TopCat.singularHomology₀LinearEquivFinsupp`: $k$-linear equivalence identifying $H_0(X; V)$ with
  finitely supported functions `ZerothHomotopy X →₀ V` on path components for any left $k$-module
  $V$.
* `TopCat.singularHomologyL1Seminorm_zero_eq_sum`: exact degree-zero evaluation
  $\|\alpha\|_{1, X} = \sum_{C \in \pi_0(X)} \|\varepsilon_C(\alpha)\|$.
* `IsCoveringMap.chainL1Norm_singularTransfer_f`,
  `IsCoveringMap.singularHomologyL1Seminorm_singularTransfer_le`, and
  `IsCoveringMap.singularHomologyL1Seminorm_singularTransfer`: $d$-sheeted covering transfer
  multiplicativity on chains and rational normed homology.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe u

/-! ### Singular homology `ℓ¹`-seminorm and homotopy invariance -/

namespace TopCat

section Seminorm

variable {k : Type*} [Ring k] {V : Type u} [SeminormedAddCommGroup V] [Module k V]
  {X Y : TopCat.{u}} {n : ℕ}

/-- Gromov's **singular `ℓ¹`-seminorm** `‖α‖_{1, X}` of a singular homology class
`α ∈ Hₙ(X; V)`, defined as the simplicial `ℓ¹`-seminorm on the singular simplicial set
`TopCat.toSSet.obj X`. -/
def singularHomologyL1Seminorm
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj X) : ℝ :=
  (TopCat.toSSet.obj X).homologyL1Seminorm α

/-- Unfolding identity for `TopCat.singularHomologyL1Seminorm`. -/
theorem singularHomologyL1Seminorm_def
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj X) :
    singularHomologyL1Seminorm α = (TopCat.toSSet.obj X).homologyL1Seminorm α :=
  (rfl)

/-- The singular `ℓ¹`-seminorm is nonnegative. -/
theorem singularHomologyL1Seminorm_nonneg
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj X) :
    0 ≤ singularHomologyL1Seminorm α :=
  (TopCat.toSSet.obj X).homologyL1Seminorm_nonneg α

/-- The singular `ℓ¹`-seminorm of the zero homology class vanishes. -/
@[simp]
theorem singularHomologyL1Seminorm_zero :
    singularHomologyL1Seminorm
      (0 : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj X) = 0 :=
  (TopCat.toSSet.obj X).homologyL1Seminorm_zero

/-- The singular `ℓ¹`-seminorm is invariant under negation. -/
@[simp]
theorem singularHomologyL1Seminorm_neg
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj X) :
    singularHomologyL1Seminorm (-α) = singularHomologyL1Seminorm α :=
  (TopCat.toSSet.obj X).homologyL1Seminorm_neg α

/-- Triangle inequality for the singular `ℓ¹`-seminorm. -/
theorem singularHomologyL1Seminorm_add_le
    (α β : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj X) :
    singularHomologyL1Seminorm (α + β) ≤
      singularHomologyL1Seminorm α + singularHomologyL1Seminorm β :=
  (TopCat.toSSet.obj X).homologyL1Seminorm_add_le α β

/-- Integer scalar submultiplicativity of the singular `ℓ¹`-seminorm. -/
theorem singularHomologyL1Seminorm_zsmul_le (d : ℤ)
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj X) :
    singularHomologyL1Seminorm (d • α) ≤ ‖d‖ * singularHomologyL1Seminorm α :=
  (TopCat.toSSet.obj X).homologyL1Seminorm_zsmul_le d α

/-- Every continuous map `f : X ⟶ Y` contracts the singular `ℓ¹`-seminorm:
`‖f_*(α)‖_{1, Y} ≤ ‖α‖_{1, X}`. -/
theorem singularHomologyL1Seminorm_map_le (f : X ⟶ Y)
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj X) :
    singularHomologyL1Seminorm
        ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map f).hom α) ≤
      singularHomologyL1Seminorm α :=
  (TopCat.toSSet.obj X).homologyL1Seminorm_homologyMap_le (TopCat.toSSet.map f) α

end Seminorm

section RatSeminorm

variable {W : Type u} [SeminormedAddCommGroup W] [NormedSpace ℚ W] {X : TopCat.{u}} {n : ℕ}

/-- Over a rational normed space, the singular `ℓ¹`-seminorm is homogeneous under integer scalar
multiplication: `‖d • α‖_{1, X} = ‖d‖ * ‖α‖_{1, X}`. -/
@[simp]
theorem singularHomologyL1Seminorm_zsmul (d : ℤ)
    (α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ W)).obj X) :
    singularHomologyL1Seminorm (d • α) = ‖d‖ * singularHomologyL1Seminorm α :=
  (TopCat.toSSet.obj X).homologyL1Seminorm_zsmul d α

end RatSeminorm

end TopCat

namespace ContinuousMap

section Homotopy

variable {k : Type*} [Ring k] {V : Type u} [SeminormedAddCommGroup V] [Module k V]
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Homotopic continuous maps induce equal singular `ℓ¹`-seminorms on homology images. -/
theorem singularHomologyL1Seminorm_map_eq_of_homotopy {f g : C(X, Y)} (H : f.Homotopy g)
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj
      (TopCat.of X)) :
    TopCat.singularHomologyL1Seminorm
        ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
          (TopCat.ofHom f)).hom α) =
      TopCat.singularHomologyL1Seminorm
        ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
          (TopCat.ofHom g)).hom α) := by
  have hfg :
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
        (TopCat.ofHom f)) =
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
        (TopCat.ofHom g)) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{u} k)
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of k V) n
  rw [hfg]

/-- Every homotopy equivalence `e : X ≃ₕ Y` preserves the singular `ℓ¹`-seminorm isometrically. -/
@[simp]
theorem HomotopyEquiv.singularHomologyL1Seminorm_map (e : HomotopyEquiv X Y)
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj
      (TopCat.of X)) :
    TopCat.singularHomologyL1Seminorm
        ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
          (TopCat.ofHom e.toFun)).hom α) =
      TopCat.singularHomologyL1Seminorm α := by
  refine le_antisymm (TopCat.singularHomologyL1Seminorm_map_le (TopCat.ofHom e.toFun) α) ?_
  have hid :
      TopCat.singularHomologyL1Seminorm
        ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
          (TopCat.ofHom (e.invFun.comp e.toFun))).hom α) =
      TopCat.singularHomologyL1Seminorm α := by
    rw [singularHomologyL1Seminorm_map_eq_of_homotopy e.left_inv.some α, TopCat.ofHom_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [← hid, TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  exact TopCat.singularHomologyL1Seminorm_map_le (TopCat.ofHom e.invFun) _

end Homotopy

end ContinuousMap

namespace Homeomorph

variable {k : Type*} [Ring k] {V : Type u} [SeminormedAddCommGroup V] [Module k V]
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Every homeomorphism `e : X ≃ₜ Y` preserves the singular `ℓ¹`-seminorm isometrically. -/
@[simp]
theorem singularHomologyL1Seminorm_map (e : X ≃ₜ Y)
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj
      (TopCat.of X)) :
    TopCat.singularHomologyL1Seminorm
        ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).map
          (TopCat.ofHom e.toContinuousMap)).hom α) =
      TopCat.singularHomologyL1Seminorm α :=
  e.toHomotopyEquiv.singularHomologyL1Seminorm_map α

end Homeomorph

/-! ### Exact evaluation in degree zero -/

namespace TopCat

section DegreeZeroAlgebraic

variable (k : Type*) [Ring k] (V : Type u) [AddCommGroup V] [Module k V] (X : TopCat.{u})

/-- Canonical `k`-linear equivalence identifying zeroth singular homology `H₀(X; V)` with finitely
supported functions `ZerothHomotopy X →₀ V` on the path components of `X`, for any left `k`-module
`V`. -/
def singularHomology₀LinearEquivFinsupp :
    (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k V)).obj X :
      ModuleCat.{u} k) ≃ₗ[k] (ZerothHomotopy X →₀ V) :=
  let _ := Classical.decEq (ZerothHomotopy X)
  (X.singularHomology₀Iso (ModuleCat.of k V)).toLinearEquiv.trans <|
    (ModuleCat.coprodIsoDirectSum fun _ : ZerothHomotopy X ↦ ModuleCat.of k V).toLinearEquiv.trans
      (finsuppLEquivDirectSum k V (ZerothHomotopy X)).symm

variable {k V X}

/-- Under the path-component equivalence, a vertex class `v • [x]` maps to the finitely supported
function supported at `ZerothHomotopy.mk x` with value `v`. -/
@[simp]
theorem singularHomology₀LinearEquivFinsupp_section (x : X) (v : V) :
    singularHomology₀LinearEquivFinsupp k V X
        ((TauCeti.singularHomology₀Section (ModuleCat.of k V) x).hom v) =
      Finsupp.single (ZerothHomotopy.mk x) v := by
  classical
  have hsec :=
    congrArg (fun g ↦ g.hom v)
      (TauCeti.singularHomology₀Section_singularHomology₀Iso_hom (ModuleCat.of k V) x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hsec
  rw [singularHomology₀LinearEquivFinsupp, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, hsec,
    ModuleCat.ι_coprodIsoDirectSum_hom_apply, finsuppLEquivDirectSum_symm_lof]

/-- The inverse path-component equivalence sends the function supported at `ZerothHomotopy.mk x`
with value `v` to the vertex class `v • [x]`. -/
@[simp]
theorem singularHomology₀LinearEquivFinsupp_symm_single (x : X) (v : V) :
    (singularHomology₀LinearEquivFinsupp k V X).symm (Finsupp.single (ZerothHomotopy.mk x) v) =
      (TauCeti.singularHomology₀Section (ModuleCat.of k V) x).hom v := by
  rw [LinearEquiv.symm_apply_eq, singularHomology₀LinearEquivFinsupp_section]

/-- Pushing a singular `0`-chain coefficients map `Sing₀(X) →₀ V` to `ZerothHomotopy X →₀ V`
recovers the path-component coordinates of its homology class when the `0`-chain is a cycle. -/
private theorem singularHomology₀LinearEquivFinsupp_homologyπ
    (z : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k V)).cycles 0) :
    singularHomology₀LinearEquivFinsupp k V X
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k V)).homologyπ 0 z) =
      Finsupp.mapDomain (fun σ ↦ ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv σ))
        ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp V 0
          (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k V)).iCycles 0 z)) := by
  let K := (TopCat.toSSet.obj X).chainComplex (ModuleCat.of k V)
  obtain ⟨c, hc⟩ : ∃ c : K.X 0, K.cycles₀Iso.inv c = z :=
    ⟨K.cycles₀Iso.hom z, Iso.hom_inv_id_apply K.cycles₀Iso z⟩
  subst hc
  have hi : (K.iCycles 0).hom (K.cycles₀Iso.inv.hom c) = c := by
    have hcomp : K.cycles₀Iso.inv ≫ K.iCycles 0 = 𝟙 _ := by simp [K]
    exact congrArg (fun g : K.X 0 ⟶ K.X 0 ↦ g.hom c) hcomp
  change singularHomology₀LinearEquivFinsupp k V X ((K.homologyπ 0).hom (K.cycles₀Iso.inv.hom c)) =
    Finsupp.mapDomain (fun σ ↦ ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv σ))
      ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp V 0
        ((K.iCycles 0).hom (K.cycles₀Iso.inv.hom c)))
  rw [hi]
  let L₁ : K.X 0 →ₗ[k] (ZerothHomotopy X →₀ V) :=
    (singularHomology₀LinearEquivFinsupp k V X).toLinearMap.comp
      ((K.homologyπ 0).hom.comp K.cycles₀Iso.inv.hom)
  let L₂ : K.X 0 →ₗ[k] (ZerothHomotopy X →₀ V) :=
    (Finsupp.lmapDomain V k (fun σ ↦ ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv σ))).comp
      ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp V 0).toLinearMap
  change L₁ c = L₂ c
  suffices hL : L₁ = L₂ by rw [hL]
  refine (TopCat.toSSet.obj X).chainComplex_linearMap_ext fun σ v ↦ ?_
  have hlift :
      (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k V) σ ≫ K.cycles₀Iso.inv =
        K.liftCycles ((TopCat.toSSet.obj X).ιChainComplex σ) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).1
    simp [K]
  have hlift_π :
      ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k V) σ ≫ K.cycles₀Iso.inv) ≫
        K.homologyπ 0 =
      K.liftCycles ((TopCat.toSSet.obj X).ιChainComplex σ) 0 (by simp) (by simp) ≫
        K.homologyπ 0 :=
    congrArg (· ≫ K.homologyπ 0) hlift
  have hsec :
      (K.homologyπ 0).hom (K.cycles₀Iso.inv.hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k V) σ).hom v)) =
        (TauCeti.singularHomology₀Section (ModuleCat.of k V) (TopCat.toSSetObj₀Equiv σ)).hom v := by
    have h₁ := congrArg (fun g ↦ g.hom v) hlift_π
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
    rw [h₁, TauCeti.singularHomology₀Section_def, Equiv.symm_apply_apply, SSet.ιHomology₀_def]
    rfl
  change singularHomology₀LinearEquivFinsupp k V X
      ((K.homologyπ 0).hom (K.cycles₀Iso.inv.hom
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k V) σ).hom v))) =
    Finsupp.mapDomain (fun τ ↦ ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv τ))
      ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp V 0
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k V) σ).hom v))
  rw [hsec, singularHomology₀LinearEquivFinsupp_section,
    SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.mapDomain_single]

end DegreeZeroAlgebraic

section DegreeZero

variable {k : Type*} [Ring k] {V : Type u} [SeminormedAddCommGroup V] [Module k V]
  {X : TopCat.{u}}

/-- **Exact evaluation of the singular `ℓ¹`-seminorm in degree zero**: under the canonical
decomposition `H₀(X; V) ≃ₗ[k] (ZerothHomotopy X →₀ V)` into path components, the singular
`ℓ¹`-seminorm equals the `ℓ¹`-sum of component norms `∑_{C ∈ π₀(X)} ‖ε_C(α)‖`. -/
theorem singularHomologyL1Seminorm_zero_eq_sum
    (α : ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k V)).obj X) :
    singularHomologyL1Seminorm α =
      (singularHomology₀LinearEquivFinsupp k V X α).sum fun _ v ↦ ‖v‖ := by
  classical
  set f := singularHomology₀LinearEquivFinsupp k V X α with hf_def
  refine le_antisymm ?_ ?_
  · let rep : ZerothHomotopy X → X := Quotient.out
    have hrep (C : ZerothHomotopy X) : ZerothHomotopy.mk (rep C) = C := Quotient.out_eq C
    let K := (TopCat.toSSet.obj X).chainComplex (ModuleCat.of k V)
    let c₀ : K.X 0 :=
      ∑ C ∈ f.support,
        (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k V)
          (TopCat.toSSetObj₀Equiv.symm (rep C)) (f C)
    let z₀ : K.cycles 0 := K.cycles₀Iso.inv c₀
    have hi : K.iCycles 0 z₀ = c₀ := by
      have hcomp : K.cycles₀Iso.inv ≫ K.iCycles 0 = 𝟙 _ := by simp [K]
      exact congrArg (fun g : K.X 0 ⟶ K.X 0 ↦ g.hom c₀) hcomp
    have hcf :
        (TopCat.toSSet.obj X).chainsLinearEquivFinsupp V 0 c₀ =
          ∑ C ∈ f.support,
            Finsupp.single (TopCat.toSSetObj₀Equiv.symm (rep C)) (f C) := by
      dsimp only [c₀]
      rw [map_sum]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      exact (TopCat.toSSet.obj X).chainsLinearEquivFinsupp_ιChainComplex _ _
    have hπ : K.homologyπ 0 z₀ = α := by
      apply (singularHomology₀LinearEquivFinsupp k V X).injective
      rw [singularHomology₀LinearEquivFinsupp_homologyπ, hi, ← hf_def, hcf,
        ← Finsupp.lmapDomain_apply V k (fun σ ↦ ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv σ)),
        map_sum]
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Equiv.apply_symm_apply, hrep]
      exact f.sum_single
    refine ((TopCat.toSSet.obj X).homologyL1Seminorm_le_chainL1Norm z₀ hπ).trans ?_
    rw [hi, SSet.chainL1Norm_def, hcf]
    have hrep_inj : Function.Injective fun C ↦ TopCat.toSSetObj₀Equiv.symm (rep C) := by
      intro C₁ C₂ h
      have h' : rep C₁ = rep C₂ := TopCat.toSSetObj₀Equiv.symm.injective h
      rw [← hrep C₁, ← hrep C₂, h']
    let S₀ : Finset ((TopCat.toSSet.obj X) _⦋0⦌) :=
      f.support.image fun C ↦ TopCat.toSSetObj₀Equiv.symm (rep C)
    have hsupp :
        (∑ C ∈ f.support,
          Finsupp.single (TopCat.toSSetObj₀Equiv.symm (rep C)) (f C)).support ⊆ S₀ := by
      intro σ hσ
      obtain ⟨C, hC, hmem⟩ := Finsupp.mem_support_finsetSum σ hσ
      rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hmem) with rfl
      exact Finset.mem_image_of_mem _ hC
    rw [Finsupp.sum_norm_eq_sum_of_support_subset _ hsupp,
      Finset.sum_image (fun C₁ _ C₂ _ h ↦ hrep_inj h), Finsupp.sum]
    refine le_of_eq (Finset.sum_congr rfl fun C hC ↦ ?_)
    have happ :
        (∑ D ∈ f.support, Finsupp.single (TopCat.toSSetObj₀Equiv.symm (rep D)) (f D))
          (TopCat.toSSetObj₀Equiv.symm (rep C)) =
        ∑ D ∈ f.support,
          (Finsupp.single (TopCat.toSSetObj₀Equiv.symm (rep D)) (f D))
            (TopCat.toSSetObj₀Equiv.symm (rep C)) := by
      simpa only [FunLike.evalLinearMap_apply] using
        map_sum (FunLike.evalLinearMap ℕ _ (TopCat.toSSetObj₀Equiv.symm (rep C)))
          (fun D ↦ Finsupp.single (TopCat.toSSetObj₀Equiv.symm (rep D)) (f D)) f.support
    rw [happ, Finset.sum_eq_single C]
    · simp
    · intro D _ hDC
      simp [hrep_inj.ne hDC]
    · intro hnot
      exact (hnot hC).elim
  · refine (TopCat.toSSet.obj X).le_homologyL1Seminorm fun z hz ↦ ?_
    have hfz : f = Finsupp.mapDomain (fun σ ↦ ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv σ))
        ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp V 0
          (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k V)).iCycles 0 z)) := by
      rw [hf_def, ← hz]
      exact singularHomology₀LinearEquivFinsupp_homologyπ z
    rw [hfz, SSet.chainL1Norm_def]
    exact Finsupp.sum_norm_mapDomain_le _ _

/-- Every vertex class `v • [x] ∈ H₀(X; V)` has singular `ℓ¹`-seminorm equal to `‖v‖`. -/
@[simp]
theorem singularHomologyL1Seminorm_section (x : X) (v : V) :
    singularHomologyL1Seminorm ((TauCeti.singularHomology₀Section (ModuleCat.of k V) x).hom v) =
      ‖v‖ := by
  rw [singularHomologyL1Seminorm_zero_eq_sum, singularHomology₀LinearEquivFinsupp_section,
    Finsupp.sum_single_index (h := fun _ w ↦ ‖w‖) norm_zero]

/-- If `x, y : X` lie in distinct path components (`¬ Joined x y`), then
`‖v • [x] + w • [y]‖_{1, X} = ‖v‖ + ‖w‖`. -/
theorem singularHomologyL1Seminorm_section_add_of_not_joined {x y : X} (hxy : ¬ Joined x y)
    (v w : V) :
    singularHomologyL1Seminorm
        ((TauCeti.singularHomology₀Section (ModuleCat.of k V) x).hom v +
          (TauCeti.singularHomology₀Section (ModuleCat.of k V) y).hom w) =
      ‖v‖ + ‖w‖ := by
  classical
  have hne : ZerothHomotopy.mk x ≠ ZerothHomotopy.mk y := fun h ↦
    hxy (Quotient.exact h)
  rw [singularHomologyL1Seminorm_zero_eq_sum, map_add,
    singularHomology₀LinearEquivFinsupp_section, singularHomology₀LinearEquivFinsupp_section]
  by_cases hv : v = 0
  · simp [hv, Finsupp.sum_single_index (h := fun _ u ↦ ‖u‖) norm_zero]
  by_cases hw : w = 0
  · simp [hw, Finsupp.sum_single_index (h := fun _ u ↦ ‖u‖) norm_zero]
  have hdisj : Disjoint (Finsupp.single (ZerothHomotopy.mk x) v).support
      (Finsupp.single (ZerothHomotopy.mk y) w).support := by
    rw [Finsupp.support_single _ hv, Finsupp.support_single _ hw, Finset.disjoint_singleton]
    exact hne
  rw [Finsupp.sum_add_index_of_disjoint hdisj,
    Finsupp.sum_single_index (h := fun _ u ↦ ‖u‖) norm_zero,
    Finsupp.sum_single_index (h := fun _ u ↦ ‖u‖) norm_zero]

end DegreeZero

end TopCat

/-! ### Finite-covering transfer `ℓ¹`-norm and rational multiplicativity -/

namespace IsCoveringMap

section TransferL1

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p)
  (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b}))

/-- For a `d`-sheeted covering map `p : E ⟶ B`, the chain transfer `τ_p` multiplies the singular
`ℓ¹`-norm of every `n`-chain by `d`. -/
theorem chainL1Norm_singularTransfer_f {k : Type*} [Ring k] {V : Type u}
    [SeminormedAddCommGroup V] [Module k V] {d : ℕ} (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d)
    (n : ℕ) (c : ((TopCat.toSSet.obj B).chainComplex (ModuleCat.of k V)).X n) :
    (TopCat.toSSet.obj E).chainL1Norm ((hp.singularTransfer hfin (ModuleCat.of k V)).f n c) =
      (d : ℝ) * (TopCat.toSSet.obj B).chainL1Norm c := by
  classical
  set f := (TopCat.toSSet.obj B).chainsLinearEquivFinsupp V n c with hf_def
  have hc : c = ((TopCat.toSSet.obj B).chainsLinearEquivFinsupp V n).symm f := by
    rw [hf_def, LinearEquiv.symm_apply_apply]
  have hcard : ∀ σ : (TopCat.toSSet.obj B) _⦋n⦌,
      (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset.card = d := by
    intro σ
    let x₀ : SimplexCategory.toTop.{u}.obj ⦋n⦌ := SimplexCategory.toTopInitialVertex _
    have hbij := hp.bijOn_simplexMap_apply σ x₀
    rw [← Set.ncard_eq_toFinset_card _ _, ← hbij.injOn.ncard_image, hbij.image_eq,
      ← Nat.card_coe_set_eq, hd]
  have hsingle : ∀ (σ : (TopCat.toSSet.obj B) _⦋n⦌) (v : V),
      (TopCat.toSSet.obj E).chainsLinearEquivFinsupp V n
          (((hp.singularTransfer hfin (ModuleCat.of k V)).f n).hom
            (((TopCat.toSSet.obj B).ιChainComplex (R := ModuleCat.of k V) σ).hom v)) =
        ∑ τ ∈ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset,
          Finsupp.single τ v := by
    intro σ v
    have hι :=
      congrArg (fun g ↦ g.hom v) (hp.ιChainComplex_singularTransfer_f hfin (ModuleCat.of k V) σ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply] at hι
    rw [hι, map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    exact (TopCat.toSSet.obj E).chainsLinearEquivFinsupp_ιChainComplex τ v
  have hfeq :
      (TopCat.toSSet.obj E).chainsLinearEquivFinsupp V n
          (((hp.singularTransfer hfin (ModuleCat.of k V)).f n).hom c) =
        ∑ σ ∈ f.support,
          ∑ τ ∈ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset,
            Finsupp.single τ (f σ) := by
    conv_lhs => rw [hc, ← f.sum_single]
    simp only [Finsupp.sum, map_sum, SSet.chainsLinearEquivFinsupp_symm_single, hsingle]
  let S : Finset ((TopCat.toSSet.obj E) _⦋n⦌) :=
    f.support.biUnion fun σ ↦ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset
  have hsupp :
      ((TopCat.toSSet.obj E).chainsLinearEquivFinsupp V n
        (((hp.singularTransfer hfin (ModuleCat.of k V)).f n).hom c)).support ⊆ S := by
    rw [hfeq]
    intro τ hτ
    obtain ⟨σ, hσ, hmem₁⟩ := Finsupp.mem_support_finsetSum τ hτ
    obtain ⟨τ', hτ', hmem₂⟩ := Finsupp.mem_support_finsetSum τ hmem₁
    rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hmem₂) with rfl
    exact Finset.mem_biUnion.2 ⟨σ, hσ, hτ'⟩
  have hdisj :
      (f.support : Set ((TopCat.toSSet.obj B) _⦋n⦌)).PairwiseDisjoint
        fun σ ↦ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset := by
    intro σ₁ _ σ₂ _ hne
    refine Finset.disjoint_left.2 fun τ hτ₁ hτ₂ ↦ hne ?_
    have h₁ : (TopCat.toSSet.map p).app (Opposite.op ⦋n⦌) τ = σ₁ := by simpa using hτ₁
    have h₂ : (TopCat.toSSet.map p).app (Opposite.op ⦋n⦌) τ = σ₂ := by simpa using hτ₂
    exact h₁.symm.trans h₂
  have heval : ∀ σ ∈ f.support,
      ∀ τ ∈ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset,
        (TopCat.toSSet.obj E).chainsLinearEquivFinsupp V n
            (((hp.singularTransfer hfin (ModuleCat.of k V)).f n).hom c) τ = f σ := by
    intro σ hσ τ hτ
    have hpτ : (TopCat.toSSet.map p).app (Opposite.op ⦋n⦌) τ = σ := by simpa using hτ
    have happ :=
      congrArg (fun g : (TopCat.toSSet.obj E) _⦋n⦌ →₀ V ↦ FunLike.evalLinearMap ℕ _ τ g) hfeq
    simp only [map_sum, FunLike.evalLinearMap_apply] at happ
    rw [happ, Finset.sum_eq_single σ]
    · rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot hτ).elim
    · intro σ' _ hσ'
      refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
      have hne_τ : τ' ≠ τ := fun h ↦ hσ' <| by
        subst h
        have hpτ' : (TopCat.toSSet.map p).app (Opposite.op ⦋n⦌) τ' = σ' := by simpa using hτ'
        exact hpτ'.symm.trans hpτ
      simp [hne_τ]
    · intro hnot
      exact (hnot hσ).elim
  rw [SSet.chainL1Norm_def, SSet.chainL1Norm_def, ← hf_def,
    Finsupp.sum_norm_eq_sum_of_support_subset _ hsupp, Finset.sum_biUnion hdisj]
  calc
    ∑ σ ∈ f.support,
        ∑ τ ∈ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset,
          ‖(TopCat.toSSet.obj E).chainsLinearEquivFinsupp V n
              (((hp.singularTransfer hfin (ModuleCat.of k V)).f n).hom c) τ‖
      = ∑ σ ∈ f.support,
          ∑ _τ ∈ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset, ‖f σ‖ := by
        refine Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr rfl fun τ hτ ↦ ?_
        rw [heval σ hσ τ hτ]
    _ = ∑ σ ∈ f.support, (d : ℝ) * ‖f σ‖ := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_const, hcard σ, nsmul_eq_mul]
    _ = (d : ℝ) * f.sum fun _ v ↦ ‖v‖ := by
        rw [Finsupp.sum, Finset.mul_sum]

/-- For a `d`-sheeted covering map `p : E ⟶ B`, the homology transfer `τ_{p, n}` multiplies the
singular `ℓ¹`-seminorm by at most `d`: `‖τ_{p, n}(β)‖_{1, E} ≤ d * ‖β‖_{1, B}`. -/
theorem singularHomologyL1Seminorm_singularTransfer_le {k : Type*} [Ring k] {V : Type u}
    [SeminormedAddCommGroup V] [Module k V] {d : ℕ} (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d)
    (n : ℕ)
    (β : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V)).obj B) :
    TopCat.singularHomologyL1Seminorm
        ((HomologicalComplex.homologyMap (hp.singularTransfer hfin (ModuleCat.of k V)) n).hom β) ≤
      (d : ℝ) * TopCat.singularHomologyL1Seminorm β :=
  (TopCat.toSSet.obj B).homologyL1Seminorm_homologyMap_le_mul
    (hp.singularTransfer hfin (ModuleCat.of k V)) (Nat.cast_nonneg d)
    (fun c ↦ (hp.chainL1Norm_singularTransfer_f hfin hd n c).le) β

/-- Over a rational normed space `W`, the homology transfer of a `d`-sheeted covering map
`p : E ⟶ B` multiplies the singular `ℓ¹`-seminorm by `d` for every `d : ℕ`:
`‖τ_{p, n}(β)‖_{1, E} = d * ‖β‖_{1, B}`. -/
theorem singularHomologyL1Seminorm_singularTransfer {W : Type u} [SeminormedAddCommGroup W]
    [NormedSpace ℚ W] {d : ℕ} (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d) (n : ℕ)
    (β : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ W)).obj B) :
    TopCat.singularHomologyL1Seminorm
        ((HomologicalComplex.homologyMap (hp.singularTransfer hfin (ModuleCat.of ℤ W)) n).hom β) =
      (d : ℝ) * TopCat.singularHomologyL1Seminorm β := by
  refine le_antisymm (hp.singularHomologyL1Seminorm_singularTransfer_le hfin hd n β) ?_
  let βS : ((TopCat.toSSet.obj B).homology (ModuleCat.of ℤ W) n : ModuleCat.{u} ℤ) := β
  have hcomp :
      (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of ℤ W) n).hom
        ((HomologicalComplex.homologyMap
          (hp.singularTransfer hfin (ModuleCat.of ℤ W)) n).hom βS) = d • βS := by
    have h₁ :=
      congrArg (fun g ↦ g.hom βS)
        (hp.homologyMap_singularTransfer_comp_homologyMap hfin (ModuleCat.of ℤ W) hd n)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_nsmul, ModuleCat.hom_id] at h₁
    exact h₁
  have hle :
      (TopCat.toSSet.obj B).homologyL1Seminorm ((d : ℤ) • βS) ≤
        (TopCat.toSSet.obj E).homologyL1Seminorm
          ((HomologicalComplex.homologyMap
            (hp.singularTransfer hfin (ModuleCat.of ℤ W)) n).hom βS) := by
    rw [natCast_zsmul, ← hcomp]
    exact (TopCat.toSSet.obj E).homologyL1Seminorm_homologyMap_le (TopCat.toSSet.map p) _
  have hnsmul :
      (TopCat.toSSet.obj B).homologyL1Seminorm ((d : ℤ) • βS) =
        (d : ℝ) * (TopCat.toSSet.obj B).homologyL1Seminorm βS := by
    rw [(TopCat.toSSet.obj B).homologyL1Seminorm_zsmul]
    simp
  exact hnsmul.symm.trans_le hle

/-- The singular chain transfer commutes with changing coefficients. -/
@[reassoc]
theorem singularTransfer_comp_chainComplexFunctor_map {C : Type*} [Category* C] [Preadditive C]
    [HasCoproducts.{u} C] {R R' : C} (ψ : R ⟶ R') :
    hp.singularTransfer hfin R ≫ ((SSet.chainComplexFunctor C).map ψ).app (TopCat.toSSet.obj E) =
      ((SSet.chainComplexFunctor C).map ψ).app (TopCat.toSSet.obj B) ≫
        hp.singularTransfer hfin R' := by
  ext n σ
  simp only [HomologicalComplex.comp_f, hp.ιChainComplex_singularTransfer_f_assoc,
    Preadditive.sum_comp, SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, hp.ιChainComplex_singularTransfer_f,
    Preadditive.comp_sum]

end TransferL1

end IsCoveringMap

end
