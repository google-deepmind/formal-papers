/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.Cohomology.VanEst
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.Homotopy.HomotopyGroup

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Topology.Algebra.Group.Preconnected

/-!
# The Van Est Isomorphism Theorem and Crossed-Homomorphism Corollaries

This module proves the degree-`0` Van Est isomorphism on connected finite-dimensional real Lie
groups under standard Lean axioms, states W. T. van Est's theorem (1953, 1955) identifying the
smooth group cohomology $H^k_{\mathrm{sm}}(G; V)$ of a connected finite-dimensional real Lie group
$G$ with the Chevalley–Eilenberg Lie algebra cohomology $H^k(\mathfrak{g}; V)$ in all degrees
$0 \le k \le n$ when the homotopy groups $\pi_m(G, 1_G)$ are trivial for $1 \le m \le n$, derives
its `@[megatheorem_corollary]` consequences for module-category isomorphisms and smooth crossed
homomorphisms, and proves non-vacuity and disconnectedness-sharpness witnesses under standard Lean
axioms.

## Main definitions

- `PaperLib.LieCohomology.SmoothRep.vanEstCohomologyIsoZero`: degree-`0` `ModuleCat ℝ` isomorphism
  `H^0_sm(G; V) ≅ H^0(𝔤; V)` on any connected finite-dimensional real Lie group `G`, proved under
  standard Lean axioms.
- `PaperLib.LieCohomology.SmoothRep.vanEstCohomologyIso`: `@[megatheorem_corollary]` `ModuleCat ℝ`
  isomorphism `H^k_sm(G; V) ≅ H^k(𝔤; V)` for `0 ≤ k ≤ n`.
- `PaperLib.LieCohomology.SmoothCrossedHom.vanEstCohomologyIso`: `@[megatheorem_corollary]`
  `ModuleCat ℝ` isomorphism `ℋ^k(D) ≅ H^k(𝔤; (𝔥, θ_𝔡))` for a smooth crossed homomorphism `D`.

## Main results

- `PaperLib.LieCohomology.SmoothRep.forall_apply_eq_self_iff_forall_lieRep_eq_zero`,
  `PaperLib.LieCohomology.SmoothRep.vanEstCohomologyMap_zero_bijective`,
  `PaperLib.LieCohomology.SmoothRep.vanEstCohomologyIsoZero_hom`: unmarked theorems under standard
  Lean axioms proving that on any connected finite-dimensional real Lie group `G`, the degree-`0`
  Van Est cohomology map `H^0_sm(G; V) → H^0(𝔤; V)` is an isomorphism.
- `PaperLib.LieCohomology.SmoothRep.vanEstCohomologyMap_bijective`: canonical `megatheorem` stating
  van Est's isomorphism theorem (1953, 1955) in degrees `0 ≤ k ≤ n` under triviality of
  `HomotopyGroup.Pi m G 1` for `1 ≤ m ≤ n`.
- `PaperLib.LieCohomology.SmoothRep.vanEstCohomologyIso_hom`,
  `PaperLib.LieCohomology.SmoothCrossedHom.vanEstCohomologyMap_bijective`,
  `PaperLib.LieCohomology.SmoothCrossedHom.vanEstCohomologyIso_hom`: `@[megatheorem_corollary]` Van
  Est consequences for `ModuleCat ℝ` isomorphisms and smooth crossed homomorphisms.
- `PaperLib.LieCohomology.subsingleton_homotopyGroup_multiplicative_real`,
  `PaperLib.LieCohomology.exists_smoothRep_units_real_not_vanEstCohomologyMap_zero_bijective`:
  standard-Lean-axioms witnesses verifying that the connectivity hypotheses hold unconditionally
  for all `n : ℕ` on `Multiplicative ℝ` (complementing the degree-`1` base case
  `LieCohomology.vanEstCohomologyMap_one_bijective_multiplicative_real`) and that connectedness of
  `G` cannot be dropped even in degree `0` (complementing the `π₁`-sharpness counterexample
  `LieCohomology.not_vanEstCohomologyMap_one_bijective_circle`).

## References

- W. T. van Est, *Group Cohomology and Lie Algebra Cohomology in Lie Groups. I*, Indag. Math.
  **15** (1953), 484–504, doi:10.1016/s1385-7258(53)50061-7.
- W. T. van Est, *On the algebraic cohomology concepts in Lie groups. II*, Indag. Math. **17**
  (1955), 225–233, doi:10.1016/s1385-7258(55)50040-0.
- W. T. van Est, *Une application d'une méthode de Cartan-Leray*, Indag. Math. **17** (1955),
  542–544, doi:10.1016/s1385-7258(55)50074-6.
- G. P. Hochschild and G. D. Mostow, *Cohomology of Lie groups*, Illinois J. Math. **6** (1962),
  367–401, doi:10.1215/ijm/1255632500.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., AMS, 2000, doi:10.1090/surv/067.
- A. W. Knapp, *Lie Groups Beyond an Introduction*, Birkhäuser, 1996,
  doi:10.1007/978-1-4757-2453-0.
- J. Jiang, Y. Sheng, and C. Zhu, *Lie theory and cohomology of relative Rota-Baxter operators*,
  J. Lond. Math. Soc. **109** (2024), doi:10.1112/jlms.12863.
* Jun Jiang, *Deformations of crossed homomorphisms on Lie groups*, arXiv:2512.12973 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Filter Function Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace PaperLib.LieCohomology

open _root_.LieCohomology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma kerHomologyClass_zero_bijective (K : CochainComplex (ModuleCat ℝ) ℕ) :
    Function.Bijective (K.moduleCatKerHomologyClass (CochainComplex.next ℕ 0)) := by
  have hm : (ComplexShape.up ℕ).next 0 = 1 := CochainComplex.next ℕ 0
  refine ⟨fun z₁ z₂ hz ↦ ?_, K.moduleCatKerHomologyClass_surjective hm⟩
  have hdiff : K.moduleCatKerHomologyClass hm (z₁ - z₂) = 0 := by
    rw [map_sub, hz, sub_self]
  let c := K.moduleCatCyclesMk (z₁ - z₂).val 1 hm (z₁ - z₂).property
  have hc_ker : K.moduleCatCyclesToKer 0 1 c = z₁ - z₂ :=
    Subtype.ext ((K.coe_moduleCatCyclesToKer 0 1 c).trans
      (K.iCycles_moduleCatCyclesMk 0 (z₁ - z₂).val 1 hm (z₁ - z₂).property))
  rw [← hc_ker, K.moduleCatKerHomologyClass_moduleCatCyclesToKer hm c] at hdiff
  have hnotrel : ¬ (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by
    simp [ComplexShape.up_Rel]
  have hcyc : c = 0 := K.moduleCat_eq_zero_of_homologyπ_eq_zero hnotrel c hdiff
  have hval : (z₁ - z₂).val = 0 := by
    have hi : K.iCycles 0 c = K.iCycles 0 0 := congrArg (K.iCycles 0) hcyc
    rw [K.iCycles_moduleCatCyclesMk 0 (z₁ - z₂).val 1 hm (z₁ - z₂).property, map_zero] at hi
    exact hi
  exact sub_eq_zero.mp (Subtype.ext hval)

private noncomputable def moduleIsoOfBijective {X Y : ModuleCat ℝ} {f : X ⟶ Y}
    (hf : Function.Bijective f) : X ≅ Y :=
  (LinearEquiv.ofBijective f.hom hf).toModuleIso

private lemma moduleIsoOfBijective_hom {X Y : ModuleCat ℝ} {f : X ⟶ Y}
    (hf : Function.Bijective f) : (moduleIsoOfBijective hf).hom = f := by
  ext x
  rfl

/-! ### 1. Degree-`0` Van Est isomorphism on connected Lie groups (standard Lean axioms) -/

namespace SmoothRep

section DegreeZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On any connected finite-dimensional smooth real Lie group `G`, a vector `v : V` is fixed by all
group elements under `ρ : SmoothRep I G V` if and only if it is annihilated by the infinitesimal
Lie algebra representation `ρ.lieRep`. -/
theorem forall_apply_eq_self_iff_forall_lieRep_eq_zero [ConnectedSpace G] (ρ : SmoothRep I G V)
    (v : V) :
    (∀ a : G, ρ a v = v) ↔ ∀ X : LeftInvariantDerivation I G, ρ.lieRep X v = 0 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  constructor
  · intro hinv X
    have hconst : (fun t : ℝ ↦ ρ (lieExp (I := I) (t • X)) v) = fun _ ↦ v :=
      funext fun t ↦ hinv _
    have hd := ρ.hasDerivAt_comp_lieExp X v; dsimp only at hd
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) v)
  · intro hlie
    let S : Subgroup G :=
      { carrier := {a : G | ρ a v = v}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change ρ (a * b) v = v
          rw [map_mul, mul_apply_eq_comp]
          exact (hb.symm ▸ ha : ρ a (ρ b v) = v)
        inv_mem' := fun {a} ha ↦ by
          change ρ a⁻¹ v = v
          have h1 : (ρ a⁻¹ * ρ a) v = ρ a⁻¹ v := by
            rw [mul_apply_eq_comp]
            exact congrArg (ρ a⁻¹) ha
          rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
          exact h1.symm }
    have hexp_mem : ∀ X : LeftInvariantDerivation I G, lieExp (I := I) X ∈ S := by
      intro X
      change ρ (lieExp (I := I) X) v = v
      have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ρ (lieExp (I := I) (u • X)) v) 0 s := by
        intro s
        have hmul (r : ℝ) :
            ρ (lieExp (I := I) ((s + r) • X)) v =
              ρ (lieExp (I := I) (s • X)) (ρ (lieExp (I := I) (r • X)) v) := by
          rw [lieExp_add_smul, map_mul, mul_apply_eq_comp]
        have hd0 : HasDerivAt (fun r : ℝ ↦ ρ (lieExp (I := I) ((s + r) • X)) v)
            (ρ (lieExp (I := I) (s • X)) (ρ.lieRep X v)) 0 := by
          simp_rw [hmul]
          exact (ρ (lieExp (I := I) (s • X))).hasFDerivAt.comp_hasDerivAt 0
            (ρ.hasDerivAt_comp_lieExp X v)
        rw [hlie X, map_zero] at hd0
        have hshift : HasDerivAt (fun u : ℝ ↦ u - s) 1 s := (hasDerivAt_id s).sub_const s
        have hcomp := HasDerivAt.scomp (𝕜 := ℝ) s (by simpa only [sub_self] using hd0) hshift
        rw [one_smul] at hcomp
        exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
          dsimp only [Function.comp_apply]
          rw [add_sub_cancel])
      have heq := isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
        (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ (hasDerivAt_const s v).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by rw [(hderiv s).deriv, (hasDerivAt_const s v).deriv])
        (Set.mem_univ (0 : ℝ)) (by simp)
      simpa using heq (Set.mem_univ (1 : ℝ))
    have hnhds : (S : Set G) ∈ 𝓝 (1 : G) :=
      (eventually_lieExp_lieLog (I := I) (G := G)).mono fun g hg ↦ by
        rw [← hg]
        exact hexp_mem _
    have hopen : IsOpen (S : Set G) := S.isOpen_of_mem_nhds hnhds
    have huniv : (S : Set G) = Set.univ :=
      IsClopen.eq_univ ⟨S.isClosed_of_isOpen hopen, hopen⟩ ⟨1, S.one_mem⟩
    intro a
    exact Set.eq_univ_iff_forall.mp huniv a

/-- On any connected finite-dimensional smooth real Lie group `G`, the degree-`0` Van Est
cohomology map $H^0_{\mathrm{sm}}(G; V) \to H^0(\mathfrak{g}; V)$ is bijective under standard Lean
axioms. -/
theorem vanEstCohomologyMap_zero_bijective [ConnectedSpace G] (ρ : SmoothRep I G V) :
    Function.Bijective (ρ.vanEstCohomologyMap 0) := by
  let L := LeftInvariantDerivation I G
  let K := ρ.cochainComplex
  let CE := TauCeti.LieModule.Cohomology.cochainComplex ℝ L ρ.LieModuleCarrier
  have hπK := kerHomologyClass_zero_bijective K
  have hπCE := kerHomologyClass_zero_bijective CE
  let vKer : LinearMap.ker (K.d 0 1).hom → LinearMap.ker (CE.d 0 1).hom := fun z ↦
    ⟨(ρ.vanEstCochainMap.f 0) z.val,
      ρ.vanEstCochainMap.d_apply_eq_zero_of_d_apply_eq_zero 0 1 z.val z.property⟩
  have hcomm (z : LinearMap.ker (K.d 0 1).hom) :
      ρ.vanEstCohomologyMap 0 (K.moduleCatKerHomologyClass (CochainComplex.next ℕ 0) z) =
        CE.moduleCatKerHomologyClass (CochainComplex.next ℕ 0) (vKer z) := by
    rw [ρ.vanEstCohomologyMap_eq 0]
    exact HomologicalComplex.homologyMap_moduleCatKerHomologyClass
      (CochainComplex.next ℕ 0) ρ.vanEstCochainMap z
  suffices hvKer : Function.Bijective vKer by
    refine ⟨fun a₁ a₂ ha ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨z₁, rfl⟩ := hπK.2 a₁
      obtain ⟨z₂, rfl⟩ := hπK.2 a₂
      rw [hcomm, hcomm] at ha
      exact congrArg _ (hvKer.1 (hπCE.1 ha))
    · obtain ⟨w, rfl⟩ := hπCE.2 b
      obtain ⟨z, rfl⟩ := hvKer.2 w
      exact ⟨K.moduleCatKerHomologyClass (CochainComplex.next ℕ 0) z, hcomm z⟩
  have hdK : (K.d 0 1).hom = ρ.coboundary 0 :=
    congrArg ModuleCat.Hom.hom (ρ.cochainComplex_d_succ 0)
  have hdCE : (CE.d 0 1).hom = TauCeti.LieModule.Cohomology.d ℝ L ρ.LieModuleCarrier 0 :=
    congrArg ModuleCat.Hom.hom
      (TauCeti.LieModule.Cohomology.cochainComplex_d_succ ℝ L ρ.LieModuleCarrier 0)
  have hvf0 : (ρ.vanEstCochainMap.f 0).hom = ρ.vanEstMap 0 := by
    rw [ρ.vanEstCochainMap_f 0]
    rfl
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
  · apply Subtype.ext
    let F₁ : SmoothCochain I G V 0 := z₁.val
    let F₂ : SmoothCochain I G V 0 := z₂.val
    have hz_val : ρ.vanEstMap 0 F₁ = ρ.vanEstMap 0 F₂ := by
      have h0 : (ρ.vanEstCochainMap.f 0).hom z₁.val = (ρ.vanEstCochainMap.f 0).hom z₂.val :=
        congrArg Subtype.val hz
      rwa [hvf0] at h0
    have hval := congrArg
      (fun η : L [⋀^Fin 0]→ₗ[ℝ] ρ.LieModuleCarrier ↦ ρ.equiv (η ![])) hz_val
    rw [ρ.vanEstMap_zero_apply F₁ ![], ρ.vanEstMap_zero_apply F₂ ![]] at hval
    exact SmoothCochain.zeroEquiv.injective hval
  · let η : L [⋀^Fin 0]→ₗ[ℝ] ρ.LieModuleCarrier := w.val
    let v : V := ρ.equiv (η ![])
    have hlie : ∀ X : L, ρ.lieRep X v = 0 := by
      intro X
      have hw0 : TauCeti.LieModule.Cohomology.d ℝ L ρ.LieModuleCarrier 0 η = 0 :=
        (congrFun (congrArg DFunLike.coe hdCE.symm) η).trans w.property
      have hX := congrArg
        (fun ξ : L [⋀^Fin 1]→ₗ[ℝ] ρ.LieModuleCarrier ↦ ρ.equiv (ξ ![X])) hw0
      rw [TauCeti.LieModule.Cohomology.d_zero_apply, Matrix.cons_val_zero, ρ.equiv_lie,
        zero_apply, map_zero] at hX
      exact hX
    have hinv : ∀ a : G, ρ a v = v :=
      (forall_apply_eq_self_iff_forall_lieRep_eq_zero ρ v).mpr hlie
    let Fv : SmoothCochain I G V 0 := SmoothCochain.zeroEquiv.symm v
    have hFv_ker : (Fv : K.X 0) ∈ LinearMap.ker (K.d 0 1).hom := by
      change (K.d 0 1).hom Fv = 0
      suffices ρ.coboundary 0 Fv = 0 from (congrFun (congrArg DFunLike.coe hdK) Fv).trans this
      ext x
      have hx : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hx]
      change ρ.coboundary 0 (SmoothCochain.zeroEquiv.symm v) ![x 0] = 0
      rw [ρ.coboundary_zero_apply, hinv (x 0), sub_self]
    refine ⟨⟨Fv, hFv_ker⟩, Subtype.ext ?_⟩
    change (ρ.vanEstCochainMap.f 0).hom Fv = η
    rw [hvf0]
    change ρ.vanEstMap 0 Fv = η
    ext u
    have hu : u = ![] := Subsingleton.elim _ _
    rw [hu]
    apply ρ.equiv.injective
    rw [ρ.vanEstMap_zero_apply]
    rfl

/-- Module-category isomorphism $H^0_{\mathrm{sm}}(G; V) \cong H^0(\mathfrak{g}; V)$ induced by the
Van Est cochain map on any connected finite-dimensional real Lie group `G`, proved under standard
Lean axioms. -/
def vanEstCohomologyIsoZero [ConnectedSpace G] (ρ : SmoothRep I G V) :
    ρ.cohomology 0 ≅
      TauCeti.LieModule.Cohomology.cohomology ℝ (LeftInvariantDerivation I G)
        ρ.LieModuleCarrier 0 :=
  moduleIsoOfBijective (vanEstCohomologyMap_zero_bijective ρ)

/-- The forward morphism of `vanEstCohomologyIsoZero` is `ρ.vanEstCohomologyMap 0`. -/
@[simp]
theorem vanEstCohomologyIsoZero_hom [ConnectedSpace G] (ρ : SmoothRep I G V) :
    (vanEstCohomologyIsoZero ρ).hom = ρ.vanEstCohomologyMap 0 :=
  moduleIsoOfBijective_hom (vanEstCohomologyMap_zero_bijective ρ)

end DegreeZero

/-! ### 2. The Van Est Isomorphism Theorem (van Est 1953, 1955) -/

section VanEstMegatheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Van Est Isomorphism Theorem** (W. T. van Est, *Indag. Math.* **15** (1953), 484–504;
*Indag. Math.* **17** (1955), 542–544; A. Guichardet, *Cohomologie des groupes topologiques et des
algèbres de Lie*, CEDIC/Nathan, 1980, Ch. III, Theorem 7.2).

Let `G` be a connected finite-dimensional smooth real Lie group with Lie algebra
`𝔤 = LeftInvariantDerivation I G`, and let `ρ : SmoothRep I G V` be a smooth linear representation
on a finite-dimensional real normed space `V`. If the homotopy groups `π_m(G, 1)` are trivial
(`Subsingleton (HomotopyGroup.Pi m G 1)`) for all `1 ≤ m ≤ n`, then for every degree `0 ≤ k ≤ n`
the Van Est cohomology map `ρ.vanEstCohomologyMap k : H^k_sm(G; V) ⟶ H^k(𝔤; V)` is bijective.

Recorded as a canonical missing-pillar `megatheorem`: its proof requires the Cartan–Leray / van
Est double-complex spectral sequence on smooth group cochains with values in `V`-valued de Rham
forms `Ω^•(G; V)` together with the Hurewicz and de Rham theorems identifying `H^q_dR(G; ℝ) = 0`
for `1 ≤ q ≤ n`, beyond current Mathlib/TauCeti foundations. -/
megatheorem vanEstCohomologyMap_bijective [ConnectedSpace G] (ρ : SmoothRep I G V) {n : ℕ}
    (hπ : ∀ m : ℕ, 1 ≤ m → m ≤ n → Subsingleton (HomotopyGroup.Pi m G (1 : G)))
    {k : ℕ} (hk : k ≤ n) :
    Function.Bijective (ρ.vanEstCohomologyMap k)

/-- **Van Est Isomorphism** as an isomorphism in `ModuleCat ℝ` in degrees `0 ≤ k ≤ n` when
`π_m(G, 1)` is trivial for `1 ≤ m ≤ n`. -/
@[megatheorem_corollary]
def vanEstCohomologyIso [ConnectedSpace G] (ρ : SmoothRep I G V) {n : ℕ}
    (hπ : ∀ m : ℕ, 1 ≤ m → m ≤ n → Subsingleton (HomotopyGroup.Pi m G (1 : G)))
    {k : ℕ} (hk : k ≤ n) :
    ρ.cohomology k ≅
      TauCeti.LieModule.Cohomology.cohomology ℝ (LeftInvariantDerivation I G)
        ρ.LieModuleCarrier k :=
  moduleIsoOfBijective (vanEstCohomologyMap_bijective ρ hπ hk)

/-- The forward morphism of `vanEstCohomologyIso` is `ρ.vanEstCohomologyMap k`. -/
@[megatheorem_corollary, simp]
theorem vanEstCohomologyIso_hom [ConnectedSpace G] (ρ : SmoothRep I G V) {n : ℕ}
    (hπ : ∀ m : ℕ, 1 ≤ m → m ≤ n → Subsingleton (HomotopyGroup.Pi m G (1 : G)))
    {k : ℕ} (hk : k ≤ n) :
    (vanEstCohomologyIso ρ hπ hk).hom = ρ.vanEstCohomologyMap k :=
  moduleIsoOfBijective_hom (vanEstCohomologyMap_bijective ρ hπ hk)

end VanEstMegatheorem

end SmoothRep

/-! ### 3. Van Est isomorphism for smooth crossed homomorphisms -/

namespace SmoothCrossedHom

section CrossedVanEstIso

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H] [LieGroup J ∞ H] [T2Space H]
  {Θ : SmoothAutHom I G J H}

/-- **Van Est bijection for smooth crossed homomorphisms**: if `G` is connected and `π_m(G, 1)` is
trivial for all `1 ≤ m ≤ n`, then for every `0 ≤ k ≤ n` the Van Est cohomology map
`D.vanEstCohomologyMap k : H^k(D) ⟶ H^k(𝔤; (𝔥, θ_𝔡))` is bijective. -/
@[megatheorem_corollary]
theorem vanEstCohomologyMap_bijective [ConnectedSpace G] (D : SmoothCrossedHom Θ) {n : ℕ}
    (hπ : ∀ m : ℕ, 1 ≤ m → m ≤ n → Subsingleton (HomotopyGroup.Pi m G (1 : G)))
    {k : ℕ} (hk : k ≤ n) :
    Function.Bijective (D.vanEstCohomologyMap k) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have h1 := SmoothRep.vanEstCohomologyMap_bijective D.twistedSmoothRep hπ hk
  let iso := D.twistedCECohomologyIso k
  have h2 : Function.Bijective iso.hom :=
    ⟨fun x y hxy ↦ by
      have h := congrArg iso.inv hxy
      simpa only [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] using h,
     fun y ↦ ⟨iso.inv y, by
      simp only [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]⟩⟩
  change Function.Bijective (D.twistedSmoothRep.vanEstCohomologyMap k ≫ iso.hom)
  have hcomp : ⇑(D.twistedSmoothRep.vanEstCohomologyMap k ≫ iso.hom) =
      ⇑iso.hom ∘ ⇑(D.twistedSmoothRep.vanEstCohomologyMap k) := by
    ext x
    exact ModuleCat.comp_apply _ _ x
  rw [hcomp]
  exact h2.comp h1

/-- **Van Est isomorphism for smooth crossed homomorphisms** as an isomorphism in `ModuleCat ℝ`:
`H^k(D) ≅ H^k(𝔤; (𝔥, θ_𝔡))` for all `0 ≤ k ≤ n` when `G` is connected and `π_m(G, 1)` is trivial
for `1 ≤ m ≤ n`. -/
@[megatheorem_corollary]
def vanEstCohomologyIso [ConnectedSpace G] (D : SmoothCrossedHom Θ) {n : ℕ}
    (hπ : ∀ m : ℕ, 1 ≤ m → m ≤ n → Subsingleton (HomotopyGroup.Pi m G (1 : G)))
    {k : ℕ} (hk : k ≤ n) :
    D.cohomology k ≅
      TauCeti.LieModule.Cohomology.cohomology ℝ (LeftInvariantDerivation I G)
        D.lieCrossedHom.TwistedModule k :=
  moduleIsoOfBijective (vanEstCohomologyMap_bijective D hπ hk)

/-- The forward morphism of `SmoothCrossedHom.vanEstCohomologyIso` is
`D.vanEstCohomologyMap k`. -/
@[megatheorem_corollary, simp]
theorem vanEstCohomologyIso_hom [ConnectedSpace G] (D : SmoothCrossedHom Θ) {n : ℕ}
    (hπ : ∀ m : ℕ, 1 ≤ m → m ≤ n → Subsingleton (HomotopyGroup.Pi m G (1 : G)))
    {k : ℕ} (hk : k ≤ n) :
    (vanEstCohomologyIso D hπ hk).hom = D.vanEstCohomologyMap k :=
  moduleIsoOfBijective_hom (vanEstCohomologyMap_bijective D hπ hk)

end CrossedVanEstIso

end SmoothCrossedHom

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses (standard Lean axioms) -/

section Witnesses

/-- **Non-vacuity of the homotopy-group hypotheses (under standard Lean axioms):** every homotopy
group `π_m(Multiplicative ℝ, 1)` is trivial (`Subsingleton`), since `Multiplicative ℝ` is linearly
contractible to `1`. Together with `ConnectedSpace (Multiplicative ℝ)` and the degree-`1` base case
`LieCohomology.vanEstCohomologyMap_one_bijective_multiplicative_real`, this witnesses that the
hypotheses of `SmoothRep.vanEstCohomologyMap_bijective` are jointly satisfiable for every `n : ℕ`
on a nontrivial Lie group. -/
theorem subsingleton_homotopyGroup_multiplicative_real (m : ℕ) :
    Subsingleton (HomotopyGroup.Pi m (Multiplicative ℝ) (1 : Multiplicative ℝ)) := by
  refine ⟨fun a b ↦ ?_⟩
  have hconst (x : HomotopyGroup.Pi m (Multiplicative ℝ) (1 : Multiplicative ℝ)) :
      x = Quotient.mk'' GenLoop.const := by
    refine Quotient.inductionOn x fun f ↦ Quotient.sound ?_
    refine ⟨{
      toFun p := Multiplicative.ofAdd ((1 - (p.1 : ℝ)) * Multiplicative.toAdd (f.val p.2))
      continuous_toFun := by
        have h1 : Continuous fun p : unitInterval × (Fin m → unitInterval) ↦
            (1 : ℝ) - (p.1 : ℝ) :=
          continuous_const.sub (continuous_subtypeVal.comp continuous_fst)
        have h2 : Continuous fun p : unitInterval × (Fin m → unitInterval) ↦
            Multiplicative.toAdd (f.val p.2) :=
          f.val.continuous.comp continuous_snd
        exact h1.mul h2
      map_zero_left y := by simp
      map_one_left y := by simp [GenLoop.const]
      prop' t y hy := by
        have hfy : f.val y = (1 : Multiplicative ℝ) := f.property y hy
        change Multiplicative.ofAdd ((1 - (t : ℝ)) * Multiplicative.toAdd (f.val y)) = f.val y
        rw [hfy, toAdd_one, mul_zero]
        rfl }⟩
  exact (hconst a).trans (hconst b).symm

private def unitsRealSignCLM (u : ℝˣ) : ℝ →L[ℝ] ℝ :=
  if (0 : ℝ) < (u : ℝ) then (1 : ℝ →L[ℝ] ℝ) else (-1 : ℝ →L[ℝ] ℝ)

private lemma unitsRealSignCLM_mul (u w : ℝˣ) :
    unitsRealSignCLM (u * w) = unitsRealSignCLM u * unitsRealSignCLM w := by
  have hu : (u : ℝ) ≠ 0 := u.ne_zero
  have hw : (w : ℝ) ≠ 0 := w.ne_zero
  unfold unitsRealSignCLM
  by_cases hup : (0 : ℝ) < (u : ℝ) <;> by_cases hwp : (0 : ℝ) < (w : ℝ)
  · have hpos : (0 : ℝ) < (u : ℝ) * (w : ℝ) := mul_pos hup hwp
    simp [hup, hwp, hpos]
  · have hwn : (w : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hwp) hw
    have hneg : ¬ (0 : ℝ) < (u : ℝ) * (w : ℝ) := not_lt.mpr (mul_neg_of_pos_of_neg hup hwn).le
    simp [hup, hwp, hneg]
  · have hun : (u : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hup) hu
    have hneg : ¬ (0 : ℝ) < (u : ℝ) * (w : ℝ) := not_lt.mpr (mul_neg_of_neg_of_pos hun hwp).le
    simp [hup, hwp, hneg]
  · have hun : (u : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hup) hu
    have hwn : (w : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hwp) hw
    have hpos : (0 : ℝ) < (u : ℝ) * (w : ℝ) := mul_pos_of_neg_of_neg hun hwn
    simp [hup, hwp, hpos]

private def unitsRealSignRep : SmoothRep 𝓘(ℝ, ℝ) ℝˣ ℝ where
  toContRep := ContRepresentation.ofMonoidHom
    { toFun := unitsRealSignCLM
      map_one' := by simp [unitsRealSignCLM]
      map_mul' := unitsRealSignCLM_mul }
  contMDiff_toFun := by
    intro u
    by_cases hup : (0 : ℝ) < (u : ℝ)
    · have hopen : IsOpen {w : ℝˣ | (0 : ℝ) < (w : ℝ)} :=
        isOpen_lt continuous_const Units.continuous_val
      have hev : (fun w : ℝˣ ↦ unitsRealSignCLM w) =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ →L[ℝ] ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hup) fun w hw ↦ by
          change (0 : ℝ) < (w : ℝ) at hw
          simp only [unitsRealSignCLM, hw, ↓reduceIte]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
    · have hun : (u : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hup) u.ne_zero
      have hopen : IsOpen {w : ℝˣ | (w : ℝ) < 0} :=
        isOpen_lt Units.continuous_val continuous_const
      have hev : (fun w : ℝˣ ↦ unitsRealSignCLM w) =ᶠ[𝓝 u] fun _ ↦ (-1 : ℝ →L[ℝ] ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hun) fun w hw ↦ by
          change (w : ℝ) < 0 at hw
          simp only [unitsRealSignCLM, not_lt.mpr hw.le, ↓reduceIte]
      exact contMDiffAt_const.congr_of_eventuallyEq hev

private lemma unitsRealSignRep_lieRep (X : LeftInvariantDerivation 𝓘(ℝ, ℝ) ℝˣ) (v : ℝ) :
    unitsRealSignRep.lieRep X v = 0 := by
  have hopen : IsOpen {w : ℝˣ | (0 : ℝ) < (w : ℝ)} :=
    isOpen_lt continuous_const Units.continuous_val
  have hcont : Continuous fun t : ℝ ↦ lieExp (I := 𝓘(ℝ, ℝ)) (t • X) :=
    (contMDiff_lieExp.comp (contDiff_id.smul contDiff_const).contMDiff).continuous
  have h0 : (0 : ℝ) < ((lieExp (I := 𝓘(ℝ, ℝ)) ((0 : ℝ) • X) : ℝˣ) : ℝ) := by
    simp
  have hev : (fun t : ℝ ↦ unitsRealSignRep (lieExp (I := 𝓘(ℝ, ℝ)) (t • X)) v) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ v := by
    refine Filter.eventually_of_mem ((hopen.preimage hcont).mem_nhds h0) fun t ht ↦ ?_
    change (0 : ℝ) < ((lieExp (I := 𝓘(ℝ, ℝ)) (t • X) : ℝˣ) : ℝ) at ht
    change unitsRealSignCLM (lieExp (I := 𝓘(ℝ, ℝ)) (t • X)) v = v
    simp only [unitsRealSignCLM, ht, ↓reduceIte, one_apply_eq_self]
  have hd := unitsRealSignRep.hasDerivAt_comp_lieExp X v
  exact hd.unique ((hasDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hev)

/-- **Sharpness of connectedness in the Van Est isomorphism (under standard Lean axioms):** on the
disconnected `1`-dimensional real Lie group `G = ℝˣ`, the sign representation on `V = ℝ` has
trivial degree-`0` smooth group cohomology `H^0_sm(ℝˣ; ℝ) = 0` (since `-1` acts by `-1`) but
nontrivial Lie algebra cohomology `H^0(𝔤; ℝ) ≅ ℝ` (since the representation is trivial on the
identity component `(0, ∞)`), so `vanEstCohomologyMap 0` fails to be bijective. Thus
`ConnectedSpace G` cannot be dropped even for `n = k = 0`. -/
theorem exists_smoothRep_units_real_not_vanEstCohomologyMap_zero_bijective :
    ∃ ρ : SmoothRep 𝓘(ℝ, ℝ) ℝˣ ℝ, ¬ Function.Bijective (ρ.vanEstCohomologyMap 0) := by
  refine ⟨unitsRealSignRep, fun hbij ↦ ?_⟩
  let L := LeftInvariantDerivation 𝓘(ℝ, ℝ) ℝˣ
  let K := unitsRealSignRep.cochainComplex
  let CE := TauCeti.LieModule.Cohomology.cochainComplex ℝ L unitsRealSignRep.LieModuleCarrier
  have hπK := kerHomologyClass_zero_bijective K
  have hπCE := kerHomologyClass_zero_bijective CE
  have hsubK : Subsingleton (K.homology 0) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨z₁, rfl⟩ := hπK.2 a
    obtain ⟨z₂, rfl⟩ := hπK.2 b
    suffices hzero : ∀ z : LinearMap.ker (K.d 0 1).hom, z = 0 by
      rw [hzero z₁, hzero z₂]
    intro z
    let F : SmoothCochain 𝓘(ℝ, ℝ) ℝˣ ℝ 0 := z.val
    have hdK : (K.d 0 1).hom = unitsRealSignRep.coboundary 0 :=
      congrArg ModuleCat.Hom.hom (unitsRealSignRep.cochainComplex_d_succ 0)
    have hcob : unitsRealSignRep.coboundary 0 F = 0 :=
      (congrFun (congrArg DFunLike.coe hdK.symm) F).trans z.property
    have hval := congrArg (fun G : SmoothCochain 𝓘(ℝ, ℝ) ℝˣ ℝ 1 ↦ G ![(-1 : ℝˣ)]) hcob
    have hFz : F = SmoothCochain.zeroEquiv.symm (F ![]) :=
      (SmoothCochain.zeroEquiv.symm_apply_apply F).symm
    rw [hFz, unitsRealSignRep.coboundary_zero_apply] at hval
    have hneg : unitsRealSignRep (-1 : ℝˣ) (F ![]) = -(F ![]) := by
      change unitsRealSignCLM (-1 : ℝˣ) (F ![]) = -(F ![])
      have hlt : ¬ (0 : ℝ) < ((-1 : ℝˣ) : ℝ) := by norm_num
      simp only [unitsRealSignCLM, hlt, ↓reduceIte, neg_apply, one_apply_eq_self]
    rw [hneg] at hval
    have h0 : F ![] = 0 := by
      change -(F ![]) - F ![] = 0 at hval
      linarith
    apply Subtype.ext
    change F = 0
    exact SmoothCochain.zeroEquiv.injective (h0.trans (map_zero SmoothCochain.zeroEquiv).symm)
  let η₁ : L [⋀^Fin 0]→ₗ[ℝ] unitsRealSignRep.LieModuleCarrier :=
    unitsRealSignRep.vanEstMap 0 (SmoothCochain.zeroEquiv.symm (1 : ℝ))
  have hdCE : (CE.d 0 1).hom =
      TauCeti.LieModule.Cohomology.d ℝ L unitsRealSignRep.LieModuleCarrier 0 :=
    congrArg ModuleCat.Hom.hom
      (TauCeti.LieModule.Cohomology.cochainComplex_d_succ ℝ L unitsRealSignRep.LieModuleCarrier 0)
  have hη₁_ker : (η₁ : CE.X 0) ∈ LinearMap.ker (CE.d 0 1).hom := by
    change (CE.d 0 1).hom η₁ = 0
    suffices TauCeti.LieModule.Cohomology.d ℝ L unitsRealSignRep.LieModuleCarrier 0 η₁ = 0 from
      (congrFun (congrArg DFunLike.coe hdCE) η₁).trans this
    ext v
    apply unitsRealSignRep.equiv.injective
    rw [TauCeti.LieModule.Cohomology.d_zero_apply, unitsRealSignRep.equiv_lie,
      unitsRealSignRep_lieRep, zero_apply, map_zero]
  let c₁ : CE.homology 0 :=
    CE.moduleCatKerHomologyClass (CochainComplex.next ℕ 0) ⟨η₁, hη₁_ker⟩
  obtain ⟨x, hx⟩ := hbij.2 c₁
  rw [Subsingleton.elim x 0, map_zero] at hx
  have hz0 : (⟨η₁, hη₁_ker⟩ : LinearMap.ker (CE.d 0 1).hom) = 0 :=
    hπCE.1 (hx.symm.trans (map_zero _).symm)
  have hη₁ : η₁ = 0 := congrArg Subtype.val hz0
  have h10 : (1 : ℝ) = 0 := by
    have h := congrArg
      (fun η : L [⋀^Fin 0]→ₗ[ℝ] unitsRealSignRep.LieModuleCarrier ↦
        unitsRealSignRep.equiv (η ![])) hη₁
    rw [unitsRealSignRep.vanEstMap_zero_apply] at h
    simp at h
  exact one_ne_zero h10

end Witnesses

end PaperLib.LieCohomology
