/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Reduced

import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic

/-!
# Singular-Homology Critical Groups and Isolated Local Minima

This module formalizes Chang's singular-homology critical groups for functionals
$J : E \to \mathbb{R}$, their excision invariance with respect to isolating neighborhoods,
strictness of isolated local minima on normed spaces, and the exact computation of critical groups
at strict and isolated local minima:
1. Sublevel sets $J^a = \{u \in E \mid J(u) \le a\}$, global critical pairs
   $(J^a, J^a \setminus \{u_0\})$ at $a = J(u_0)$, local critical pairs
   $(J^a \cap U, (J^a \setminus \{u_0\}) \cap U)$, and the resulting $q$-th critical groups
   $C_q(J, u_0; R)$ (`TauCeti.sublevelSet`, `TauCeti.criticalPair`, `TauCeti.criticalLocalPair`,
   `TauCeti.criticalGroup`, `TauCeti.criticalLocalGroup`);
2. Excision independence of the neighborhood $U \in \mathcal{N}(u_0)$ in any $T_1$ topological
   space and compatibility with monotone restriction to $U_1 \cap U_2$
   (`TauCeti.criticalLocalPairMapOfSubset`, `TauCeti.isIso_criticalLocalGroup_excision`,
   `TauCeti.criticalLocalGroupIso`, `TauCeti.criticalLocalGroupCongrIso`,
   `TauCeti.criticalLocalPairMap_comp_criticalLocalGroupCongrIso_hom`);
3. Strictness of isolated local minima on real normed spaces via Fermat's theorem
   (`TauCeti.exists_isOpen_strict_min_of_isLocalMin_of_isolated`,
   `TauCeti.eventually_lt_of_isLocalMin_of_isolated`) and canonical evaluation of critical groups
   $C_0(J, u_0; R) \cong R$ and $C_{q+1}(J, u_0; R) = 0$ at strict and isolated local minima
   (`TauCeti.criticalGroupZeroIsoOfEventuallyLt`, `TauCeti.criticalGroupZeroIsoOfIsLocalMin`,
   `TauCeti.isZero_criticalGroup_succ_of_eventually_lt`,
   `TauCeti.isZero_criticalGroup_succ_of_isLocalMin`), together with concrete `ModuleCat ℤ`
   specializations;
4. Domain-authentic positive and sharpness witnesses on $\mathbb{R}$: $J(x) = x^2$ at $0$ has
   $C_0 \simeq_{\mathbb{Z}} \mathbb{Z}$ and trivial positive-degree critical groups, whereas the
   non-isolated local minimum $J(x) = 0$ at $0$ has $C_0 = 0$ and
   $C_1 \simeq_{\mathbb{Z}} \mathbb{Z} \neq 0$.

## Main declarations

- `TauCeti.sublevelSet`, `TauCeti.criticalPair`, `TauCeti.criticalLocalPair`,
  `TauCeti.criticalPairExcisionMap`, `TauCeti.criticalLocalPairMapOfSubset`,
  `TauCeti.criticalGroup`, `TauCeti.criticalLocalGroup`: sublevel sets, global/local critical
  topological pairs, excision and monotone restriction maps, and singular-homology critical groups.
- `TauCeti.isIso_criticalLocalGroup_excision`, `TauCeti.criticalLocalGroupIso`,
  `TauCeti.criticalLocalGroupCongrIso`, `TauCeti.criticalLocalGroupCongrIso_hom_eq_of_subset`,
  `TauCeti.criticalLocalPairMap_comp_criticalLocalGroupCongrIso_hom`: excision independence of
  neighborhoods $U \in \mathcal{N}(u_0)$ and compatibility with restriction to $U_1 \cap U_2$.
- `TauCeti.exists_isOpen_strict_min_of_isLocalMin_of_isolated`,
  `TauCeti.eventually_lt_of_isLocalMin_of_isolated`: strictness of isolated local minima on real
  normed spaces.
- `TauCeti.criticalGroupZeroSection`, `TauCeti.criticalLocalGroupZeroSection`,
  `TauCeti.criticalGroupZeroIsoOfEventuallyLt`, `TauCeti.criticalLocalGroupZeroIsoOfEventuallyLt`,
  `TauCeti.criticalGroupZeroIsoOfIsLocalMin`, `TauCeti.criticalLocalGroupZeroIsoOfIsLocalMin`,
  `TauCeti.isZero_criticalGroup_succ_of_eventually_lt`,
  `TauCeti.isZero_criticalLocalGroup_succ_of_eventually_lt`,
  `TauCeti.isZero_criticalGroup_succ_of_isLocalMin`,
  `TauCeti.isZero_criticalLocalGroup_succ_of_isLocalMin`: exact critical groups at strict and
  isolated local minima.
- `TauCeti.criticalGroupZeroLinearEquivOfEventuallyLt`,
  `TauCeti.criticalLocalGroupZeroLinearEquivOfEventuallyLt`,
  `TauCeti.criticalGroupZeroLinearEquivOfIsLocalMin`,
  `TauCeti.criticalLocalGroupZeroLinearEquivOfIsLocalMin`,
  `TauCeti.subsingleton_criticalGroup_succ_of_eventually_lt`,
  `TauCeti.subsingleton_criticalLocalGroup_succ_of_eventually_lt`,
  `TauCeti.subsingleton_criticalGroup_succ_of_isLocalMin`,
  `TauCeti.subsingleton_criticalLocalGroup_succ_of_isLocalMin`: concrete $\mathbb{Z}$-module
  specializations.
- `TauCeti.sqCriticalGroupZeroLinearEquiv`, `TauCeti.subsingleton_sq_criticalGroup_succ`,
  `TauCeti.isZero_criticalGroup_const_zero`, `TauCeti.isZero_criticalGroup_zero_fun`,
  `TauCeti.isLocalMin_and_isZero_criticalGroup_zero_fun`, `TauCeti.criticalGroupOneZeroFunIso`,
  `TauCeti.criticalGroupOneZeroFunLinearEquiv`, `TauCeti.not_isZero_criticalGroup_one_zero_fun`,
  `TauCeti.zero_fun_sharpness_criticalGroups`: positive and hypothesis-sharpness witnesses.

## References

* Kaizhe Chen, Heng Zhang, *Existence results for Tzitzéica equation via topological degree
  method on graphs*, arXiv:2505.19704 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Filter Topology Set

universe w v u

namespace TauCeti

/-! ### Sublevel sets and critical topological pairs -/

section Sublevel

variable {E : Type w}

/-- The sublevel set `{u : E | J u ≤ a}` of a functional `J : E → ℝ` at level `a`. -/
def sublevelSet (J : E → ℝ) (a : ℝ) : Set E :=
  {u | J u ≤ a}

/-- Definitional expansion of `TauCeti.sublevelSet`. -/
theorem sublevelSet_def (J : E → ℝ) (a : ℝ) : sublevelSet J a = {u | J u ≤ a} :=
  rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {J : E → ℝ} {a : ℝ} {u : E} :
    u ∈ sublevelSet J a ↔ J u ≤ a :=
  Iff.rfl

/-- Every point `u₀` belongs to the sublevel set `sublevelSet J (J u₀)` at its own level. -/
theorem self_mem_sublevelSet (J : E → ℝ) (u₀ : E) : u₀ ∈ sublevelSet J (J u₀) :=
  le_refl (J u₀)

/-- Sublevel sets of `J` are monotone with respect to the level threshold. -/
theorem sublevelSet_mono (J : E → ℝ) : Monotone (sublevelSet J) :=
  fun _ _ hab _ hu ↦ hu.trans hab

/-- For a continuous functional `J : E → ℝ`, every sublevel set `sublevelSet J a` is closed. -/
theorem isClosed_sublevelSet [TopologicalSpace E] {J : E → ℝ} (hJ : Continuous J) (a : ℝ) :
    IsClosed (sublevelSet J a) :=
  isClosed_Iic.preimage hJ

end Sublevel

section PairsAndGroups

variable {E : Type w} [TopologicalSpace E]

/-- The global critical topological pair `(J^a, J^a \ {u₀})` at level `a = J u₀`. -/
def criticalPair (J : E → ℝ) (u₀ : E) : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of ↥(sublevelSet J (J u₀))) ({⟨u₀, self_mem_sublevelSet J u₀⟩}ᶜ)

/-- Definitional expansion of `TauCeti.criticalPair`. -/
theorem criticalPair_def (J : E → ℝ) (u₀ : E) :
    criticalPair J u₀ =
      TopPair.ofSubset (X := TopCat.of ↥(sublevelSet J (J u₀)))
        ({⟨u₀, self_mem_sublevelSet J u₀⟩}ᶜ) :=
  rfl

/-- The local critical topological pair `(J^a ∩ U, (J^a \ {u₀}) ∩ U)` at level `a = J u₀` inside a
subset `U ⊆ E`, following Chang (*Infinite Dimensional Morse Theory and Multiple Solution Problems*,
Ch. 1, Def. 4.1). -/
def criticalLocalPair (J : E → ℝ) (u₀ : E) (U : Set E) : TopPair.{w} :=
  TopPair.interPair (X := TopCat.of ↥(sublevelSet J (J u₀))) {x | (x : E) ∈ U}
    ({⟨u₀, self_mem_sublevelSet J u₀⟩}ᶜ)

/-- Definitional expansion of `TauCeti.criticalLocalPair`. -/
theorem criticalLocalPair_def (J : E → ℝ) (u₀ : E) (U : Set E) :
    criticalLocalPair J u₀ U =
      TopPair.interPair (X := TopCat.of ↥(sublevelSet J (J u₀)))
        {x | (x : E) ∈ U} ({⟨u₀, self_mem_sublevelSet J u₀⟩}ᶜ) :=
  rfl

/-- The canonical excision inclusion `(J^a ∩ U, (J^a \ {u₀}) ∩ U) ⟶ (J^a, J^a \ {u₀})` from a
local critical pair into the global critical pair. -/
def criticalPairExcisionMap (J : E → ℝ) (u₀ : E) (U : Set E) :
    criticalLocalPair J u₀ U ⟶ criticalPair J u₀ :=
  TopPair.excisionMap (X := TopCat.of ↥(sublevelSet J (J u₀))) {x | (x : E) ∈ U}
    ({(⟨u₀, self_mem_sublevelSet J u₀⟩ : ↥(sublevelSet J (J u₀)))}ᶜ)

/-- Definitional expansion of `TauCeti.criticalPairExcisionMap`. -/
theorem criticalPairExcisionMap_def (J : E → ℝ) (u₀ : E) (U : Set E) :
    criticalPairExcisionMap J u₀ U =
      TopPair.excisionMap (X := TopCat.of ↥(sublevelSet J (J u₀))) {x | (x : E) ∈ U}
        ({(⟨u₀, self_mem_sublevelSet J u₀⟩ : ↥(sublevelSet J (J u₀)))}ᶜ) :=
  rfl

@[simp]
theorem criticalPairExcisionMap_fst_apply (J : E → ℝ) (u₀ : E) (U : Set E)
    (x : (criticalLocalPair J u₀ U).fst) :
    TopPair.Hom.fst (criticalPairExcisionMap J u₀ U) x = x.val :=
  TopPair.excisionMap_fst_apply _ _ x

@[simp]
theorem criticalPairExcisionMap_snd_apply (J : E → ℝ) (u₀ : E) (U : Set E)
    (x : (criticalLocalPair J u₀ U).snd) :
    (TopPair.Hom.snd (criticalPairExcisionMap J u₀ U) x).val = x.val.val :=
  TopPair.excisionMap_snd_apply _ _ x

/-- The monotone inclusion `(J^a ∩ U, (J^a \ {u₀}) ∩ U) ⟶ (J^a ∩ V, (J^a \ {u₀}) ∩ V)` of local
critical pairs induced by an inclusion `U ⊆ V` of subsets of `E`. -/
def criticalLocalPairMapOfSubset (J : E → ℝ) (u₀ : E) {U V : Set E} (hUV : U ⊆ V) :
    criticalLocalPair J u₀ U ⟶ criticalLocalPair J u₀ V :=
  TopPair.interPairMap
    (X := TopCat.of ↥(sublevelSet J (J u₀))) (Y := TopCat.of ↥(sublevelSet J (J u₀)))
    (𝟙 (TopCat.of ↥(sublevelSet J (J u₀))))
    (A := {x | (x : E) ∈ U}) (A' := {x | (x : E) ∈ V})
    (B := {(⟨u₀, self_mem_sublevelSet J u₀⟩ : ↥(sublevelSet J (J u₀)))}ᶜ)
    (B' := {(⟨u₀, self_mem_sublevelSet J u₀⟩ : ↥(sublevelSet J (J u₀)))}ᶜ)
    (fun _ hx ↦ Set.mem_of_subset_of_mem (s₁ := U) (s₂ := V) hUV hx) (Set.mapsTo_id _)

/-- Definitional expansion of `TauCeti.criticalLocalPairMapOfSubset`. -/
theorem criticalLocalPairMapOfSubset_def (J : E → ℝ) (u₀ : E) {U V : Set E} (hUV : U ⊆ V) :
    criticalLocalPairMapOfSubset J u₀ hUV =
      TopPair.interPairMap
        (X := TopCat.of ↥(sublevelSet J (J u₀))) (Y := TopCat.of ↥(sublevelSet J (J u₀)))
        (𝟙 (TopCat.of ↥(sublevelSet J (J u₀))))
        (A := {x | (x : E) ∈ U}) (A' := {x | (x : E) ∈ V})
        (B := {(⟨u₀, self_mem_sublevelSet J u₀⟩ : ↥(sublevelSet J (J u₀)))}ᶜ)
        (B' := {(⟨u₀, self_mem_sublevelSet J u₀⟩ : ↥(sublevelSet J (J u₀)))}ᶜ)
        (fun _ hx ↦ Set.mem_of_subset_of_mem (s₁ := U) (s₂ := V) hUV hx) (Set.mapsTo_id _) :=
  rfl

/-- Action of `TauCeti.criticalLocalPairMapOfSubset` on the ambient space of a local critical
pair. -/
@[simp]
theorem criticalLocalPairMapOfSubset_fst_apply (J : E → ℝ) (u₀ : E) {U V : Set E} (hUV : U ⊆ V)
    (x : (criticalLocalPair J u₀ U).fst) :
    (TopPair.Hom.fst (criticalLocalPairMapOfSubset J u₀ hUV) x).val = x.val := by
  rw [criticalLocalPairMapOfSubset_def]
  exact TopPair.interPairMap_fst_apply _ _ _ x

/-- Action of `TauCeti.criticalLocalPairMapOfSubset` on the punctured subspace of a local critical
pair. -/
@[simp]
theorem criticalLocalPairMapOfSubset_snd_apply (J : E → ℝ) (u₀ : E) {U V : Set E} (hUV : U ⊆ V)
    (x : (criticalLocalPair J u₀ U).snd) :
    (TopPair.Hom.snd (criticalLocalPairMapOfSubset J u₀ hUV) x).val.val = x.val.val := by
  rw [criticalLocalPairMapOfSubset_def]
  exact TopPair.interPairMap_snd_apply _ _ _ x

/-- `TauCeti.criticalLocalPairMapOfSubset` sends the identity subset inclusion `U ⊆ U` to the
identity morphism of `TauCeti.criticalLocalPair J u₀ U`. -/
@[simp]
theorem criticalLocalPairMapOfSubset_rfl (J : E → ℝ) (u₀ : E) (U : Set E) :
    criticalLocalPairMapOfSubset J u₀ (Subset.refl U) = 𝟙 (criticalLocalPair J u₀ U) := by
  apply TopPair.hom_ext_of_fst
  ext x
  exact Subtype.ext (criticalLocalPairMapOfSubset_fst_apply J u₀ (Subset.refl U) x)

/-- Functoriality of `TauCeti.criticalLocalPairMapOfSubset` under composition of subset
inclusions. -/
@[reassoc]
theorem criticalLocalPairMapOfSubset_comp (J : E → ℝ) (u₀ : E) {U V W : Set E}
    (hUV : U ⊆ V) (hVW : V ⊆ W) :
    criticalLocalPairMapOfSubset J u₀ hUV ≫ criticalLocalPairMapOfSubset J u₀ hVW =
      criticalLocalPairMapOfSubset J u₀ (hUV.trans hVW) := by
  apply TopPair.hom_ext_of_fst
  ext x
  exact Subtype.ext (by simp)

/-- Including a smaller local critical pair into a larger one and then excising into the global
critical pair agrees with excising directly from the smaller local critical pair. -/
@[reassoc, simp]
theorem criticalLocalPairMapOfSubset_comp_excision (J : E → ℝ) (u₀ : E) {U V : Set E}
    (hUV : U ⊆ V) :
    criticalLocalPairMapOfSubset J u₀ hUV ≫ criticalPairExcisionMap J u₀ V =
      criticalPairExcisionMap J u₀ U := by
  apply TopPair.hom_ext_of_fst
  ext x
  exact (criticalPairExcisionMap_fst_apply J u₀ V _).trans
    ((criticalLocalPairMapOfSubset_fst_apply J u₀ hUV x).trans
      (criticalPairExcisionMap_fst_apply J u₀ U x).symm)

section Homology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Preadditive A]
  [CategoryWithHomology A]

/-- The `q`-th singular-homology critical group `C_q(J, u₀; R) = H_q(J^a, J^a \ {u₀}; R)` with
`a = J u₀` and coefficients in `R`. -/
def criticalGroup (J : E → ℝ) (u₀ : E) (R : A) (q : ℕ) : A :=
  (criticalPair J u₀).singularHomology R q

/-- Definitional expansion of `TauCeti.criticalGroup`. -/
theorem criticalGroup_def (J : E → ℝ) (u₀ : E) (R : A) (q : ℕ) :
    criticalGroup J u₀ R q = (criticalPair J u₀).singularHomology R q :=
  rfl

/-- The local `q`-th singular-homology critical group
`H_q(J^a ∩ U, (J^a \ {u₀}) ∩ U; R)` at `a = J u₀` on a subset `U ⊆ E` with coefficients in `R`. -/
def criticalLocalGroup (J : E → ℝ) (u₀ : E) (U : Set E) (R : A) (q : ℕ) : A :=
  (criticalLocalPair J u₀ U).singularHomology R q

/-- Definitional expansion of `TauCeti.criticalLocalGroup`. -/
theorem criticalLocalGroup_def (J : E → ℝ) (u₀ : E) (U : Set E) (R : A) (q : ℕ) :
    criticalLocalGroup J u₀ U R q = (criticalLocalPair J u₀ U).singularHomology R q :=
  rfl

/-- The canonical morphism `R ⟶ C₀(J, u₀; R)` sending the coefficient object to the relative
zeroth singular homology class of the point `u₀ ∈ J^{J u₀}`. -/
def criticalGroupZeroSection (J : E → ℝ) (u₀ : E) (R : A) : R ⟶ criticalGroup J u₀ R 0 :=
  singularHomology₀Section R (X := (criticalPair J u₀).fst) ⟨u₀, self_mem_sublevelSet J u₀⟩ ≫
    (criticalPair J u₀).singularHomologyπ R 0

/-- Definitional expansion of `TauCeti.criticalGroupZeroSection`. -/
theorem criticalGroupZeroSection_def (J : E → ℝ) (u₀ : E) (R : A) :
    criticalGroupZeroSection J u₀ R =
      singularHomology₀Section R (X := (criticalPair J u₀).fst) ⟨u₀, self_mem_sublevelSet J u₀⟩ ≫
        (criticalPair J u₀).singularHomologyπ R 0 :=
  rfl

/-- The canonical morphism `R ⟶ H₀(J^a ∩ U, (J^a \ {u₀}) ∩ U; R)` sending the coefficient object
to the relative zeroth singular homology class of `u₀ ∈ J^{J u₀} ∩ U` when `u₀ ∈ U`. -/
def criticalLocalGroupZeroSection (J : E → ℝ) {u₀ : E} {U : Set E} (hu₀ : u₀ ∈ U) (R : A) :
    R ⟶ criticalLocalGroup J u₀ U R 0 :=
  singularHomology₀Section R (X := (criticalLocalPair J u₀ U).fst)
      ⟨⟨u₀, self_mem_sublevelSet J u₀⟩, hu₀⟩ ≫
    (criticalLocalPair J u₀ U).singularHomologyπ R 0

/-- Definitional expansion of `TauCeti.criticalLocalGroupZeroSection`. -/
theorem criticalLocalGroupZeroSection_def (J : E → ℝ) {u₀ : E} {U : Set E} (hu₀ : u₀ ∈ U) (R : A) :
    criticalLocalGroupZeroSection J hu₀ R =
      singularHomology₀Section R (X := (criticalLocalPair J u₀ U).fst)
          ⟨⟨u₀, self_mem_sublevelSet J u₀⟩, hu₀⟩ ≫
        (criticalLocalPair J u₀ U).singularHomologyπ R 0 :=
  rfl

/-- The local degree-zero point section maps to the global degree-zero point section under the
excision inclusion. -/
@[reassoc, simp]
theorem criticalLocalGroupZeroSection_comp_excision (J : E → ℝ) {u₀ : E} {U : Set E}
    (hu₀ : u₀ ∈ U) (R : A) :
    criticalLocalGroupZeroSection J hu₀ R ≫
        TopPair.singularHomologyMap (criticalPairExcisionMap J u₀ U) R 0 =
      criticalGroupZeroSection J u₀ R := by
  let x₀ : (criticalLocalPair J u₀ U).fst := ⟨⟨u₀, self_mem_sublevelSet J u₀⟩, hu₀⟩
  have h1 := (Category.assoc (singularHomology₀Section R x₀)
    ((criticalLocalPair J u₀ U).singularHomologyπ R 0)
    (TopPair.singularHomologyMap (criticalPairExcisionMap J u₀ U) R 0)).trans
    (singularHomology₀Section R x₀ ≫=
      (TopPair.singularHomologyπ_naturality (criticalPairExcisionMap J u₀ U) R 0).symm)
  have h2 := (Category.assoc _ _ _).symm.trans
    ((singularHomology₀Section_naturality R
      (TopPair.Hom.fst (criticalPairExcisionMap J u₀ U)) x₀).trans
      (congrArg (singularHomology₀Section R)
        (criticalPairExcisionMap_fst_apply J u₀ U x₀)) =≫
      (criticalPair J u₀).singularHomologyπ R 0)
  exact h1.trans h2

end Homology

end PairsAndGroups

/-! ### Excision independence of the neighborhood `U` -/

section Excision

variable {E : Type w} [TopologicalSpace E] [T1Space E]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

/-- **Excision invariance of critical groups.** In any `T₁` topological space `E`, for every
neighborhood `U ∈ 𝓝 u₀`, the inclusion `(J^a ∩ U, (J^a \ {u₀}) ∩ U) ⟶ (J^a, J^a \ {u₀})` with
`a = J u₀` induces an isomorphism on relative singular homology in every degree `q`. -/
theorem isIso_criticalLocalGroup_excision (J : E → ℝ) {u₀ : E} {U : Set E} (hU : U ∈ 𝓝 u₀)
    (R : A) (q : ℕ) :
    IsIso (TopPair.singularHomologyMap (criticalPairExcisionMap J u₀ U) R q) := by
  let x₀ : ↥(sublevelSet J (J u₀)) := ⟨u₀, self_mem_sublevelSet J u₀⟩
  rw [criticalPairExcisionMap_def]
  refine TopPair.isIso_singularHomologyMap_excisionMap R
    (X := TopCat.of ↥(sublevelSet J (J u₀))) {x | (x : E) ∈ U} ({x₀}ᶜ) ?_ q
  apply eq_univ_of_forall
  intro x
  by_cases hx : x = x₀
  · subst hx
    left
    exact mem_interior_iff_mem_nhds.mpr (continuous_subtypeVal.continuousAt.preimage_mem_nhds hU)
  · right
    have hopen : IsOpen (({x₀} : Set ↥(sublevelSet J (J u₀)))ᶜ) :=
      isClosed_singleton.isOpen_compl
    rw [hopen.interior_eq]
    exact hx

/-- The excision isomorphism `H_q(J^a ∩ U, (J^a \ {u₀}) ∩ U; R) ≅ C_q(J, u₀; R)` for any
neighborhood `U ∈ 𝓝 u₀` in a `T₁` space `E`. -/
def criticalLocalGroupIso (J : E → ℝ) {u₀ : E} {U : Set E} (hU : U ∈ 𝓝 u₀) (R : A) (q : ℕ) :
    criticalLocalGroup J u₀ U R q ≅ criticalGroup J u₀ R q :=
  @asIso _ _ _ _ _ (isIso_criticalLocalGroup_excision J hU R q)

@[simp]
theorem criticalLocalGroupIso_hom (J : E → ℝ) {u₀ : E} {U : Set E} (hU : U ∈ 𝓝 u₀)
    (R : A) (q : ℕ) :
    (criticalLocalGroupIso J hU R q).hom =
      TopPair.singularHomologyMap (criticalPairExcisionMap J u₀ U) R q :=
  rfl

/-- Excision comparison isomorphism between local critical groups computed on any two neighborhoods
`U₁, U₂ ∈ 𝓝 u₀` in a `T₁` space `E`. -/
def criticalLocalGroupCongrIso (J : E → ℝ) {u₀ : E} {U₁ U₂ : Set E}
    (hU₁ : U₁ ∈ 𝓝 u₀) (hU₂ : U₂ ∈ 𝓝 u₀) (R : A) (q : ℕ) :
    criticalLocalGroup J u₀ U₁ R q ≅ criticalLocalGroup J u₀ U₂ R q :=
  criticalLocalGroupIso J hU₁ R q ≪≫ (criticalLocalGroupIso J hU₂ R q).symm

@[simp]
theorem criticalLocalGroupCongrIso_refl (J : E → ℝ) {u₀ : E} {U : Set E} (hU : U ∈ 𝓝 u₀)
    (R : A) (q : ℕ) :
    criticalLocalGroupCongrIso J hU hU R q = Iso.refl _ :=
  Iso.self_symm_id _

@[simp]
theorem criticalLocalGroupCongrIso_symm (J : E → ℝ) {u₀ : E} {U₁ U₂ : Set E}
    (hU₁ : U₁ ∈ 𝓝 u₀) (hU₂ : U₂ ∈ 𝓝 u₀) (R : A) (q : ℕ) :
    (criticalLocalGroupCongrIso J hU₁ hU₂ R q).symm =
      criticalLocalGroupCongrIso J hU₂ hU₁ R q := by
  ext
  simp [criticalLocalGroupCongrIso]

/-- Transitivity of `TauCeti.criticalLocalGroupCongrIso` across three neighborhoods of `u₀`. -/
theorem criticalLocalGroupCongrIso_trans (J : E → ℝ) {u₀ : E} {U₁ U₂ U₃ : Set E}
    (hU₁ : U₁ ∈ 𝓝 u₀) (hU₂ : U₂ ∈ 𝓝 u₀) (hU₃ : U₃ ∈ 𝓝 u₀) (R : A) (q : ℕ) :
    criticalLocalGroupCongrIso J hU₁ hU₂ R q ≪≫ criticalLocalGroupCongrIso J hU₂ hU₃ R q =
      criticalLocalGroupCongrIso J hU₁ hU₃ R q := by
  ext
  simp [criticalLocalGroupCongrIso]

/-- Composing `TauCeti.criticalLocalGroupCongrIso` with the target excision isomorphism recovers
the source excision isomorphism. -/
@[reassoc]
theorem criticalLocalGroupCongrIso_hom_comp_iso (J : E → ℝ) {u₀ : E} {U₁ U₂ : Set E}
    (hU₁ : U₁ ∈ 𝓝 u₀) (hU₂ : U₂ ∈ 𝓝 u₀) (R : A) (q : ℕ) :
    (criticalLocalGroupCongrIso J hU₁ hU₂ R q).hom ≫ (criticalLocalGroupIso J hU₂ R q).hom =
      (criticalLocalGroupIso J hU₁ R q).hom := by
  rw [criticalLocalGroupCongrIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- When `U₁ ⊆ U₂`, the forward morphism of `TauCeti.criticalLocalGroupCongrIso` is the map on
relative singular homology induced by `TauCeti.criticalLocalPairMapOfSubset`. -/
theorem criticalLocalGroupCongrIso_hom_eq_of_subset (J : E → ℝ) {u₀ : E} {U₁ U₂ : Set E}
    (hU₁ : U₁ ∈ 𝓝 u₀) (hU₂ : U₂ ∈ 𝓝 u₀) (hUV : U₁ ⊆ U₂) (R : A) (q : ℕ) :
    (criticalLocalGroupCongrIso J hU₁ hU₂ R q).hom =
      TopPair.singularHomologyMap (criticalLocalPairMapOfSubset J u₀ hUV) R q := by
  refine (cancel_mono (criticalLocalGroupIso J hU₂ R q).hom).mp ?_
  exact (criticalLocalGroupCongrIso_hom_comp_iso J hU₁ hU₂ R q).trans <|
    (congrArg (TopPair.singularHomologyMap · R q)
      (criticalLocalPairMapOfSubset_comp_excision J u₀ hUV)).symm.trans <|
    TopPair.singularHomologyMap_comp (criticalLocalPairMapOfSubset J u₀ hUV) R
      (criticalPairExcisionMap J u₀ U₂) q

/-- The comparison isomorphism `TauCeti.criticalLocalGroupCongrIso` between local critical groups on
two neighborhoods `U₁, U₂ ∈ 𝓝 u₀` commutes with the homology maps induced by restriction from
`U₁ ∩ U₂`. -/
@[reassoc]
theorem criticalLocalPairMap_comp_criticalLocalGroupCongrIso_hom (J : E → ℝ) {u₀ : E}
    {U₁ U₂ : Set E} (hU₁ : U₁ ∈ 𝓝 u₀) (hU₂ : U₂ ∈ 𝓝 u₀) (R : A) (q : ℕ) :
    TopPair.singularHomologyMap (criticalLocalPairMapOfSubset J u₀ Set.inter_subset_left) R q ≫
        (criticalLocalGroupCongrIso J hU₁ hU₂ R q).hom =
      TopPair.singularHomologyMap (criticalLocalPairMapOfSubset J u₀ Set.inter_subset_right)
        R q := by
  refine (cancel_mono (criticalLocalGroupIso J hU₂ R q).hom).mp ?_
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (criticalLocalGroupCongrIso_hom_comp_iso J hU₁ hU₂ R q)).trans <|
    (TopPair.singularHomologyMap_comp
      (criticalLocalPairMapOfSubset J u₀ Set.inter_subset_left) R
      (criticalPairExcisionMap J u₀ U₁) q).symm.trans <|
    (congrArg (TopPair.singularHomologyMap · R q)
      (criticalLocalPairMapOfSubset_comp_excision J u₀ Set.inter_subset_left)).trans <|
    (congrArg (TopPair.singularHomologyMap · R q)
      (criticalLocalPairMapOfSubset_comp_excision J u₀ Set.inter_subset_right)).symm.trans <|
    TopPair.singularHomologyMap_comp
      (criticalLocalPairMapOfSubset J u₀ Set.inter_subset_right) R
      (criticalPairExcisionMap J u₀ U₂) q

end Excision

/-! ### Strictness of isolated local minima and exact critical groups -/

section Strictness

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Strictness of an isolated local minimum.** If `J : E → ℝ` on a real normed space has a local
minimum at `u₀` and `fderiv ℝ J u ≠ 0` on a punctured neighborhood of `u₀`, then there exists an
open neighborhood `V` of `u₀` on which `u₀` is a strict minimum (`∀ u ∈ V, u ≠ u₀ → J u₀ < J u`).

Indeed, if `J u = J u₀` at any `u ≠ u₀` inside an open neighborhood where `J u₀ ≤ J` holds, then
`J` also attains a local minimum at `u`, contradicting `fderiv ℝ J u ≠ 0` by Fermat's theorem. -/
theorem exists_isOpen_strict_min_of_isLocalMin_of_isolated {J : E → ℝ} {u₀ : E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) :
    ∃ V : Set E, IsOpen V ∧ u₀ ∈ V ∧ ∀ u ∈ V, u ≠ u₀ → J u₀ < J u := by
  obtain ⟨V₁, hV₁_le, hV₁_open, hu₀₁⟩ := mem_nhds_iff.mp hmin
  obtain ⟨V₂, hV₂_ne, hV₂_open, hu₀₂⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  refine ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hu₀₁, hu₀₂⟩, fun u hu hne ↦ ?_⟩
  refine (hV₁_le hu.1).lt_of_ne fun heq ↦ hV₂_ne hu.2 hne ?_
  have hmin_u : IsLocalMin J u :=
    Filter.eventually_of_mem (hV₁_open.mem_nhds hu.1) fun w hw ↦ heq ▸ hV₁_le hw
  exact hmin_u.fderiv_eq_zero

/-- An isolated local minimum `u₀` of `J : E → ℝ` on a real normed space (in the sense that
`fderiv ℝ J u ≠ 0` eventually on `𝓝[≠] u₀`) is a strict local minimum: `J u₀ < J u` eventually on
`𝓝[≠] u₀`. -/
theorem eventually_lt_of_isLocalMin_of_isolated {J : E → ℝ} {u₀ : E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) :
    ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u := by
  obtain ⟨V, hV_open, hu₀V, hV_lt⟩ := exists_isOpen_strict_min_of_isLocalMin_of_isolated hmin hiso
  exact eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem (hV_open.mem_nhds hu₀V) hV_lt)

end Strictness

section LocalMinCriticalGroups

section TopologicalStrictMin

variable {E : Type w} [TopologicalSpace E]

private lemma eq_basepoint_of_strict_on {J : E → ℝ} {u₀ : E} {V : Set E} (hu₀ : u₀ ∈ V)
    (hV : ∀ u ∈ V, u ≠ u₀ → J u₀ < J u) (x : (criticalLocalPair J u₀ V).fst) :
    x = ⟨⟨u₀, self_mem_sublevelSet J u₀⟩, hu₀⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  by_contra hne
  exact (hV x.val.val x.property hne).not_ge x.val.property

private lemma isEmpty_criticalLocalPair_snd_of_strict_on {J : E → ℝ} {u₀ : E} {V : Set E}
    (hu₀ : u₀ ∈ V) (hV : ∀ u ∈ V, u ≠ u₀ → J u₀ < J u) :
    IsEmpty (criticalLocalPair J u₀ V).snd :=
  ⟨fun y ↦ y.property (congrArg Subtype.val (eq_basepoint_of_strict_on hu₀ hV y.val))⟩

variable [T1Space E] {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

/-- At a strict local minimum `u₀` of `J` in a `T₁` space `E`, the canonical point-class morphism
`R ⟶ C₀(J, u₀; R)` is an isomorphism. -/
theorem isIso_criticalGroupZeroSection_of_eventually_lt (J : E → ℝ) {u₀ : E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (R : A) :
    IsIso (criticalGroupZeroSection J u₀ R) := by
  obtain ⟨V, hV_lt, hV_open, hu₀V⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hstrict)
  have hV_nhds : V ∈ 𝓝 u₀ := hV_open.mem_nhds hu₀V
  let P := criticalLocalPair J u₀ V
  let pt : P.fst := ⟨⟨u₀, self_mem_sublevelSet J u₀⟩, hu₀V⟩
  have hsub : Subsingleton P.fst :=
    ⟨fun x y ↦ (eq_basepoint_of_strict_on hu₀V hV_lt x).trans
      (eq_basepoint_of_strict_on hu₀V hV_lt y).symm⟩
  have hpc : PathConnectedSpace P.fst := ⟨⟨pt⟩, fun x y ↦ Subsingleton.elim x y ▸ Joined.refl x⟩
  have hemp : IsEmpty P.snd := isEmpty_criticalLocalPair_snd_of_strict_on hu₀V hV_lt
  have hsec : IsIso (singularHomology₀Section R (X := P.fst) pt) :=
    ⟨P.fst.singularHomology₀ε R, singularHomology₀Section_singularHomology₀ε R pt,
      singularHomology₀ε_singularHomology₀Section R pt⟩
  have hπ : IsIso (P.singularHomologyπ R 0) := inferInstance
  have hexc : IsIso (TopPair.singularHomologyMap (criticalPairExcisionMap J u₀ V) R 0) :=
    isIso_criticalLocalGroup_excision J hV_nhds R 0
  rw [← criticalLocalGroupZeroSection_comp_excision J hu₀V R, criticalLocalGroupZeroSection_def]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' hsec hπ) hexc

/-- At a strict local minimum `u₀` of `J` in a `T₁` space `E`, for any neighborhood `W ∈ 𝓝 u₀`,
the local point-class morphism `R ⟶ H₀(J^a ∩ W, (J^a \ {u₀}) ∩ W; R)` is an isomorphism. -/
theorem isIso_criticalLocalGroupZeroSection_of_eventually_lt (J : E → ℝ) {u₀ : E} {W : Set E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (hW : W ∈ 𝓝 u₀) (R : A) :
    IsIso (criticalLocalGroupZeroSection J (mem_of_mem_nhds hW) R) := by
  have hexc : IsIso (TopPair.singularHomologyMap (criticalPairExcisionMap J u₀ W) R 0) :=
    isIso_criticalLocalGroup_excision J hW R 0
  have htot : IsIso (criticalLocalGroupZeroSection J (mem_of_mem_nhds hW) R ≫
      TopPair.singularHomologyMap (criticalPairExcisionMap J u₀ W) R 0) := by
    rw [criticalLocalGroupZeroSection_comp_excision]
    exact isIso_criticalGroupZeroSection_of_eventually_lt J hstrict R
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hexc htot

/-- **Zeroth critical group at a strict local minimum.** If `J u₀ < J u` eventually on `𝓝[≠] u₀`
in a `T₁` space `E`, then `C₀(J, u₀; R) ≅ R`, canonically inverse to the point-class morphism
`TauCeti.criticalGroupZeroSection`. -/
def criticalGroupZeroIsoOfEventuallyLt (J : E → ℝ) {u₀ : E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (R : A) :
    criticalGroup J u₀ R 0 ≅ R :=
  (@asIso _ _ _ _ _ (isIso_criticalGroupZeroSection_of_eventually_lt J hstrict R)).symm

@[simp]
theorem criticalGroupZeroIsoOfEventuallyLt_inv (J : E → ℝ) {u₀ : E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (R : A) :
    (criticalGroupZeroIsoOfEventuallyLt J hstrict R).inv = criticalGroupZeroSection J u₀ R :=
  rfl

@[reassoc (attr := simp)]
theorem criticalGroupZeroSection_comp_criticalGroupZeroIsoOfEventuallyLt_hom (J : E → ℝ) {u₀ : E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (R : A) :
    criticalGroupZeroSection J u₀ R ≫ (criticalGroupZeroIsoOfEventuallyLt J hstrict R).hom = 𝟙 R :=
  (criticalGroupZeroIsoOfEventuallyLt J hstrict R).inv_hom_id

/-- **Local zeroth critical group at a strict local minimum.** For any neighborhood `W ∈ 𝓝 u₀` of
a strict local minimum `u₀` in a `T₁` space `E`, `H₀(J^a ∩ W, (J^a \ {u₀}) ∩ W; R) ≅ R`. -/
def criticalLocalGroupZeroIsoOfEventuallyLt (J : E → ℝ) {u₀ : E} {W : Set E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (hW : W ∈ 𝓝 u₀) (R : A) :
    criticalLocalGroup J u₀ W R 0 ≅ R :=
  criticalLocalGroupIso J hW R 0 ≪≫ criticalGroupZeroIsoOfEventuallyLt J hstrict R

@[simp]
theorem criticalLocalGroupZeroIsoOfEventuallyLt_inv (J : E → ℝ) {u₀ : E} {W : Set E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (hW : W ∈ 𝓝 u₀) (R : A) :
    (criticalLocalGroupZeroIsoOfEventuallyLt J hstrict hW R).inv =
      criticalLocalGroupZeroSection J (mem_of_mem_nhds hW) R := by
  rw [← cancel_mono (criticalLocalGroupIso J hW R 0).hom, criticalLocalGroupZeroIsoOfEventuallyLt,
    Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    criticalGroupZeroIsoOfEventuallyLt_inv, criticalLocalGroupIso_hom]
  exact (criticalLocalGroupZeroSection_comp_excision J (mem_of_mem_nhds hW) R).symm

/-- Composing the local-to-global excision isomorphism with the global degree-zero trivialization at
a strict local minimum yields the local degree-zero trivialization. -/
@[reassoc]
theorem criticalLocalGroupIso_hom_comp_criticalGroupZeroIsoOfEventuallyLt_hom (J : E → ℝ) {u₀ : E}
    {W : Set E} (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (hW : W ∈ 𝓝 u₀) (R : A) :
    (criticalLocalGroupIso J hW R 0).hom ≫ (criticalGroupZeroIsoOfEventuallyLt J hstrict R).hom =
      (criticalLocalGroupZeroIsoOfEventuallyLt J hstrict hW R).hom :=
  rfl

/-- **Positive-degree critical groups vanish at a strict local minimum.** If `J u₀ < J u`
eventually on `𝓝[≠] u₀` in a `T₁` space `E`, then `C_{q+1}(J, u₀; R)` is a zero object for every
`q : ℕ`. -/
theorem isZero_criticalGroup_succ_of_eventually_lt (J : E → ℝ) {u₀ : E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (R : A) (q : ℕ) :
    IsZero (criticalGroup J u₀ R (q + 1)) := by
  obtain ⟨V, hV_lt, hV_open, hu₀V⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hstrict)
  have hV_nhds : V ∈ 𝓝 u₀ := hV_open.mem_nhds hu₀V
  let P := criticalLocalPair J u₀ V
  have hsub : Subsingleton P.fst :=
    ⟨fun x y ↦ (eq_basepoint_of_strict_on hu₀V hV_lt x).trans
      (eq_basepoint_of_strict_on hu₀V hV_lt y).symm⟩
  have hemp : IsEmpty P.snd := isEmpty_criticalLocalPair_snd_of_strict_on hu₀V hV_lt
  have hπ : IsIso (P.singularHomologyπ R (q + 1)) := inferInstance
  have hzero_amb :
      IsZero (((AlgebraicTopology.singularHomologyFunctor A (q + 1)).obj R).obj P.fst) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace A (q + 1) R P.fst
      q.succ_ne_zero
  have hzero_loc : IsZero (criticalLocalGroup J u₀ V R (q + 1)) :=
    hzero_amb.of_iso (asIso (P.singularHomologyπ R (q + 1))).symm
  exact hzero_loc.of_iso (criticalLocalGroupIso J hV_nhds R (q + 1)).symm

/-- **Positive-degree local critical groups vanish at a strict local minimum.** For any
neighborhood `W ∈ 𝓝 u₀` of a strict local minimum `u₀` in a `T₁` space `E`,
`H_{q+1}(J^a ∩ W, (J^a \ {u₀}) ∩ W; R)` is a zero object for every `q : ℕ`. -/
theorem isZero_criticalLocalGroup_succ_of_eventually_lt (J : E → ℝ) {u₀ : E} {W : Set E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (hW : W ∈ 𝓝 u₀) (R : A) (q : ℕ) :
    IsZero (criticalLocalGroup J u₀ W R (q + 1)) :=
  (isZero_criticalGroup_succ_of_eventually_lt J hstrict R q).of_iso
    (criticalLocalGroupIso J hW R (q + 1))

end TopologicalStrictMin

section NormedIsolatedLocalMin

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]

/-- **Zeroth critical group at an isolated local minimum on a normed space.** If `IsLocalMin J u₀`
and `fderiv ℝ J u ≠ 0` eventually on `𝓝[≠] u₀`, then `C₀(J, u₀; R) ≅ R`. -/
def criticalGroupZeroIsoOfIsLocalMin (J : E → ℝ) {u₀ : E} (hmin : IsLocalMin J u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (R : A) :
    criticalGroup J u₀ R 0 ≅ R :=
  criticalGroupZeroIsoOfEventuallyLt J (eventually_lt_of_isLocalMin_of_isolated hmin hiso) R

@[simp]
theorem criticalGroupZeroIsoOfIsLocalMin_inv (J : E → ℝ) {u₀ : E} (hmin : IsLocalMin J u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (R : A) :
    (criticalGroupZeroIsoOfIsLocalMin J hmin hiso R).inv = criticalGroupZeroSection J u₀ R :=
  rfl

/-- **Local zeroth critical group at an isolated local minimum on a normed space.** If
`IsLocalMin J u₀`, `fderiv ℝ J u ≠ 0` eventually on `𝓝[≠] u₀`, and `W ∈ 𝓝 u₀`, then
`H₀(J^a ∩ W, (J^a \ {u₀}) ∩ W; R) ≅ R`. -/
def criticalLocalGroupZeroIsoOfIsLocalMin (J : E → ℝ) {u₀ : E} {W : Set E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (hW : W ∈ 𝓝 u₀) (R : A) :
    criticalLocalGroup J u₀ W R 0 ≅ R :=
  criticalLocalGroupZeroIsoOfEventuallyLt J (eventually_lt_of_isLocalMin_of_isolated hmin hiso) hW R

@[simp]
theorem criticalLocalGroupZeroIsoOfIsLocalMin_inv (J : E → ℝ) {u₀ : E} {W : Set E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (hW : W ∈ 𝓝 u₀) (R : A) :
    (criticalLocalGroupZeroIsoOfIsLocalMin J hmin hiso hW R).inv =
      criticalLocalGroupZeroSection J (mem_of_mem_nhds hW) R :=
  criticalLocalGroupZeroIsoOfEventuallyLt_inv J
    (eventually_lt_of_isLocalMin_of_isolated hmin hiso) hW R

/-- **Positive-degree critical groups vanish at an isolated local minimum on a normed space.** If
`IsLocalMin J u₀` and `fderiv ℝ J u ≠ 0` eventually on `𝓝[≠] u₀`, then `C_{q+1}(J, u₀; R)` is a
zero object for every `q : ℕ`. -/
theorem isZero_criticalGroup_succ_of_isLocalMin (J : E → ℝ) {u₀ : E} (hmin : IsLocalMin J u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (R : A) (q : ℕ) :
    IsZero (criticalGroup J u₀ R (q + 1)) :=
  isZero_criticalGroup_succ_of_eventually_lt J
    (eventually_lt_of_isLocalMin_of_isolated hmin hiso) R q

/-- **Positive-degree local critical groups vanish at an isolated local minimum on a normed
space.** If `IsLocalMin J u₀`, `fderiv ℝ J u ≠ 0` eventually on `𝓝[≠] u₀`, and `W ∈ 𝓝 u₀`, then
`H_{q+1}(J^a ∩ W, (J^a \ {u₀}) ∩ W; R)` is a zero object for every `q : ℕ`. -/
theorem isZero_criticalLocalGroup_succ_of_isLocalMin (J : E → ℝ) {u₀ : E} {W : Set E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (hW : W ∈ 𝓝 u₀)
    (R : A) (q : ℕ) :
    IsZero (criticalLocalGroup J u₀ W R (q + 1)) :=
  isZero_criticalLocalGroup_succ_of_eventually_lt J
    (eventually_lt_of_isLocalMin_of_isolated hmin hiso) hW R q

end NormedIsolatedLocalMin

/-! ### Concrete `ModuleCat ℤ` specializations -/

section ModuleCatInt

section TopologicalModuleCat

variable {E : Type w} [TopologicalSpace E] [T1Space E]

/-- Concrete `ℤ`-linear equivalence `C₀(J, u₀; G) ≃ₗ[ℤ] G` for coefficients in an abelian group `G`
at a strict local minimum `u₀` of `J` in a `T₁` space `E`. -/
def criticalGroupZeroLinearEquivOfEventuallyLt (J : E → ℝ) {u₀ : E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (G : Type w) [AddCommGroup G] :
    ↥(criticalGroup J u₀ (ModuleCat.of ℤ G) 0) ≃ₗ[ℤ] G :=
  (criticalGroupZeroIsoOfEventuallyLt J hstrict (ModuleCat.of ℤ G)).toLinearEquiv

@[simp]
theorem criticalGroupZeroLinearEquivOfEventuallyLt_symm_apply (J : E → ℝ) {u₀ : E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) {G : Type w} [AddCommGroup G] (g : G) :
    (criticalGroupZeroLinearEquivOfEventuallyLt J hstrict G).symm g =
      criticalGroupZeroSection J u₀ (ModuleCat.of ℤ G) g :=
  rfl

/-- Concrete `ℤ`-linear equivalence `H₀(J^a ∩ W, (J^a \ {u₀}) ∩ W; G) ≃ₗ[ℤ] G` for any
neighborhood `W ∈ 𝓝 u₀` of a strict local minimum `u₀` in a `T₁` space `E`. -/
def criticalLocalGroupZeroLinearEquivOfEventuallyLt (J : E → ℝ) {u₀ : E} {W : Set E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (hW : W ∈ 𝓝 u₀) (G : Type w) [AddCommGroup G] :
    ↥(criticalLocalGroup J u₀ W (ModuleCat.of ℤ G) 0) ≃ₗ[ℤ] G :=
  (criticalLocalGroupZeroIsoOfEventuallyLt J hstrict hW (ModuleCat.of ℤ G)).toLinearEquiv

/-- With coefficients in an abelian group `G`, positive-degree critical groups `C_{q+1}(J, u₀; G)`
at a strict local minimum `u₀` in a `T₁` space `E` are trivial (`Subsingleton`). -/
theorem subsingleton_criticalGroup_succ_of_eventually_lt (J : E → ℝ) {u₀ : E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton ↥(criticalGroup J u₀ (ModuleCat.of ℤ G) (q + 1)) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_criticalGroup_succ_of_eventually_lt J hstrict (ModuleCat.of ℤ G) q)

/-- With coefficients in an abelian group `G`, positive-degree local critical groups
`H_{q+1}(J^a ∩ W, (J^a \ {u₀}) ∩ W; G)` on any neighborhood `W ∈ 𝓝 u₀` of a strict local minimum
are trivial (`Subsingleton`). -/
theorem subsingleton_criticalLocalGroup_succ_of_eventually_lt (J : E → ℝ) {u₀ : E} {W : Set E}
    (hstrict : ∀ᶠ u in 𝓝[≠] u₀, J u₀ < J u) (hW : W ∈ 𝓝 u₀) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    Subsingleton ↥(criticalLocalGroup J u₀ W (ModuleCat.of ℤ G) (q + 1)) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_criticalLocalGroup_succ_of_eventually_lt J hstrict hW (ModuleCat.of ℤ G) q)

end TopologicalModuleCat

section NormedModuleCat

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Concrete `ℤ`-linear equivalence `C₀(J, u₀; G) ≃ₗ[ℤ] G` at an isolated local minimum `u₀` of
`J : E → ℝ` on a real normed space. -/
def criticalGroupZeroLinearEquivOfIsLocalMin (J : E → ℝ) {u₀ : E} (hmin : IsLocalMin J u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (G : Type w) [AddCommGroup G] :
    ↥(criticalGroup J u₀ (ModuleCat.of ℤ G) 0) ≃ₗ[ℤ] G :=
  (criticalGroupZeroIsoOfIsLocalMin J hmin hiso (ModuleCat.of ℤ G)).toLinearEquiv

@[simp]
theorem criticalGroupZeroLinearEquivOfIsLocalMin_symm_apply (J : E → ℝ) {u₀ : E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0)
    {G : Type w} [AddCommGroup G] (g : G) :
    (criticalGroupZeroLinearEquivOfIsLocalMin J hmin hiso G).symm g =
      criticalGroupZeroSection J u₀ (ModuleCat.of ℤ G) g :=
  rfl

/-- Concrete `ℤ`-linear equivalence `H₀(J^a ∩ W, (J^a \ {u₀}) ∩ W; G) ≃ₗ[ℤ] G` on any neighborhood
`W ∈ 𝓝 u₀` of an isolated local minimum `u₀` on a real normed space. -/
def criticalLocalGroupZeroLinearEquivOfIsLocalMin (J : E → ℝ) {u₀ : E} {W : Set E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (hW : W ∈ 𝓝 u₀)
    (G : Type w) [AddCommGroup G] :
    ↥(criticalLocalGroup J u₀ W (ModuleCat.of ℤ G) 0) ≃ₗ[ℤ] G :=
  (criticalLocalGroupZeroIsoOfIsLocalMin J hmin hiso hW (ModuleCat.of ℤ G)).toLinearEquiv

/-- With coefficients in an abelian group `G`, positive-degree critical groups `C_{q+1}(J, u₀; G)`
at an isolated local minimum `u₀` on a real normed space are trivial (`Subsingleton`). -/
theorem subsingleton_criticalGroup_succ_of_isLocalMin (J : E → ℝ) {u₀ : E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton ↥(criticalGroup J u₀ (ModuleCat.of ℤ G) (q + 1)) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_criticalGroup_succ_of_isLocalMin J hmin hiso (ModuleCat.of ℤ G) q)

/-- With coefficients in an abelian group `G`, positive-degree local critical groups
`H_{q+1}(J^a ∩ W, (J^a \ {u₀}) ∩ W; G)` on any neighborhood `W ∈ 𝓝 u₀` of an isolated local minimum
on a real normed space are trivial (`Subsingleton`). -/
theorem subsingleton_criticalLocalGroup_succ_of_isLocalMin (J : E → ℝ) {u₀ : E} {W : Set E}
    (hmin : IsLocalMin J u₀) (hiso : ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ J u ≠ 0) (hW : W ∈ 𝓝 u₀)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton ↥(criticalLocalGroup J u₀ W (ModuleCat.of ℤ G) (q + 1)) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_criticalLocalGroup_succ_of_isLocalMin J hmin hiso hW (ModuleCat.of ℤ G) q)

end NormedModuleCat

end ModuleCatInt

end LocalMinCriticalGroups

/-! ### Domain-authentic positive and hypothesis-sharpness witnesses -/

section Witnesses

private lemma isLocalMin_sq_zero : IsLocalMin (fun x : ℝ ↦ x ^ 2) 0 :=
  Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    nlinarith [sq_nonneg x]

private lemma eventually_fderiv_sq_ne_zero :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, fderiv ℝ (fun y : ℝ ↦ y ^ 2) x ≠ 0 := by
  refine eventually_nhdsWithin_iff.mpr <|
    Filter.Eventually.of_forall fun x (hx : x ≠ 0) hzero ↦ hx ?_
  have h1 := DFunLike.congr_fun ((hasDerivAt_pow 2 x).hasFDerivAt.fderiv.symm.trans hzero) 1
  have h2 : 2 * x = 0 := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using h1
  linarith

/-- **Positive witness:** the quadratic functional `J(x) = x ^ 2` on `ℝ` has an isolated local
minimum at `0`, so its zeroth critical group with integer coefficients satisfies
`C₀(x ↦ x², 0; ℤ) ≃ₗ[ℤ] ℤ`. -/
@[no_expose]
def sqCriticalGroupZeroLinearEquiv :
    ↥(criticalGroup (fun x : ℝ ↦ x ^ 2) 0 (ModuleCat.of ℤ ℤ) 0) ≃ₗ[ℤ] ℤ :=
  criticalGroupZeroLinearEquivOfIsLocalMin (fun x : ℝ ↦ x ^ 2)
    isLocalMin_sq_zero eventually_fderiv_sq_ne_zero ℤ

/-- **Positive witness in positive degrees:** all higher critical groups `C_{q+1}(x ↦ x², 0; ℤ)` of
`J(x) = x ^ 2` at `0` are trivial (`Subsingleton`). -/
theorem subsingleton_sq_criticalGroup_succ (q : ℕ) :
    Subsingleton ↥(criticalGroup (fun x : ℝ ↦ x ^ 2) 0 (ModuleCat.of ℤ ℤ) (q + 1)) :=
  subsingleton_criticalGroup_succ_of_isLocalMin (fun x : ℝ ↦ x ^ 2)
    isLocalMin_sq_zero eventually_fderiv_sq_ne_zero ℤ q

/-- **Vanishing of `C₀` for constant functionals on nontrivial path-connected spaces.** If `E` is
nontrivial and path-connected, the constant functional `fun _ : E ↦ c` attains a non-isolated
minimum at every `u₀ : E`, and `C₀(fun _ ↦ c, u₀; R)` vanishes because `J^c = E` is path-connected
while `J^c \ {u₀}` is nonempty. -/
theorem isZero_criticalGroup_const_zero {E : Type w} [TopologicalSpace E] [PathConnectedSpace E]
    [Nontrivial E] {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
    (c : ℝ) (u₀ : E) (R : A) :
    IsZero (criticalGroup (fun _ : E ↦ c) u₀ R 0) := by
  let P := criticalPair (fun _ : E ↦ c) u₀
  let e : E ≃ₜ P.fst :=
    (Homeomorph.Set.univ E).symm.trans
      (Homeomorph.setCongr (eq_univ_of_forall fun _ ↦ self_mem_sublevelSet _ _).symm)
  have hpc : PathConnectedSpace P.fst := e.surjective.pathConnectedSpace e.continuous
  obtain ⟨v, hv⟩ := exists_ne u₀
  have hne : Nonempty P.snd :=
    ⟨⟨⟨v, self_mem_sublevelSet _ v⟩, fun h ↦ hv (congrArg Subtype.val h)⟩⟩
  exact TopPair.isZero_singularHomology_zero P R

/-- **Sharpness witness (non-isolated local minimum):** for the constant functional `J(x) = 0` on
`ℝ` at `0`, the zeroth critical group `C₀(0, 0; ℤ)` vanishes, demonstrating that the isolatedness
hypothesis in `TauCeti.criticalGroupZeroIsoOfIsLocalMin` cannot be omitted. -/
theorem isZero_criticalGroup_zero_fun :
    IsZero (criticalGroup (fun _ : ℝ ↦ (0 : ℝ)) 0 (ModuleCat.of ℤ ℤ) 0) :=
  isZero_criticalGroup_const_zero 0 0 (ModuleCat.of ℤ ℤ)

/-- **Combined sharpness witness:** `J(x) = 0` on `ℝ` satisfies `IsLocalMin J 0`, yet its zeroth
critical group `C₀(J, 0; ℤ)` is zero (`Limits.IsZero`). -/
theorem isLocalMin_and_isZero_criticalGroup_zero_fun :
    IsLocalMin (fun _ : ℝ ↦ (0 : ℝ)) 0 ∧
      IsZero (criticalGroup (fun _ : ℝ ↦ (0 : ℝ)) 0 (ModuleCat.of ℤ ℤ) 0) :=
  ⟨Filter.Eventually.of_forall fun _ ↦ le_rfl, isZero_criticalGroup_zero_fun⟩

/-- **Sharpness witness in degree one:** for the constant zero functional `J(x) = 0` on `ℝ` at `0`,
the first critical group satisfies `C₁(0, 0; ℤ) ≅ ℤ` in `ModuleCat ℤ`, via identification of
`(J⁰, J⁰ \ {0})` with `(ℝ, ℝ \ {0})` and one-dimensional local homology. -/
@[no_expose]
def criticalGroupOneZeroFunIso :
    criticalGroup (fun _ : ℝ ↦ (0 : ℝ)) 0 (ModuleCat.of ℤ ℤ) 1 ≅ ModuleCat.of ℤ ℤ := by
  let f : ℝ → ℝ := fun _ ↦ 0
  let e : ↥(sublevelSet f (f 0)) ≃ₜ ℝ :=
    (Homeomorph.setCongr (eq_univ_of_forall fun _ ↦ self_mem_sublevelSet f 0)).trans
      (Homeomorph.Set.univ ℝ)
  let pairIso : criticalPair f 0 ≅ TopPair.ofSubset ({(0 : ℝ)}ᶜ : Set (TopCat.of ℝ)) :=
    TopPair.ofSubsetIso (X := TopCat.of ↥(sublevelSet f (f 0))) (Y := TopCat.of ℝ) e
      fun _ ↦ Subtype.ext_iff.not
  let homIso : (criticalPair f 0).singularHomology (ModuleCat.of ℤ ℤ) 1 ≅
      (TopPair.ofSubset ({(0 : ℝ)}ᶜ : Set (TopCat.of ℝ))).singularHomology
        (ModuleCat.of ℤ ℤ) 1 :=
    { hom := TopPair.singularHomologyMap pairIso.hom (ModuleCat.of ℤ ℤ) 1
      inv := TopPair.singularHomologyMap pairIso.inv (ModuleCat.of ℤ ℤ) 1
      hom_inv_id := by
        rw [← TopPair.singularHomologyMap_comp, pairIso.hom_inv_id, TopPair.singularHomologyMap_id]
      inv_hom_id := by
        rw [← TopPair.singularHomologyMap_comp, pairIso.inv_hom_id,
          TopPair.singularHomologyMap_id] }
  exact homIso ≪≫
    singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℤ ℤ)
      (OpenPartialHomeomorph.refl ℝ) (Set.mem_univ (0 : ℝ)) (Module.finrank_self ℝ)

/-- **Sharpness witness (`ℤ`-linear equivalence):** for the constant zero functional `J(x) = 0` on
`ℝ` at `0`, the first critical group satisfies `C₁(0, 0; ℤ) ≃ₗ[ℤ] ℤ`. -/
@[no_expose]
def criticalGroupOneZeroFunLinearEquiv :
    ↥(criticalGroup (fun _ : ℝ ↦ (0 : ℝ)) 0 (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] ℤ :=
  criticalGroupOneZeroFunIso.toLinearEquiv

/-- **Non-vanishing of `C₁(0, 0; ℤ)`:** for the constant zero functional `J(x) = 0` on `ℝ` at `0`,
the first critical group `C₁(0, 0; ℤ)` is not a zero object. -/
theorem not_isZero_criticalGroup_one_zero_fun :
    ¬ IsZero (criticalGroup (fun _ : ℝ ↦ (0 : ℝ)) 0 (ModuleCat.of ℤ ℤ) 1) := by
  intro h
  have hsub : Subsingleton ℤ :=
    ModuleCat.isZero_iff_subsingleton.mp (h.of_iso criticalGroupOneZeroFunIso.symm)
  exact one_ne_zero (hsub.elim 1 0)

/-- **Sharpness of isolation for local-minimum critical groups:** the constant zero functional
`J(x) = 0` on `ℝ` attains a local minimum at `0`, yet `C₀(0, 0; ℤ) = 0` while
`C₁(0, 0; ℤ) ≃ₗ[ℤ] ℤ` is nonzero, showing that both conclusions of the isolated local-minimum
theorem fail without isolatedness. -/
theorem zero_fun_sharpness_criticalGroups :
    IsLocalMin (fun _ : ℝ ↦ (0 : ℝ)) 0 ∧
      IsZero (criticalGroup (fun _ : ℝ ↦ (0 : ℝ)) 0 (ModuleCat.of ℤ ℤ) 0) ∧
      Nonempty (↥(criticalGroup (fun _ : ℝ ↦ (0 : ℝ)) 0 (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] ℤ) ∧
      ¬ IsZero (criticalGroup (fun _ : ℝ ↦ (0 : ℝ)) 0 (ModuleCat.of ℤ ℤ) 1) :=
  ⟨Filter.Eventually.of_forall fun _ ↦ le_rfl, isZero_criticalGroup_zero_fun,
    ⟨criticalGroupOneZeroFunLinearEquiv⟩, not_isZero_criticalGroup_one_zero_fun⟩

end Witnesses

end TauCeti
