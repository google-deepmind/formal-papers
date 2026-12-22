/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.CompactFiniteDimensional
public import PaperLib.Geometry.Manifold.DeRham.KunnethConvex
public import PaperLib.Geometry.Manifold.DeRham.KunnethMap
public import PaperLib.Geometry.Manifold.DeRham.KunnethMayerVietoris
import PaperLib.Geometry.Manifold.DeRham.DisjointUnion
import PaperLib.Geometry.Manifold.DeRham.OpenCoverBootstrap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The De Rham Künneth Theorem

This module proves the de Rham Künneth theorem (both degreewise and as a graded `ℝ`-algebra
isomorphism via `GradedTensorProduct`) for Hausdorff σ-compact finite-dimensional `C^∞` manifolds,
possibly with boundary or corners, by combining the convex base case (`KunnethConvex`), binary
Mayer–Vietoris Five-Lemma gluing (`KunnethMayerVietoris`), countable disjoint-union decomposition
(`DisjointUnion`), and the convex-model open-cover bootstrap (`OpenCoverBootstrap`). It also
publicly re-exports `KunnethMap`, `CompactFiniteDimensional`, `KunnethConvex`, and
`KunnethMayerVietoris`. The sharp counterexample showing necessity of the finite-dimensionality
hypothesis lives in `PaperLib.Geometry.Manifold.DeRham.KunnethCounterexample`.

## Main declarations

* `Manifold.DeRham.kunnethDegreeMap_bijective`, `Manifold.DeRham.kunnethDegreeEquiv`,
  `Manifold.DeRham.kunnethDegreeEquiv_apply`, `Manifold.DeRham.kunnethDegreeMap_bijective_left`,
  `Manifold.DeRham.kunnethDegreeEquivRight`: degree-`k` de Rham Künneth bijectivity and linear
  isomorphisms when either factor has finite-dimensional cohomology in all degrees.
* `Manifold.DeRham.kunnethAlgEquiv`, `Manifold.DeRham.kunnethAlgEquiv_apply`,
  `Manifold.DeRham.kunnethAlgEquivRight`: graded `ℝ`-algebra de Rham Künneth isomorphisms.
* `Manifold.DeRham.kunnethDegreeEquivOfCompactLeft`,
  `Manifold.DeRham.kunnethDegreeEquivOfCompactRight`,
  `Manifold.DeRham.kunnethAlgEquivOfCompactLeft`,
  `Manifold.DeRham.kunnethAlgEquivOfCompactRight`: compact-factor corollaries derived from
  `finiteDimensional_deRhamCohomology_of_compact`.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold DirectSum TensorProduct

namespace Manifold.DeRham

open TauCeti

/-! ### Countable disjoint-union gluing and main Künneth theorem -/

section KunnethTheorem

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

private def piTensorRightEquivOfFinite {ι : Type*} (V : ι → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] (W : Type*) [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W] :
    (∀ i, V i) ⊗[ℝ] W ≃ₗ[ℝ] ∀ i, V i ⊗[ℝ] W :=
  let eW := (Module.finBasis ℝ W).equivFun
  (LinearEquiv.lTensor _ eW).trans <|
    (TensorProduct.piScalarRight ℝ ℝ (∀ i, V i) _).trans <|
    ({ toFun := fun f i j ↦ f j i, invFun := fun g j i ↦ g i j,
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (Fin (Module.finrank ℝ W) → ∀ i, V i) ≃ₗ[ℝ]
        (∀ i, Fin (Module.finrank ℝ W) → V i)).trans <|
    (LinearEquiv.piCongrRight fun i ↦ (TensorProduct.piScalarRight ℝ ℝ (V i) _).symm).trans
      (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.lTensor (V i) eW.symm)

private theorem piTensorRightEquivOfFinite_tmul {ι : Type*} (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] (W : Type*) [AddCommGroup W] [Module ℝ W]
    [Module.Finite ℝ W] (f : ∀ i, V i) (w : W) (i : ι) :
    piTensorRightEquivOfFinite V W (f ⊗ₜ[ℝ] w) i = f i ⊗ₜ[ℝ] w := by
  let eW := (Module.finBasis ℝ W).equivFun
  have hsymm : (TensorProduct.piScalarRight ℝ ℝ (V i) (Fin (Module.finrank ℝ W))).symm
      (fun j ↦ eW w j • f i) = f i ⊗ₜ[ℝ] eW w :=
    (TensorProduct.piScalarRight ℝ ℝ (V i) _).symm_apply_eq.mpr
      (by rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul])
  simp only [piTensorRightEquivOfFinite, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.piCongrRight_apply]
  change LinearEquiv.lTensor (V i) eW.symm ((TensorProduct.piScalarRight ℝ ℝ (V i) _).symm
    (fun j ↦ eW w j • f i)) = f i ⊗ₜ[ℝ] w
  rw [hsymm, LinearEquiv.lTensor_tmul, LinearEquiv.symm_apply_apply]

private theorem kunnethDegreeMap_bijective_iSup_disjoint {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)]
    (U : ℕ → Opens M) (hU : Pairwise (Disjoint on U))
    (hUm : ∀ m k, Function.Bijective (kunnethDegreeMap I J ↥(U m) N k)) (k : ℕ) :
    Function.Bijective (kunnethDegreeMap I J ↥(⨆ m, U m) N k) := by
  let UN (m : ℕ) := prodUnivOpens (N := N) (U m)
  let ΦiSup : (↥(⨆ m, U m) × N) ≃ₘ⟮I.prod J, I.prod J⟯ ↥(⨆ m, UN m) :=
    (prodUnivOpensDiffeomorph (N := N) (⨆ m, U m)).trans
      (opensEqDiffeomorph (I := I.prod J) (prodUnivOpens_iSup U))
  let eCod := ((deRhamCohomology.equivOfDiffeomorph ΦiSup k).symm.trans
    (deRhamCohomologyISupEquivOfDisjoint (I := I.prod J) UN
      (pairwise_disjoint_prodUnivOpens hU) k)).trans
    (LinearEquiv.piCongrRight fun m ↦
      deRhamCohomology.equivOfDiffeomorph (prodUnivOpensDiffeomorph (U m)) k)
  let eFlip : (∀ p : Fin (k + 1), ∀ m : ℕ, deRhamCohomology I ↥(U m) p.val ⊗[ℝ]
        deRhamCohomology J N (k - p.val)) ≃ₗ[ℝ]
      ∀ m : ℕ, ∀ p : Fin (k + 1), deRhamCohomology I ↥(U m) p.val ⊗[ℝ]
        deRhamCohomology J N (k - p.val) :=
    { toFun := fun f m p ↦ f p m, invFun := fun g p m ↦ g m p,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eStep (p : Fin (k + 1)) :=
    (LinearEquiv.rTensor (deRhamCohomology J N (k - p.val))
      (deRhamCohomologyISupEquivOfDisjoint (I := I) U hU p.val)).trans
      (piTensorRightEquivOfFinite (fun m ↦ deRhamCohomology I ↥(U m) p.val)
        (deRhamCohomology J N (k - p.val)))
  let eDom := (DirectSum.congrLinearEquiv eStep).trans <|
    (DirectSum.linearEquivFunOnFintype ℝ (Fin (k + 1)) _).trans <|
      eFlip.trans (LinearEquiv.piCongrRight fun m ↦
        (DirectSum.linearEquivFunOnFintype ℝ (Fin (k + 1))
          (fun p : Fin (k + 1) ↦ deRhamCohomology I ↥(U m) p.val ⊗[ℝ]
            deRhamCohomology J N (k - p.val))).symm)
  let piK : (∀ m, ⨁ p : Fin (k + 1), deRhamCohomology I ↥(U m) p.val ⊗[ℝ]
        deRhamCohomology J N (k - p.val)) →ₗ[ℝ]
      ∀ m, deRhamCohomology (I.prod J) (↥(U m) × N) k :=
    LinearMap.pi fun m ↦ (kunnethDegreeMap I J ↥(U m) N k).comp (LinearMap.proj m)
  have hpi_bij : Function.Bijective piK :=
    ⟨fun _ _ h ↦ funext fun m ↦ (hUm m k).1 (congrFun h m),
     fun y ↦ ⟨fun m ↦ ((hUm m k).2 (y m)).choose,
       funext fun m ↦ ((hUm m k).2 (y m)).choose_spec⟩⟩
  have hcomp : eCod ∘ kunnethDegreeMap I J ↥(⨆ m, U m) N k = piK ∘ eDom := funext fun x ↦
    funext fun m ↦ by
      have hlin : (LinearMap.proj m).comp
            (eCod.toLinearMap.comp (kunnethDegreeMap I J ↥(⨆ i, U i) N k)) =
          (LinearMap.proj m).comp (piK.comp eDom.toLinearMap) :=
        DirectSum.linearMap_ext ℝ fun p ↦ TensorProduct.ext' fun a b ↦ by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply, piK,
            LinearMap.pi_apply]
          have hL : eCod (kunnethDegreeMap I J ↥(⨆ i, U i) N k
                (DirectSum.lof ℝ (Fin (k + 1)) _ p (a ⊗ₜ[ℝ] b))) m =
              deRhamCohomology.map
                (Prod.map (Opens.inclusion (le_iSup U m)) (id : N → N))
                ((contMDiff_inclusion _).prodMap contMDiff_id) k
                (kunnethDegreeMap I J ↥(⨆ i, U i) N k
                  (DirectSum.lof ℝ (Fin (k + 1)) _ p (a ⊗ₜ[ℝ] b))) := by
            simp only [eCod, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
              deRhamCohomologyISupEquivOfDisjoint_apply,
              deRhamCohomology.equivOfDiffeomorph_apply,
              deRhamCohomology.equivOfDiffeomorph_symm_apply]
            rw [← LinearMap.comp_apply, ← deRhamCohomology.map_comp,
              ← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
            exact LinearMap.congr_fun (deRhamCohomology_map_congr rfl _ _ k) _
          rw [hL, map_prodMap_kunnethDegreeMap (Opens.inclusion (le_iSup U m))
            (contMDiff_inclusion _) id contMDiff_id]
          congr 1; refine DFinsupp.ext fun q ↦ ?_
          have hR : (eDom (DirectSum.lof ℝ (Fin (k + 1)) _ p (a ⊗ₜ[ℝ] b)) m) q =
              ((DirectSum.lmap fun i ↦ (eStep i).toLinearMap)
                (DirectSum.lof ℝ (Fin (k + 1)) _ p (a ⊗ₜ[ℝ] b)) q) m := by
            simp only [eDom, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, eFlip,
              LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
              DirectSum.coe_congrLinearEquiv]
            rfl
          rw [hR, DirectSum.lmap_lof, DirectSum.lmap_lof, TensorProduct.map_tmul,
            deRhamCohomology.map_id, LinearMap.id_apply]
          by_cases hpq : p = q
          · subst hpq
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_same,
              DirectSum.lof_eq_of, DirectSum.of_eq_same]
            simp [eStep, piTensorRightEquivOfFinite_tmul,
              deRhamCohomologyISupEquivOfDisjoint_apply]
          · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne p q _ (Ne.symm hpq),
              DirectSum.lof_eq_of, DirectSum.of_eq_of_ne p q _ (Ne.symm hpq), Pi.zero_apply]
      exact LinearMap.congr_fun hlin x
  exact (Function.Bijective.of_comp_iff' eCod.bijective _).mp <|
    hcomp ▸ hpi_bij.comp eDom.bijective

/-- **De Rham Künneth theorem (bijectivity in degree `k`).** For Hausdorff σ-compact
finite-dimensional `C^∞` manifolds `M, N` (possibly with boundary or corners) such that
`H^q_dR(N)` is finite-dimensional in every degree `q`, the degree-`k` Künneth map is bijective. -/
theorem kunnethDegreeMap_bijective [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)] (k : ℕ) :
    Function.Bijective (kunnethDegreeMap I J M N k) := by
  have htop : ∀ j, Function.Bijective (kunnethDegreeMap I J ↥(⊤ : Opens M) N j) :=
    opens_bootstrap_of_convex_model I
      (fun V : Opens H ↦ ∀ j, Function.Bijective (kunnethDegreeMap I J ↥V N j))
      (fun W : Opens M ↦ ∀ j, Function.Bijective (kunnethDegreeMap I J ↥W N j))
      (fun j ↦ let _ : IsEmpty ↥(⊥ : Opens H) := ⟨fun x ↦ x.property⟩
        kunnethDegreeMap_bijective_of_isEmpty j)
      (fun V hV j ↦ kunnethDegreeMap_bijective_of_convex V hV j)
      (fun U V hU hV hUV j ↦ by
        have := I.isClosedEmbedding.toIsEmbedding.t2Space; have := I.locallyCompactSpace
        have := I.secondCountableTopology
        have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
        exact kunnethDegreeMap_bijective_sup U V hU hV hUV j)
      (fun U hU hUm j ↦ kunnethDegreeMap_bijective_iSup_disjoint U hU hUm j)
      (fun j ↦ let _ : IsEmpty ↥(⊥ : Opens M) := ⟨fun x ↦ x.property⟩
        kunnethDegreeMap_bijective_of_isEmpty j)
      (fun U V ⟨Φ⟩ hV j ↦ kunnethDegreeMap_bijective_of_diffeomorph Φ j (hV j))
      (fun U V hU hV hUV j ↦ kunnethDegreeMap_bijective_sup U V hU hV hUV j)
      (fun U hU hUm j ↦ kunnethDegreeMap_bijective_iSup_disjoint U hU hUm j) ⊤
  exact kunnethDegreeMap_bijective_of_diffeomorph
    (Diffeomorph.ofTop (I := I) (⊤ : Opens M) rfl).symm k (htop k)

/-- **De Rham Künneth isomorphism in degree `k` (right factor finite-dimensional).** -/
def kunnethDegreeEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)] (k : ℕ) :
    (⨁ p : Fin (k + 1),
        deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) ≃ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  LinearEquiv.ofBijective (kunnethDegreeMap I J M N k) (kunnethDegreeMap_bijective I J M N k)

@[simp]
theorem kunnethDegreeEquiv_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)] (k : ℕ)
    (x : ⨁ p : Fin (k + 1), deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) :
    kunnethDegreeEquiv I J M N k x = kunnethDegreeMap I J M N k x := by
  rw [kunnethDegreeEquiv, LinearEquiv.ofBijective_apply]

/-- **De Rham Künneth theorem in degree `k` (left factor finite-dimensional).** -/
theorem kunnethDegreeMap_bijective_left [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [∀ p, Module.Finite ℝ (deRhamCohomology I M p)] (k : ℕ) :
    Function.Bijective (kunnethDegreeMap I J M N k) :=
  (Function.Bijective.of_comp_iff'
    (deRhamCohomology.equivOfDiffeomorph
      (Diffeomorph.prodComm J I N M ∞) k).bijective _).mp <| by
    rw [show (deRhamCohomology.equivOfDiffeomorph (Diffeomorph.prodComm J I N M ∞) k) ∘
        kunnethDegreeMap I J M N k = kunnethDegreeMap J I N M k ∘ kunnethSwapEquiv I J M N k from
      funext (equivOfDiffeomorph_prodComm_kunnethDegreeMap I J M N k)]
    exact (kunnethDegreeMap_bijective J I N M k).comp (kunnethSwapEquiv I J M N k).bijective

/-- **De Rham Künneth isomorphism in degree `k` (left factor finite-dimensional).** -/
def kunnethDegreeEquivRight [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [∀ p, Module.Finite ℝ (deRhamCohomology I M p)] (k : ℕ) :
    (⨁ p : Fin (k + 1),
        deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) ≃ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  LinearEquiv.ofBijective (kunnethDegreeMap I J M N k) (kunnethDegreeMap_bijective_left I J M N k)

/-- **Graded-algebra de Rham Künneth isomorphism (right factor finite-dimensional).** -/
def kunnethAlgEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  AlgEquiv.ofBijective (kunnethAlgHom I J M N)
    (kunnethAlgHom_bijective_of_degreewise (kunnethDegreeMap_bijective I J M N))

@[simp]
theorem kunnethAlgEquiv_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [∀ q, Module.Finite ℝ (deRhamCohomology J N q)]
    (x : GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N)) :
    kunnethAlgEquiv I J M N x = kunnethAlgHom I J M N x := by
  rw [kunnethAlgEquiv, AlgEquiv.ofBijective_apply]

/-- **Graded-algebra de Rham Künneth isomorphism (left factor finite-dimensional).** -/
def kunnethAlgEquivRight [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [∀ p, Module.Finite ℝ (deRhamCohomology I M p)] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  AlgEquiv.ofBijective (kunnethAlgHom I J M N)
    (kunnethAlgHom_bijective_of_degreewise (kunnethDegreeMap_bijective_left I J M N))

/-- **De Rham Künneth isomorphism in degree `k` when `M` is compact.** -/
def kunnethDegreeEquivOfCompactLeft [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    (k : ℕ) :
    (⨁ p : Fin (k + 1),
        deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) ≃ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  have : ∀ p, Module.Finite ℝ (deRhamCohomology I M p) :=
    finiteDimensional_deRhamCohomology_of_compact I
  kunnethDegreeEquivRight I J M N k

/-- **De Rham Künneth isomorphism in degree `k` when `N` is compact.** -/
def kunnethDegreeEquivOfCompactRight [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
    (k : ℕ) :
    (⨁ p : Fin (k + 1),
        deRhamCohomology I M p.val ⊗[ℝ] deRhamCohomology J N (k - p.val)) ≃ₗ[ℝ]
      deRhamCohomology (I.prod J) (M × N) k :=
  have : ∀ q, Module.Finite ℝ (deRhamCohomology J N q) :=
    finiteDimensional_deRhamCohomology_of_compact J
  kunnethDegreeEquiv I J M N k

/-- **Graded-algebra de Rham Künneth isomorphism when `M` is compact.** -/
def kunnethAlgEquivOfCompactLeft [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    [SigmaCompactSpace N] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  have : ∀ p, Module.Finite ℝ (deRhamCohomology I M p) :=
    finiteDimensional_deRhamCohomology_of_compact I
  kunnethAlgEquivRight I J M N

/-- **Graded-algebra de Rham Künneth isomorphism when `N` is compact.** -/
def kunnethAlgEquivOfCompactRight [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (M N : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N] :
    GradedTensorProduct ℝ (deRhamSubmodule I M) (deRhamSubmodule J N) ≃ₐ[ℝ]
      deRhamAlgebra (I.prod J) (M × N) :=
  have : ∀ q, Module.Finite ℝ (deRhamCohomology J N q) :=
    finiteDimensional_deRhamCohomology_of_compact J
  kunnethAlgEquiv I J M N

end KunnethTheorem

end Manifold.DeRham
