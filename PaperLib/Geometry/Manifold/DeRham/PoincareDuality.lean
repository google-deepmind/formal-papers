/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.DisjointUnion
public import PaperLib.Geometry.Manifold.DeRham.PoincarePairing
import PaperLib.Geometry.IndexTheory.BoxCover
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Noncompact Poincaré Duality for de Rham Cohomology

This module establishes noncompact Poincaré duality
`H^k_dR(M) ≃ₗ[ℝ] Module.Dual ℝ (H^l_c(M))` (`k + l = dim M`) for arbitrary oriented, boundaryless,
Hausdorff, σ-compact, finite-dimensional `C^∞` manifolds `M` under standard Lean axioms, by feeding
the Euclidean base case, Mayer–Vietoris Five-Lemma gluing, and disjoint-union commutation into the
Bredon–Lee open-cover bootstrap `Manifold.DeRham.opens_bootstrap_of_euclideanSpace`.

We also define the `ℤ`-graded de Rham and compactly supported de Rham cohomology groups
`deRhamCohomologyInt` and `csDeRhamCohomologyInt` (vanishing in negative degrees) and establish the
uniform `ℤ`-graded duality equivalence `H^k_dR(M) ≃ₗ[ℝ] Module.Dual ℝ (H^{n - k}_c(M))` for all
`k : ℤ`.

## Main declarations

* `Manifold.DeRham.poincarePairing_bijective_sup`,
  `Manifold.DeRham.poincarePairing_bijective_of_sup_eq_top`: binary Mayer–Vietoris Five-Lemma
  gluing for bijectivity of the Poincaré pairing.
* `Manifold.DeRham.dualDirectSumEquivPiDual`,
  `Manifold.DeRham.poincarePairing_bijective_iSup_of_disjoint`,
  `Manifold.DeRham.poincarePairing_bijective_of_disjoint`: dual of a direct sum and disjoint-union
  commutation for Poincaré duality.
* `Manifold.DeRham.poincarePairing_bijective`, `Manifold.DeRham.poincareDualityEquiv`:
  noncompact Poincaré duality on oriented boundaryless σ-compact manifolds.
* `Manifold.DeRham.deRhamCohomologyInt`, `Manifold.DeRham.csDeRhamCohomologyInt`,
  `Manifold.DeRham.poincareDualityEquivInt`: `ℤ`-graded Poincaré duality.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open CategoryTheory Limits Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold DirectSum

namespace Manifold.DeRham

open TauCeti

/-! ### Mayer–Vietoris Five-Lemma gluing -/

section MayerVietorisGluing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem orientation_reindex_finCongr_refl' {a : ℕ}
    (o : Manifold.Orientation I M (Fin a)) : o.reindex (finCongr rfl) = o := by
  apply Manifold.Orientation.ext
  intro x
  simp only [Manifold.Orientation.orientationAt_reindex, finCongr_refl,
    _root_.Orientation.reindex_refl, Equiv.refl_apply]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem orientation_reindex_finCongr_comp' {a b c : ℕ} (hab : a = b) (hbc : b = c)
    (o : Manifold.Orientation I M (Fin a)) :
    (o.reindex (finCongr hab)).reindex (finCongr hbc) = o.reindex (finCongr (hab.trans hbc)) := by
  subst hab
  subst hbc
  rw [orientation_reindex_finCongr_refl', orientation_reindex_finCongr_refl']

/-- **Mayer–Vietoris Five-Lemma gluing step for Poincaré duality.** If the Poincaré pairing is
bijective on `U`, `V`, and `U ⊓ V` in all complementary degrees `a + b = k + l`, then it is
bijective on `U ⊔ V` in degrees `(k, l)`. -/
theorem poincarePairing_bijective_sup {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (U V : Opens M)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    [SigmaCompactSpace ↥(U ⊔ V)] [SigmaCompactSpace ↥(U ⊓ V)]
    (hU : ∀ (a b : ℕ) (hab : a + b = k + l),
      Function.Bijective (poincarePairing I U ((o.reindex (finCongr hab.symm)).restrict U)))
    (hV : ∀ (a b : ℕ) (hab : a + b = k + l),
      Function.Bijective (poincarePairing I V ((o.reindex (finCongr hab.symm)).restrict V)))
    (hUV : ∀ (a b : ℕ) (hab : a + b = k + l),
      Function.Bijective
        (poincarePairing I ↥(U ⊓ V) ((o.reindex (finCongr hab.symm)).restrict (U ⊓ V)))) :
    Function.Bijective (poincarePairing I ↥(U ⊔ V) (o.restrict (U ⊔ V))) := by
  let N := k + l
  let o' {a b : ℕ} (hab : a + b = N) : Manifold.Orientation I M (Fin (a + b)) :=
    o.reindex (finCongr hab.symm)
  let P (W : Opens M) [SigmaCompactSpace W] {a b : ℕ} (hab : a + b = N) :=
    poincarePairing I W ((o' hab).restrict W)
  let F (j : ℕ) :=
    (deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
        (contMDiff_inclusion (I := I) _) j).prod
      (deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
        (contMDiff_inclusion (I := I) _) j)
  let G (j : ℕ) :=
    (deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion (I := I) _) j).coprod
      (-deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion (I := I) _) j)
  let Fc (j : ℕ) :=
    (compactlySupportedDeRhamCohomology.extendByZero (I := I)
        (inf_le_left : U ⊓ V ≤ U) j).prod
      (-compactlySupportedDeRhamCohomology.extendByZero (I := I)
        (inf_le_right : U ⊓ V ≤ V) j)
  let Gc (j : ℕ) :=
    (compactlySupportedDeRhamCohomology.extendByZero (I := I)
        (le_sup_left : U ≤ U ⊔ V) j).coprod
      (compactlySupportedDeRhamCohomology.extendByZero (I := I)
        (le_sup_right : V ≤ U ⊔ V) j)
  have hsqF {a b : ℕ} (hab : a + b = N)
      (c : deRhamCohomology I (U ⊔ V : Opens M) a) :
      (Gc b).dualMap (P (U ⊔ V) hab c) =
        (1 : ℝˣ) • prodDualPairing (P U hab) (P V hab) (F a c) := by
    rw [one_smul]
    refine LinearMap.ext fun ⟨d₁, d₂⟩ ↦ ?_
    simp only [LinearMap.dualMap_apply, LinearMap.coprod_apply, Gc, map_add,
      prodDualPairing_apply, LinearMap.prod_apply, Function.prod_apply, F, P]
    rw [poincarePairing_map_eq_extendByZero (o' hab) le_sup_left,
      poincarePairing_map_eq_extendByZero (o' hab) le_sup_right]
  have hsqG {a b : ℕ} (hab : a + b = N)
      (c : deRhamCohomology I U a × deRhamCohomology I V a) :
      (Fc b).dualMap (prodDualPairing (P U hab) (P V hab) c) =
        (1 : ℝˣ) • P (U ⊓ V) hab (G a c) := by
    rw [one_smul]
    refine LinearMap.ext fun d ↦ ?_
    simp only [LinearMap.dualMap_apply, prodDualPairing_apply, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.neg_apply, Fc, LinearMap.coprod_apply, G, P, map_add,
      map_neg, LinearMap.add_apply]
    rw [poincarePairing_map_eq_extendByZero (o' hab) inf_le_left,
      poincarePairing_map_eq_extendByZero (o' hab) inf_le_right]
  have hgoal : Function.Bijective (P (U ⊔ V) (rfl : k + l = N)) →
      Function.Bijective (poincarePairing I ↥(U ⊔ V) (o.restrict (U ⊔ V))) := by
    simpa only [P, o', orientation_reindex_finCongr_refl'] using id
  apply hgoal
  cases k with
  | zero =>
    have hMV := exact_mayerVietoris_cohomology (I := I) U V 0
    have hMVc := exact_csMayerVietoris_cohomology (I := I) U V l
    have hsub : Subsingleton (compactlySupportedDeRhamCohomology I (U ⊓ V : Opens M) (l + 1)) :=
      subsingleton_compactlySupportedDeRhamCohomology_of_finrank_lt I (U ⊓ V : Opens M) (by
        have hcard := o.card_eq
        simp only [Fintype.card_fin] at hcard
        omega)
    have hGc_surj : Function.Surjective (Gc l) := fun y ↦
      (hMVc.2.2.1 y).mp (Subsingleton.elim _ 0)
    have hGc_inj : Function.Injective (Gc l).dualMap :=
      TauCeti.dualMap_injective_of_surjective hGc_surj
    refine bijective_of_five_lemma_units
      (f₁ := (0 : Unit →ₗ[ℝ] Unit)) (f₂ := (0 : Unit →ₗ[ℝ] _))
      (f₃ := F 0) (f₄ := G 0)
      (g₁ := (0 : Unit →ₗ[ℝ] Unit)) (g₂ := (0 : Unit →ₗ[ℝ] _))
      (g₃ := (Gc l).dualMap) (g₄ := (Fc l).dualMap)
      (α₁ := (0 : Unit →ₗ[ℝ] Unit)) (α₂ := (0 : Unit →ₗ[ℝ] Unit))
      (α₃ := P (U ⊔ V) rfl) (α₄ := prodDualPairing (P U rfl) (P V rfl))
      (α₅ := P (U ⊓ V) rfl)
      (fun x ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ x⟩, fun _ ↦ rfl⟩)
      (fun x ↦ ⟨fun hx ↦ ⟨0, (hMV.2.2.2 (hx.trans (map_zero _).symm)).symm⟩,
        fun ⟨_, h⟩ ↦ by rw [← h, LinearMap.zero_apply, map_zero]⟩)
      hMV.2.1
      (fun x ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ x⟩, fun _ ↦ rfl⟩)
      (fun x ↦ ⟨fun hx ↦ ⟨0, (hGc_inj (hx.trans (map_zero _).symm)).symm⟩,
        fun ⟨_, h⟩ ↦ by rw [← h, LinearMap.zero_apply, map_zero]⟩)
      (exact_dualMap hMVc.2.1)
      1 1 1 1
      (fun _ ↦ by simp) (fun _ ↦ by simp) (hsqF rfl) (hsqG rfl)
      (fun y ↦ ⟨0, Subsingleton.elim _ y⟩)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
      (bijective_prodDualPairing (hU 0 l rfl) (hV 0 l rfl))
      (hUV 0 l rfl).1
  | succ k' =>
    have hkl' : k' + (l + 1) = N := by omega
    have hMVk' := exact_mayerVietoris_cohomology (I := I) U V k'
    have hMVk := exact_mayerVietoris_cohomology (I := I) U V (k' + 1)
    have hMVcl := exact_csMayerVietoris_cohomology (I := I) U V l
    have hsqδ (c : deRhamCohomology I (U ⊓ V : Opens M) k') :
        (csMayerVietorisδ I U V l).dualMap (P (U ⊓ V) hkl' c) =
          ((-1 : ℝˣ) ^ (k' + 1)) • P (U ⊔ V) rfl
            (deRhamCohomology.mayerVietorisδ I U V k' c) := by
      ext d
      let o₀ : Manifold.Orientation I M (Fin (k' + l + 1)) :=
        o.reindex (finCongr (by omega : (k' + 1) + l = k' + l + 1))
      have ho₁ : o₀.reindex (finCongr (by omega : k' + l + 1 = (k' + 1) + l)) = o' rfl :=
        orientation_reindex_finCongr_comp' _ _ _
      have ho₂ : o₀.reindex (finCongr (by omega : k' + l + 1 = k' + (l + 1))) = o' hkl' :=
        orientation_reindex_finCongr_comp' _ _ _
      have hδ := poincarePairing_mayerVietorisδ o₀ U V c d
      rw [ho₁, ho₂] at hδ
      simp only [LinearMap.dualMap_apply, Units.smul_def, LinearMap.smul_apply, smul_eq_mul,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, P]
      rw [hδ, ← mul_assoc, ← mul_pow]
      norm_num
    refine bijective_of_five_lemma_units
      (f₁ := G k') (f₂ := deRhamCohomology.mayerVietorisδ I U V k')
      (f₃ := F (k' + 1)) (f₄ := G (k' + 1))
      (g₁ := (Fc (l + 1)).dualMap)
      (g₂ := (csMayerVietorisδ I U V l).dualMap)
      (g₃ := (Gc l).dualMap) (g₄ := (Fc l).dualMap)
      (α₁ := prodDualPairing (P U hkl') (P V hkl')) (α₂ := P (U ⊓ V) hkl')
      (α₃ := P (U ⊔ V) rfl) (α₄ := prodDualPairing (P U rfl) (P V rfl))
      (α₅ := P (U ⊓ V) rfl)
      hMVk'.2.2.1 hMVk'.1 hMVk.2.1
      (exact_dualMap hMVcl.1) (exact_dualMap hMVcl.2.2.1) (exact_dualMap hMVcl.2.1)
      1 ((-1 : ℝˣ) ^ (k' + 1)) 1 1
      (hsqG hkl') hsqδ (hsqF rfl) (hsqG rfl)
      (bijective_prodDualPairing (hU k' (l + 1) hkl') (hV k' (l + 1) hkl')).2
      (hUV k' (l + 1) hkl')
      (bijective_prodDualPairing (hU (k' + 1) l rfl) (hV (k' + 1) l rfl))
      (hUV (k' + 1) l rfl).1

/-- When two open subsets `U, V : Opens M` cover `M` (`U ⊔ V = ⊤`), bijectivity of the Poincaré
pairing on `U`, `V`, and `U ⊓ V` in all complementary degrees implies bijectivity on `M`. -/
theorem poincarePairing_bijective_of_sup_eq_top {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) {U V : Opens M} (htop : U ⊔ V = ⊤)
    [SigmaCompactSpace U] [SigmaCompactSpace V] [SigmaCompactSpace ↥(U ⊓ V)]
    (hU : ∀ (a b : ℕ) (hab : a + b = k + l),
      Function.Bijective (poincarePairing I U ((o.reindex (finCongr hab.symm)).restrict U)))
    (hV : ∀ (a b : ℕ) (hab : a + b = k + l),
      Function.Bijective (poincarePairing I V ((o.reindex (finCongr hab.symm)).restrict V)))
    (hUV : ∀ (a b : ℕ) (hab : a + b = k + l),
      Function.Bijective
        (poincarePairing I ↥(U ⊓ V) ((o.reindex (finCongr hab.symm)).restrict (U ⊓ V)))) :
    Function.Bijective (poincarePairing I M o) := by
  have : SigmaCompactSpace ↥(U ⊔ V) := sigmaCompactSpace_opens I (U ⊔ V)
  have hsup := poincarePairing_bijective_sup o U V hU hV hUV
  let Φ : ↥(U ⊔ V) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop (U ⊔ V) htop
  have hΦ : ∀ x : ↥(U ⊔ V), (o.restrict (U ⊔ V)).IsOrientationPreservingAt o Φ x := fun x ↦ by
    rw [Diffeomorph.coe_ofTop]
    exact Manifold.Orientation.isOrientationPreservingAt_restrict o (U ⊔ V) x
  exact (poincarePairing_bijective_iff_of_isOrientationPreserving (o.restrict (U ⊔ V)) o Φ hΦ).mp
    hsup

end MayerVietorisGluing

/-! ### Disjoint-union commutation -/

section DisjointUnion

/-- Canonical linear equivalence identifying the algebraic dual of a direct sum `⨁ i, V i` with
the direct product `∀ i, Module.Dual ℝ (V i)` of the duals. -/
def dualDirectSumEquivPiDual {ι : Type*} [DecidableEq ι] (V : ι → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)] :
    Module.Dual ℝ (⨁ i, V i) ≃ₗ[ℝ] ∀ i, Module.Dual ℝ (V i) where
  toFun φ i := φ.comp (DirectSum.lof ℝ ι V i)
  invFun ψ := DirectSum.toModule ℝ ι ℝ ψ
  map_add' _ _ := funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  left_inv φ := DirectSum.linearMap_ext ℝ fun i ↦ LinearMap.ext fun x ↦ by
    change DirectSum.toModule ℝ ι ℝ (fun j ↦ φ.comp (DirectSum.lof ℝ ι V j))
      (DirectSum.lof ℝ ι V i x) = φ (DirectSum.lof ℝ ι V i x)
    exact DirectSum.toModule_lof ℝ i x
  right_inv ψ := funext fun i ↦ LinearMap.ext fun x ↦ DirectSum.toModule_lof ℝ i x

@[simp]
theorem dualDirectSumEquivPiDual_apply {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)] (φ : Module.Dual ℝ (⨁ i, V i)) (i : ι)
    (x : V i) :
    dualDirectSumEquivPiDual V φ i x = φ (DirectSum.lof ℝ ι V i x) := by
  rw [dualDirectSumEquivPiDual]
  rfl

@[simp]
theorem dualDirectSumEquivPiDual_symm_apply {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)] (ψ : ∀ i, Module.Dual ℝ (V i)) (i : ι)
    (x : V i) :
    (dualDirectSumEquivPiDual V).symm ψ (DirectSum.lof ℝ ι V i x) = ψ i x := by
  rw [dualDirectSumEquivPiDual]
  exact DirectSum.toModule_lof ℝ i x

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Disjoint-union commutation for Poincaré duality on open subsets.** If `U : ι → Opens M` is
a pairwise-disjoint family and the Poincaré pairing is bijective on every `U i`, then it is
bijective on `⨆ i, U i`. -/
theorem poincarePairing_bijective_iSup_of_disjoint {ι : Type*} {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U))
    (hbij : ∀ i, let _ := sigmaCompactSpace_opens I (U i)
      Function.Bijective (poincarePairing I ↥(U i) (o.restrict (U i)))) :
    let _ := sigmaCompactSpace_opens I (⨆ i, U i)
    Function.Bijective (poincarePairing I ↥(⨆ i, U i) (o.restrict (⨆ i, U i))) := by
  classical
  let _ := sigmaCompactSpace_opens I (⨆ i, U i)
  let _ (i : ι) := sigmaCompactSpace_opens I (U i)
  let e₁ := deRhamCohomologyISupEquivOfDisjoint (I := I) U hU k
  let e₂ := csDeRhamISupEquivOfDisjoint (I := I) U hU l
  let eD : Module.Dual ℝ (compactlySupportedDeRhamCohomology I ↥(⨆ i, U i) l) ≃ₗ[ℝ]
      ∀ i, Module.Dual ℝ (compactlySupportedDeRhamCohomology I ↥(U i) l) :=
    e₂.symm.dualMap.trans (dualDirectSumEquivPiDual _)
  let piP : (∀ i, deRhamCohomology I ↥(U i) k) →
      ∀ i, Module.Dual ℝ (compactlySupportedDeRhamCohomology I ↥(U i) l) :=
    fun f i ↦ poincarePairing I ↥(U i) (o.restrict (U i)) (f i)
  have hcomm : (eD : _ → _) ∘ poincarePairing I ↥(⨆ i, U i) (o.restrict (⨆ i, U i)) =
      piP ∘ e₁ := by
    funext c; funext i; ext d
    simp only [Function.comp_apply, eD, LinearEquiv.trans_apply, dualDirectSumEquivPiDual_apply,
      LinearEquiv.dualMap_apply, piP, e₁, e₂,
      csDeRhamISupEquivOfDisjoint_symm_lof, deRhamCohomologyISupEquivOfDisjoint_apply]
    exact (poincarePairing_map_eq_extendByZero o (le_iSup U i) c d).symm
  have hpi : Function.Bijective piP := by
    refine ⟨fun f g h ↦ funext fun i ↦ (hbij i).1 (congrFun h i), fun ψ ↦ ?_⟩
    choose f hf using fun i ↦ (hbij i).2 (ψ i)
    exact ⟨f, funext hf⟩
  have hcomp : Function.Bijective ((eD : _ → _) ∘
      poincarePairing I ↥(⨆ i, U i) (o.restrict (⨆ i, U i))) := by
    rw [hcomm]
    exact hpi.comp e₁.bijective
  exact (EquivLike.comp_bijective _ eD).mp hcomp

/-- When a pairwise-disjoint family `U : ι → Opens M` covers `M` (`⨆ i, U i = ⊤`), bijectivity
of the Poincaré pairing on every `U i` implies bijectivity on `M`. -/
theorem poincarePairing_bijective_of_disjoint {ι : Type*} {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤)
    (hbij : ∀ i, let _ := sigmaCompactSpace_opens I (U i)
      Function.Bijective (poincarePairing I ↥(U i) (o.restrict (U i)))) :
    Function.Bijective (poincarePairing I M o) := by
  let _ := sigmaCompactSpace_opens I (⨆ i, U i)
  have hiSup := poincarePairing_bijective_iSup_of_disjoint o U hU hbij
  let Φ : ↥(⨆ i, U i) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop (⨆ i, U i) htop
  have hΦ : ∀ x : ↥(⨆ i, U i), (o.restrict (⨆ i, U i)).IsOrientationPreservingAt o Φ x :=
    fun x ↦ by
      rw [Diffeomorph.coe_ofTop]
      exact Manifold.Orientation.isOrientationPreservingAt_restrict o (⨆ i, U i) x
  exact (poincarePairing_bijective_iff_of_isOrientationPreserving (o.restrict (⨆ i, U i)) o Φ hΦ).mp
    hiSup

end DisjointUnion

/-! ### Noncompact Poincaré duality and `ℤ`-graded duality -/

section MainTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem poincare_opens_sup_closure {U V : Opens M}
    (hU : let _ := sigmaCompactSpace_opens I U
      ∀ (k l : ℕ) (o : Manifold.Orientation I ↥U (Fin (k + l))),
        Function.Bijective (poincarePairing I ↥U o))
    (hV : let _ := sigmaCompactSpace_opens I V
      ∀ (k l : ℕ) (o : Manifold.Orientation I ↥V (Fin (k + l))),
        Function.Bijective (poincarePairing I ↥V o))
    (hUV : let _ := sigmaCompactSpace_opens I (U ⊓ V)
      ∀ (k l : ℕ) (o : Manifold.Orientation I ↥(U ⊓ V) (Fin (k + l))),
        Function.Bijective (poincarePairing I ↥(U ⊓ V) o)) :
    let _ := sigmaCompactSpace_opens I (U ⊔ V)
    ∀ (k l : ℕ) (o : Manifold.Orientation I ↥(U ⊔ V) (Fin (k + l))),
      Function.Bijective (poincarePairing I ↥(U ⊔ V) o) := by
  let _ := sigmaCompactSpace_opens I U
  let _ := sigmaCompactSpace_opens I V
  let _ := sigmaCompactSpace_opens I (U ⊓ V)
  dsimp only
  intro k l o
  let W := U ⊔ V
  let _ : SigmaCompactSpace W := sigmaCompactSpace_opens I W
  let U' : Opens W := opensComapSubtype W U
  let V' : Opens W := opensComapSubtype W V
  let _ := sigmaCompactSpace_opens I U'
  let _ := sigmaCompactSpace_opens I V'
  let _ := sigmaCompactSpace_opens I (U' ⊓ V')
  have htop : U' ⊔ V' = ⊤ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦
      (Opens.mem_sup.mp x.property).imp (mem_opensComapSubtype W U x).mpr
        (mem_opensComapSubtype W V x).mpr⟩
  refine poincarePairing_bijective_of_sup_eq_top (I := I) (M := W) o htop ?_ ?_ ?_
  · intro a b _
    exact poincarePairing_bijective_of_diffeomorph
      (opensSubtypeEquiv (I := I) (le_sup_left : U ≤ W)).symm (hU a b) _
  · intro a b _
    exact poincarePairing_bijective_of_diffeomorph
      (opensSubtypeEquiv (I := I) (le_sup_right : V ≤ W)).symm (hV a b) _
  · intro a b _
    have hUV_eq : U' ⊓ V' = opensComapSubtype W (U ⊓ V) := by
      ext x
      exact ⟨fun ⟨h1, h2⟩ ↦ (mem_opensComapSubtype W (U ⊓ V) x).mpr
          ⟨(mem_opensComapSubtype W U x).mp h1, (mem_opensComapSubtype W V x).mp h2⟩,
        fun h ↦ let ⟨h1, h2⟩ := (mem_opensComapSubtype W (U ⊓ V) x).mp h
          ⟨(mem_opensComapSubtype W U x).mpr h1, (mem_opensComapSubtype W V x).mpr h2⟩⟩
    let eEq : ↥(U' ⊓ V') ≃ₘ⟮I, I⟯ ↥(opensComapSubtype W (U ⊓ V)) :=
      hUV_eq ▸ Diffeomorph.refl I ↥(U' ⊓ V') ∞
    have heq : ↥(U' ⊓ V') ≃ₘ⟮I, I⟯ ↥(U ⊓ V) :=
      eEq.trans (opensSubtypeEquiv (I := I) (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).symm
    exact poincarePairing_bijective_of_diffeomorph heq (hUV a b) _

private theorem poincare_opens_iSup_closure {U : ℕ → Opens M}
    (hUd : Pairwise (Disjoint on U))
    (hU : ∀ m, let _ := sigmaCompactSpace_opens I (U m)
      ∀ (k l : ℕ) (o : Manifold.Orientation I ↥(U m) (Fin (k + l))),
        Function.Bijective (poincarePairing I ↥(U m) o)) :
    let _ := sigmaCompactSpace_opens I (⨆ m, U m)
    ∀ (k l : ℕ) (o : Manifold.Orientation I ↥(⨆ m, U m) (Fin (k + l))),
      Function.Bijective (poincarePairing I ↥(⨆ m, U m) o) := by
  dsimp only
  intro k l o
  let W := ⨆ m, U m
  let _ : SigmaCompactSpace W := sigmaCompactSpace_opens I W
  let U' (m : ℕ) : Opens W := opensComapSubtype W (U m)
  have hUd' : Pairwise (Disjoint on U') := fun i j hij ↦ by
    rw [Function.onFun, disjoint_iff]
    ext x
    simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have hbot : (x : M) ∈ (U i ⊓ U j : Opens M) :=
      ⟨(mem_opensComapSubtype W (U i) x).mp h1, (mem_opensComapSubtype W (U j) x).mp h2⟩
    rw [(hUd hij).eq_bot] at hbot
    exact hbot
  have htop : ⨆ m, U' m = ⊤ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨m, hm⟩ := Opens.mem_iSup.mp x.property
    exact Opens.mem_iSup.mpr ⟨m, (mem_opensComapSubtype W (U m) x).mpr hm⟩
  refine poincarePairing_bijective_of_disjoint (I := I) (M := W) o U' hUd' htop fun m ↦ ?_
  let _ := sigmaCompactSpace_opens I (U m)
  let _ := sigmaCompactSpace_opens I (U' m)
  exact poincarePairing_bijective_of_diffeomorph
    (opensSubtypeEquiv (I := I) (le_iSup U m)).symm (hU m k l) _

/-- **Noncompact Poincaré duality.** For any oriented, boundaryless, Hausdorff, σ-compact,
finite-dimensional `C^∞` manifold `M` of dimension `k + l`, the Poincaré pairing
`H^k_dR(M) → Module.Dual ℝ (H^l_c(M))` is bijective. -/
theorem poincarePairing_bijective {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l))) :
    Function.Bijective (poincarePairing I M o) := by
  let E₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let I₀ := 𝓘(ℝ, E₀)
  let P₀ : Opens E₀ → Prop := fun W ↦
    let _ := sigmaCompactSpace_opens I₀ W
    ∀ (a b : ℕ) (oW : Manifold.Orientation I₀ ↥W (Fin (a + b))),
      Function.Bijective (poincarePairing I₀ ↥W oW)
  let P : Opens M → Prop := fun Ω ↦
    let _ := sigmaCompactSpace_opens I Ω
    ∀ (a b : ℕ) (oΩ : Manifold.Orientation I ↥Ω (Fin (a + b))),
      Function.Bijective (poincarePairing I ↥Ω oΩ)
  have htop : P ⊤ := opens_bootstrap_of_euclideanSpace I P₀ P
    (by
      let _ := sigmaCompactSpace_opens I₀ (⊥ : Opens E₀)
      have : IsEmpty (⊥ : Opens E₀) := ⟨fun x ↦ x.property⟩
      exact fun _ _ o' ↦ poincarePairing_bijective_of_isEmpty o')
    (by
      let _ := sigmaCompactSpace_opens I₀ (⊤ : Opens E₀)
      exact fun a b o' ↦ poincarePairing_bijective_of_diffeomorph
        (Diffeomorph.ofTop (⊤ : Opens E₀) rfl)
        (fun oE ↦ poincarePairing_bijective_normedSpace oE) o')
    (fun U V ⟨Φ⟩ hV a b oU ↦ by
      let _ := sigmaCompactSpace_opens I₀ U
      let _ := sigmaCompactSpace_opens I₀ V
      exact poincarePairing_bijective_of_diffeomorph Φ (hV a b) oU)
    (fun _ _ hU hV hUV ↦ poincare_opens_sup_closure hU hV hUV)
    (fun _ hUd hU ↦ poincare_opens_iSup_closure hUd hU)
    (by
      let _ := sigmaCompactSpace_opens I (⊥ : Opens M)
      have : IsEmpty (⊥ : Opens M) := ⟨fun x ↦ x.property⟩
      exact fun _ _ o' ↦ poincarePairing_bijective_of_isEmpty o')
    (fun U W ⟨Φ⟩ hW a b oU ↦ by
      let _ := sigmaCompactSpace_opens I U
      let _ := sigmaCompactSpace_opens I₀ W
      exact poincarePairing_bijective_of_diffeomorph Φ (hW a b) oU)
    (fun _ _ hU hV hUV ↦ poincare_opens_sup_closure hU hV hUV)
    (fun _ hUd hU ↦ poincare_opens_iSup_closure hUd hU) ⊤
  let _ := sigmaCompactSpace_opens I (⊤ : Opens M)
  exact poincarePairing_bijective_of_diffeomorph
    (Diffeomorph.ofTop (⊤ : Opens M) rfl).symm (htop k l) o

/-- **Noncompact Poincaré duality linear equivalence**
`H^k_dR(M) ≃ₗ[ℝ] Module.Dual ℝ (H^l_c(M))` for complementary degrees `k + l = dim M`. -/
def poincareDualityEquiv {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l))) :
    deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (compactlySupportedDeRhamCohomology I M l) :=
  LinearEquiv.ofBijective (poincarePairing I M o) (poincarePairing_bijective o)

@[simp]
theorem poincareDualityEquiv_apply {k l : ℕ} (o : Manifold.Orientation I M (Fin (k + l)))
    (c : deRhamCohomology I M k) :
    poincareDualityEquiv o c = poincarePairing I M o c := by
  rw [poincareDualityEquiv, LinearEquiv.ofBijective_apply]

end MainTheorems

/-! ### `ℤ`-graded de Rham cohomology and Poincaré duality -/

section IntGraded

section IntDefs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- `ℤ`-graded de Rham cohomology: `H^m_dR(M)` for `k = m : ℕ` and the zero vector space `PUnit`
for `k < 0`. -/
@[expose] def deRhamCohomologyInt (k : ℤ) : Type _ :=
  match k with
  | Int.ofNat m => deRhamCohomology I M m
  | Int.negSucc _ => PUnit

instance instAddCommGroupDeRhamCohomologyInt (k : ℤ) :
    AddCommGroup (deRhamCohomologyInt I M k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (AddCommGroup (deRhamCohomology I M _))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

instance instModuleDeRhamCohomologyInt (k : ℤ) :
    Module ℝ (deRhamCohomologyInt I M k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (Module ℝ (deRhamCohomology I M _))
  | Int.negSucc _ => inferInstanceAs (Module ℝ PUnit)

/-- `ℤ`-graded compactly supported de Rham cohomology: `H^m_c(M)` for `k = m : ℕ` and the zero
vector space `PUnit` for `k < 0`. -/
@[expose] def csDeRhamCohomologyInt (k : ℤ) : Type _ :=
  match k with
  | Int.ofNat m => compactlySupportedDeRhamCohomology I M m
  | Int.negSucc _ => PUnit

instance instAddCommGroupCsDeRhamCohomologyInt (k : ℤ) :
    AddCommGroup (csDeRhamCohomologyInt I M k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (AddCommGroup (compactlySupportedDeRhamCohomology I M _))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

instance instModuleCsDeRhamCohomologyInt (k : ℤ) :
    Module ℝ (csDeRhamCohomologyInt I M k) :=
  match k with
  | Int.ofNat _ => inferInstanceAs (Module ℝ (compactlySupportedDeRhamCohomology I M _))
  | Int.negSucc _ => inferInstanceAs (Module ℝ PUnit)

private def csDeRhamCohomologyIntCast {a b : ℤ} (h : a = b) :
    csDeRhamCohomologyInt I M a ≃ₗ[ℝ] csDeRhamCohomologyInt I M b :=
  LinearEquiv.cast (R := ℝ) (M := fun q ↦ csDeRhamCohomologyInt I M q) h

end IntDefs

private def linearEquivOfSubsingleton {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Subsingleton V] [Subsingleton W] : V ≃ₗ[ℝ] W where
  toFun _ := 0
  invFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  map_smul' _ _ := (smul_zero _).symm
  left_inv x := Subsingleton.elim 0 x
  right_inv y := Subsingleton.elim 0 y

section IntDuality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **`ℤ`-graded Poincaré duality.** For every `k : ℤ` and any oriented, boundaryless, Hausdorff,
σ-compact, finite-dimensional `C^∞` `n`-manifold `M`,
`H^k_dR(M) ≃ₗ[ℝ] Module.Dual ℝ (H^{n - k}_c(M))`. -/
def poincareDualityEquivInt {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℤ) :
    deRhamCohomologyInt I M k ≃ₗ[ℝ] Module.Dual ℝ (csDeRhamCohomologyInt I M ((n : ℤ) - k)) := by
  cases k with
  | ofNat m =>
    by_cases hmn : m ≤ n
    · have hsub : (n : ℤ) - Int.ofNat m = Int.ofNat (n - m) := by
        change (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ)
        omega
      have hadd : n = m + (n - m) := by omega
      have e₁ : deRhamCohomologyInt I M (Int.ofNat m) ≃ₗ[ℝ]
          Module.Dual ℝ (csDeRhamCohomologyInt I M (Int.ofNat (n - m))) :=
        poincareDualityEquiv (o.reindex (finCongr hadd))
      exact e₁.trans (csDeRhamCohomologyIntCast I M hsub).dualMap
    · have hlt : Module.finrank ℝ E < m := by
        have hcard := o.card_eq
        simp only [Fintype.card_fin] at hcard
        omega
      have : Subsingleton (deRhamCohomologyInt I M (Int.ofNat m)) :=
        subsingleton_deRhamCohomology_of_finrank_lt I M hlt
      have hsub : (n : ℤ) - Int.ofNat m = Int.negSucc (m - n - 1) := by
        rw [Int.negSucc_eq]
        change (n : ℤ) - (m : ℤ) = -(((m - n - 1 : ℕ) : ℤ) + 1)
        omega
      have hcs : Subsingleton (csDeRhamCohomologyInt I M ((n : ℤ) - Int.ofNat m)) := by
        rw [hsub]
        change Subsingleton PUnit
        infer_instance
      have : Subsingleton (Module.Dual ℝ (csDeRhamCohomologyInt I M ((n : ℤ) - Int.ofNat m))) :=
        subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun y ↦ by
          rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
      exact linearEquivOfSubsingleton
  | negSucc m =>
    have : Subsingleton (deRhamCohomologyInt I M (Int.negSucc m)) := by
      change Subsingleton PUnit
      infer_instance
    have hsub : (n : ℤ) - Int.negSucc m = Int.ofNat (n + m + 1) := by
      rw [Int.negSucc_eq]
      change (n : ℤ) - -(m + 1 : ℤ) = ((n + m + 1 : ℕ) : ℤ)
      omega
    have hlt : Module.finrank ℝ E < n + m + 1 := by
      have hcard := o.card_eq
      simp only [Fintype.card_fin] at hcard
      omega
    have hcs : Subsingleton (csDeRhamCohomologyInt I M ((n : ℤ) - Int.negSucc m)) := by
      rw [hsub]
      exact subsingleton_compactlySupportedDeRhamCohomology_of_finrank_lt I M hlt
    have : Subsingleton (Module.Dual ℝ (csDeRhamCohomologyInt I M ((n : ℤ) - Int.negSucc m))) :=
      subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun y ↦ by
        rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
    exact linearEquivOfSubsingleton

end IntDuality

end IntGraded

end Manifold.DeRham
