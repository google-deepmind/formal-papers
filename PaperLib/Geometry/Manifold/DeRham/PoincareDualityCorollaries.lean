/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.PoincareDuality
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Compact Poincaré Duality, Top-Degree Cohomology, Finite-Dimensionality, and Sharp Reverse Failure

This module derives the principal consequences of noncompact Poincaré duality
(`PaperLib.Geometry.Manifold.DeRham.PoincareDuality`) under standard Lean axioms:

* top-degree de Rham cohomology `H^n_dR(M) ≃ₗ[ℝ] ℝ` via integration on compact connected oriented
  boundaryless `n`-manifolds (building on
  `TauCeti.compactlySupportedDeRhamCohomologyIntegralEquiv`);
* compact Poincaré duality `H^k_dR(M) ≃ₗ[ℝ] Module.Dual ℝ (H^l_dR(M))` (`k + l = dim M`),
  finite-dimensionality of `H^k_dR(M)` in every degree via double duality and the Erdős–Kaplansky
  theorem, and equality of complementary Betti numbers `dim_ℝ H^k_dR(M) = dim_ℝ H^l_dR(M)`;
* the sharp counterexample on the countable disjoint union `Σ m : ℕ, E`, showing that the reverse
  Poincaré duality map `H^n_c(Σ m, E) → Module.Dual ℝ (H^0_dR(Σ m, E))` is injective but not
  surjective.

## Main declarations

* `Manifold.DeRham.deRhamTopEquivOfCompactConnected`,
  `Manifold.DeRham.deRhamTopEquivOfCompactConnected_toDeRhamCohomology`: top-degree cohomology
  of compact connected oriented manifolds.
* `Manifold.DeRham.poincareDualityCompactEquiv`,
  `Manifold.DeRham.poincareDualityCompactEquiv_toDeRhamCohomology`,
  `Manifold.DeRham.poincareDualityCompactEquiv_mk`,
  `Manifold.DeRham.finiteDimensional_of_compact_oriented`,
  `Manifold.DeRham.finrank_deRhamCohomology_eq_complementary`: compact Poincaré duality,
  finite-dimensionality, and Betti number symmetry.
* `Manifold.DeRham.sigmaConstOrientation`,
  `Manifold.DeRham.isOrientationPreservingAt_sigmaMk_sigmaConstOrientation`,
  `Manifold.DeRham.reversePoincareDuality_injective_sigma`,
  `Manifold.DeRham.reversePoincareDuality_not_surjective_sigma`: sharp failure of reverse Poincaré
  duality on `Σ m : ℕ, E`.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold DirectSum

namespace Manifold.DeRham

open TauCeti

/-! ### Top cohomology, compact Poincaré duality, finite-dimensionality, and Betti symmetry -/

private theorem module_finite_of_equiv_dual_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V ≃ₗ[ℝ] Module.Dual ℝ (Module.Dual ℝ V)) : Module.Finite ℝ V := by
  rw [← Module.rank_lt_aleph0_iff]
  by_contra! hinf
  have h₁ : Cardinal.lift.{0} (Module.rank ℝ V) < Module.rank ℝ (Module.Dual ℝ V) :=
    lift_rank_lt_rank_dual hinf
  have hinf' : Cardinal.aleph0 ≤ Module.rank ℝ (Module.Dual ℝ V) :=
    le_trans (by simpa using hinf) h₁.le
  have h₂ : Cardinal.lift.{0} (Module.rank ℝ (Module.Dual ℝ V)) <
      Module.rank ℝ (Module.Dual ℝ (Module.Dual ℝ V)) :=
    lift_rank_lt_rank_dual hinf'
  rw [Cardinal.lift_id'] at h₁ h₂
  have hlt : Module.rank ℝ V < Module.rank ℝ (Module.Dual ℝ (Module.Dual ℝ V)) :=
    lt_trans h₁ h₂
  exact lt_irrefl _ (e.rank_eq ▸ hlt)

section CompactDuality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Top de Rham cohomology of a compact connected oriented manifold.** On a compact, connected,
oriented, boundaryless, Hausdorff, finite-dimensional `C^∞` `n`-manifold `M`,
`H^n_dR(M) ≃ₗ[ℝ] ℝ`. -/
def deRhamTopEquivOfCompactConnected [ConnectedSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) :
    deRhamCohomology I M n ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M n)
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I n)).symm.trans
    (compactlySupportedDeRhamCohomologyIntegralEquiv o)

@[simp]
theorem deRhamTopEquivOfCompactConnected_toDeRhamCohomology [ConnectedSpace M]
    {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (c : compactlySupportedDeRhamCohomology I M n) :
    deRhamTopEquivOfCompactConnected o
        (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M n c) =
      compactlySupportedDeRhamCohomology.integral o c := by
  rw [deRhamTopEquivOfCompactConnected, LinearEquiv.trans_apply,
    compactlySupportedDeRhamCohomologyIntegralEquiv_apply]
  congr 1
  exact (LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M n)
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I n)).symm_apply_apply c

/-- **Compact Poincaré duality.** For a compact, oriented, boundaryless, Hausdorff,
finite-dimensional `C^∞` manifold `M` of dimension `k + l`, the Poincaré pairing identifies
`H^k_dR(M)` with the algebraic dual of `H^l_dR(M)`. -/
def poincareDualityCompactEquiv {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) :
    deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (deRhamCohomology I M l) :=
  (poincareDualityEquiv o).trans
    (LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l)
      (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I l)).symm.dualMap

@[simp]
theorem poincareDualityCompactEquiv_toDeRhamCohomology {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (c : deRhamCohomology I M k)
    (d : compactlySupportedDeRhamCohomology I M l) :
    poincareDualityCompactEquiv o c
        (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l d) =
      poincarePairing I M o c d := by
  rw [poincareDualityCompactEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    poincareDualityEquiv_apply]
  congr 1
  exact (LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l)
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I l)).symm_apply_apply d

theorem poincareDualityCompactEquiv_mk {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l)))
    (φ : closedForms I M k) (ψ : closedForms I M l) :
    poincareDualityCompactEquiv o (deRhamCohomology.mk I k φ) (deRhamCohomology.mk I l ψ) =
      integralTopForm o (RoughForm.wedge φ.val.val ψ.val.val) := by
  let ψc : compactlySupportedClosedForms I M l :=
    ⟨ψ.val, (mem_compactlySupportedClosedForms I).mpr
      ⟨by rw [compactlySupportedForms_eq_top]; trivial, ψ.property⟩⟩
  have hψ : compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l
      (compactlySupportedDeRhamCohomology.mk I l ψc) = deRhamCohomology.mk I l ψ :=
    compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk I l ψc
  rw [← hψ, poincareDualityCompactEquiv_toDeRhamCohomology, poincarePairing_mk]

/-- **Finite-dimensionality of de Rham cohomology on compact oriented manifolds.** Every compact,
oriented, boundaryless, Hausdorff, finite-dimensional `C^∞` manifold has finite-dimensional
de Rham cohomology in every degree `k : ℕ`, deduced from double Poincaré duality and the
Erdős–Kaplansky theorem. -/
theorem finiteDimensional_of_compact_oriented {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) (k : ℕ) :
    Module.Finite ℝ (deRhamCohomology I M k) := by
  by_cases hkn : k ≤ n
  · let l := n - k
    have hkl : n = k + l := by omega
    have hlk : n = l + k := by omega
    let e₁ := poincareDualityCompactEquiv (o.reindex (finCongr hkl))
    let e₂ := poincareDualityCompactEquiv (o.reindex (finCongr hlk))
    exact module_finite_of_equiv_dual_dual (e₁.trans e₂.symm.dualMap)
  · have : Subsingleton (deRhamCohomology I M k) :=
      subsingleton_deRhamCohomology_of_finrank_lt I M (by
        have hcard := o.card_eq
        simp only [Fintype.card_fin] at hcard
        omega)
    exact inferInstance

/-- **Symmetry of Betti numbers.** On a compact, oriented, boundaryless, Hausdorff,
finite-dimensional `C^∞` manifold of dimension `k + l`,
`dim_ℝ H^k_dR(M) = dim_ℝ H^l_dR(M)`. -/
theorem finrank_deRhamCohomology_eq_complementary {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) :
    Module.finrank ℝ (deRhamCohomology I M k) = Module.finrank ℝ (deRhamCohomology I M l) := by
  have : Module.Finite ℝ (deRhamCohomology I M l) :=
    finiteDimensional_of_compact_oriented (o.reindex (finCongr (Nat.add_comm k l))) l
  exact (poincareDualityCompactEquiv o).finrank_eq.trans Subspace.dual_finrank_eq

end CompactDuality

/-! ### Sharp failure of the reverse Poincaré duality map on `Σ m : ℕ, E` -/

section ReverseDualFailure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_sigmaSnd :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (Sigma.snd : (Σ _ : ℕ, E) → E) :=
  contMDiff_sigma_iff.mpr fun _ ↦ contMDiff_id

omit [FiniteDimensional ℝ E] in
private theorem isInvertible_mfderiv_sigmaSnd (p : Σ _ : ℕ, E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.snd : (Σ _ : ℕ, E) → E) p).IsInvertible := by
  rcases p with ⟨m, x⟩
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.snd : (Σ _ : ℕ, E) → E) ⟨m, x⟩)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.mk (β := fun _ : ℕ ↦ E) m) x) ?_ ?_, rfl⟩
  · have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) x
      ((contMDiff_sigmaSnd (E := E)).mdifferentiable one_ne_zero ⟨m, x⟩)
      ((contMDiff_sigmaMk (I := 𝓘(ℝ, E)) (M := fun _ : ℕ ↦ E) (n := ∞) m).mdifferentiable
        (by simp) x)
    have hid : (Sigma.snd : (Σ _ : ℕ, E) → E) ∘ Sigma.mk (β := fun _ : ℕ ↦ E) m = id := rfl
    rw [hid, mfderiv_id] at hcomp
    exact hcomp.symm
  · have hev : ((Sigma.mk (β := fun _ : ℕ ↦ E) m) ∘ Sigma.snd) =ᶠ[𝓝 ⟨m, x⟩] id := by
      filter_upwards [IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds ⟨x, rfl⟩] with q ⟨y, hq⟩
      subst hq; rfl
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
      (⟨m, x⟩ : Σ _ : ℕ, E)
      ((contMDiff_sigmaMk (I := 𝓘(ℝ, E)) (M := fun _ : ℕ ↦ E) (n := ∞) m).mdifferentiable
        (by simp) x)
      ((contMDiff_sigmaSnd (E := E)).mdifferentiable one_ne_zero ⟨m, x⟩)
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    exact hcomp.symm

/-- Constant orientation on the countable disjoint union `Σ m : ℕ, E` pulled back from an
orientation `o` on `E` along the projection `Sigma.snd`. -/
def sigmaConstOrientation {ι : Type*} [Fintype ι]
    (o : Manifold.Orientation 𝓘(ℝ, E) E ι) :
    Manifold.Orientation 𝓘(ℝ, E) (Σ _ : ℕ, E) ι :=
  o.pullback (contMDiff_sigmaSnd (E := E)) (isInvertible_mfderiv_sigmaSnd (E := E)) o.card_eq

/-- Each summand inclusion `Sigma.mk m : E → Σ _ : ℕ, E` preserves orientation with respect to
`sigmaConstOrientation o`. -/
theorem isOrientationPreservingAt_sigmaMk_sigmaConstOrientation {ι : Type*} [Fintype ι]
    (o : Manifold.Orientation 𝓘(ℝ, E) E ι) (m : ℕ) (x : E) :
    o.IsOrientationPreservingAt (sigmaConstOrientation o)
      (Sigma.mk (β := fun _ : ℕ ↦ E) m) x := by
  have hps : (sigmaConstOrientation o).IsOrientationPreservingAt o
      (Sigma.snd : (Σ _ : ℕ, E) → E) ⟨m, x⟩ := by
    rw [sigmaConstOrientation]
    exact Manifold.Orientation.isOrientationPreservingAt_pullback o
      (contMDiff_sigmaSnd (E := E)) (isInvertible_mfderiv_sigmaSnd (E := E)) o.card_eq ⟨m, x⟩
  exact hps.of_comp (Manifold.Orientation.isOrientationPreservingAt_id o x)
    ((contMDiff_sigmaMk (I := 𝓘(ℝ, E)) (M := fun _ : ℕ ↦ E) (n := ∞) m).mdifferentiable
      (by simp) x)

private theorem poincarePairing_sigma_extendByZero {k l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) E (Fin (k + l))) (m : ℕ)
    (c : deRhamCohomology 𝓘(ℝ, E) (Σ _ : ℕ, E) k)
    (d : compactlySupportedDeRhamCohomology 𝓘(ℝ, E) E l) :
    poincarePairing 𝓘(ℝ, E) (Σ _ : ℕ, E) (sigmaConstOrientation o) c
        (csDeRhamExtendByZeroSigma (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) l m d) =
      poincarePairing 𝓘(ℝ, E) E o
        (deRhamCohomology.map (Sigma.mk (β := fun _ : ℕ ↦ E) m)
          (contMDiff_sigmaMk (M := fun _ : ℕ ↦ E) m) k c) d := by
  classical
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ, E) k c
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective 𝓘(ℝ, E) l d
  rw [csDeRhamExtendByZeroSigma_mk, deRhamCohomology.map_mk, poincarePairing_mk,
    poincarePairing_mk, closedForms.coe_mpullback]
  let extψ := csClosedFormsExtendByZeroSigma (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) l m ψ
  have h2 : extψ.val = (smoothFormSigmaEquiv (I := 𝓘(ℝ, E)) ℝ (fun _ : ℕ ↦ E) l).symm
      (Pi.single (M := fun _ : ℕ ↦ SmoothForm 𝓘(ℝ, E) E ℝ l) m ψ.val) :=
    coe_csClosedFormsExtendByZeroSigma (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) l m ψ
  have hpull : TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.mk (β := fun _ : ℕ ↦ E) m)
      (RoughForm.wedge φ.val.val extψ.val.val) =
      RoughForm.wedge
        (SmoothForm.mpullback (Sigma.mk (β := fun _ : ℕ ↦ E) m)
          (contMDiff_sigmaMk (M := fun _ : ℕ ↦ E) m) φ.val).val
        ψ.val.val := by
    rw [mpullback_wedge, SmoothForm.coe_mpullback]
    congr 1
    have h := mpullback_sigmaMk_smoothFormSigmaEquiv_symm (I := 𝓘(ℝ, E)) (F := ℝ)
      (M := fun _ : ℕ ↦ E) (Pi.single (M := fun _ : ℕ ↦ SmoothForm 𝓘(ℝ, E) E ℝ l) m ψ.val) m
    rw [Pi.single_eq_same] at h
    have hcoe : (SmoothForm.mpullback (Sigma.mk (β := fun _ : ℕ ↦ E) m)
        (contMDiff_sigmaMk (M := fun _ : ℕ ↦ E) m) extψ.val).val =
        TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.mk (β := fun _ : ℕ ↦ E) m) extψ.val.val :=
      SmoothForm.coe_mpullback _ _ _
    rw [← hcoe, h2, h]
  have hsupp : _root_.tsupport (α := E [⋀^Fin (k + l)]→L[ℝ] ℝ)
      (RoughForm.wedge φ.val.val extψ.val.val) ⊆ Set.range (Sigma.mk (β := fun _ : ℕ ↦ E) m) := by
    rintro ⟨j, y⟩ hy
    have hji : j = m := by
      by_contra hne
      refine absurd hy (_root_.notMem_tsupport_iff_eventuallyEq.mpr ?_)
      filter_upwards [IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds ⟨y, rfl⟩] with q ⟨z, hq⟩
      subst hq
      have h0 := mpullback_sigmaMk_smoothFormSigmaEquiv_symm (I := 𝓘(ℝ, E)) (F := ℝ)
        (M := fun _ : ℕ ↦ E) (Pi.single (M := fun _ : ℕ ↦ SmoothForm 𝓘(ℝ, E) E ℝ l) m ψ.val) j
      rw [Pi.single_eq_of_ne hne] at h0
      have hpt := congrFun (congrArg Subtype.val h0) z
      rw [SmoothForm.coe_mpullback, ← h2] at hpt
      have hmp : TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.mk (β := fun _ : ℕ ↦ E) j)
          extψ.val.val z = 0 := hpt
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
        (⟨j, z⟩ : Σ _ : ℕ, E)
        ((contMDiff_sigmaMk (I := 𝓘(ℝ, E)) (M := fun _ : ℕ ↦ E) (n := ∞) j).mdifferentiable
          (by simp) z)
        ((contMDiff_sigmaSnd (E := E)).mdifferentiable one_ne_zero ⟨j, z⟩)
      have hev : ((Sigma.mk (β := fun _ : ℕ ↦ E) j) ∘ Sigma.snd) =ᶠ[𝓝 ⟨j, z⟩] id := by
        filter_upwards [IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds ⟨z, rfl⟩] with p ⟨u, hp⟩
        subst hp; rfl
      rw [hev.mfderiv_eq, mfderiv_id] at hcomp
      have hext0 : extψ.val.val ⟨j, z⟩ = 0 := by
        ext v
        have hval := DFunLike.congr_fun hmp
          (fun r ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.snd : (Σ _ : ℕ, E) → E) ⟨j, z⟩ (v r))
        rw [TauCeti.mpullback_apply] at hval
        have harg : (fun r ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.mk (β := fun _ : ℕ ↦ E) j) z
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Sigma.snd : (Σ _ : ℕ, E) → E) ⟨j, z⟩ (v r))) = v := by
          funext r
          exact (DFunLike.congr_fun hcomp (v r)).symm
        rw [harg] at hval
        exact hval
      ext v
      rw [RoughForm.wedge_apply, hext0]
      simp
      rfl
    subst hji
    exact ⟨y, rfl⟩
  rw [← hpull]
  exact (IsOpenEmbedding.sigmaMk.integralTopForm_mpullback_of_isOrientationPreservingAt
    (fun x ↦ isOrientationPreservingAt_sigmaMk_sigmaConstOrientation o m x) hsupp).symm

private theorem poincarePairing_sigma_zero_top_eval {n : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) E (Fin (0 + n))) :
    ∃ (e₀ : deRhamCohomology 𝓘(ℝ, E) (Σ _ : ℕ, E) 0 ≃ₗ[ℝ] (ℕ → ℝ))
      (eₙ : compactlySupportedDeRhamCohomology 𝓘(ℝ, E) (Σ _ : ℕ, E) n ≃ₗ[ℝ]
        (⨁ _ : ℕ, ℝ)),
      ∀ (c : deRhamCohomology 𝓘(ℝ, E) (Σ _ : ℕ, E) 0)
        (d : compactlySupportedDeRhamCohomology 𝓘(ℝ, E) (Σ _ : ℕ, E) n),
        poincarePairing 𝓘(ℝ, E) (Σ _ : ℕ, E) (sigmaConstOrientation o) c d =
          ∑ m ∈ (eₙ d).support, e₀ c m * eₙ d m := by
  classical
  let o' : Manifold.Orientation 𝓘(ℝ, E) E (Fin n) := o.reindex (finCongr (zero_add n))
  let eConst : ℝ ≃ₗ[ℝ] deRhamCohomology 𝓘(ℝ, E) E 0 :=
    LinearEquiv.ofBijective (deRhamCohomology.const 𝓘(ℝ, E) E)
      ⟨deRhamCohomology.const_injective,
        fun c ↦ (deRhamCohomology.exists_eq_const c).imp fun _ h ↦ h.symm⟩
  let eInt : compactlySupportedDeRhamCohomology 𝓘(ℝ, E) E n ≃ₗ[ℝ] ℝ :=
    compactlySupportedDeRhamCohomologyIntegralEquiv o'
  let e₀ : deRhamCohomology 𝓘(ℝ, E) (Σ _ : ℕ, E) 0 ≃ₗ[ℝ] (ℕ → ℝ) :=
    (deRhamCohomologySigmaEquiv (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) 0).trans
      (LinearEquiv.piCongrRight fun _ ↦ eConst.symm)
  let eₙ : compactlySupportedDeRhamCohomology 𝓘(ℝ, E) (Σ _ : ℕ, E) n ≃ₗ[ℝ]
      (⨁ _ : ℕ, ℝ) :=
    (csDeRhamSigmaEquiv (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) n).trans
      (DirectSum.congrLinearEquiv fun _ ↦ eInt)
  refine ⟨e₀, eₙ, fun c d ↦ ?_⟩
  let u : ⨁ _ : ℕ, ℝ := eₙ d
  have hd : d = ∑ m ∈ u.support,
      csDeRhamExtendByZeroSigma (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) n m (eInt.symm (u m)) := by
    apply eₙ.injective
    rw [map_sum]
    change u = ∑ m ∈ u.support,
      DirectSum.congrLinearEquiv (fun _ ↦ eInt)
        (csDeRhamSigmaEquiv (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) n
          (csDeRhamExtendByZeroSigma (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) n m (eInt.symm (u m))))
    have hterm (m : ℕ) :
        DirectSum.congrLinearEquiv (fun _ ↦ eInt)
          (csDeRhamSigmaEquiv (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) n
            (csDeRhamExtendByZeroSigma (I := 𝓘(ℝ, E)) (fun _ : ℕ ↦ E) n m (eInt.symm (u m)))) =
          DFinsupp.single (β := fun _ : ℕ ↦ ℝ) m (u m) := by
      rw [← csDeRhamSigmaEquiv_symm_lof, LinearEquiv.apply_symm_apply]
      ext j
      change eInt ((DirectSum.lof ℝ ℕ (fun _ ↦ compactlySupportedDeRhamCohomology 𝓘(ℝ, E) E n) m
        (eInt.symm (u m))) j) = DFinsupp.single (β := fun _ : ℕ ↦ ℝ) m (u m) j
      rw [← DirectSum.single_eq_lof]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj]
    simp_rw [hterm]
    exact (DFinsupp.sum_single (f := u)).symm
  conv_lhs => rw [hd, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [poincarePairing_sigma_extendByZero]
  have hc : deRhamCohomology.map (Sigma.mk (β := fun _ : ℕ ↦ E) m)
        (contMDiff_sigmaMk (M := fun _ : ℕ ↦ E) m) 0 c =
      deRhamCohomology.const 𝓘(ℝ, E) E (e₀ c m) := by
    have h1 : e₀ c m = eConst.symm
        (deRhamCohomology.map (Sigma.mk (β := fun _ : ℕ ↦ E) m)
          (contMDiff_sigmaMk (M := fun _ : ℕ ↦ E) m) 0 c) := by
      simp [e₀]
    rw [h1]
    exact (eConst.apply_symm_apply _).symm
  rw [hc, poincarePairing_const, integral_compactlySupportedDeRhamCohomologyIntegralEquiv_symm]

/-- On `Σ m : ℕ, E`, the reverse Poincaré duality map
`H^n_c(Σ m, E) → Module.Dual ℝ (H^0_dR(Σ m, E))` is injective. -/
theorem reversePoincareDuality_injective_sigma {n : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) E (Fin (0 + n))) :
    Function.Injective
      (poincarePairing 𝓘(ℝ, E) (Σ _ : ℕ, E) (sigmaConstOrientation o)).flip := by
  classical
  obtain ⟨e₀, eₙ, heval⟩ := poincarePairing_sigma_zero_top_eval o
  refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ eₙ.injective ?_
  rw [map_zero]
  ext m
  have h := DFunLike.congr_fun hd (e₀.symm (Pi.single (M := fun _ : ℕ ↦ ℝ) m (1 : ℝ)))
  rw [LinearMap.flip_apply, LinearMap.zero_apply, heval] at h
  have hsum : ∑ j ∈ (eₙ d).support,
      e₀ (e₀.symm (Pi.single (M := fun _ : ℕ ↦ ℝ) m (1 : ℝ))) j * eₙ d j = eₙ d m := by
    simp only [LinearEquiv.apply_symm_apply]
    by_cases hm : m ∈ (eₙ d).support
    · rw [Finset.sum_eq_single m
        (fun j _ hjm ↦ by rw [Pi.single_eq_of_ne hjm, zero_mul])
        (fun h' ↦ absurd hm h'), Pi.single_eq_same, one_mul]
    · rw [Finset.sum_eq_zero (fun j hj ↦ by
        have hjm : j ≠ m := fun h' ↦ hm (h' ▸ hj)
        rw [Pi.single_eq_of_ne hjm, zero_mul])]
      exact (DFinsupp.notMem_support_iff.mp hm).symm
  exact hsum.symm.trans h

/-- **Sharp failure of reverse Poincaré duality.** On the noncompact manifold `Σ m : ℕ, E`
(with constant orientation `sigmaConstOrientation o`), the reverse Poincaré duality map
`H^n_c(Σ m, E) → Module.Dual ℝ (H^0_dR(Σ m, E))` is injective but not surjective. -/
theorem reversePoincareDuality_not_surjective_sigma {n : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) E (Fin (0 + n))) :
    Function.Injective
        (poincarePairing 𝓘(ℝ, E) (Σ _ : ℕ, E) (sigmaConstOrientation o)).flip ∧
      ¬Function.Surjective
        (poincarePairing 𝓘(ℝ, E) (Σ _ : ℕ, E) (sigmaConstOrientation o)).flip := by
  classical
  refine ⟨reversePoincareDuality_injective_sigma o, fun hsurj ↦ ?_⟩
  obtain ⟨e₀, eₙ, heval⟩ := poincarePairing_sigma_zero_top_eval o
  let W₀ : Submodule ℝ (ℕ → ℝ) :=
    LinearMap.range (DirectSum.coeFnLinearMap (ι := ℕ) (M := fun _ ↦ ℝ) ℝ)
  let ones : ℕ → ℝ := fun _ ↦ 1
  have hnot : ones ∉ W₀ := by
    rintro ⟨u, hu⟩
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset u.support
    have h0 : u m = 0 := DFinsupp.notMem_support_iff.mp hm
    have h1 : u m = 1 := congrFun hu m
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨Λ₀, hΛ₁, hW₀⟩ := Submodule.exists_le_ker_of_notMem hnot
  let Λ : Module.Dual ℝ (deRhamCohomology 𝓘(ℝ, E) (Σ _ : ℕ, E) 0) := Λ₀.comp e₀.toLinearMap
  obtain ⟨d, hd⟩ := hsurj Λ
  let s : Finset ℕ := (eₙ d).support
  let f : ℕ → ℝ := fun m ↦ if m ∈ s then 0 else 1
  have hdiff : ones - f ∈ W₀ := by
    refine ⟨∑ m ∈ s, DFinsupp.single (β := fun _ : ℕ ↦ ℝ) m (1 : ℝ), funext fun j ↦ ?_⟩
    change (∑ m ∈ s, DFinsupp.single (β := fun _ : ℕ ↦ ℝ) m (1 : ℝ)) j = ones j - f j
    rw [DirectSum.sum_apply]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single j (fun m _ hmj ↦ DFinsupp.single_eq_of_ne hmj.symm)
        (fun h' ↦ absurd hj h'), DFinsupp.single_eq_same]
      simp [ones, f, hj]
    · rw [Finset.sum_eq_zero fun m hm ↦ by
        have hjm : j ≠ m := fun h ↦ hj (h ▸ hm)
        exact DFinsupp.single_eq_of_ne hjm]
      simp [ones, f, hj]
  have hΛf : Λ₀ f = Λ₀ ones := by
    have h0 : Λ₀ (ones - f) = 0 := hW₀ hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hval := DFunLike.congr_fun hd (e₀.symm f)
  rw [LinearMap.flip_apply, heval] at hval
  have hlhs : ∑ m ∈ s, e₀ (e₀.symm f) m * eₙ d m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [f, hm]
  have hrhs : Λ (e₀.symm f) = Λ₀ ones := by
    change Λ₀ (e₀ (e₀.symm f)) = Λ₀ ones
    rw [e₀.apply_symm_apply, hΛf]
  exact hΛ₁ (hrhs.symm.trans (hval.symm.trans hlhs))

end ReverseDualFailure

end Manifold.DeRham
