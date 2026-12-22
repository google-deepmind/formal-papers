/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.SpaceTimeHierarchy

/-!
# Spatial Translation Pullback and Coordinate 2-Jet Decomposition in Parabolic Hölder Spaces

Establishes three textbook-general structural identities (under standard Lean axioms) for
parabolic Hölder spaces `HolderSpace α (slab (E := E) a b) F` and
`ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ` for arbitrary Hölder exponent
`α : ℝ≥0`:

1. Non-expansiveness of spatial translation pullback on `HolderSpace α (slab (E := E) a b) F`
   for any normed additive commutative group `E` and real normed space `F`.
2. Coordinate-basis expansion of `(0, jet4Of u y t)` in `EuclideanSpace ℝ (Fin n) × BootJet4 n`
   along the canonical value, gradient, and matrix-unit basis elements.
3. Commutation of spatial difference quotients
   `h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w)` with the `jet4Of` 2-jet map.

## Main declarations

* `PaperLib.Analysis.PDE.Parabolic.norm_compLipschitz_shift`:
  non-expansive spatial translation pullback in `HolderSpace α (slab (E := E) a b) F`.
* `PaperLib.Analysis.PDE.Parabolic.interior_decomp_jet4`:
  coordinate-basis expansion of `(0, jet4Of u y t)` in `EuclideanSpace ℝ (Fin n) × BootJet4 n`.
* `PaperLib.Analysis.PDE.Parabolic.interior_diffQuot_hdiff_jet`:
  commutation of spatial difference quotients with `jet4Of`.

## References

* H. Amann, *Quasilinear parabolic problems via maximal regularity*, Adv. Differential Equations 10
  (2005), 1081–1110, DOI: 10.57262/ade/1355867805.
* M. G. Crandall, M. Kocan, and A. Święch, *$L^p$-Theory for fully nonlinear uniformly parabolic
  equations*, Comm. Partial Differential Equations 25 (2000), 1997–2053,
  DOI: 10.1080/03605300008821576.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser /
  Springer, 1995, DOI: 10.1007/978-3-0348-0557-5.
* J. W. Prüss and G. Simonett, *Moving Interfaces and Quasilinear Parabolic Evolution Equations*,
  Birkhäuser, 2016, DOI: 10.1007/978-3-319-27698-4.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. 45 (1992), 27–76, DOI: 10.1002/cpa.3160450103.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.Parabolic

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal

/-- Spatial translation pullback in `HolderSpace α (slab (E := E) a b) F` with non-expansive
norm bound `‖f_sh‖ ≤ ‖f‖`, for an arbitrary real normed space `E`, codomain `F`, time interval
`[a, b]`, and Hölder exponent `α : ℝ≥0`. -/
lemma norm_compLipschitz_shift {α : ℝ≥0} {a b : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (f : HolderSpace α (slab (E := E) a b) F) :
    ∃ f_sh : HolderSpace α (slab (E := E) a b) F,
      (∀ p, f_sh p = f (slabMk (p.val.space + v) (slabTime p))) ∧ ‖f_sh‖ ≤ ‖f‖ := by
  refine ⟨HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight v) f, fun p ↦ ?_,
    (LinearIsometryEquiv.norm_map _ f).le⟩
  rw [HolderSpace.slabSpaceIsometryEquivLIE_apply]
  conv_lhs => rw [← slabMk_space_slabTime p]
  rw [slabSpaceMap_slabMk]
  rfl

section JetDecomposition

variable {n : ℕ}

/-- Coordinate-basis expansion of `(0, jet4Of u y t)` in `EuclideanSpace ℝ (Fin n) × BootJet4 n`
for any Hölder exponent `α : ℝ≥0`. -/
lemma interior_decomp_jet4 {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    ((0 : EuclideanSpace ℝ (Fin n)), jet4Of u y t) =
      u (slabMk y t) • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin n)), (0 : Matrix (Fin n) (Fin n) ℝ)) +
      ∑ i : Fin n, spatialFDerivL u (slabMk y t) (EuclideanSpace.single i 1) •
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), EuclideanSpace.single i 1,
          (0 : Matrix (Fin n) (Fin n) ℝ)) +
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL u (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) •
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)),
          Matrix.single i j (1 : ℝ)) := by
  have hgrad : gradient (fun z ↦ u (slabMk z t)) y =
      ∑ i : Fin n, spatialFDerivL u (slabMk y t) (EuclideanSpace.single i 1) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext k'
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single k']
    · simp only [↓reduceIte, mul_one]
      rw [← gradOfCLM_fderiv, (u.hasSpatialFDerivAt t y).fderiv, gradOfCLM_apply]
    · intro i _ hik
      rw [ite_eq_right_iff.mpr fun h ↦ (hik h.symm).elim, mul_zero]
    · intro hk'
      exact (hk' (Finset.mem_univ k')).elim
  have hhess : hessianMatrix (fun z ↦ u (slabMk z t)) y =
      ∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL u (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • Matrix.single i j (1 : ℝ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [hessianMatrix_apply, and_self, ↓reduceIte, mul_one]
        have hfd_eq :
            fderiv ℝ (fun z ↦ u (slabMk z t)) = fun z ↦ spatialFDerivL u (slabMk z t) :=
          funext fun z ↦ (u.hasSpatialFDerivAt t z).fderiv
        rw [hfd_eq, (u.hasSpatialSecondFDerivAt t y).fderiv]
      · intro j' _ hj'
        simp [hj']
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    · intro i' _ hi'
      simp [hi']
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hsum2 : ∀ (f : Fin n → EuclideanSpace ℝ (Fin n)),
      (∑ i : Fin n, ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), f i,
        (0 : Matrix (Fin n) (Fin n) ℝ))) = (0, 0, ∑ i : Fin n, f i, 0) := fun f ↦ by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
      (Prod.ext ?_ (by simp [Prod.snd_sum])))
    simp [Prod.fst_sum, Prod.snd_sum]
  have hsum3 : ∀ (f : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ),
      (∑ i : Fin n, ∑ j : Fin n, ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
        (0 : EuclideanSpace ℝ (Fin n)), f i j)) = (0, 0, 0, ∑ i : Fin n, ∑ j : Fin n, f i j) :=
    fun f ↦ by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
      (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) ?_))
    simp [Prod.snd_sum]
  have hs1 : u (slabMk y t) • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin n)), (0 : Matrix (Fin n) (Fin n) ℝ)) =
      (0, u (slabMk y t), 0, 0) := by
    simp
  have hs2 : (∑ i : Fin n, spatialFDerivL u (slabMk y t) (EuclideanSpace.single i 1) •
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), EuclideanSpace.single i 1,
          (0 : Matrix (Fin n) (Fin n) ℝ))) =
      (0, 0, gradient (fun z ↦ u (slabMk z t)) y, 0) := by
    rw [hgrad]
    simp only [Prod.smul_mk, smul_zero]
    exact hsum2 _
  have hs3 : (∑ i : Fin n, ∑ j : Fin n, spatialSecondFDerivL u (slabMk y t)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) •
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)),
          Matrix.single i j (1 : ℝ))) =
      (0, 0, 0, hessianMatrix (fun z ↦ u (slabMk z t)) y) := by
    rw [hhess]
    simp only [Prod.smul_mk, smul_zero]
    exact hsum3 _
  rw [hs1, hs2, hs3]
  simp [jet4Of_apply]

/-- Spatial difference quotient commutes with the `jet4Of` 2-jet map for any Hölder exponent
`α : ℝ≥0`. -/
lemma interior_diffQuot_hdiff_jet {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (s : Fin n) {h : ℝ} (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    h⁻¹ • (((0 : EuclideanSpace ℝ (Fin n)), jet4Of w (x + h • EuclideanSpace.single s 1) t) -
      (0, jet4Of w x t)) =
      (0, jet4Of (h⁻¹ • (translateLIE α ℝ hτ (h • EuclideanSpace.single s 1) w - w)) x t) := by
  rw [jet4Of_smul, jet4Of_sub, jet4Of_translateLIE]
  simp [Prod.smul_mk]

end JetDecomposition

end PaperLib.Analysis.PDE.Parabolic

end
