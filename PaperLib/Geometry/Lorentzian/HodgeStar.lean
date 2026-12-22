/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.VolumeForm
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Discriminant
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Multilinear.Basis
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Fibrewise and Smooth Hodge Star Operators on Pseudo-Riemannian and Lorentzian Manifolds

This module constructs, under standard Lean axioms, the fibrewise Hodge star linear equivalence
`Lorentzian.fiberHodgeStar` on continuous alternating forms and the smooth Hodge star bundle
operator `Lorentzian.hodgeStarForm` on smooth differential forms of an oriented smooth manifold
equipped with a smooth symmetric nondegenerate metric. In four-dimensional Lorentzian signature,
explicit contraction and involution identities are proved on null tetrads `(s, l, α, n)`.

## Main declarations

* `Lorentzian.fiberHodgeStar`, `Lorentzian.fiberHodgeStar_two_wedge_oneForm`,
  `Lorentzian.fiberHodgeStar_three_tetrad`, `Lorentzian.fiberHodgeStar_two_tetrad`:
  fibrewise Hodge star linear equivalence on continuous alternating forms and its algebraic
  evaluations on decomposable 2-forms, 3-forms, and null tetrads in dimension four.
* `Lorentzian.hodgeStarFormRaw`, `Lorentzian.isSmoothForm_hodgeStarFormRaw`,
  `Lorentzian.hodgeStarForm`:
  the smooth Hodge star linear operator `SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l` on an
  oriented manifold `(M, g, o)` of dimension `n = k + l`.
* `Lorentzian.hodgeStarForm_two_wedge_flat`, `Lorentzian.hodgeStarForm_three_tetrad`,
  `Lorentzian.fiberHodgeStar_two_tetrad_flat`, `Lorentzian.hodgeStarForm_two_tetrad_wedge`,
  `Lorentzian.hodgeStarForm_hodgeStarForm_two_tetrad`:
  smooth four-dimensional Lorentzian Hodge star identities on flat wedges and null tetrads,
  including the double Hodge star involution `**(α♭ ∧ l♭) = -(α♭ ∧ l♭)`.

*:
  and
; see also B. O'Neill, *Semi-Riemannian Geometry With Applications
  to Relativity*, Academic Press, 1983, and R. Penrose and W. Rindler, *Spinors and Space-Time*,
  Vol. 1, Cambridge University Press, 1984.

## References

* Govind Menon, Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic
  Fields*, arXiv:2603.14046 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Lorentzian

open Bundle Filter Module Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

/-! ### 1. Fibrewise Hodge Star and Algebraic Four-Dimensional Null Tetrad Identities -/

section AlgebraicHodgeStar

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- Fibrewise Hodge star linear equivalence on continuous alternating forms of `V` associated to a
bijective bilinear form `B` and a nonzero top form `Ω`. -/
def fiberHodgeStar (B : LinearMap.BilinForm ℝ V) (hB : Function.Bijective B)
    {n : ℕ} (hn : Module.finrank ℝ V = n) (Ω : V [⋀^Fin n]→L[ℝ] ℝ) (hΩ : Ω ≠ 0)
    {k l : ℕ} (hkl : k + l = n) :
    (V [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] (V [⋀^Fin l]→L[ℝ] ℝ) :=
  (bilinFormExteriorEquiv B hB k).symm.trans
    ((exteriorPower.hodgeStar B hB (topFormVolumeEquiv hn Ω hΩ)
      (hkl.trans hn.symm)).trans (bilinFormExteriorEquiv B hB l))

private theorem perm_sign_mul_self {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V] in
private theorem coe_ιMulti_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (u₁ : Fin d₁ → V) (u₂ : Fin d₂ → V)
    (hu : ∀ i, u₁ i = u₂ (Fin.cast hd i)) :
    (ExteriorAlgebra.ιMulti ℝ d₁ u₁ : ExteriorAlgebra ℝ V) = ExteriorAlgebra.ιMulti ℝ d₂ u₂ := by
  subst hd; exact congrArg (ExteriorAlgebra.ιMulti ℝ d₁) (funext hu)

/-- Local basis expansion formula for the fibrewise Hodge star operator `fiberHodgeStar`. -/
theorem fiberHodgeStar_basis_expand (B : LinearMap.BilinForm ℝ V)
    (hB : Function.Bijective B) {n k l : ℕ} (hn : Module.finrank ℝ V = n) (hkl : k + l = n)
    (Ω : V [⋀^Fin n]→L[ℝ] ℝ) (hΩ : Ω ≠ 0) (b : Module.Basis (Fin n) ℝ V)
    (bd : Fin n → V) (hbd : ∀ j i : Fin n, B (bd j) (b i) = if j = i then (1 : ℝ) else 0)
    (η : V [⋀^Fin k]→L[ℝ] ℝ) (w : Fin l → V) :
    fiberHodgeStar B hB hn Ω hΩ hkl η w =
      ((k.factorial : ℝ)⁻¹) * ∑ f : Fin k → Fin n,
        η (b ∘ f) * Ω ((Fin.append (bd ∘ f) w) ∘ Fin.cast hkl.symm) := by
  classical
  let θ : (Fin k → Fin n) → (V [⋀^Fin k]→L[ℝ] ℝ) := fun f ↦
    bilinFormExteriorEquiv B hB k (exteriorPower.ιMulti ℝ k (bd ∘ f))
  have hθ_apply : ∀ (f p : Fin k → Fin n),
      θ f (b ∘ p) = ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * if f = p ∘ σ then (1 : ℝ) else 0 := by
    intro f p
    simp only [θ, bilinFormExteriorEquiv_apply_ιMulti, Function.comp_apply, hbd]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    by_cases hfp : f = p ∘ σ
    · subst hfp; simp
    · rw [ite_eq_right hfp]
      obtain ⟨c, hc⟩ := not_forall.mp (mt funext hfp)
      exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)
  have hdecomp : η = ((k.factorial : ℝ)⁻¹) • ∑ f : Fin k → Fin n, η (b ∘ f) • θ f := by
    refine continuousAlternatingMap_eq_of_apply_basis b η _ fun p ↦ ?_
    simp only [smul_apply, sum_apply, smul_eq_mul, hθ_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin k),
        (∑ x : Fin k → Fin n, (k.factorial : ℝ)⁻¹ *
          (η (b ∘ x) * ((Equiv.Perm.sign σ : ℝ) * if x = p ∘ σ then (1 : ℝ) else 0))) =
          (k.factorial : ℝ)⁻¹ * η (b ∘ p) := by
      intro σ
      have hterm : ∀ x : Fin k → Fin n,
          (k.factorial : ℝ)⁻¹ *
            (η (b ∘ x) * ((Equiv.Perm.sign σ : ℝ) * if x = p ∘ σ then (1 : ℝ) else 0)) =
            if x = p ∘ σ then
              (k.factorial : ℝ)⁻¹ * ((Equiv.Perm.sign σ : ℝ) * η (b ∘ (p ∘ σ)))
            else 0 := fun x ↦ by split_ifs with hx <;> simp [hx, mul_comm]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)]
      have hperm : η (b ∘ (p ∘ σ)) = (Equiv.Perm.sign σ : ℝ) * η (b ∘ p) := by
        simpa [Function.comp_def, Units.smul_def, zsmul_eq_mul] using η.map_perm (b ∘ p) σ
      rw [hperm, ← mul_assoc (↑↑(Equiv.Perm.sign σ) : ℝ), perm_sign_mul_self, one_mul]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  have hstar_θ : ∀ f : Fin k → Fin n,
      fiberHodgeStar B hB hn Ω hΩ hkl (θ f) w =
        Ω ((Fin.append (bd ∘ f) w) ∘ Fin.cast hkl.symm) := by
    intro f
    simp only [θ, fiberHodgeStar, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [bilinFormExteriorEquiv_apply,
      exteriorPower.exteriorPower_hodgeStar_apply B hB (topFormVolumeEquiv hn Ω hΩ)
        (hkl.trans hn.symm) (exteriorPower.ιMulti ℝ k (bd ∘ f)) (exteriorPower.ιMulti ℝ l w)]
    let z : ⋀[ℝ]^(Module.finrank ℝ V) V :=
      exteriorPower.ιMulti ℝ (Module.finrank ℝ V)
        ((Fin.append (bd ∘ f) w) ∘ Fin.cast (hkl.trans hn.symm).symm)
    have hmul : ((exteriorPower.ιMulti ℝ k (bd ∘ f) : ExteriorAlgebra ℝ V) *
        (exteriorPower.ιMulti ℝ l w : ExteriorAlgebra ℝ V)) = (z : ExteriorAlgebra ℝ V) := by
      rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
        ExteriorAlgebra.ιMulti_mul_ιMulti]
      dsimp only [z]
      rw [exteriorPower.ιMulti_apply_coe]
      exact coe_ιMulti_congr (hkl.trans hn.symm) _ _ fun i ↦ by simp
    rw [exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq _ _ _ _ z hmul,
      topFormVolumeEquiv_apply_ιMulti]
    congr 1
  conv_lhs => rw [hdecomp]
  rw [map_smul, map_sum]
  simp only [smul_apply, sum_apply, map_smul, smul_eq_mul, hstar_θ, Finset.mul_sum]

/-- In dimension four, the fibrewise Hodge star of the wedge product `(B u₁) ∧ (B u₂)` evaluates on
`(w₀, w₁)` to `Ω ![u₁, u₂, w₀, w₁]`. -/
theorem fiberHodgeStar_two_wedge_oneForm (B : LinearMap.BilinForm ℝ V)
    (hB : Function.Bijective B) (hn : Module.finrank ℝ V = 4)
    (Ω : V [⋀^Fin 4]→L[ℝ] ℝ) (hΩ : Ω ≠ 0) (u₁ u₂ : V) (w : Fin 2 → V) :
    fiberHodgeStar B hB hn Ω hΩ (show 2 + 2 = 4 by rfl)
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (oneFormOfLinear (B u₁)) (oneFormOfLinear (B u₂))) w =
      Ω ![u₁, u₂, w 0, w 1] := by
  rw [← bilinFormExteriorEquiv_ιMulti_two B hB u₁ u₂]
  simp only [fiberHodgeStar, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    bilinFormExteriorEquiv_apply,
    exteriorPower.exteriorPower_hodgeStar_apply B hB (topFormVolumeEquiv hn Ω hΩ)
      (show 2 + 2 = Module.finrank ℝ V by omega)
      (exteriorPower.ιMulti ℝ 2 ![u₁, u₂]) (exteriorPower.ιMulti ℝ 2 w)]
  let z : ⋀[ℝ]^(Module.finrank ℝ V) V :=
    exteriorPower.ιMulti ℝ (Module.finrank ℝ V)
      (![u₁, u₂, w 0, w 1] ∘ Fin.cast (show Module.finrank ℝ V = 4 by exact hn))
  have hmul : ((exteriorPower.ιMulti ℝ 2 ![u₁, u₂] : ExteriorAlgebra ℝ V) *
      (exteriorPower.ιMulti ℝ 2 w : ExteriorAlgebra ℝ V)) = (z : ExteriorAlgebra ℝ V) := by
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
    dsimp only [z]
    rw [exteriorPower.ιMulti_apply_coe]
    refine coe_ιMulti_congr (show 2 + 2 = Module.finrank ℝ V by omega) _ _ fun i ↦ ?_
    fin_cases i <;> rfl
  rw [exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq _ _ _ _ z hmul,
    topFormVolumeEquiv_apply_ιMulti]
  congr 1

private def tetDualEntry (a c : Fin 4) : ℤ :=
  match a, c with
  | 0, 0 => 1 | 1, 3 => -1 | 2, 2 => 1 | 3, 1 => -1
  | _, _ => 0

private def tetSubTriple (m : Fin 4) (i : Fin 3) : Fin 4 :=
  match m, i with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 3

private def tetDet4 (m : Fin 4) (f : Fin 3 → Fin 4) : ℤ :=
  (Matrix.of fun r c : Fin 4 ↦ match r with
    | 0 => tetDualEntry (f 0) c | 1 => tetDualEntry (f 1) c
    | 2 => tetDualEntry (f 2) c | 3 => if c = m then (1 : ℤ) else 0).det

private theorem tetDet4_comp_perm (m : Fin 4) (σ : Equiv.Perm (Fin 3)) :
    tetDet4 m (tetSubTriple m ∘ σ) = Equiv.Perm.sign σ := by
  fin_cases m <;> revert σ <;> decide

private theorem tetDet4_eq_zero_of_ne (m : Fin 4) (f : Fin 3 → Fin 4)
    (hf : ∀ σ : Equiv.Perm (Fin 3), f ≠ tetSubTriple m ∘ σ) :
    tetDet4 m f = 0 := by
  fin_cases m <;> revert f <;> decide

private def tetTwoMat (f : Fin 2 → Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun r c : Fin 4 ↦ match r with
    | 0 => if c = 2 then (1 : ℤ) else 0 | 1 => if c = 1 then (1 : ℤ) else 0
    | 2 => if c = f 0 then (1 : ℤ) else 0 | 3 => if c = f 1 then (1 : ℤ) else 0

private theorem tetTwoMat_det (f : Fin 2 → Fin 4) :
    (tetTwoMat f).det =
      tetDualEntry 0 (f 0) * tetDualEntry 1 (f 1) -
        tetDualEntry 1 (f 0) * tetDualEntry 0 (f 1) := by
  revert f; decide

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
private theorem eval_four_eq_intDet_mul (Ω : V [⋀^Fin 4]→L[ℝ] ℝ)
    (be : Module.Basis (Fin 4) ℝ V) (w : Fin 4 → V) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hmat : ∀ r c : Fin 4, be.repr (w r) c = (M r c : ℝ)) :
    Ω w = (M.det : ℝ) * Ω be := by
  rw [Ω.apply_eq_det_mul be]; congr 1; rw [be.det_apply, ← Matrix.det_transpose]
  have hm : (be.toMatrix w)ᵀ = M.map (Int.castRingHom ℝ) := by
    ext r c; rw [Matrix.transpose_apply, be.toMatrix_apply, Matrix.map_apply, hmat r c]; rfl
  have hdet_cast : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det M).symm
  rw [hm, hdet_cast]

/-- Evaluation of the fibrewise Hodge star of any 3-form `η` on each leg of a four-dimensional
Lorentzian null tetrad `(s, l, α, n)`. -/
theorem fiberHodgeStar_three_tetrad (B : LinearMap.BilinForm ℝ V)
    (hB : Function.Bijective B) (hn : Module.finrank ℝ V = 4)
    (Ω : V [⋀^Fin 4]→L[ℝ] ℝ) (hΩ : Ω ≠ 0) (s l α n : V)
    (hss : B s s = 1) (hαα : B α α = 1) (hnl : B n l = -1) (hln : B l n = -1)
    (hll : B l l = 0) (hnn : B n n = 0) (hsl : B s l = 0) (hls : B l s = 0)
    (hsα : B s α = 0) (hαs : B α s = 0) (hsn : B s n = 0) (hns : B n s = 0)
    (hlα : B l α = 0) (hαl : B α l = 0) (hαn : B α n = 0) (hnα : B n α = 0)
    (η : V [⋀^Fin 3]→L[ℝ] ℝ) :
    let starη := fiberHodgeStar B hB hn Ω hΩ (show 3 + 1 = 4 by rfl) η
    let ε := Ω ![s, l, α, n]
    starη ![s] = ε * η ![l, α, n] ∧
      starη ![l] = ε * η ![s, l, α] ∧
      starη ![α] = ε * η ![s, l, n] ∧
      starη ![n] = ε * η ![s, α, n] := by
  classical
  intro starη ε
  let e : Fin 4 → V := ![s, l, α, n]
  let ed : Fin 4 → V := ![s, -n, α, -l]
  obtain ⟨hed_B, he_li⟩ := tetrad_linearIndependent B s l α n
    hss hαα hnl hln hll hnn hsl hls hsα hαs hsn hns hlα hαl hαn hnα
  let be : Module.Basis (Fin 4) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank he_li (by simp [hn])
  have hbe_apply : ∀ i : Fin 4, be i = e i := fun i ↦ by simp [be]; rfl
  have hed_repr : ∀ a c : Fin 4, be.repr (ed a) c = (tetDualEntry a c : ℝ) := by
    intro a c
    have ha : ed a = ∑ d : Fin 4, (tetDualEntry a d : ℝ) • be d := by
      fin_cases a <;> simp [ed, tetDualEntry, Fin.sum_univ_four, hbe_apply, e]
    rw [ha, map_sum]; simp [be.repr_self, Finsupp.single_apply]
  have hmain : ∀ m : Fin 4,
      starη ![e m] = ε * η (fun i : Fin 3 ↦ e (tetSubTriple m i)) := by
    intro m
    rw [fiberHodgeStar_basis_expand B hB hn (show 3 + 1 = 4 by rfl) Ω hΩ be ed
      (fun j i ↦ by rw [hbe_apply]; exact hed_B j i) η ![e m]]
    have hΩ4 : ∀ f : Fin 3 → Fin 4,
        Ω ((Fin.append (ed ∘ f) ![e m]) ∘ Fin.cast (show 4 = 3 + 1 by rfl)) =
          (tetDet4 m f : ℝ) * ε := by
      intro f
      have harg : (Fin.append (ed ∘ f) ![e m]) ∘ Fin.cast (show 4 = 3 + 1 by rfl) =
          ![ed (f 0), ed (f 1), ed (f 2), e m] :=
        funext fun r ↦ by fin_cases r <;> rfl
      rw [harg]
      let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun r c : Fin 4 ↦ match r with
        | 0 => tetDualEntry (f 0) c | 1 => tetDualEntry (f 1) c
        | 2 => tetDualEntry (f 2) c | 3 => if c = m then (1 : ℤ) else 0
      have hdet4 : Ω ![ed (f 0), ed (f 1), ed (f 2), e m] = (M.det : ℝ) * Ω be := by
        refine eval_four_eq_intDet_mul Ω be _ M fun r c ↦ ?_
        fin_cases r
        · exact hed_repr (f 0) c
        · exact hed_repr (f 1) c
        · exact hed_repr (f 2) c
        · change (be.repr (e m)) c = ((if c = m then (1 : ℤ) else 0 : ℤ) : ℝ)
          rw [← hbe_apply m, be.repr_self, Finsupp.single_apply]
          by_cases hcm : c = m <;> simp [hcm]
      rw [hdet4, show (be : Fin 4 → V) = ![s, l, α, n] from funext hbe_apply]; rfl
    have hterm : ∀ f : Fin 3 → Fin 4,
        η (be ∘ f) * Ω ((Fin.append (ed ∘ f) ![e m]) ∘ Fin.cast (show 4 = 3 + 1 by rfl)) =
          if ∃ σ : Equiv.Perm (Fin 3), f = tetSubTriple m ∘ σ then
            ε * η (fun i : Fin 3 ↦ e (tetSubTriple m i))
          else 0 := by
      intro f; rw [hΩ4 f]; split_ifs with hex
      · obtain ⟨σ, rfl⟩ := hex
        rw [tetDet4_comp_perm]
        have hcomp : be ∘ (tetSubTriple m ∘ σ) =
            (fun i : Fin 3 ↦ e (tetSubTriple m i)) ∘ σ :=
          funext fun i ↦ hbe_apply (tetSubTriple m (σ i))
        have hperm : η ((fun i : Fin 3 ↦ e (tetSubTriple m i)) ∘ σ) =
            (Equiv.Perm.sign σ : ℝ) * η (fun i : Fin 3 ↦ e (tetSubTriple m i)) := by
          simpa [Units.smul_def, zsmul_eq_mul] using
            η.map_perm (fun i : Fin 3 ↦ e (tetSubTriple m i)) σ
        rw [hcomp, hperm]
        calc
          ((Equiv.Perm.sign σ : ℝ) * η (fun i : Fin 3 ↦ e (tetSubTriple m i))) *
              ((Equiv.Perm.sign σ : ℝ) * ε)
            = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) *
                (ε * η (fun i : Fin 3 ↦ e (tetSubTriple m i))) := by ring
          _ = ε * η (fun i : Fin 3 ↦ e (tetSubTriple m i)) := by rw [perm_sign_mul_self, one_mul]
      · rw [tetDet4_eq_zero_of_ne m f (not_exists.mp hex)]; simp
    simp_rw [hterm]
    have hinj : Function.Injective (fun σ : Equiv.Perm (Fin 3) ↦
        (tetSubTriple m ∘ σ : Fin 3 → Fin 4)) := by
      have hsub : Function.Injective (tetSubTriple m) := by fin_cases m <;> decide
      exact fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦ hsub (congrFun h i)
    have hfilt : (Finset.univ.filter fun f : Fin 3 → Fin 4 ↦
        ∃ σ : Equiv.Perm (Fin 3), f = tetSubTriple m ∘ σ) =
        Finset.univ.image (fun σ : Equiv.Perm (Fin 3) ↦ tetSubTriple m ∘ σ) := by
      ext f; simp [eq_comm]
    rw [← Finset.sum_filter, hfilt, Finset.sum_image (fun σ₁ _ σ₂ _ h ↦ hinj h),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
    norm_num; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change starη ![e 0] = _; rw [hmain 0]; congr 2; ext i; fin_cases i <;> rfl
  · change starη ![e 1] = _; rw [hmain 1]; congr 2; ext i; fin_cases i <;> rfl
  · change starη ![e 2] = _; rw [hmain 2]; congr 2; ext i; fin_cases i <;> rfl
  · change starη ![e 3] = _; rw [hmain 3]; congr 2; ext i; fin_cases i <;> rfl

/-- Fibrewise Hodge star identity `*(B α ∧ B l) = Ω ![s, l, α, n] • (B s ∧ B l)` for a
four-dimensional Lorentzian null tetrad `(s, l, α, n)`. -/
theorem fiberHodgeStar_two_tetrad (B : LinearMap.BilinForm ℝ V)
    (hB : Function.Bijective B) (hn : Module.finrank ℝ V = 4)
    (Ω : V [⋀^Fin 4]→L[ℝ] ℝ) (hΩ : Ω ≠ 0) (s l α n : V)
    (hss : B s s = 1) (hαα : B α α = 1) (hnl : B n l = -1) (hln : B l n = -1)
    (hll : B l l = 0) (hnn : B n n = 0) (hsl : B s l = 0) (hls : B l s = 0)
    (hsα : B s α = 0) (hαs : B α s = 0) (hsn : B s n = 0) (hns : B n s = 0)
    (hlα : B l α = 0) (hαl : B α l = 0) (hαn : B α n = 0) (hnα : B n α = 0) :
    fiberHodgeStar B hB hn Ω hΩ (show 2 + 2 = 4 by rfl)
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (oneFormOfLinear (B α)) (oneFormOfLinear (B l))) =
      Ω ![s, l, α, n] •
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (oneFormOfLinear (B s)) (oneFormOfLinear (B l)) := by
  let e : Fin 4 → V := ![s, l, α, n]
  obtain ⟨-, he_li⟩ := tetrad_linearIndependent B s l α n
    hss hαα hnl hln hll hnn hsl hls hsα hαs hsn hns hlα hαl hαn hnα
  have he_B : ∀ j i : Fin 4, B (e j) (e i) = (tetDualEntry j i : ℝ) := fun j i ↦ by
    fin_cases j <;> fin_cases i <;>
      simp [e, tetDualEntry, hss, hαα, hnl, hln, hll, hnn, hsl, hls, hsα, hαs, hsn, hns,
        hlα, hαl, hαn, hnα]
  let be : Module.Basis (Fin 4) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank he_li (by simp [hn])
  have hbe_apply : ∀ i : Fin 4, be i = e i := fun i ↦ by simp [be]; rfl
  refine continuousAlternatingMap_eq_of_apply_basis be _ _ fun f ↦ ?_
  have hf_eq : be ∘ f = ![e (f 0), e (f 1)] := funext fun k ↦ by fin_cases k <;> exact hbe_apply _
  rw [hf_eq, fiberHodgeStar_two_wedge_oneForm]
  simp only [smul_apply,
    ContinuousAlternatingMap.pairedWedge_apply_one_one, oneFormOfLinear_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  have hΩ4 : Ω ![α, l, e (f 0), e (f 1)] =
      ((tetTwoMat f).det : ℝ) * Ω ![s, l, α, n] := by
    have hdet4 : Ω ![α, l, e (f 0), e (f 1)] = ((tetTwoMat f).det : ℝ) * Ω be := by
      refine eval_four_eq_intDet_mul Ω be _ (tetTwoMat f) fun r c ↦ ?_
      have hrepr : ∀ v : V, ∀ a : Fin 4, v = be a →
          (be.repr v) c = ((if c = a then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        rintro v a rfl; rw [be.repr_self, Finsupp.single_apply]
        by_cases hca : c = a <;> simp [hca]
      fin_cases r
      · exact hrepr α 2 (hbe_apply 2).symm
      · exact hrepr l 1 (hbe_apply 1).symm
      · exact hrepr (e (f 0)) (f 0) (hbe_apply (f 0)).symm
      · exact hrepr (e (f 1)) (f 1) (hbe_apply (f 1)).symm
    rw [hdet4, show (be : Fin 4 → V) = ![s, l, α, n] from funext hbe_apply]
  rw [hΩ4, tetTwoMat_det]
  have hs0 : s = e 0 := rfl; have hl1 : l = e 1 := rfl
  rw [hs0, hl1, he_B 0 (f 0), he_B 1 (f 1), he_B 1 (f 0), he_B 0 (f 1)]
  simp only [ContinuousLinearMap.mul_apply']; push_cast; ring

end AlgebraicHodgeStar

/-! ### 2. Smooth Hodge Star Operator and Lorentzian Null Tetrad Identities -/

section SmoothHodgeStar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

include g

/-- Unbundled rough `l`-form underlying `hodgeStarForm`. -/
def hodgeStarFormRaw {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) {k l : ℕ} (hkl : k + l = n)
    (η : SmoothForm I M ℝ k) : RoughForm I M ℝ l :=
  fun x ↦ fiberHodgeStar (g x).toBilinForm (bijective_toBilinForm g x)
    (by rw [TauCeti.finrank_tangentSpace, hn])
    ((metricVolumeForm g o hn).val x) (metricVolumeForm_ne_zero g o hn x) hkl (η.val x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] g in
private theorem contMDiffAt_fin_prod {x₀ : M} {m : ℕ} (f : Fin m → M → ℝ)
    (hf : ∀ i, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f i) x₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∏ i : Fin m, f i y) x₀ := by
  induction m with
  | zero => simpa using contMDiffAt_const
  | succ m ih =>
    have hsplit : (fun y ↦ ∏ i : Fin (m + 1), f i y) =
        fun y ↦ f 0 y * ∏ i : Fin m, f i.succ y := by
      funext y
      exact Fin.prod_univ_succ (fun i ↦ f i y)
    rw [hsplit]
    exact (hf 0).mul (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] g in
private theorem contMDiffAt_matrix_det {x₀ : M} {m : ℕ} (A : M → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ A y i j) x₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (A y).det) x₀ := by
  classical
  have hexp : (fun y ↦ (A y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  exact ContMDiffAt.sum fun σ _ ↦
    contMDiffAt_const.mul (contMDiffAt_fin_prod (fun i y ↦ A y (σ i) i) fun i ↦ hA (σ i) i)

omit [FiniteDimensional ℝ E] g in
private theorem matrix_inv_eq_cramer {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0)
    (i j : Fin m) :
    B⁻¹ i j = B.det⁻¹ * (B.updateCol i (Pi.single j 1)).det := by
  classical
  let b : Fin m → ℝ := Pi.single j 1
  let x : Fin m → ℝ := fun r ↦ B.det⁻¹ * (B.updateCol r b).det
  have hx_mul : B *ᵥ x = b := by
    have hx_smul : x = B.det⁻¹ • B.cramer b := by
      ext r
      simp [x, Matrix.cramer_apply, smul_eq_mul]
    rw [hx_smul, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
      inv_mul_cancel₀ hB, one_smul]
  have hinv_mul : B⁻¹ *ᵥ (B *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
      Matrix.one_mulVec]
  have hcol : B⁻¹ *ᵥ b = fun r ↦ B⁻¹ r j := by
    ext r
    simp [Matrix.mulVec, b]
  have hpt := congrFun (hinv_mul.symm.trans (by rw [hx_mul, hcol])) i
  simpa [b] using hpt.symm

/-- The rough form `hodgeStarFormRaw g o hn hkl η` of any smooth `k`-form `η` is `C^∞`-smooth. -/
theorem isSmoothForm_hodgeStarFormRaw {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) {k l : ℕ} (hkl : k + l = n)
    (η : SmoothForm I M ℝ k) :
    IsSmoothForm I ∞ (hodgeStarFormRaw g o hn hkl η) := by
  classical
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  let B := (Module.finBasis ℝ E).reindex (finCongr hn)
  let e := trivializationAt E (TangentSpace I) x₀
  let Ω := metricVolumeForm g o hn
  let Gmat : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    g.chartGramMatrix x₀
  let Ginv : M → Matrix (Fin n) (Fin n) ℝ := fun y ↦
    (Gmat y)⁻¹.submatrix (Fin.cast hn.symm) (Fin.cast hn.symm)
  let coeff : M → (Fin k → Fin n) → Fin n → Fin n → ℝ := fun y f r q ↦
    if hr : (Fin.cast hkl.symm r).val < k then
      Ginv y (f ⟨(Fin.cast hkl.symm r).val, hr⟩) q
    else if q.val = 0 then 1 else 0
  let vec : Fin n → Fin n → E := fun r q ↦
    if hr : (Fin.cast hkl.symm r).val < k then B q
    else v ⟨(Fin.cast hkl.symm r).val - k, by omega⟩
  have heq : (fun y ↦ hodgeStarFormRaw g o hn hkl η y (e.symmL ℝ y ∘ v)) =ᶠ[𝓝 x₀]
      fun y ↦ ((k.factorial : ℝ)⁻¹) * ∑ f : Fin k → Fin n, ∑ p : Fin n → Fin n,
        η.val y (e.symmL ℝ y ∘ (B ∘ f)) *
          Ω.val y (e.symmL ℝ y ∘ fun r ↦ vec r (p r)) *
          (∏ r : Fin n, coeff y f r (p r)) := by
    filter_upwards [e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x₀)] with
      y hy_base
    let by_ := e.basisAt B hy_base
    let by_d : Fin n → TangentSpace I y := fun j ↦ ∑ r : Fin n, Ginv y j r • by_ r
    have hbd : ∀ j i : Fin n, (g y).toBilinForm (by_d j) (by_ i) =
        if j = i then (1 : ℝ) else 0 := by
      intro j i
      simp only [by_d, ContinuousLinearMap.toBilinForm_apply, map_sum, LinearMap.sum_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hG : ∀ r : Fin n, g y (by_ r) (by_ i) =
          Gmat y (Fin.cast hn.symm r) (Fin.cast hn.symm i) := by
        intro r
        dsimp only [Gmat]
        rw [g.chartGramMatrix_eq_toMatrix x₀ hy_base]
        simp only [by_, B, LinearMap.BilinForm.toMatrix_apply, basisAt_apply,
          Module.Basis.reindex_apply]
        congr 2
      simp_rw [hG, Ginv, Matrix.submatrix_apply]
      have hinv : (Gmat y)⁻¹ * Gmat y = 1 :=
        Matrix.nonsing_inv_mul (Gmat y)
          (isUnit_iff_ne_zero.mpr (g.chartGramMatrix_det_ne_zero x₀ hy_base))
      have hcomp := congrArg (fun M : Matrix _ _ ℝ ↦
        M (Fin.cast hn.symm j) (Fin.cast hn.symm i)) hinv
      rw [Matrix.mul_apply, Matrix.one_apply] at hcomp
      have hsum_cast : (∑ r : Fin n, (Gmat y)⁻¹ (Fin.cast hn.symm j) (Fin.cast hn.symm r) *
          Gmat y (Fin.cast hn.symm r) (Fin.cast hn.symm i)) =
          ∑ r : Fin (Module.finrank ℝ E), (Gmat y)⁻¹ (Fin.cast hn.symm j) r *
            Gmat y r (Fin.cast hn.symm i) :=
        Fintype.sum_equiv (finCongr hn.symm) _ _ fun _ ↦ rfl
      rw [hsum_cast, hcomp]
      simp [Fin.cast_inj]
    change fiberHodgeStar (g y).toBilinForm (bijective_toBilinForm g y)
      (by rw [TauCeti.finrank_tangentSpace, hn])
      (Ω.val y) (metricVolumeForm_ne_zero g o hn y) hkl (η.val y) (e.symmL ℝ y ∘ v) = _
    rw [fiberHodgeStar_basis_expand (g y).toBilinForm (bijective_toBilinForm g y)
      (by rw [TauCeti.finrank_tangentSpace, hn]) hkl
      (Ω.val y) (metricVolumeForm_ne_zero g o hn y) by_ by_d hbd (η.val y) (e.symmL ℝ y ∘ v)]
    have hη_f : ∀ f : Fin k → Fin n, η.val y (by_ ∘ f) = η.val y (e.symmL ℝ y ∘ (B ∘ f)) := by
      intro f; congr 1; ext i; exact basisAt_apply B hy_base (f i)
    have hΩ_f : ∀ f : Fin k → Fin n,
        Ω.val y ((Fin.append (by_d ∘ f) (e.symmL ℝ y ∘ v)) ∘ Fin.cast hkl.symm) =
          ∑ p : Fin n → Fin n,
            Ω.val y (e.symmL ℝ y ∘ fun r ↦ vec r (p r)) * (∏ r : Fin n, coeff y f r (p r)) := by
      intro f
      have harg : ((Fin.append (by_d ∘ f) (e.symmL ℝ y ∘ v)) ∘ Fin.cast hkl.symm) =
          fun r : Fin n ↦ ∑ q : Fin n, coeff y f r q • (e.symmL ℝ y) (vec r q) := by
        ext r
        by_cases hrk : (r : ℕ) < k
        · have hrk' : (Fin.cast hkl.symm r).val < k := hrk
          have hsum_q : (∑ q : Fin n, coeff y f r q • (e.symmL ℝ y) (vec r q)) =
              ∑ q : Fin n, Ginv y (f ⟨r.val, hrk⟩) q • by_ q :=
            Finset.sum_congr rfl fun q _ ↦ by
              dsimp only [coeff, vec]
              rw [dite_eq_left hrk', dite_eq_left hrk', basisAt_apply B hy_base]; rfl
          rw [hsum_q]
          simp only [Function.comp_apply, Fin.append, Fin.addCases]
          rw [dite_eq_left hrk']; rfl
        · have hrk' : ¬ (Fin.cast hkl.symm r).val < k := hrk
          let z0 : Fin n := ⟨0, by omega⟩
          have hterm_q : ∀ q : Fin n, coeff y f r q • (e.symmL ℝ y) (vec r q) =
              if q = z0 then (e.symmL ℝ y) (v ⟨r.val - k, by omega⟩) else 0 := fun q ↦ by
            dsimp only [coeff, vec]
            rw [dite_eq_right hrk', dite_eq_right hrk']
            by_cases hq : q = z0
            · subst hq; simp [z0]
            · have hq0 : q.val ≠ 0 := fun h ↦ hq (Fin.ext h)
              simp [hq, hq0]
          simp_rw [hterm_q, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
          rw [Function.comp_apply,
            show Fin.cast hkl.symm r = Fin.natAdd k ⟨r.val - k, by omega⟩ from
              Fin.ext (by simp; omega),
            Fin.append_right]
          rfl
      rw [harg, show Ω.val y (fun r : Fin n ↦
            ∑ q : Fin n, coeff y f r q • (e.symmL ℝ y) (vec r q)) =
          ∑ p : Fin n → Fin n,
            Ω.val y (fun r : Fin n ↦ coeff y f r (p r) • (e.symmL ℝ y) (vec r (p r))) from by
        simpa [Fintype.piFinset_univ] using (Ω.val y).toMultilinearMap.map_sum_finset
          (fun r q ↦ coeff y f r q • (e.symmL ℝ y) (vec r q))
          (fun _ : Fin n ↦ (Finset.univ : Finset (Fin n)))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsm : Ω.val y (fun r : Fin n ↦ coeff y f r (p r) • (e.symmL ℝ y) (vec r (p r))) =
          (∏ r : Fin n, coeff y f r (p r)) •
            Ω.val y (fun r : Fin n ↦ (e.symmL ℝ y) (vec r (p r))) := by
        simpa using (Ω.val y).toMultilinearMap.map_smul_univ
          (fun r : Fin n ↦ coeff y f r (p r)) (fun r : Fin n ↦ (e.symmL ℝ y) (vec r (p r)))
      rw [hsm, smul_eq_mul, mul_comm]; rfl
    simp_rw [hη_f, hΩ_f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hGinv_sm : ∀ a b : Fin n, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ Ginv y a b) x₀ := by
    intro a b
    have hx_base := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x₀
    have hU := e.open_baseSet.mem_nhds hx_base
    have hG_entry : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ Gmat y i j) x₀ := fun i j ↦
      (g.contMDiffOn_chartGramMatrix_entry x₀ i j).contMDiffAt hU
    let a' : Fin (Module.finrank ℝ E) := Fin.cast hn.symm a
    let b' : Fin (Module.finrank ℝ E) := Fin.cast hn.symm b
    have hcramer_sm : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ ((Gmat y).updateCol a' (Pi.single (M := fun _ ↦ ℝ) b' 1)).det) x₀ := by
      refine contMDiffAt_matrix_det _ fun r c ↦ ?_
      simp_rw [Matrix.updateCol_apply]
      split_ifs <;> [exact contMDiffAt_const; exact hG_entry r c]
    have hinv_ev : (fun y ↦ Ginv y a b) =ᶠ[𝓝 x₀]
        fun y ↦ (Gmat y).det⁻¹ * ((Gmat y).updateCol a' (Pi.single b' 1)).det := by
      filter_upwards [hU] with y hy
      exact matrix_inv_eq_cramer (Gmat y) (g.chartGramMatrix_det_ne_zero x₀ hy) a' b'
    exact ContMDiffAt.congr_of_eventuallyEq
      (((g.contMDiffOn_chartGramMatrix_det x₀).contMDiffAt hU).inv₀
        (g.chartGramMatrix_det_ne_zero x₀ hx_base) |>.mul hcramer_sm) hinv_ev
  have hcoeff_sm : ∀ f r q, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ coeff y f r q) x₀ := by
    intro f r q; dsimp only [coeff]; split_ifs <;> [exact hGinv_sm _ _; exact contMDiffAt_const;
      exact contMDiffAt_const]
  refine contMDiffAt_const.mul (ContMDiffAt.sum fun f _ ↦ ContMDiffAt.sum fun p _ ↦ ?_)
  exact (((isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp η.isSmoothForm) x₀
      (B ∘ f)).mul
    ((isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp Ω.isSmoothForm) x₀
      (fun r ↦ vec r (p r)))).mul
    (contMDiffAt_fin_prod (fun r y ↦ coeff y f r (p r)) fun r ↦ hcoeff_sm f r (p r))

/-- The smooth Hodge star operator `SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l` on an oriented
manifold `(M, g, o)` of dimension `n = k + l`. -/
def hodgeStarForm {n : ℕ} (o : Orientation I M (Fin n)) (hn : Module.finrank ℝ E = n)
    {k l : ℕ} (hkl : k + l = n) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l where
  toFun η := ⟨hodgeStarFormRaw g o hn hkl η,
    (isSmoothForm_hodgeStarFormRaw g o hn hkl η).mem_smoothBundleForms⟩
  map_add' η₁ η₂ := Subtype.ext <| funext fun x ↦ map_add _ (η₁.val x) (η₂.val x)
  map_smul' c η := Subtype.ext <| funext fun x ↦ map_smul _ c (η.val x)

@[simp]
theorem hodgeStarForm_apply {n : ℕ} (o : Orientation I M (Fin n)) (hn : Module.finrank ℝ E = n)
    {k l : ℕ} (hkl : k + l = n) (η : SmoothForm I M ℝ k) (x : M) :
    (hodgeStarForm g o hn hkl η).val x =
      fiberHodgeStar (g x).toBilinForm (bijective_toBilinForm g x)
        (by rw [TauCeti.finrank_tangentSpace, hn])
        ((metricVolumeForm g o hn).val x) (metricVolumeForm_ne_zero g o hn x) hkl (η.val x) := by
  rfl

/-- Pointwise local basis expansion formula for the smooth Hodge star operator `hodgeStarForm`. -/
theorem hodgeStarForm_basis_expand {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) {k l : ℕ} (hkl : k + l = n) (η : SmoothForm I M ℝ k) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (bd : Fin n → TangentSpace I x)
    (hbd : ∀ j i : Fin n, g x (bd j) (b i) = if j = i then (1 : ℝ) else 0)
    (w : Fin l → TangentSpace I x) :
    (hodgeStarForm g o hn hkl η).val x w =
      ((k.factorial : ℝ)⁻¹) * ∑ f : Fin k → Fin n,
        η.val x (b ∘ f) *
          (metricVolumeForm g o hn).val x ((Fin.append (bd ∘ f) w) ∘ Fin.cast hkl.symm) := by
  rw [hodgeStarForm_apply]
  exact fiberHodgeStar_basis_expand (g x).toBilinForm (bijective_toBilinForm g x)
    (by rw [TauCeti.finrank_tangentSpace, hn]) hkl ((metricVolumeForm g o hn).val x)
    (metricVolumeForm_ne_zero g o hn x) b bd hbd (η.val x) w

/-- In dimension four, the smooth Hodge star of the wedge `U♭ ∧ V♭` of two flat 1-forms evaluates
on `(w₀, w₁)` to the metric volume form on `![U x, V x, w₀, w₁]`. -/
theorem hodgeStarForm_two_wedge_flat (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (U V : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M)
    (w : Fin 2 → TangentSpace I x) :
    (hodgeStarForm g o h4 (show 2 + 2 = 4 by rfl)
      (SmoothForm.wedge (flatForm g U) (flatForm g V))).val x w =
      (metricVolumeForm g o h4).val x ![U x, V x, w 0, w 1] := by
  rw [hodgeStarForm_apply, wedge_flat_eq_pairedWedge, flatOneFormAt_eq_oneFormOfLinear,
    flatOneFormAt_eq_oneFormOfLinear]
  exact fiberHodgeStar_two_wedge_oneForm (g x).toBilinForm (bijective_toBilinForm g x)
    (by rw [TauCeti.finrank_tangentSpace, h4])
    ((metricVolumeForm g o h4).val x) (metricVolumeForm_ne_zero g o h4 x) (U x) (V x) w

/-- Pointwise evaluation of the smooth Hodge star of a 3-form `η` on a four-dimensional Lorentzian
null tetrad `(s, l, α, n)`. -/
theorem hodgeStarForm_three_tetrad (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {x : M} (s l α n : TangentSpace I x)
    (hss : g x s s = 1) (hαα : g x α α = 1) (hnl : g x n l = -1)
    (hll : g x l l = 0) (hnn : g x n n = 0) (hsl : g x s l = 0)
    (hsα : g x s α = 0) (hsn : g x s n = 0) (hlα : g x l α = 0) (hαn : g x α n = 0)
    (η : SmoothForm I M ℝ 3) :
    let starη := (hodgeStarForm g o h4 (show 3 + 1 = 4 by rfl) η).val x
    let ε := (metricVolumeForm g o h4).val x ![s, l, α, n]
    starη ![s] = ε * η.val x ![l, α, n] ∧
      starη ![l] = ε * η.val x ![s, l, α] ∧
      starη ![α] = ε * η.val x ![s, l, n] ∧
      starη ![n] = ε * η.val x ![s, α, n] := by
  rw [hodgeStarForm_apply]
  exact fiberHodgeStar_three_tetrad (g x).toBilinForm (bijective_toBilinForm g x)
    (by rw [TauCeti.finrank_tangentSpace, h4])
    ((metricVolumeForm g o h4).val x) (metricVolumeForm_ne_zero g o h4 x) s l α n
    hss hαα hnl ((g.apply_comm x l n).trans hnl) hll hnn hsl ((g.apply_comm x l s).trans hsl)
    hsα ((g.apply_comm x α s).trans hsα) hsn ((g.apply_comm x n s).trans hsn)
    hlα ((g.apply_comm x α l).trans hlα) hαn ((g.apply_comm x n α).trans hαn) (η.val x)

/-- Pointwise Hodge star identity `*(α♭ ∧ l♭) = Ω ![s, l, α, n] • (s♭ ∧ l♭)` on a four-dimensional
Lorentzian null tetrad `(s, l, α, n)`. -/
theorem fiberHodgeStar_two_tetrad_flat (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {x : M} (s l α n : TangentSpace I x)
    (hss : g x s s = 1) (hαα : g x α α = 1) (hnl : g x n l = -1)
    (hll : g x l l = 0) (hnn : g x n n = 0) (hsl : g x s l = 0)
    (hsα : g x s α = 0) (hsn : g x s n = 0) (hlα : g x l α = 0) (hαn : g x α n = 0) :
    fiberHodgeStar (g x).toBilinForm (bijective_toBilinForm g x)
      (by rw [TauCeti.finrank_tangentSpace, h4])
      ((metricVolumeForm g o h4).val x) (metricVolumeForm_ne_zero g o h4 x)
      (show 2 + 2 = 4 by rfl)
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (flatOneFormAt g α) (flatOneFormAt g l)) =
      (metricVolumeForm g o h4).val x ![s, l, α, n] •
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (flatOneFormAt g s) (flatOneFormAt g l) := by
  simp only [flatOneFormAt_eq_oneFormOfLinear]
  exact fiberHodgeStar_two_tetrad (g x).toBilinForm (bijective_toBilinForm g x)
    (by rw [TauCeti.finrank_tangentSpace, h4])
    ((metricVolumeForm g o h4).val x) (metricVolumeForm_ne_zero g o h4 x) s l α n
    hss hαα hnl ((g.apply_comm x l n).trans hnl) hll hnn hsl ((g.apply_comm x l s).trans hsl)
    hsα ((g.apply_comm x α s).trans hsα) hsn ((g.apply_comm x n s).trans hsn)
    hlα ((g.apply_comm x α l).trans hlα) hαn ((g.apply_comm x n α).trans hαn)

/-- Smooth Hodge star identity `*(α♭ ∧ l♭) = ε • (s♭ ∧ l♭)` for smooth four-dimensional Lorentzian
null tetrad fields `(s, l, α, n)`. -/
theorem hodgeStarForm_two_tetrad_wedge (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4)
    (s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (htet : ∀ x, g x (s x) (s x) = 1 ∧ g x (α x) (α x) = 1 ∧ g x (n x) (l x) = -1 ∧
      g x (l x) (l x) = 0 ∧ g x (n x) (n x) = 0 ∧ g x (s x) (l x) = 0 ∧
      g x (s x) (α x) = 0 ∧ g x (s x) (n x) = 0 ∧ g x (l x) (α x) = 0 ∧
      g x (α x) (n x) = 0) :
    (hodgeStarForm g o h4 (show 2 + 2 = 4 by rfl)
      (SmoothForm.wedge (flatForm g α) (flatForm g l))).val =
      fun x ↦ (metricVolumeForm g o h4).val x ![s x, l x, α x, n x] •
        (SmoothForm.wedge (flatForm g s) (flatForm g l)).val x := by
  funext x
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet x
  rw [hodgeStarForm_apply, wedge_flat_eq_pairedWedge, wedge_flat_eq_pairedWedge]
  exact fiberHodgeStar_two_tetrad_flat g o h4 (s x) (l x) (α x) (n x)
    hss hαα hnl hll hnn hsl hsα hsn hlα hαn

/-- Double Hodge star involution `**(α♭ ∧ l♭) = -(α♭ ∧ l♭)` on a smooth four-dimensional Lorentzian
null tetrad `(s, l, α, n)`. -/
theorem hodgeStarForm_hodgeStarForm_two_tetrad (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4)
    (s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (htet : ∀ x, g x (s x) (s x) = 1 ∧ g x (α x) (α x) = 1 ∧ g x (n x) (l x) = -1 ∧
      g x (l x) (l x) = 0 ∧ g x (n x) (n x) = 0 ∧ g x (s x) (l x) = 0 ∧
      g x (s x) (α x) = 0 ∧ g x (s x) (n x) = 0 ∧ g x (l x) (α x) = 0 ∧
      g x (α x) (n x) = 0) :
    hodgeStarForm g o h4 (show 2 + 2 = 4 by rfl)
      (hodgeStarForm g o h4 (show 2 + 2 = 4 by rfl)
        (SmoothForm.wedge (flatForm g α) (flatForm g l))) =
      -(SmoothForm.wedge (flatForm g α) (flatForm g l)) := by
  ext x w
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet x
  have h1 : (hodgeStarForm g o h4 (show 2 + 2 = 4 by rfl)
      (SmoothForm.wedge (flatForm g α) (flatForm g l))).val x =
      (metricVolumeForm g o h4).val x ![s x, l x, α x, n x] •
        (SmoothForm.wedge (flatForm g s) (flatForm g l)).val x :=
    congrFun (hodgeStarForm_two_tetrad_wedge g o h4 s l α n htet) x
  have hstar_sl := fiberHodgeStar_two_tetrad_flat g o h4 (-α x) (l x) (s x) (n x)
    (by simp [hαα]) hss hnl hll hnn
    (by simp [g.apply_comm x (α x) (l x), hlα])
    (by simp [g.apply_comm x (α x) (s x), hsα])
    (by simp [hαn]) ((g.apply_comm x (l x) (s x)).trans hsl) hsn
  have hΩ_swap : (metricVolumeForm g o h4).val x ![-α x, l x, s x, n x] =
      (metricVolumeForm g o h4).val x ![s x, l x, α x, n x] := by
    let Ωx : TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ := (metricVolumeForm g o h4).val x
    have hsw := Ωx.map_swap ![s x, l x, α x, n x] (show (0 : Fin 4) ≠ 2 by decide)
    have hneg := Ωx.toAlternatingMap.map_update_smul ![α x, l x, s x, n x]
      (0 : Fin 4) (-1 : ℝ) (α x)
    rw [show (![s x, l x, α x, n x] ∘ Equiv.swap (0 : Fin 4) 2 : Fin 4 → TangentSpace I x) =
        ![α x, l x, s x, n x] from funext fun i ↦ by fin_cases i <;> rfl] at hsw
    rw [show Function.update ![α x, l x, s x, n x] (0 : Fin 4) ((-1 : ℝ) • α x) =
        ![-α x, l x, s x, n x] from funext fun i ↦ by fin_cases i <;> simp,
      show Function.update ![α x, l x, s x, n x] (0 : Fin 4) (α x) =
        ![α x, l x, s x, n x] from funext fun i ↦ by fin_cases i <;> rfl, hsw] at hneg
    simpa [Ωx] using hneg
  have hpneg : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (flatOneFormAt g (-α x)) (flatOneFormAt g (l x)) w =
      -(SmoothForm.wedge (flatForm g α) (flatForm g l)).val x w := by
    have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hw, ContinuousAlternatingMap.pairedWedge_apply_one_one, SmoothForm.wedge_apply_one_one]
    simp only [flatOneFormAt_apply, flatForm_apply, ContinuousLinearMap.mul_apply', map_neg,
      neg_apply, Matrix.cons_val_zero]
    ring
  rw [hodgeStarForm_apply, h1, map_smul, wedge_flat_eq_pairedWedge]
  change (metricVolumeForm g o h4).val x ![s x, l x, α x, n x] *
      fiberHodgeStar (g x).toBilinForm (bijective_toBilinForm g x)
        (by rw [TauCeti.finrank_tangentSpace, h4])
        ((metricVolumeForm g o h4).val x) (metricVolumeForm_ne_zero g o h4 x)
        (show 2 + 2 = 4 by rfl)
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          (flatOneFormAt g (s x)) (flatOneFormAt g (l x))) w = _
  rw [hstar_sl, hΩ_swap]
  simp only [smul_apply, neg_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply, smul_eq_mul]
  rw [hpneg]
  have hsq : ((metricVolumeForm g o h4).val x ![s x, l x, α x, n x]) ^ 2 = 1 :=
    metricVolumeForm_tetrad_sq g o h4 (s x) (l x) (α x) (n x)
      hss hαα hnl hll hnn hsl hsα hsn hlα hαn
  rw [mul_neg, mul_neg, ← mul_assoc, ← sq, hsq, one_mul]

end SmoothHodgeStar

end

end Lorentzian
