/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Grassmannian.SchubertDecomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertVariety
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import PaperLib.LinearAlgebra.Grassmannian.FiniteCard
import PaperLib.LinearAlgebra.Grassmannian.SchubertSection

/-!
# Schubert Codes and Minimum-Weight Codewords

This module formalizes Schubert codes `PaperLib.Grassmannian.schubertCode b α` associated with
the Plücker projective system of a Schubert variety `Ω_α(b) ⊆ Gr_K(ℓ, V)` over a finite field `K`
(Ghorpade–Lachaud 2000; Ghorpade–Tsfasman 2005), proves the minimum-distance formula
`d(C_α(ℓ, V, b)) = |K|^(schubertDim α)` (Xiang 2008, Theorem 2; Ghorpade–Singh 2018,
Theorem 3.6), and establishes the correspondence between minimum-weight codewords and maximum
Schubert hyperplane sections (Ghorpade–Singh 2018, Theorems 5.3 and 5.5), including the Grassmann
code specialization (Nogin 1996), all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Grassmannian.schubertPluckerRep`: canonical nonzero Plücker representative in
  `pluckerSchubertSubspace b α` for a point `L : schubertSubvariety b α`.
* `PaperLib.Grassmannian.schubertCodeEval`: evaluation linear map from
  `Module.Dual K (pluckerSchubertSubspace b α)` to functions on `schubertSubvariety b α`.
* `PaperLib.Grassmannian.schubertCode`: the projective-system linear code `C_α(ℓ, V, b)` of
  dimension `(Finset.Iic α).card`.
* `PaperLib.Grassmannian.schubertHyperplaneOfDual`: projective subspace of `ℙ(W_α(b))` cut out by
  a linear functional on `pluckerSchubertSubspace b α`.

## Main results

* `PaperLib.Grassmannian.schubertCodeEval_injective`,
  `PaperLib.Grassmannian.finrank_schubertCode`,
  `PaperLib.Grassmannian.schubertCode_ne_bot`: injectivity, exact dimension, and non-triviality
  of `C_α(ℓ, V, b)`.
* `PaperLib.Grassmannian.pluckerEmbedding_mem_schubertHyperplaneOfDual_iff`,
  `PaperLib.Grassmannian.isSchubertHyperplane_schubertHyperplaneOfDual`,
  `PaperLib.Grassmannian.exists_dual_schubertHyperplaneOfDual_eq`,
  `PaperLib.Grassmannian.hammingNorm_schubertCodeEval`: correspondence between nonzero codewords
  and Schubert hyperplanes, and the Hamming weight formula `|Ω_α(b)| - |P_φ ∩ Ω_α(b)|`.
* Minimum-distance and minimum-weight codeword theorems in `PaperLib.Grassmannian`:
  `pow_schubertDim_le_hammingNorm`, `hammingMinDist_schubertCode`,
  `hammingNorm_schubertCodeEval_eq_minDist_iff`, and
  `hammingNorm_schubertCodeEval_eq_minDist_of_isSchubertDecomposableHyperplane`.
* `PaperLib.Grassmannian.card_topSchubertSubvariety`,
  `PaperLib.Grassmannian.finrank_grassmannCode`,
  `PaperLib.Grassmannian.hammingMinDist_grassmannCode`: Grassmann code parameter specialization.
* `PaperLib.Grassmannian.schubertCode_schubertDivisorIndex24_zmod2`: concrete `[19, 5, 8]_2`
  Schubert code evaluation on `ZMod 2`.

## References

* S. R. Ghorpade and G. Lachaud, *Higher weights of Grassmann codes*, Coding Theory,
  Cryptography and Related Areas (Guanajuato, 1998), Springer, 2000, pp. 122–131,
  doi:10.1007/978-3-642-57189-3_11.
* S. R. Ghorpade and M. A. Tsfasman, *Schubert varieties, linear codes and enumerative
  combinatorics*, Finite Fields Appl. **11** (2005), 684–699, doi:10.1016/j.ffa.2004.09.002.
* X. Xiang, *On the minimum distance conjecture for Schubert codes*, IEEE Trans. Inform.
  Theory **54** (2008), 486–488, doi:10.1109/tit.2007.911283.
* S. R. Ghorpade and P. Singh, *Minimum distance and the minimum weight codewords of Schubert
  codes*, Finite Fields Appl. **49** (2018), 1–28, doi:10.1016/j.ffa.2017.08.014.
* D. Y. Nogin, *Codes associated to Grassmannians*, Arithmetic, Geometry and Coding Theory
  (Luminy, 1993), de Gruyter, 1996, pp. 145–154.
* M. Tsfasman, S. Vlăduț, and D. Nogin, *Algebraic Geometric Codes: Basic Notions*,
  Mathematical Surveys and Monographs 139, Amer. Math. Soc., 2007, doi:10.1090/surv/139.
* Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen, *Towards the characterization of minimum weight
  codewords of Schubert codes*, arXiv:2603.14247 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset LinearAlgebra.Projectivization
open Grassmannian

namespace PaperLib.Grassmannian

/-! ### 1. Definition and Dimension of Schubert Codes -/

section DefinitionAndDimension

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private lemma rep_mem_pluckerSchubertSubspace {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) {L : Grassmannian K ℓ V} (hL : L ∈ schubertSubvariety b α) :
    (pluckerEmbedding L).rep ∈ pluckerSchubertSubspace b α := by
  have h1 : Projectivization.mk K (pluckerEmbedding L).rep (pluckerEmbedding L).rep_ne_zero ∈
      (pluckerSchubertSubspace b α).projectivization := by
    rw [(pluckerEmbedding L).mk_rep]
    exact (mem_schubertSubvariety_iff_pluckerEmbedding b α L).mp hL
  rw [← Projectivization.Subspace.mem_submodule_iff _ (pluckerEmbedding L).rep_ne_zero,
    Projectivization.Subspace.submodule.apply_symm_apply] at h1
  exact h1

/-- Canonical nonzero Plücker representative in `pluckerSchubertSubspace b α` for a point
`L : schubertSubvariety b α`. -/
noncomputable def schubertPluckerRep {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (L : schubertSubvariety b α) : pluckerSchubertSubspace b α :=
  ⟨(pluckerEmbedding L.val).rep, rep_mem_pluckerSchubertSubspace b α L.property⟩

/-- Coercion of `schubertPluckerRep b α L` to `⋀[K]^ℓ V`. -/
@[simp]
theorem coe_schubertPluckerRep {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (L : schubertSubvariety b α) :
    (schubertPluckerRep b α L : ⋀[K]^ℓ V) = (pluckerEmbedding L.val).rep := by rfl

/-- `schubertPluckerRep b α L` is nonzero in `⋀[K]^ℓ V`. -/
theorem schubertPluckerRep_ne_zero {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (L : schubertSubvariety b α) :
    (schubertPluckerRep b α L : ⋀[K]^ℓ V) ≠ 0 := by
  rw [coe_schubertPluckerRep]
  exact (pluckerEmbedding L.val).rep_ne_zero

/-- Projectivizing `schubertPluckerRep b α L` recovers `pluckerEmbedding L.1`. -/
theorem mk_schubertPluckerRep {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (L : schubertSubvariety b α) :
    Projectivization.mk K (schubertPluckerRep b α L : ⋀[K]^ℓ V)
        (schubertPluckerRep_ne_zero b α L) =
      pluckerEmbedding L.val := by
  simp only [coe_schubertPluckerRep]
  exact (pluckerEmbedding L.val).mk_rep

/-- Evaluation linear map from `Module.Dual K (pluckerSchubertSubspace b α)` to functions on
`schubertSubvariety b α`, defining the projective system code of `Ω_α(b)`. -/
noncomputable def schubertCodeEval {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Module.Dual K (pluckerSchubertSubspace b α) →ₗ[K] (schubertSubvariety b α → K) where
  toFun φ L := φ (schubertPluckerRep b α L)
  map_add' φ₁ φ₂ := by ext L; simp
  map_smul' c φ := by ext L; simp

/-- Coordinate evaluation formula for `schubertCodeEval`. -/
@[simp]
theorem schubertCodeEval_apply {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (φ : Module.Dual K (pluckerSchubertSubspace b α)) (L : schubertSubvariety b α) :
    schubertCodeEval b α φ L = φ (schubertPluckerRep b α L) := by rfl

private lemma exists_extend_dual {E : Type*} [AddCommGroup E] [Module K E]
    (W : Submodule K E) (φ : Module.Dual K W) :
    ∃ ψ : Module.Dual K E, ∀ y : W, ψ y.val = φ y := by
  obtain ⟨g, hg⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  refine ⟨φ.comp g, fun y ↦ ?_⟩
  rw [LinearMap.comp_apply]
  exact congrArg φ (LinearMap.congr_fun hg y)

/-- Non-degeneracy of `Ω_α(b)` in `ℙ(W_α(b))` implies injectivity of `schubertCodeEval b α`. -/
theorem schubertCodeEval_injective {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Function.Injective (schubertCodeEval b α) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  obtain ⟨ψ, hψ⟩ := exists_extend_dual (pluckerSchubertSubspace b α) φ
  ext ⟨x, hx⟩
  have hzero : ∀ L ∈ schubertSubvariety b α, ψ (pluckerEmbedding L).rep = 0 := fun L hL ↦ by
    have h1 := congr_fun hφ ⟨L, hL⟩
    rw [schubertCodeEval_apply, Pi.zero_apply] at h1
    have h2 : ψ (schubertPluckerRep b α ⟨L, hL⟩ : ⋀[K]^ℓ V) =
        φ (schubertPluckerRep b α ⟨L, hL⟩) := hψ _
    rw [coe_schubertPluckerRep] at h2
    exact h2.trans h1
  have hx0 := eq_zero_on_pluckerSchubertSubspace_of_schubertSubvariety b α hzero hx
  exact (hψ ⟨x, hx⟩).symm.trans hx0

/-- The **Schubert code** `C_α(ℓ, V, b)` associated with `Ω_α(b)`. -/
noncomputable def schubertCode {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) : TauCeti.LinearCode K (schubertSubvariety b α) :=
  LinearMap.range (schubertCodeEval b α)

/-- Membership characterization for `schubertCode b α`. -/
theorem mem_schubertCode_iff {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {c : schubertSubvariety b α → K} :
    c ∈ schubertCode b α ↔
      ∃ φ : Module.Dual K (pluckerSchubertSubspace b α), schubertCodeEval b α φ = c := by rfl

private lemma finrank_schubertCode_eq_pluckerSubspace {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Module.finrank K (schubertCode b α) = Module.finrank K (pluckerSchubertSubspace b α) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have h1 : Module.finrank K (schubertCode b α) =
      Module.finrank K (Module.Dual K (pluckerSchubertSubspace b α)) :=
    (LinearEquiv.ofInjective (schubertCodeEval b α)
      (schubertCodeEval_injective b α)).symm.finrank_eq
  exact h1.trans (Subspace.dual_finrank_eq (K := K) (V := ↥(pluckerSchubertSubspace b α)))

/-- Dimension of the Schubert code: `dim_K C_α(ℓ, V, b) = |(Finset.Iic α)| = k_α`. -/
theorem finrank_schubertCode {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Module.finrank K (schubertCode b α) = (Finset.Iic α).card :=
  (finrank_schubertCode_eq_pluckerSubspace b α).trans (finrank_pluckerSchubertSubspace b α)

/-- Every Schubert code `C_α(ℓ, V, b)` is nonzero (`k_α ≥ 1`). -/
theorem schubertCode_ne_bot {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    schubertCode b α ≠ ⊥ := by
  intro hbot
  have hfin := finrank_schubertCode b α
  rw [hbot, finrank_bot] at hfin
  have hpos : 0 < (Finset.Iic α).card := Finset.card_pos.mpr ⟨α, Finset.mem_Iic.mpr le_rfl⟩
  omega

end DefinitionAndDimension

/-! ### 2. Hyperplane Correspondence, Hamming Weights, and Minimum Distance -/

section MinimumDistance

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The projective subspace of `ℙ(W_α(b))` cut out by a linear functional `φ` on
`pluckerSchubertSubspace b α`. -/
noncomputable def schubertHyperplaneOfDual {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (φ : Module.Dual K (pluckerSchubertSubspace b α)) :
    Projectivization.Subspace K (⋀[K]^ℓ V) :=
  ((LinearMap.ker φ).map (pluckerSchubertSubspace b α).subtype).projectivization

/-- Definitional unfolding of `schubertHyperplaneOfDual`. -/
theorem schubertHyperplaneOfDual_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (φ : Module.Dual K (pluckerSchubertSubspace b α)) :
    schubertHyperplaneOfDual b α φ =
      ((LinearMap.ker φ).map (pluckerSchubertSubspace b α).subtype).projectivization := by rfl

private lemma dualAnnihilatorHyperplane_inf_eq {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) {φ : Module.Dual K (pluckerSchubertSubspace b α)}
    {ψ : Module.Dual K (⋀[K]^ℓ V)} (hψ : ∀ y, ψ y.val = φ y) :
    dualAnnihilatorHyperplane ψ ⊓ (pluckerSchubertSubspace b α).projectivization =
      schubertHyperplaneOfDual b α φ := by
  refine Projectivization.Subspace.submodule.injective (Submodule.ext fun x ↦ ?_)
  simp only [Projectivization.Subspace.submodule_inf, dualAnnihilatorHyperplane_def,
    schubertHyperplaneOfDual_def, Projectivization.Subspace.submodule.apply_symm_apply,
    Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map, Submodule.coe_subtype]
  exact ⟨fun ⟨hxψ, hxW⟩ ↦ ⟨⟨x, hxW⟩, (hψ ⟨x, hxW⟩).symm.trans hxψ, rfl⟩,
    fun ⟨⟨x, hxW⟩, hxφ, hxe⟩ ↦ hxe ▸ ⟨(hψ ⟨x, hxW⟩).trans hxφ, hxW⟩⟩

/-- Vanishing of `schubertCodeEval b α φ` at `L` is equivalent to `pluckerEmbedding L.1`
lying in `schubertHyperplaneOfDual b α φ`. -/
theorem pluckerEmbedding_mem_schubertHyperplaneOfDual_iff {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (φ : Module.Dual K (pluckerSchubertSubspace b α)) (L : schubertSubvariety b α) :
    pluckerEmbedding L.val ∈ schubertHyperplaneOfDual b α φ ↔
      schubertCodeEval b α φ L = 0 := by
  rw [← (pluckerEmbedding L.val).mk_rep, schubertHyperplaneOfDual_def,
    ← Projectivization.Subspace.mem_submodule_iff _ (pluckerEmbedding L.val).rep_ne_zero,
    Projectivization.Subspace.submodule.apply_symm_apply, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyL : y = schubertPluckerRep b α L := Subtype.ext hyx
    rw [schubertCodeEval_apply, ← hyL]
    exact LinearMap.mem_ker.mp hy
  · intro h0
    rw [schubertCodeEval_apply] at h0
    exact ⟨schubertPluckerRep b α L, LinearMap.mem_ker.mpr h0, rfl⟩

/-- For any nonzero functional `φ`, `schubertHyperplaneOfDual b α φ` is a Schubert hyperplane
of `Ω_α(b)`. -/
theorem isSchubertHyperplane_schubertHyperplaneOfDual {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {φ : Module.Dual K (pluckerSchubertSubspace b α)} (hφ : φ ≠ 0) :
    IsSchubertHyperplane b α (schubertHyperplaneOfDual b α φ) := by
  obtain ⟨ψ, hψ⟩ := exists_extend_dual (pluckerSchubertSubspace b α) φ
  have hnot : ¬ pluckerSchubertSubspace b α ≤ LinearMap.ker ψ := by
    intro hle
    apply hφ
    ext y
    have hy : (y : ⋀[K]^ℓ V) ∈ LinearMap.ker ψ := hle y.property
    rw [LinearMap.mem_ker] at hy
    exact (hψ y).symm.trans hy
  have hP := isSchubertHyperplane_dualAnnihilatorHyperplane_inf b α ψ hnot
  rwa [dualAnnihilatorHyperplane_inf_eq b α hψ] at hP

/-- Every Schubert hyperplane `P` of `Ω_α(b)` arises as `schubertHyperplaneOfDual b α φ` for
some nonzero `φ : Module.Dual K (pluckerSchubertSubspace b α)`. -/
theorem exists_dual_schubertHyperplaneOfDual_eq {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)} (hP : IsSchubertHyperplane b α P) :
    ∃ φ : Module.Dual K (pluckerSchubertSubspace b α),
      φ ≠ 0 ∧ schubertHyperplaneOfDual b α φ = P := by
  rcases (isSchubertHyperplane_iff_exists_dual b α P).mp hP with ⟨ψ, hnot, rfl⟩
  let φ : Module.Dual K (pluckerSchubertSubspace b α) :=
    ψ.comp (pluckerSchubertSubspace b α).subtype
  have hφ : φ ≠ 0 := fun h0 ↦ hnot fun x hx ↦
    LinearMap.mem_ker.mpr (LinearMap.congr_fun h0 ⟨x, hx⟩)
  exact ⟨φ, hφ, (dualAnnihilatorHyperplane_inf_eq b α fun _ ↦ rfl).symm⟩

/-- Hamming weight formula for codewords of `schubertCode b α`:
`w_H(ev(φ)) = |Ω_α(b)| - |P_φ ∩ Ω_α(b)|`. -/
theorem hammingNorm_schubertCodeEval [DecidableEq K]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    [Fintype (schubertSubvariety b α)]
    (φ : Module.Dual K (pluckerSchubertSubspace b α)) :
    hammingNorm (schubertCodeEval b α φ) =
      Nat.card (schubertSubvariety b α) -
        Nat.card {L : Grassmannian K ℓ V //
          L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ schubertHyperplaneOfDual b α φ} := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (schubertSubvariety b α)))
    (p := fun L ↦ schubertCodeEval b α φ L ≠ 0)
  have hnorm : hammingNorm (schubertCodeEval b α φ) =
      (Finset.univ.filter fun L : schubertSubvariety b α ↦ schubertCodeEval b α φ L ≠ 0).card :=
    rfl
  have hzero : (Finset.univ.filter fun L : schubertSubvariety b α ↦
      ¬ schubertCodeEval b α φ L ≠ 0).card =
      Nat.card {L : Grassmannian K ℓ V //
        L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ schubertHyperplaneOfDual b α φ} := by
    simp_rw [not_ne_iff, ← pluckerEmbedding_mem_schubertHyperplaneOfDual_iff b α φ]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      ⟨fun L ↦ ⟨L.val.val, L.val.property, L.property⟩,
       fun L ↦ ⟨⟨L.val, L.property.1⟩, L.property.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← hnorm, hzero] at hsplit
  omega

private lemma pow_schubertDim_le_natCard_schubertSubvariety [Fintype K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Fintype.card K ^ schubertDim α ≤ Nat.card (schubertSubvariety b α) := by
  rw [natCard_schubertSubvariety]
  exact Finset.single_le_sum
    (f := fun β : Fin ℓ ↪o Fin m ↦ Fintype.card K ^ schubertDim β)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)

/-- Every nonzero codeword of `schubertCode b α` has Hamming weight ≥ `|K|^(schubertDim α)`. -/
theorem pow_schubertDim_le_hammingNorm [Fintype K] [DecidableEq K]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    [Fintype (schubertSubvariety b α)]
    {c : schubertSubvariety b α → K} (hc : c ∈ schubertCode b α) (hc0 : c ≠ 0) :
    Fintype.card K ^ schubertDim α ≤ hammingNorm c := by
  rcases (mem_schubertCode_iff b α).mp hc with ⟨φ, rfl⟩
  have hφ : φ ≠ 0 := fun h0 ↦ hc0 (by rw [h0, map_zero])
  have hP := isSchubertHyperplane_schubertHyperplaneOfDual b α hφ
  have hle := card_schubertHyperplane_le b α hP
  have hle_card := pow_schubertDim_le_natCard_schubertSubvariety b α
  rw [hammingNorm_schubertCodeEval]
  omega

/-- **Xiang (2008, Theorem 2) / Ghorpade–Singh (2018, Theorem 3.6)**: the minimum Hamming distance
of the Schubert code `C_α(ℓ, V, b)` over a finite field `K` equals `|K|^(schubertDim α)`. -/
theorem hammingMinDist_schubertCode [Fintype K] [DecidableEq K]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    [Fintype (schubertSubvariety b α)] :
    Set.hammingMinDist (schubertCode b α : Set (schubertSubvariety b α → K)) =
      Fintype.card K ^ schubertDim α := by
  have hne : (schubertCode b α).toAddSubgroup ≠ ⊥ := fun h ↦
    schubertCode_ne_bot b α (by ext x; exact AddSubgroup.ext_iff.mp h x)
  have hlb : Fintype.card K ^ schubertDim α ≤
      Set.hammingMinDist (schubertCode b α : Set (schubertSubvariety b α → K)) :=
    (Set.le_hammingMinDist_iff_hammingNorm (E := (schubertCode b α).toAddSubgroup) hne).mpr
      fun _ hc hc0 ↦ pow_schubertDim_le_hammingNorm b α hc hc0
  obtain ⟨P₀, hP₀⟩ := exists_schubertDecomposableHyperplane b α
  obtain ⟨φ₀, hφ₀, hP₀_eq⟩ := exists_dual_schubertHyperplaneOfDual_eq b α
    ((isSchubertDecomposableHyperplane_def b α P₀).mp hP₀).1
  have hc₀_mem : schubertCodeEval b α φ₀ ∈ (schubertCode b α : Set (schubertSubvariety b α → K)) :=
    ⟨φ₀, rfl⟩
  have hc₀_ne : schubertCodeEval b α φ₀ ≠ 0 := fun h0 ↦
    hφ₀ (schubertCodeEval_injective b α (h0.trans (map_zero _).symm))
  have hub : Set.hammingMinDist (schubertCode b α : Set (schubertSubvariety b α → K)) ≤
      hammingNorm (schubertCodeEval b α φ₀) :=
    Set.hammingMinDist_le_hammingNorm (schubertCode b α).zero_mem hc₀_mem hc₀_ne
  have hcard_eq : Nat.card {L : Grassmannian K ℓ V //
      L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ schubertHyperplaneOfDual b α φ₀} =
      Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α := by
    rw [hP₀_eq]
    exact card_schubertHyperplane_of_isSchubertDecomposableHyperplane b α hP₀
  have hle_card := pow_schubertDim_le_natCard_schubertSubvariety b α
  rw [hammingNorm_schubertCodeEval, hcard_eq, Nat.sub_sub_self hle_card] at hub
  exact le_antisymm hub hlb

/-- Characterization of minimum-weight codewords of `schubertCode b α`: a nonzero codeword
`schubertCodeEval b α φ` has minimum weight if and only if its Schubert hyperplane `P_φ` attains
the maximum hyperplane section `|Ω_α(b)| - |K|^(schubertDim α)`. -/
theorem hammingNorm_schubertCodeEval_eq_minDist_iff [Fintype K] [DecidableEq K]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    [Fintype (schubertSubvariety b α)]
    {φ : Module.Dual K (pluckerSchubertSubspace b α)} (hφ : φ ≠ 0) :
    hammingNorm (schubertCodeEval b α φ) =
        Set.hammingMinDist (schubertCode b α : Set (schubertSubvariety b α → K)) ↔
      Nat.card {L : Grassmannian K ℓ V //
          L ∈ schubertSubvariety b α ∧ pluckerEmbedding L ∈ schubertHyperplaneOfDual b α φ} =
        Nat.card (schubertSubvariety b α) - Fintype.card K ^ schubertDim α := by
  have hP := isSchubertHyperplane_schubertHyperplaneOfDual b α hφ
  have hle_sec := card_schubertHyperplane_le b α hP
  have hle_card := pow_schubertDim_le_natCard_schubertSubvariety b α
  rw [hammingNorm_schubertCodeEval, hammingMinDist_schubertCode b α]
  omega

/-- **Ghorpade–Singh (2018, Theorem 5.3), codeword form**: every Schubert decomposable hyperplane
produces a minimum-weight codeword of `schubertCode b α`. -/
theorem hammingNorm_schubertCodeEval_eq_minDist_of_isSchubertDecomposableHyperplane
    [Finite K] [DecidableEq K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) [Fintype (schubertSubvariety b α)]
    {φ : Module.Dual K (pluckerSchubertSubspace b α)}
    (hdec : IsSchubertDecomposableHyperplane b α (schubertHyperplaneOfDual b α φ)) :
    hammingNorm (schubertCodeEval b α φ) =
      Set.hammingMinDist (schubertCode b α : Set (schubertSubvariety b α → K)) := by
  let _ := Fintype.ofFinite K
  have hφ : φ ≠ 0 := by
    intro h0
    have hP := ((isSchubertDecomposableHyperplane_def b α _).mp hdec).1
    have hcov := (isSchubertHyperplane_iff_covBy_submodule b α _).mp hP
    have htop : (schubertHyperplaneOfDual b α φ).submodule = pluckerSchubertSubspace b α := by
      rw [schubertHyperplaneOfDual_def, Projectivization.Subspace.submodule.apply_symm_apply, h0,
        LinearMap.ker_zero, Submodule.map_top, Submodule.range_subtype]
    exact hcov.ne htop
  exact (hammingNorm_schubertCodeEval_eq_minDist_iff b α hφ).mpr
    (card_schubertHyperplane_of_isSchubertDecomposableHyperplane b α hdec)

end MinimumDistance

/-! ### 3. Grassmann Code Parameters and Concrete Witness -/

section GrassmannSpecialization

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Nogin (1996)**: length of the Grassmann code `C_{(m - ℓ, ..., m - 1)}(ℓ, V, b)` equals the
Gaussian binomial coefficient `qBinom |K| m ℓ`. -/
theorem card_topSchubertSubvariety [Fintype K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (hℓm : ℓ ≤ m) :
    Nat.card (schubertSubvariety b (topSchubertIndex hℓm)) = qBinom (Fintype.card K) m ℓ := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  rw [schubertSubvariety_top, Nat.card_congr (Equiv.Set.univ _),
    natCard_eq_qBinom K ℓ V, Nat.card_eq_fintype_card, hfinV]

/-- Dimension of the Grassmann code equals `Nat.choose m ℓ`. -/
theorem finrank_grassmannCode {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓm : ℓ ≤ m) :
    Module.finrank K (schubertCode b (topSchubertIndex hℓm)) = Nat.choose m ℓ := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have htop : pluckerSchubertSubspace b (topSchubertIndex hℓm) = ⊤ := by
    rw [pluckerSchubertSubspace_def]
    have himg : ((fun β : Fin ℓ ↪o Fin m ↦ b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv β)) ''
        {β : Fin ℓ ↪o Fin m | β ≤ topSchubertIndex hℓm}) = Set.range (b.exteriorPower ℓ) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun ⟨β, _, h⟩ ↦ ⟨_, h⟩, fun ⟨s, h⟩ ↦ ⟨Set.powersetCard.ofFinEmbEquiv.symm s,
        le_topSchubertIndex hℓm _, ?_⟩⟩
      simp [h]
    rw [himg, (b.exteriorPower ℓ).span_eq]
  rw [finrank_schubertCode_eq_pluckerSubspace, htop, finrank_top,
    Module.finrank_eq_card_basis (b.exteriorPower ℓ), ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Nogin (1996)**: minimum Hamming distance of the Grassmann code equals `|K|^(ℓ * (m - ℓ))`. -/
theorem hammingMinDist_grassmannCode [Fintype K] [DecidableEq K] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (hℓm : ℓ ≤ m)
    [Fintype (schubertSubvariety b (topSchubertIndex hℓm))] :
    Set.hammingMinDist
        (schubertCode b (topSchubertIndex hℓm) :
          Set (schubertSubvariety b (topSchubertIndex hℓm) → K)) =
      Fintype.card K ^ (ℓ * (m - ℓ)) := by
  rw [hammingMinDist_schubertCode, schubertDim_topSchubertIndex]

/-- Concrete witness: over `ZMod 2`, the Schubert code for `α = (1, 3)` in `Gr(2, 4)` is a
`[19, 5, 8]_2` linear code. -/
theorem schubertCode_schubertDivisorIndex24_zmod2 :
    let _ : Fintype (schubertSubvariety (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24) :=
      Fintype.ofFinite _
    Nat.card (schubertSubvariety (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24) = 19 ∧
      Module.finrank (ZMod 2)
        (schubertCode (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24) = 5 ∧
      Set.hammingMinDist
        (schubertCode (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24 :
          Set (schubertSubvariety (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24 → ZMod 2)) =
        8 := by
  intro _
  refine ⟨natCard_schubertSubvariety_schubertDivisorIndex24_zmod2, ?_, ?_⟩
  · rw [finrank_schubertCode]
    have hbij : (Finset.Iic schubertDivisorIndex24).card =
        ((Finset.range 2 ×ˢ Finset.range 4).filter fun p : ℕ × ℕ ↦ p.1 < p.2).card := by
      refine Finset.card_bij (fun β _ ↦ ((β 0 : ℕ), (β 1 : ℕ))) (fun β hβ ↦ ?_)
        (fun _ _ _ _ h ↦ DFunLike.ext _ _ fun i ↦ Fin.ext
          (by fin_cases i <;> [exact congr_arg Prod.fst h; exact congr_arg Prod.snd h]))
        (fun p hp ↦ ?_)
      · have hle := Finset.mem_Iic.mp hβ
        have h0 : (β 0 : ℕ) ≤ 1 := Fin.le_iff_val_le_val.mp (by simpa using hle 0)
        have h1 : (β 1 : ℕ) ≤ 3 := Fin.le_iff_val_le_val.mp (by simpa using hle 1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h0),
           Finset.mem_range.mpr (Nat.lt_succ_of_le h1)⟩,
          Fin.lt_def.mp (β.strictMono (by decide : (0 : Fin 2) < 1))⟩
      · rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
        have hp1' : p.1 < 2 := Finset.mem_range.mp hp1
        have hp2' : p.2 < 4 := Finset.mem_range.mp hp2
        refine ⟨OrderEmbedding.ofStrictMono ![⟨p.1, by omega⟩, ⟨p.2, hp2'⟩] (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]),
          Finset.mem_Iic.mpr (fun i ↦ Fin.le_iff_val_le_val.mpr (by
            fin_cases i <;> dsimp [OrderEmbedding.ofStrictMono]
            · simp only [schubertDivisorIndex24_zero, Fin.val_one]; omega
            · simp only [schubertDivisorIndex24_one]; omega)),
          rfl⟩
    rw [hbij]
    decide
  · rw [hammingMinDist_schubertCode, schubertDim_schubertDivisorIndex24]
    decide

end GrassmannSpecialization

end PaperLib.Grassmannian
