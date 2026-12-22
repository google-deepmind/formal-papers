module

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.Coding.ReedMuller.Projective
public import PaperLib.InformationTheory.Coding.ReedMuller.ProjectiveDual
public import PaperLib.InformationTheory.Coding.SupportDesign
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Action

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Reed–Muller Automorphisms, Representative Bridges, and Support Designs

This module extends `PaperLib.InformationTheory.Coding.ReedMuller.Projective` and
`ProjectiveDual` with representative-family bridges, the projective general linear action, and
support $2$-designs under standard Lean axioms:

1. **Point count and representative-family bridges**: `card_projectivization_fin_eq_div`,
   `evalMapWith`, `codeWith`, `codeWith_isMonomialEquivalent_code`,
   `euclideanDual_codeWith_of_not_dvd`, the binary representative coincidence
   `code_eq_codeWith_rep_of_card_eq_two`, and the degree-$1$ Simplex bridges
   `codeWith_one_eq_simplexCodeWith`, `codeWith_one_rep_eq_simplexCode`,
   `code_one_isMonomialEquivalent_simplexCode`.
2. **Projective general linear action, $2$-transitivity, and Berger's lemma**: `pglPermSubgroup`,
   `toPermHom_pgl_injective`, `isMultiplyPretransitive_one_pglPermSubgroup`,
   `isMultiplyPretransitive_two_pglPermSubgroup`,
   `pglPermSubgroup_le_coordPermMonomialAut_codeWith`, `pglPermSubgroup_le_coordPermMonomialAut`,
   `pglPermSubgroup_le_coordPermSemilinearAut_codeWith`, and
   `pglPermSubgroup_le_coordPermSemilinearAut`.
3. **Support $2$-designs of projective Reed–Muller codes**: `supportBlocks_isTDesign_two_codeWith`,
   `supportBlocks_isTDesign_two`, `supportBlocks_isTDesign_one`, and the sharpness witness
   `weightDistribution_one_code_zmod_two_one_two_ne_zero`.

## Main declarations

* `ProjectiveReedMuller.card_projectivization_fin_eq_div`,
  `ProjectiveReedMuller.evalMapWith`, `ProjectiveReedMuller.evalMapWith_def`,
  `ProjectiveReedMuller.evalMapWith_apply`, `ProjectiveReedMuller.evalMapWith_stdRep`,
  `ProjectiveReedMuller.codeWith`, `ProjectiveReedMuller.codeWith_def`,
  `ProjectiveReedMuller.mem_codeWith`, `ProjectiveReedMuller.codeWith_stdRep`,
  `ProjectiveReedMuller.codeWith_isMonomialEquivalent_code`,
  `ProjectiveReedMuller.euclideanDual_codeWith_of_not_dvd`,
  `ProjectiveReedMuller.code_eq_codeWith_rep_of_card_eq_two`,
  `ProjectiveReedMuller.codeWith_one_eq_simplexCodeWith`,
  `ProjectiveReedMuller.codeWith_one_rep_eq_simplexCode`,
  `ProjectiveReedMuller.code_one_isMonomialEquivalent_simplexCode`.
* `ProjectiveReedMuller.pglPermSubgroup`, `ProjectiveReedMuller.pglPermSubgroup_def`,
  `ProjectiveReedMuller.mem_pglPermSubgroup`, `ProjectiveReedMuller.toPermHom_pgl_injective`,
  `ProjectiveReedMuller.isMultiplyPretransitive_one_pglPermSubgroup`,
  `ProjectiveReedMuller.isMultiplyPretransitive_two_pglPermSubgroup`,
  `ProjectiveReedMuller.pglPermSubgroup_le_coordPermMonomialAut_codeWith`,
  `ProjectiveReedMuller.pglPermSubgroup_le_coordPermMonomialAut`,
  `ProjectiveReedMuller.pglPermSubgroup_le_coordPermSemilinearAut_codeWith`,
  `ProjectiveReedMuller.pglPermSubgroup_le_coordPermSemilinearAut`.
* `ProjectiveReedMuller.supportBlocks_isTDesign_two_codeWith`,
  `ProjectiveReedMuller.supportBlocks_isTDesign_two`,
  `ProjectiveReedMuller.supportBlocks_isTDesign_one`,
  `ProjectiveReedMuller.weightDistribution_one_code_zmod_two_one_two_ne_zero`.

## References

* Cunsheng Ding, Zhonghua Sun, Qianqian Yan, *The Support Designs of Several Families of Lifted
  Linear Codes*, arXiv:2407.15104 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped BigOperators Matrix

namespace ProjectiveReedMuller

/-! ### 1. Point count, representative bridges, and Simplex specialization -/

section RepresentativeBridge

/-- Closed division formula for the point count of `ℙ^n(F)` over a finite field `F`:
`Fintype.card (Projectivization F (Fin (n + 1) → F)) = (|F|^(n + 1) - 1) / (|F| - 1)`. -/
theorem card_projectivization_fin_eq_div (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    Fintype.card (Projectivization F (Fin (n + 1) → F)) =
      (Fintype.card F ^ (n + 1) - 1) / (Fintype.card F - 1) :=
  Nat.eq_div_of_mul_eq_left (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)
    (by rw [mul_comm]; exact card_F_sub_one_mul_card_projectivization F n)

/-- Homogeneous evaluation linear map associated to an arbitrary representative family
`rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)`. -/
noncomputable def evalMapWith (F : Type*) [Field F] (n k : ℕ)
    (rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F k →ₗ[F]
      (Projectivization F (Fin (n + 1) → F) → F) where
  toFun f P := MvPolynomial.eval (rep P) f.val
  map_add' f g := by ext P; simp
  map_smul' a f := by ext P; simp

/-- Definitional expansion of `ProjectiveReedMuller.evalMapWith`. -/
theorem evalMapWith_def (F : Type*) [Field F] (n k : ℕ)
    (rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)) :
    evalMapWith F n k rep =
      { toFun := fun f P ↦ MvPolynomial.eval (rep P) f.val
        map_add' := fun f g ↦ by ext P; simp
        map_smul' := fun a f ↦ by ext P; simp } := by
  rfl

@[simp, grind =]
theorem evalMapWith_apply (F : Type*) [Field F] (n k : ℕ)
    (rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F k)
    (P : Projectivization F (Fin (n + 1) → F)) :
    evalMapWith F n k rep f P = MvPolynomial.eval (rep P) f.val := by
  rfl

/-- Projective Reed–Muller code of order `k` in projective dimension `n` with respect to an
arbitrary representative family `rep`. -/
noncomputable def codeWith (F : Type*) [Field F] (n k : ℕ)
    (rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)) :
    TauCeti.LinearCode F (Projectivization F (Fin (n + 1) → F)) :=
  LinearMap.range (evalMapWith F n k rep)

/-- Definitional expansion of `ProjectiveReedMuller.codeWith`. -/
theorem codeWith_def (F : Type*) [Field F] (n k : ℕ)
    (rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)) :
    codeWith F n k rep = LinearMap.range (evalMapWith F n k rep) := by
  rfl

@[simp, grind =]
theorem mem_codeWith {F : Type*} [Field F] {n k : ℕ}
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    {w : Projectivization F (Fin (n + 1) → F) → F} :
    w ∈ codeWith F n k rep ↔
      ∃ f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F k,
        evalMapWith F n k rep f = w :=
  LinearMap.mem_range

/-- `codeWith F n k stdRep` coincides with canonical `ProjectiveReedMuller.code F n k`. -/
@[simp]
theorem codeWith_stdRep (F : Type*) [Field F] [DecidableEq F] (n k : ℕ) :
    codeWith F n k stdRep = code F n k := by
  ext c
  rw [mem_codeWith, mem_code_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.val, f.property, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩

private lemma codeWith_eq_map_code {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (u : Projectivization F (Fin (n + 1) → F) → Fˣ)
    (hu : ∀ P, (u P : F) • stdRep P = rep P) :
    codeWith F n k rep =
      (code F n k).map (TauCeti.monomialEquiv (fun P ↦ u P ^ k) (Equiv.refl _) :
        (Projectivization F (Fin (n + 1) → F) → F) →ₗ[F] _) := by
  ext w
  rw [Submodule.mem_map_equiv, mem_codeWith, mem_code_iff]
  let D := TauCeti.monomialEquiv (fun P ↦ u P ^ k) (Equiv.refl _)
  have hD (f : MvPolynomial (Fin (n + 1)) F) (hf : f.IsHomogeneous k) :
      D (fun P ↦ MvPolynomial.eval (stdRep P) f) = evalMapWith F n k rep ⟨f, hf⟩ := by
    ext P
    simp [D, TauCeti.monomialEquiv_apply, ← hu P, hf.eval_smul]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    refine ⟨f, hf, ?_⟩
    exact (D.symm_apply_eq.mpr (hD f hf).symm).symm
  · rintro ⟨f, hf, hfe⟩
    refine ⟨⟨f, hf⟩, ?_⟩
    have h1 : w = D (fun P ↦ MvPolynomial.eval (stdRep P) f) :=
      D.symm_apply_eq.mp hfe.symm
    rw [h1, hD f hf]

/-- Any valid choice of nonzero projective representatives `rep` yields a projective Reed–Muller
code monomially equivalent to canonical `ProjectiveReedMuller.code F n k`. -/
theorem codeWith_isMonomialEquivalent_code {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ P : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep P ≠ 0, Projectivization.mk F (rep P) hr = P) :
    TauCeti.IsMonomialEquivalent (code F n k) (codeWith F n k rep) := by
  have hu (P : Projectivization F (Fin (n + 1) → F)) :
      ∃ a : Fˣ, (a : F) • stdRep P = rep P := by
    obtain ⟨hr, hmk⟩ := hrep P
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F (rep P) (stdRep P) hr
      (stdRep_ne_zero P)).mp (hmk.trans (mk_stdRep P).symm)
    exact ⟨a, by simpa [Units.smul_def] using ha⟩
  choose u hu_eq using hu
  rw [TauCeti.isMonomialEquivalent_iff]
  exact ⟨fun P ↦ u P ^ k, Equiv.refl _, (codeWith_eq_map_code u hu_eq).symm⟩

/-- Over `|F| = 2`, every valid projective point has a unique nonzero representative, so
`code F n k = codeWith F n k Projectivization.rep` literally. -/
theorem code_eq_codeWith_rep_of_card_eq_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 2) (n k : ℕ) :
    code F n k = codeWith F n k Projectivization.rep := by
  have hsub : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [Fintype.card_units, hq])
  have hrep : (stdRep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)) =
      Projectivization.rep := by
    ext P j
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F P.rep (stdRep P) P.rep_ne_zero
      (stdRep_ne_zero P)).mp (P.mk_rep.trans (mk_stdRep P).symm)
    have ha1 : a = 1 := Subsingleton.elim a 1
    simpa [ha1] using congrFun ha j
  rw [← codeWith_stdRep F n k, hrep]

/-- Arbitrary-representative Euclidean duality for non-divisible orders: when `1 ≤ k ≤ n(|F| - 1)`
and `(|F| - 1) ∤ k`, `(codeWith F n k rep).euclideanDual = codeWith F n (n(|F| - 1) - k) rep`. -/
theorem euclideanDual_codeWith_of_not_dvd (F : Type*) [Field F] [Fintype F]
    {n k : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hk1 : 1 ≤ k) (hkn : k ≤ n * (Fintype.card F - 1))
    (hndvd : ¬ (Fintype.card F - 1 ∣ k))
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ P : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep P ≠ 0, Projectivization.mk F (rep P) hr = P) :
    (codeWith F n k rep).euclideanDual =
      codeWith F n (n * (Fintype.card F - 1) - k) rep := by
  classical
  have hu (P : Projectivization F (Fin (n + 1) → F)) :
      ∃ a : Fˣ, (a : F) • stdRep P = rep P := by
    obtain ⟨hr, hmk⟩ := hrep P
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F (rep P) (stdRep P) hr
      (stdRep_ne_zero P)).mp (hmk.trans (mk_stdRep P).symm)
    exact ⟨a, by simpa [Units.smul_def] using ha⟩
  choose u hu_eq using hu
  let l := n * (Fintype.card F - 1) - k
  have hcode_map : codeWith F n k rep =
      (code F n k).map (TauCeti.monomialEquiv (fun P ↦ u P ^ k) (Equiv.refl _) :
        (Projectivization F (Fin (n + 1) → F) → F) →ₗ[F] _) :=
    codeWith_eq_map_code u hu_eq
  have hpow_inv (P : Projectivization F (Fin (n + 1) → F)) : u P ^ l = (u P ^ k)⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    rw [← pow_add, show l + k = n * (Fintype.card F - 1) by dsimp [l]; omega, mul_comm,
      pow_mul, ← Fintype.card_units (α := F), pow_card_eq_one, one_pow]
  have hcode_map_l : codeWith F n l rep =
      (code F n l).map (TauCeti.monomialEquiv (fun P ↦ (u P ^ k)⁻¹) (Equiv.refl _) :
        (Projectivization F (Fin (n + 1) → F) → F) →ₗ[F] _) := by
    simpa only [← hpow_inv] using codeWith_eq_map_code (k := l) u hu_eq
  rw [hcode_map, hcode_map_l, ← euclideanDual_code_of_not_dvd hk1 hkn hndvd]
  ext y
  rw [Submodule.mem_euclideanDual, Submodule.mem_map_equiv, Submodule.mem_euclideanDual]
  constructor
  · intro hy x hx
    have hdot := hy (TauCeti.monomialEquiv (fun P ↦ u P ^ k) (Equiv.refl _) x) ⟨x, hx, rfl⟩
    simpa [dotProduct, TauCeti.monomialEquiv_apply, mul_assoc, mul_left_comm] using hdot
  · rintro hy _ ⟨x, hx, rfl⟩
    have hdot := hy x hx
    simpa [dotProduct, TauCeti.monomialEquiv_apply, mul_assoc, mul_left_comm] using hdot

/-- First-order projective Reed–Muller codes with representative family `rep` coincide with the
projective Simplex code `TauCeti.simplexCodeWith F (Fin (n + 1) → F) rep`. -/
theorem codeWith_one_eq_simplexCodeWith (F : Type*) [Field F] (n : ℕ)
    (rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)) :
    codeWith F n 1 rep = TauCeti.simplexCodeWith F (Fin (n + 1) → F) rep := by
  ext w
  rw [mem_codeWith, TauCeti.mem_simplexCodeWith]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨∑ i : Fin (n + 1), f.val.coeff (Finsupp.single i 1) • LinearMap.proj i, ?_⟩
    ext P
    have hf1 : f.val = ∑ i : Fin (n + 1), f.val.coeff (Finsupp.single i 1) • MvPolynomial.X i := by
      have hcomp := MvPolynomial.homogeneousComponent_eq_self f.property
      rw [MvPolynomial.homogeneousComponent_one_eq_sum] at hcomp
      exact hcomp.symm
    rw [evalMapWith_apply, hf1]
    simp [map_sum]
  · rintro ⟨φ, rfl⟩
    let P : MvPolynomial (Fin (n + 1)) F :=
      ∑ i : Fin (n + 1), MvPolynomial.C (φ (Pi.single i 1)) * MvPolynomial.X i
    have hP : P.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ ↦
      MvPolynomial.isHomogeneous_C_mul_X _ i
    refine ⟨⟨P, hP⟩, ?_⟩
    ext pt
    have hv : rep pt = ∑ i : Fin (n + 1), rep pt i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    simp only [evalMapWith_apply, TauCeti.projectiveEvalLinearMapWith_apply, P, map_sum,
      map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    conv_rhs => rw [hv, map_sum]
    simp [mul_comm]

/-- `codeWith F n 1 Projectivization.rep` coincides literally with
`TauCeti.simplexCode F (Fin (n + 1) → F)`. -/
@[simp]
theorem codeWith_one_rep_eq_simplexCode (F : Type*) [Field F] (n : ℕ) :
    codeWith F n 1 Projectivization.rep = TauCeti.simplexCode F (Fin (n + 1) → F) := by
  rw [TauCeti.simplexCode_def, TauCeti.projectiveEvalLinearMap_def, ← TauCeti.simplexCodeWith_def]
  exact codeWith_one_eq_simplexCodeWith F n Projectivization.rep

/-- Canonical first-order projective Reed–Muller code `ProjectiveReedMuller.code F n 1` is
monomially equivalent to `TauCeti.simplexCode F (Fin (n + 1) → F)`. -/
theorem code_one_isMonomialEquivalent_simplexCode (F : Type*) [Field F] [DecidableEq F]
    (n : ℕ) :
    TauCeti.IsMonomialEquivalent (code F n 1) (TauCeti.simplexCode F (Fin (n + 1) → F)) := by
  rw [← codeWith_one_rep_eq_simplexCode F n]
  exact codeWith_isMonomialEquivalent_code fun P ↦ ⟨P.rep_ne_zero, P.mk_rep⟩

end RepresentativeBridge

/-! ### 2. Projective general linear action, $2$-transitivity, and Berger's lemma -/

section PGLAction

/-- The subgroup of `Equiv.Perm (Projectivization F (Fin m → F))` induced by the natural action of
$\mathrm{PGL}(m, F)$. -/
noncomputable def pglPermSubgroup (m : ℕ) (F : Type*) [Field F] :
    Subgroup (Equiv.Perm (Projectivization F (Fin m → F))) :=
  (MulAction.toPermHom (Matrix.ProjGenLinGroup (Fin m) F)
    (Projectivization F (Fin m → F))).range

/-- Definitional expansion of `ProjectiveReedMuller.pglPermSubgroup`. -/
theorem pglPermSubgroup_def (m : ℕ) (F : Type*) [Field F] :
    pglPermSubgroup m F =
      (MulAction.toPermHom (Matrix.ProjGenLinGroup (Fin m) F)
        (Projectivization F (Fin m → F))).range := by
  rfl

@[simp, grind =]
theorem mem_pglPermSubgroup {m : ℕ} {F : Type*} [Field F]
    {e : Equiv.Perm (Projectivization F (Fin m → F))} :
    e ∈ pglPermSubgroup m F ↔
      ∃ g : Matrix.ProjGenLinGroup (Fin m) F,
        MulAction.toPermHom (Matrix.ProjGenLinGroup (Fin m) F)
          (Projectivization F (Fin m → F)) g = e := by
  rfl

/-- The projective permutation representation of $\mathrm{PGL}(m, F)$ on
`Projectivization F (Fin m → F)` is injective for every `m : ℕ` (and hence embeds
$\mathrm{PGL}(m, F)$ isomorphically onto `pglPermSubgroup m F`). -/
theorem toPermHom_pgl_injective (m : ℕ) (F : Type*) [Field F] :
    Function.Injective (MulAction.toPermHom (Matrix.ProjGenLinGroup (Fin m) F)
      (Projectivization F (Fin m → F))) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  refine Matrix.ProjGenLinGroup.induction_on g (fun A ↦ ?_) hg
  intro hA
  rw [MonoidHom.mem_ker] at hA
  cases m with
  | zero =>
    have hA1 : A = 1 := by ext i; exact Fin.elim0 i
    rw [hA1, map_one]
  | succ n =>
    have hline (v : Fin (n + 1) → F) (hv : v ≠ 0) :
        ∃ u : Fˣ, (A : Matrix _ _ F) *ᵥ v = (u : F) • v := by
      have hp := Equiv.congr_fun hA (Projectivization.mk F v hv)
      rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, Projectivization.PGL.mk_smul_mk,
        Equiv.Perm.one_apply, Projectivization.mk_eq_mk_iff] at hp
      obtain ⟨u, hu⟩ := hp
      exact ⟨u, hu.symm⟩
    have he_ne (i : Fin (n + 1)) : (Pi.single i (1 : F) : Fin (n + 1) → F) ≠ 0 := fun h ↦ by
      have hi := congrFun h i
      simp at hi
    choose u hu using fun i ↦ hline (Pi.single i 1) (he_ne i)
    have hu_eq (i : Fin (n + 1)) : u i = u 0 := by
      by_cases hi : i = 0
      · subst hi; rfl
      · have hv_ne : (Pi.single 0 (1 : F) + Pi.single i (1 : F) : Fin (n + 1) → F) ≠ 0 :=
          fun h ↦ by
            have h0 := congrFun h 0
            simp [Pi.single_eq_of_ne (Ne.symm hi)] at h0
        obtain ⟨w, hw⟩ := hline _ hv_ne
        have hmul : (A : Matrix _ _ F) *ᵥ (Pi.single 0 1 + Pi.single i 1) =
            (u 0 : F) • Pi.single 0 1 + (u i : F) • Pi.single i 1 := by
          rw [Matrix.mulVec_add, hu 0, hu i]
        rw [hmul] at hw
        have hw0 : (u 0 : F) = w := by
          simpa [Pi.single_eq_of_ne (Ne.symm hi)] using congrFun hw 0
        have hwi : (u i : F) = w := by
          simpa [Pi.single_eq_of_ne hi] using congrFun hw i
        exact Units.ext (hwi.trans hw0.symm)
    have hAscalar : A = Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) (u 0) := by
      ext r c
      have hcol := congrFun (hu c) r
      rw [hu_eq c, Matrix.mulVec_single_one] at hcol
      simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
        Pi.single_apply, eq_comm] using hcol
    rw [hAscalar, Matrix.ProjGenLinGroup.mk_scalar]

/-- The permutation subgroup `pglPermSubgroup m F` acts $2$-transitively on
`Projectivization F (Fin m → F)` for every `m : ℕ` (vacuously when `m < 2`). -/
theorem isMultiplyPretransitive_two_pglPermSubgroup (m : ℕ) (F : Type*) [Field F] :
    MulAction.IsMultiplyPretransitive (pglPermSubgroup m F) (Projectivization F (Fin m → F)) 2 := by
  rw [MulAction.isMultiplyPretransitive_iff]
  intro f₁ f₂
  obtain ⟨g, hg⟩ :=
    (MulAction.isMultiplyPretransitive_iff.mp
      (Projectivization.generalLinearGroup_is_two_pretransitive F (Fin m → F))) f₁ f₂
  let A : Matrix.GeneralLinearGroup (Fin m) F :=
    (Matrix.GeneralLinearGroup.toLin (R := F) (n := Fin m)).symm g
  have hAg (p : Projectivization F (Fin m → F)) :
      Matrix.ProjGenLinGroup.mk A • p = g • p := by
    refine Projectivization.ind (fun v hv ↦ ?_) p
    rw [Projectivization.PGL.mk_smul_mk, Projectivization.smul_mk]
    congr 1
    have hcoe : (A : Matrix (Fin m) (Fin m) F).mulVecLin = (g : (Fin m → F) →ₗ[F] (Fin m → F)) := by
      rw [← Matrix.GeneralLinearGroup.coe_toLin,
        (Matrix.GeneralLinearGroup.toLin (R := F) (n := Fin m)).apply_symm_apply]
    exact LinearMap.congr_fun hcoe v
  refine ⟨⟨MulAction.toPermHom (Matrix.ProjGenLinGroup (Fin m) F)
    (Projectivization F (Fin m → F)) (Matrix.ProjGenLinGroup.mk A),
    ⟨Matrix.ProjGenLinGroup.mk A, rfl⟩⟩, ?_⟩
  ext j
  have hj := congrArg (fun f : Fin 2 ↪ Projectivization F (Fin m → F) ↦ f j) hg
  exact (hAg (f₁ j)).trans hj

/-- The permutation subgroup `pglPermSubgroup m F` acts $1$-transitively on
`Projectivization F (Fin m → F)` for every `m : ℕ` (vacuously when `m = 0`). -/
theorem isMultiplyPretransitive_one_pglPermSubgroup (m : ℕ) (F : Type*) [Field F] :
    MulAction.IsMultiplyPretransitive (pglPermSubgroup m F) (Projectivization F (Fin m → F)) 1 := by
  by_cases h : (2 : ℕ) ≤ ENat.card (Projectivization F (Fin m → F))
  · have := isMultiplyPretransitive_two_pglPermSubgroup m F
    exact MulAction.isMultiplyPretransitive_of_le' (by omega) h
  · rw [MulAction.isMultiplyPretransitive_iff]
    intro f₁ f₂
    have hsub : Subsingleton (Projectivization F (Fin m → F)) := by
      rw [← ENat.card_le_one_iff_subsingleton]
      exact Order.le_of_lt_succ (lt_of_not_ge h)
    exact ⟨1, by ext j; exact Subsingleton.elim _ _⟩

private noncomputable def substMat {m : ℕ} {F : Type*} [Field F] (B : Matrix (Fin m) (Fin m) F)
    (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.aeval (fun i ↦ ∑ k : Fin m, MvPolynomial.C (B i k) * MvPolynomial.X k) P

private theorem isHomogeneous_substMat {m h : ℕ} {F : Type*} [Field F]
    (B : Matrix (Fin m) (Fin m) F) {P : MvPolynomial (Fin m) F} (hP : P.IsHomogeneous h) :
    (substMat B P).IsHomogeneous h := by
  rw [substMat]
  simpa only [one_mul] using hP.aeval
    (fun i ↦ ∑ k : Fin m, MvPolynomial.C (B i k) * MvPolynomial.X k)
    (fun i ↦ MvPolynomial.IsHomogeneous.sum _ _ 1 fun k _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ k)

private theorem eval_substMat {m : ℕ} {F : Type*} [Field F] (B : Matrix (Fin m) (Fin m) F)
    (P : MvPolynomial (Fin m) F) (v : Fin m → F) :
    MvPolynomial.eval v (substMat B P) = MvPolynomial.eval (B *ᵥ v) P := by
  rw [substMat]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [Matrix.mulVec, dotProduct]

private theorem substMat_mul {m : ℕ} {F : Type*} [Field F]
    (A B : Matrix (Fin m) (Fin m) F) (P : MvPolynomial (Fin m) F) :
    substMat B (substMat A P) = substMat (A * B) P := by
  rw [substMat, substMat, substMat]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_sum]
    congr 1
    simp only [Matrix.mul_apply, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

private theorem substMat_one {m : ℕ} {F : Type*} [Field F] (P : MvPolynomial (Fin m) F) :
    substMat (1 : Matrix (Fin m) (Fin m) F) P = P := by
  have hfun : (fun i : Fin m ↦ ∑ k : Fin m,
      MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) F) i k) * MvPolynomial.X k) = MvPolynomial.X := by
    ext i : 1
    simp [Matrix.one_apply]
  simp [substMat, hfun, MvPolynomial.aeval_X_left]

/-- **Berger's lemma** (general representative form): for any valid representative family `rep`,
every permutation in `pglPermSubgroup (n + 1) F` lifts to a monomial automorphism of
`codeWith F n k rep`. -/
theorem pglPermSubgroup_le_coordPermMonomialAut_codeWith {F : Type*} [Field F] {n k : ℕ}
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ P : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep P ≠ 0, Projectivization.mk F (rep P) hr = P) :
    pglPermSubgroup (n + 1) F ≤ (codeWith F n k rep).coordPermMonomialAut := by
  rintro e ⟨g, rfl⟩
  refine Matrix.ProjGenLinGroup.induction_on g fun A ↦ ?_
  let perm := MulAction.toPermHom (Matrix.ProjGenLinGroup (Fin (n + 1)) F)
    (Projectivization F (Fin (n + 1) → F)) (Matrix.ProjGenLinGroup.mk A)
  have hscale (P : Projectivization F (Fin (n + 1) → F)) :
      ∃ c : Fˣ, ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ rep (perm P) = (c : F) • rep P := by
    obtain ⟨hrp, hmkp⟩ := hrep P
    obtain ⟨_, hmk_img⟩ := hrep (perm P)
    have hinv_perm : Matrix.ProjGenLinGroup.mk A⁻¹ • perm P = P := by
      change Matrix.ProjGenLinGroup.mk A⁻¹ • (Matrix.ProjGenLinGroup.mk A • P) = P
      rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    rw [← hmk_img, Projectivization.PGL.mk_smul_mk] at hinv_perm
    have hmk_eq := hinv_perm.trans hmkp.symm
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ hrp).mp hmk_eq
    exact ⟨c, hc.symm⟩
  choose c hc using hscale
  rw [Submodule.mem_coordPermMonomialAut]
  refine ⟨fun P ↦ c P ^ k, ?_⟩
  rw [TauCeti.mem_monomialAut]
  refine ⟨TauCeti.monomialEquiv_mem_monomialGroup (fun P ↦ c P ^ k) perm, ?_⟩
  have himg (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F k) :
      TauCeti.monomialEquiv (fun P ↦ c P ^ k) perm (evalMapWith F n k rep f) =
        evalMapWith F n k rep
          ⟨substMat ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) f.val, isHomogeneous_substMat _ f.property⟩ := by
    ext q
    have hcq := hc (perm.symm q)
    rw [Equiv.apply_symm_apply] at hcq
    have hf : f.val.IsHomogeneous k := f.property
    rw [TauCeti.monomialEquiv_apply, evalMapWith_apply, evalMapWith_apply,
      eval_substMat, hcq, hf.eval_smul]
    simp
  apply le_antisymm
  · rintro _ ⟨w, ⟨f, rfl⟩, rfl⟩
    exact ⟨⟨substMat ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) f.val,
      isHomogeneous_substMat _ f.property⟩, (himg f).symm⟩
  · rintro _ ⟨f, rfl⟩
    let g_inv : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F k :=
      ⟨substMat (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) f.val,
        isHomogeneous_substMat _ f.property⟩
    refine ⟨evalMapWith F n k rep g_inv, ⟨g_inv, rfl⟩, ?_⟩
    have himg' := himg g_inv
    change (TauCeti.monomialEquiv (fun P ↦ c P ^ k) perm) (evalMapWith F n k rep g_inv) = _
    rw [himg']
    congr 1
    ext1
    simp [g_inv, substMat_mul, substMat_one]

/-- **Berger's lemma** for canonical `ProjectiveReedMuller.code F n k`:
`pglPermSubgroup (n + 1) F ≤ (code F n k).coordPermMonomialAut`. -/
theorem pglPermSubgroup_le_coordPermMonomialAut (F : Type*) [Field F] [DecidableEq F]
    (n k : ℕ) :
    pglPermSubgroup (n + 1) F ≤ (code F n k).coordPermMonomialAut := by
  rw [← codeWith_stdRep F n k]
  exact pglPermSubgroup_le_coordPermMonomialAut_codeWith fun P ↦
    ⟨stdRep_ne_zero P, mk_stdRep P⟩

/-- Semilinear coordinate-permutation inclusion for `codeWith F n k rep` under any valid
representative family `rep`. -/
theorem pglPermSubgroup_le_coordPermSemilinearAut_codeWith {F : Type*} [Field F] {n k : ℕ}
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ P : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep P ≠ 0, Projectivization.mk F (rep P) hr = P) :
    pglPermSubgroup (n + 1) F ≤ (codeWith F n k rep).coordPermSemilinearAut :=
  (pglPermSubgroup_le_coordPermMonomialAut_codeWith hrep).trans
    (Submodule.coordPermMonomialAut_le_coordPermSemilinearAut _)

/-- Semilinear coordinate-permutation inclusion for canonical `ProjectiveReedMuller.code F n k`:
`pglPermSubgroup (n + 1) F ≤ (code F n k).coordPermSemilinearAut`. -/
theorem pglPermSubgroup_le_coordPermSemilinearAut (F : Type*) [Field F] [DecidableEq F]
    (n k : ℕ) :
    pglPermSubgroup (n + 1) F ≤ (code F n k).coordPermSemilinearAut :=
  (pglPermSubgroup_le_coordPermMonomialAut F n k).trans
    (Submodule.coordPermMonomialAut_le_coordPermSemilinearAut _)

end PGLAction

/-! ### 3. Support $2$-designs -/

section SupportDesigns

/-- Support $2$-design theorem for `codeWith F n k rep`: for every weight `i ≥ 2` with nonzero
weight distribution, `(codeWith F n k rep : Set _).supportBlocks i` forms a simple $2$-design
on `Projectivization F (Fin (n + 1) → F)`. -/
theorem supportBlocks_isTDesign_two_codeWith (F : Type*) [Field F] [Finite F] [DecidableEq F]
    {n k i : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))]
    {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ P : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep P ≠ 0, Projectivization.mk F (rep P) hr = P)
    (hi : 2 ≤ i)
    (hAi : (codeWith F n k rep : Set (Projectivization F (Fin (n + 1) → F) → F)).weightDistribution
      i ≠ 0) :
    ∃ l : ℕ, ((codeWith F n k rep :
        Set (Projectivization F (Fin (n + 1) → F) → F)).supportBlocks i).IsTDesign
      2 (Fintype.card (Projectivization F (Fin (n + 1) → F))) i l :=
  (codeWith F n k rep).supportBlocks_isTDesign_of_isMultiplyPretransitive
    (pglPermSubgroup_le_coordPermSemilinearAut_codeWith hrep)
    (isMultiplyPretransitive_two_pglPermSubgroup (n + 1) F) hi hAi

/-- Support $2$-design theorem for canonical `ProjectiveReedMuller.code F n k`: for every weight
`i ≥ 2` with nonzero weight distribution, `(code F n k : Set _).supportBlocks i` forms a simple
$2$-design on `Projectivization F (Fin (n + 1) → F)`. -/
theorem supportBlocks_isTDesign_two (F : Type*) [Field F] [Finite F] [DecidableEq F]
    {n k i : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))] (hi : 2 ≤ i)
    (hAi : (code F n k : Set (Projectivization F (Fin (n + 1) → F) → F)).weightDistribution i ≠
      0) :
    ∃ l : ℕ, ((code F n k : Set (Projectivization F (Fin (n + 1) → F) → F)).supportBlocks
        i).IsTDesign
      2 (Fintype.card (Projectivization F (Fin (n + 1) → F))) i l :=
  (code F n k).supportBlocks_isTDesign_of_isMultiplyPretransitive
    (pglPermSubgroup_le_coordPermSemilinearAut F n k)
    (isMultiplyPretransitive_two_pglPermSubgroup (n + 1) F) hi hAi

/-- Support $1$-design theorem for canonical `ProjectiveReedMuller.code F n k`: for every weight
`i ≥ 1` with nonzero weight distribution, `(code F n k : Set _).supportBlocks i` forms a simple
$1$-design on `Projectivization F (Fin (n + 1) → F)`. -/
theorem supportBlocks_isTDesign_one (F : Type*) [Field F] [Finite F] [DecidableEq F]
    {n k i : ℕ} [Fintype (Projectivization F (Fin (n + 1) → F))] (hi : 1 ≤ i)
    (hAi : (code F n k : Set (Projectivization F (Fin (n + 1) → F) → F)).weightDistribution i ≠
      0) :
    ∃ l : ℕ, ((code F n k : Set (Projectivization F (Fin (n + 1) → F) → F)).supportBlocks
        i).IsTDesign
      1 (Fintype.card (Projectivization F (Fin (n + 1) → F))) i l :=
  (code F n k).supportBlocks_isTDesign_of_isMultiplyPretransitive
    (pglPermSubgroup_le_coordPermSemilinearAut F n k)
    (isMultiplyPretransitive_one_pglPermSubgroup (n + 1) F) hi hAi

/-- Weight-`1` positivity benchmark: for `n = 1` (`PG(1, 𝔽_2)`), `F = ZMod 2`, and
`k = 2 > n * (q - 1)`, `(code (ZMod 2) 1 2 : Set _).weightDistribution 1 ≠ 0`, showing that
`i = 1` occurs outside `k ≤ n * (q - 1)` so `hi : 2 ≤ i` in `supportBlocks_isTDesign_two` cannot
be dropped without a bound on `k`. -/
theorem weightDistribution_one_code_zmod_two_one_two_ne_zero :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 2 → ZMod 2)),
      (code (ZMod 2) 1 2 :
        Set (Projectivization (ZMod 2) (Fin 2 → ZMod 2) → ZMod 2)).weightDistribution 1 ≠ 0 := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin 2 → ZMod 2)) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  classical
  let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
  have hP : P.IsHomogeneous 2 := by
    simpa [P] using (MvPolynomial.isHomogeneous_X (ZMod 2) (0 : Fin 2)).mul
      (MvPolynomial.isHomogeneous_X (ZMod 2) (1 : Fin 2))
  let w : Projectivization (ZMod 2) (Fin 2 → ZMod 2) → ZMod 2 :=
    fun p ↦ MvPolynomial.eval (stdRep p) P
  have hw_mem : w ∈ code (ZMod 2) 1 2 := eval_mem_code_of_isHomogeneous (ZMod 2) hP
  let p₁₁ : Projectivization (ZMod 2) (Fin 2 → ZMod 2) :=
    Projectivization.mk (ZMod 2) ![1, 1] (by decide)
  have hrep_eq (p : Projectivization (ZMod 2) (Fin 2 → ZMod 2)) :
      w p = if p = p₁₁ then 1 else 0 := by
    induction p using Projectivization.ind with | h v hv =>
    have hstd_v : stdRep (Projectivization.mk (ZMod 2) v hv) = v := by
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff (ZMod 2) (stdRep _) v
        (stdRep_ne_zero _) hv).mp (mk_stdRep _)
      have ha1 : a = 1 := Subsingleton.elim a 1
      simpa [ha1] using ha.symm
    have hval : w (Projectivization.mk (ZMod 2) v hv) = v 0 * v 1 := by
      simp [w, P, hstd_v]
    rw [hval]
    have hp_iff : Projectivization.mk (ZMod 2) v hv = p₁₁ ↔ v = ![1, 1] := by
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ⟨1, by simpa using h.symm⟩⟩
      have hu1 : u = 1 := Subsingleton.elim u 1
      simpa [hu1] using hu.symm
    rw [hp_iff]
    have hv0 : v 0 = 0 ∨ v 0 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v 0)
    have hv1 : v 1 = 0 ∨ v 1 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v 1)
    have hv_cases : v = ![0, 0] ∨ v = ![0, 1] ∨ v = ![1, 0] ∨ v = ![1, 1] := by
      rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    rcases hv_cases with rfl | rfl | rfl | rfl
    · refine absurd ?_ hv
      ext i; fin_cases i <;> rfl
    · have hne : ![(0 : ZMod 2), 1] ≠ ![1, 1] := fun h ↦
        (by decide : (0 : ZMod 2) ≠ 1) (congrFun h 0)
      simp [hne]
    · have hne : ![(1 : ZMod 2), 0] ≠ ![1, 1] := fun h ↦
        (by decide : (0 : ZMod 2) ≠ 1) (congrFun h 1)
      simp [hne]
    · simp
  have hsupp : Function.hammingSupport w = {p₁₁} := by
    ext p
    simp [Function.mem_hammingSupport, hrep_eq p]
  have hwt : hammingNorm w = 1 := by
    rw [← Function.card_hammingSupport, hsupp, Finset.card_singleton]
  exact (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨w, hw_mem, hwt⟩

end SupportDesigns

end ProjectiveReedMuller
