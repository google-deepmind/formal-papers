/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Basic
import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel

/-!
# Weak Schanuel's Conjecture and Preservation under Linear Change of Variables

This module defines the weak Schanuel property `PaperLib.AddChar.IsWeakSchanuel` for an additive
character $E : F \to F$ over a field $F$ of characteristic $0$ and its complex specialization
`PaperLib.Complex.WeakSchanuelConjecture` for `Complex.expAddChar`, proves that algebraic
independence over a field $K$ is preserved under full-row-rank $K$-linear change of variables,
establishes the equivalences of `PaperLib.Complex.WeakSchanuelConjecture` with the
arbitrary-branch formulation on `TauCeti.algebraicLogs` and the principal-branch formulation on
`Complex.log`, proves the implications from `AddChar.IsSchanuelExp` / `Complex.SchanuelConjecture`
to weak Schanuel and from weak Schanuel to Baker's inhomogeneous and homogeneous linear-logarithm
properties, and records both a positive `[Nontrivial]` witness (`AddChar.freeSchanuelExp`) and a
negative witness (`1 : AddChar ℂ ℂ`). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AddChar.IsWeakSchanuel`: weak Schanuel property for an additive character $E : F \to F$.
- `PaperLib.Complex.WeakSchanuelConjecture`: weak Schanuel's conjecture on $\mathbb{C}$ for
  `Complex.expAddChar`.

## Main results

- `PaperLib.AlgebraicIndependent.linearCombination_of_linearIndependent`: preservation of algebraic
  independence over a field $K$ under $K$-linear combinations with linearly independent rows.
- `PaperLib.AddChar.isWeakSchanuel_def`, `PaperLib.AddChar.isWeakSchanuel_iff`,
  `PaperLib.AddChar.IsWeakSchanuel.algebraicIndependent_rat`,
  `PaperLib.AddChar.isWeakSchanuel_iff_forall`, `PaperLib.AddChar.isWeakSchanuel_iff_finite`,
  `PaperLib.AddChar.IsWeakSchanuel.algebraicIndependent_integralClosure`,
  `PaperLib.AddChar.IsWeakSchanuel.isInhomogeneousBaker`,
  `PaperLib.AddChar.IsWeakSchanuel.isHomogeneousBaker`,
  `PaperLib.AddChar.IsWeakSchanuel.transcendental_of_mem_algebraicLogs`,
  `PaperLib.AddChar.IsSchanuelExp.isWeakSchanuel`,
  `PaperLib.AddChar.isWeakSchanuel_freeSchanuelExp`: structural characterizations, Baker and
  Hermite–Lindemann consequences, dominance by Zilber's Schanuel predimension inequality, and
  positive witness.
- `PaperLib.Complex.weakSchanuelConjecture_def`, `PaperLib.Complex.weakSchanuelConjecture_iff`,
  `PaperLib.Complex.weakSchanuelConjecture_iff_algebraicLogs`,
  `PaperLib.Complex.weakSchanuelConjecture_iff_forall`,
  `PaperLib.Complex.weakSchanuelConjecture_iff_principal_log`,
  `PaperLib.Complex.SchanuelConjecture.weakSchanuelConjecture`,
  `PaperLib.Complex.WeakSchanuelConjecture.algebraicIndependent_rat`,
  `PaperLib.Complex.WeakSchanuelConjecture.algebraicIndependent_integralClosure`,
  `PaperLib.Complex.WeakSchanuelConjecture.algebraicIndependent_log`,
  `PaperLib.Complex.WeakSchanuelConjecture.algebraicIndependent_real_log`,
  `PaperLib.Complex.WeakSchanuelConjecture.algebraicIndependent_integralClosure_real_log`,
  `PaperLib.Complex.WeakSchanuelConjecture.isInhomogeneousBaker`,
  `PaperLib.Complex.WeakSchanuelConjecture.isHomogeneousBaker`,
  `PaperLib.Complex.not_isWeakSchanuel_one`: complex weak Schanuel's conjecture, principal-logarithm
  equivalence, real and complex specializations, and negative separation witness.

## References

- A. Baker, *Linear forms in the logarithms of algebraic numbers*, Mathematika 13 (1966),
  204–216, doi:10.1112/s0025579300003971.
- A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975,
  doi:10.1017/cbo9780511565977.
- A. Baker and G. Wüstholz, *Logarithmic forms and group varieties*, J. Reine Angew. Math. 442
  (1993), 19–62, doi:10.1515/crll.1993.442.19.
- S. Lang, *Algebra*, rev. 3rd ed., Springer, 2002, ISBN 978-0-387-95385-4,
  doi:10.1007/978-1-4613-0041-0.
- M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer, 2000,
  doi:10.1007/978-3-662-11569-5.
- B. Zilber, *Pseudo-exponentiation on algebraically closed fields of characteristic zero*, Ann.
  Pure Appl. Logic 132 (2005), 67–95, doi:10.1016/j.apal.2004.07.001.
* Tapas Chatterjee, Sonika Dhillon, *Special values of derivatives of certain $L$-functions*,
  arXiv:2408.13737 (2024) (source licensed under CC BY 4.0).

## Tags

weak Schanuel conjecture, transcendental number theory, algebraic independence, Baker's theorem,
exponential fields
-/

public section

namespace PaperLib

section PrivateHelpers

private lemma algebraicIndependent_fin_of_uLift {K F : Type*} [CommRing K] [CommRing F]
    [Algebra K F] {n : ℕ} {l : Fin n → F}
    (hind : _root_.AlgebraicIndependent K (l ∘ ULift.down)) :
    _root_.AlgebraicIndependent K l :=
  hind.comp ULift.up ULift.up_injective

private lemma linearIndependent_option_elim_of_algebraicIndependent
    {F : Type*} [Field F] [CharZero F] {n : ℕ} {l : Fin n → F}
    (hind : _root_.AlgebraicIndependent (integralClosure ℚ F) l) :
    LinearIndependent (integralClosure ℚ F) (Option.elim · (1 : F) l) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_
  let p : MvPolynomial (Fin n) (integralClosure ℚ F) :=
    MvPolynomial.C (c none) + ∑ i : Fin n, MvPolynomial.C (c (some i)) * MvPolynomial.X i
  have hp_eval : MvPolynomial.aeval l p = 0 := by
    dsimp only [p]
    rw [map_add, MvPolynomial.aeval_C, map_sum]
    have hsum_eq : (c none : F) +
        ∑ i : Fin n, (MvPolynomial.aeval l) (MvPolynomial.C (c (some i)) * MvPolynomial.X i) =
        ∑ x : Option (Fin n), c x • Option.elim x (1 : F) l := by
      rw [Fintype.sum_option]
      simp [Subalgebra.smul_def, Algebra.algebraMap_eq_smul_one]
    change (c none : F) + _ = 0
    rw [hsum_eq, hc]
  have hp0 : p = 0 := algebraicIndependent_iff.mp hind p hp_eval
  have hc_none : c none = 0 := by
    let ev0 : MvPolynomial (Fin n) (integralClosure ℚ F) →ₐ[integralClosure ℚ F]
        integralClosure ℚ F := MvPolynomial.aeval 0
    have hev : ev0 p = c none := by
      dsimp only [p, ev0]
      simp
    rw [hp0, map_zero] at hev
    exact hev.symm
  cases o with
  | none => exact hc_none
  | some j =>
    let evj : MvPolynomial (Fin n) (integralClosure ℚ F) →ₐ[integralClosure ℚ F]
        integralClosure ℚ F := MvPolynomial.aeval (Pi.single j 1)
    have hev : evj p = c (some j) := by
      dsimp only [p, evj]
      rw [map_add, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hc_none,
        zero_add, map_sum]
      simp [Pi.single_apply]
    rw [hp0, map_zero] at hev
    exact hev.symm

end PrivateHelpers

/-! ### Linear Change of Variables for Algebraic Independence -/

namespace AlgebraicIndependent

private lemma linearCombination_of_linearIndependent_finite
    {K F : Type*} [Field K] [CommRing F] [Algebra K F]
    {ι κ : Type*} [Fintype ι] [Finite κ]
    {y : ι → F} (hy : _root_.AlgebraicIndependent K y)
    {A : κ → ι → K} (hA : LinearIndependent K A) :
    _root_.AlgebraicIndependent K (fun i ↦ ∑ j, algebraMap K F (A i j) * y j) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  -- Step 1: Build the linear map `L v i = ∑ j, A i j * v j` and invert its rows via duality.
  let L : (ι → K) →ₗ[K] (κ → K) :=
    { toFun := fun v i ↦ ∑ j, A i j * v j
      map_add' := fun u v ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }
  have hL_inj : Function.Injective L.dualMap := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    have hrow : ∑ i : κ, φ (Pi.single i 1) • A i = 0 := by
      ext j
      have h0 : (L.dualMap φ) (Pi.single j 1) = 0 := by
        rw [hφ]
        rfl
      have hLj : L (Pi.single j 1) = ∑ i : κ, A i j • Pi.single i (1 : K) := by
        ext i
        simp [L, Pi.single_apply, Finset.sum_apply]
      rw [LinearMap.dualMap_apply, hLj, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa [Finset.sum_apply, mul_comm] using h0
    have hcoeff : ∀ i : κ, φ (Pi.single i 1) = 0 :=
      Fintype.linearIndependent_iff.mp hA _ hrow
    apply LinearMap.ext
    intro x
    have hx : x = ∑ i : κ, x i • Pi.single i (1 : K) := by
      ext i
      simp [Pi.single_apply]
    rw [hx, map_sum]
    simp [map_smul, hcoeff]
  have hL_surj : Function.Surjective L := LinearMap.dualMap_injective_iff.mp hL_inj
  have hex : ∀ k : κ, ∃ w : ι → K, L w = Pi.single k 1 :=
    fun k ↦ hL_surj (Pi.single k 1)
  choose w hw using hex
  -- Step 2: Pull back polynomial relations via `MvPolynomial.aeval` and right-inverse polynomials.
  let f : κ → MvPolynomial ι K := fun i ↦ ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X j
  let g : ι → MvPolynomial κ K := fun j ↦ ∑ k : κ, MvPolynomial.C (w k j) * MvPolynomial.X k
  have hgf : ∀ i : κ, MvPolynomial.aeval g (f i) = MvPolynomial.X i := fun i ↦ by
    dsimp only [f, g]
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum :
        (∑ k : κ, ∑ j : ι, MvPolynomial.C (A i j) * (MvPolynomial.C (w k j) * MvPolynomial.X k)) =
          ∑ k : κ, MvPolynomial.C (L (w k) i) * MvPolynomial.X k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, ← map_mul, ← Finset.sum_mul,
        ← map_sum]
    rw [hsum]
    simp [hw, Pi.single_apply]
  rw [algebraicIndependent_iff]
  intro P hP
  let Q : MvPolynomial ι K := MvPolynomial.aeval f P
  have hQ_eval : MvPolynomial.aeval y Q = 0 := by
    dsimp only [Q]
    rw [MvPolynomial.comp_aeval_apply]
    have hfy :
        (fun i ↦ MvPolynomial.aeval y (f i)) = fun i ↦ ∑ j, algebraMap K F (A i j) * y j := by
      ext i
      simp [f]
    rwa [hfy]
  have hQ0 : Q = 0 := algebraicIndependent_iff.mp hy Q hQ_eval
  have hPg : MvPolynomial.aeval g Q = P := by
    dsimp only [Q]
    rw [MvPolynomial.comp_aeval_apply,
      show (fun i ↦ MvPolynomial.aeval g (f i)) = MvPolynomial.X from funext hgf,
      MvPolynomial.aeval_X_left, AlgHom.id_apply]
  rw [hQ0, map_zero] at hPg
  exact hPg.symm

/-- Linear change of variables preserves algebraic independence: if `y : ι → F` is algebraically
independent over a field `K` and `A : κ → ι → K` is `K`-linearly independent, then the
`K`-linear combinations `i ↦ ∑ j, algebraMap K F (A i j) * y j` are algebraically independent over
`K`. -/
theorem linearCombination_of_linearIndependent
    {K F : Type*} [Field K] [CommRing F] [Algebra K F]
    {ι κ : Type*} [Fintype ι]
    {y : ι → F} (hy : _root_.AlgebraicIndependent K y)
    {A : κ → ι → K} (hA : LinearIndependent K A) :
    _root_.AlgebraicIndependent K (fun i ↦ ∑ j, algebraMap K F (A i j) * y j) := by
  refine algebraicIndependent_of_finite_type fun t ht ↦ ?_
  have : Finite t := ht.to_subtype
  exact linearCombination_of_linearIndependent_finite hy
    (hA.comp Subtype.val Subtype.val_injective)

end AlgebraicIndependent

/-! ### Weak Schanuel Property for Additive Characters -/

namespace AddChar

section WeakSchanuel

variable {F : Type*} [Field F] [CharZero F]

/-- Weak Schanuel property for an additive character $E : F \to F$: every $\mathbb{Q}$-linearly
independent finite tuple in $\mathcal{L}_E = \{l \in F \mid E(l) \text{ is algebraic over }
\mathbb{Q}\}$ is algebraically independent over $\mathbb{Q}$. -/
@[expose] def IsWeakSchanuel (E : _root_.AddChar F F) : Prop :=
  ∀ (n : ℕ) (l : Fin n → F),
    (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l → _root_.AlgebraicIndependent ℚ l

/-- Definitional equality for `PaperLib.AddChar.IsWeakSchanuel`. -/
lemma isWeakSchanuel_def (E : _root_.AddChar F F) :
    IsWeakSchanuel E =
      ∀ (n : ℕ) (l : Fin n → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l → _root_.AlgebraicIndependent ℚ l :=
  rfl

/-- Unfolding equivalence for `PaperLib.AddChar.IsWeakSchanuel`. -/
lemma isWeakSchanuel_iff {E : _root_.AddChar F F} :
    IsWeakSchanuel E ↔
      ∀ (n : ℕ) (l : Fin n → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l → _root_.AlgebraicIndependent ℚ l :=
  Iff.rfl

private lemma IsWeakSchanuel.algebraicIndependent_rat_finite {E : _root_.AddChar F F}
    (hE : IsWeakSchanuel E) {ι : Type*} [Finite ι] {l : ι → F}
    (hl : ∀ i, l i ∈ E.algebraicLogs) (hli : LinearIndependent ℚ l) :
    _root_.AlgebraicIndependent ℚ l := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hl' : ∀ j, (l ∘ e.symm) j ∈ E.algebraicLogs := fun j ↦ hl (e.symm j)
  have hli' : LinearIndependent ℚ (l ∘ e.symm) := hli.comp e.symm e.symm.injective
  have hind' := isWeakSchanuel_iff.mp hE (Fintype.card ι) (l ∘ e.symm) hl' hli'
  have hcomp : (l ∘ e.symm) ∘ e = l := by
    ext i
    simp
  exact hcomp ▸ hind'.comp e e.injective

/-- Under `PaperLib.AddChar.IsWeakSchanuel`, every (possibly infinite) $\mathbb{Q}$-linearly
independent family in `E.algebraicLogs` is algebraically independent over $\mathbb{Q}$. -/
theorem IsWeakSchanuel.algebraicIndependent_rat {E : _root_.AddChar F F} (hE : IsWeakSchanuel E)
    {ι : Type*} {l : ι → F} (hl : ∀ i, l i ∈ E.algebraicLogs) (hli : LinearIndependent ℚ l) :
    _root_.AlgebraicIndependent ℚ l := by
  refine algebraicIndependent_of_finite_type fun t ht ↦ ?_
  have : Finite t := ht.to_subtype
  exact hE.algebraicIndependent_rat_finite (fun i ↦ hl i.val)
    (hli.comp Subtype.val Subtype.val_injective)

/-- Arbitrary-index characterization of `PaperLib.AddChar.IsWeakSchanuel` over any universe. -/
theorem isWeakSchanuel_iff_forall {E : _root_.AddChar F F} :
    IsWeakSchanuel E ↔
      ∀ (ι : Type*) (l : ι → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l → _root_.AlgebraicIndependent ℚ l :=
  ⟨fun hE _ _ hl hli ↦ hE.algebraicIndependent_rat hl hli, fun hall n l hl hli ↦
    algebraicIndependent_fin_of_uLift (hall (ULift (Fin n)) (l ∘ ULift.down)
      (fun i ↦ hl i.down) (hli.comp ULift.down ULift.down_injective))⟩

/-- Arbitrary finite-index characterization of `PaperLib.AddChar.IsWeakSchanuel` over any
universe. -/
theorem isWeakSchanuel_iff_finite {E : _root_.AddChar F F} :
    IsWeakSchanuel E ↔
      ∀ (ι : Type*) [Finite ι] (l : ι → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l → _root_.AlgebraicIndependent ℚ l :=
  ⟨fun hE _ _ _ hl hli ↦ hE.algebraicIndependent_rat hl hli, fun hall n l hl hli ↦
    algebraicIndependent_fin_of_uLift (hall (ULift (Fin n)) (l ∘ ULift.down)
      (fun i ↦ hl i.down) (hli.comp ULift.down ULift.down_injective))⟩

/-- Under `PaperLib.AddChar.IsWeakSchanuel`, every $\mathbb{Q}$-linearly independent family in
`E.algebraicLogs` is algebraically independent over `integralClosure ℚ F`. -/
theorem IsWeakSchanuel.algebraicIndependent_integralClosure {E : _root_.AddChar F F}
    (hE : IsWeakSchanuel E) {ι : Type*} {l : ι → F} (hl : ∀ i, l i ∈ E.algebraicLogs)
    (hli : LinearIndependent ℚ l) :
    _root_.AlgebraicIndependent (integralClosure ℚ F) l :=
  (hE.algebraicIndependent_rat hl hli).integralClosure

/-- Weak Schanuel implies Baker's inhomogeneous linear-logarithm property
`AddChar.IsInhomogeneousBaker`. -/
theorem IsWeakSchanuel.isInhomogeneousBaker {E : _root_.AddChar F F} (hE : IsWeakSchanuel E) :
    E.IsInhomogeneousBaker :=
  _root_.AddChar.isInhomogeneousBaker_iff.mpr fun _ _ hl hli ↦
    linearIndependent_option_elim_of_algebraicIndependent
      (hE.algebraicIndependent_integralClosure hl hli)

/-- Weak Schanuel implies Baker's homogeneous linear-logarithm property
`AddChar.IsHomogeneousBaker`. -/
theorem IsWeakSchanuel.isHomogeneousBaker {E : _root_.AddChar F F} (hE : IsWeakSchanuel E) :
    E.IsHomogeneousBaker :=
  hE.isInhomogeneousBaker.isHomogeneousBaker

/-- Weak Schanuel implies Hermite–Lindemann transcendence: every nonzero element of
`E.algebraicLogs` is transcendental over $\mathbb{Q}$. -/
theorem IsWeakSchanuel.transcendental_of_mem_algebraicLogs {E : _root_.AddChar F F}
    (hE : IsWeakSchanuel E) {l : F} (hl : l ∈ E.algebraicLogs) (hl0 : l ≠ 0) :
    Transcendental ℚ l :=
  hE.isInhomogeneousBaker.transcendental_of_mem_algebraicLogs hl hl0

/-- Schanuel's predimension inequality `AddChar.IsSchanuelExp` implies
`PaperLib.AddChar.IsWeakSchanuel`. -/
theorem IsSchanuelExp.isWeakSchanuel {E : _root_.AddChar F F} (hE : E.IsSchanuelExp) :
    IsWeakSchanuel E :=
  isWeakSchanuel_iff.mpr fun _ _ hl hli ↦ hE.algebraicIndependent_rat_of_mem_algebraicLogs hl hli

end WeakSchanuel

/-- Positive `[Nontrivial]` witness: `AddChar.freeSchanuelExp` on `AddChar.FreeExpField` satisfies
`PaperLib.AddChar.IsWeakSchanuel` unconditionally. -/
theorem isWeakSchanuel_freeSchanuelExp :
    IsWeakSchanuel _root_.AddChar.freeSchanuelExp :=
  IsSchanuelExp.isWeakSchanuel _root_.AddChar.isSchanuelExp_freeSchanuelExp

end AddChar

/-! ### Complex Weak Schanuel's Conjecture -/

namespace Complex

/-- Weak Schanuel's conjecture on $\mathbb{C}$: the complex exponential character
`Complex.expAddChar` satisfies `PaperLib.AddChar.IsWeakSchanuel`, i.e., every
$\mathbb{Q}$-linearly independent finite tuple of logarithms of algebraic numbers is algebraically
independent over $\mathbb{Q}$. -/
@[expose] def WeakSchanuelConjecture : Prop :=
  AddChar.IsWeakSchanuel _root_.Complex.expAddChar

/-- Definitional equality for `PaperLib.Complex.WeakSchanuelConjecture`. -/
lemma weakSchanuelConjecture_def :
    WeakSchanuelConjecture = AddChar.IsWeakSchanuel _root_.Complex.expAddChar :=
  rfl

/-- Unfolding equivalence for `PaperLib.Complex.WeakSchanuelConjecture`. -/
@[simp, grind =]
lemma weakSchanuelConjecture_iff :
    WeakSchanuelConjecture ↔ AddChar.IsWeakSchanuel _root_.Complex.expAddChar :=
  Iff.rfl

/-- Characterization of `PaperLib.Complex.WeakSchanuelConjecture` directly on
`TauCeti.algebraicLogs`. -/
theorem weakSchanuelConjecture_iff_algebraicLogs :
    WeakSchanuelConjecture ↔
      ∀ (n : ℕ) (l : Fin n → ℂ),
        (∀ i, l i ∈ TauCeti.algebraicLogs) → LinearIndependent ℚ l →
          _root_.AlgebraicIndependent ℚ l := by
  rw [weakSchanuelConjecture_iff, AddChar.isWeakSchanuel_iff]
  simp only [_root_.Complex.algebraicLogs_expAddChar]

/-- Arbitrary-index characterization of `PaperLib.Complex.WeakSchanuelConjecture` on
`TauCeti.algebraicLogs`. -/
theorem weakSchanuelConjecture_iff_forall :
    WeakSchanuelConjecture ↔
      ∀ (ι : Type*) (l : ι → ℂ),
        (∀ i, l i ∈ TauCeti.algebraicLogs) → LinearIndependent ℚ l →
          _root_.AlgebraicIndependent ℚ l := by
  refine ⟨fun hW ι l hl hli ↦ ?_, fun hall ↦ ?_⟩
  · exact (weakSchanuelConjecture_iff.mp hW).algebraicIndependent_rat
      (fun i ↦ _root_.Complex.algebraicLogs_expAddChar.symm ▸ hl i) hli
  · rw [weakSchanuelConjecture_iff_algebraicLogs]
    intro n l hl hli
    exact algebraicIndependent_fin_of_uLift (hall (ULift (Fin n)) (l ∘ ULift.down)
      (fun i ↦ hl i.down) (hli.comp ULift.down ULift.down_injective))

/-- Equivalence between `PaperLib.Complex.WeakSchanuelConjecture` (for all branches of logarithms of
algebraic numbers) and its restriction to principal logarithms `Complex.log` of nonzero algebraic
numbers. -/
theorem weakSchanuelConjecture_iff_principal_log :
    WeakSchanuelConjecture ↔
      ∀ (n : ℕ) (α : Fin n → ℂ),
        (∀ i, IsAlgebraic ℚ (α i) ∧ α i ≠ 0) →
        LinearIndependent ℚ (fun i ↦ _root_.Complex.log (α i)) →
          _root_.AlgebraicIndependent ℚ (fun i ↦ _root_.Complex.log (α i)) := by
  rw [weakSchanuelConjecture_iff_algebraicLogs]
  refine ⟨fun hW n α hα hli ↦ hW n (fun i ↦ _root_.Complex.log (α i))
    (fun i ↦ TauCeti.log_mem_algebraicLogs_iff.mpr (hα i).1) hli, fun hP n l hl hli ↦ ?_⟩
  -- Step 1: Express each `l i` in the `ℚ`-span of principal logs of algebraic numbers plus `π i`.
  have hex : ∀ i : Fin n, ∃ α : ℂ, (IsAlgebraic ℚ α ∧ α ≠ 0) ∧
      ∃ k : ℤ, l i = _root_.Complex.log α + k * (2 * Real.pi * _root_.Complex.I) := fun i ↦ by
    rcases TauCeti.mem_algebraicLogs_iff_exists_int.mp (hl i) with ⟨α, hα, hα0, hk⟩
    exact ⟨α, ⟨hα, hα0⟩, hk⟩
  choose α hα hk using hex
  choose k hk_eq using hk
  let β : Option (Fin n) → ℂ := (Option.elim · (-1 : ℂ) α)
  have hβ : ∀ o : Option (Fin n), IsAlgebraic ℚ (β o) ∧ β o ≠ 0 := fun o ↦
    Option.casesOn o ⟨isAlgebraic_one.neg, neg_ne_zero.mpr one_ne_zero⟩ hα
  let g : Option (Fin n) → ℂ := fun o ↦ _root_.Complex.log (β o)
  have hl_span : ∀ i : Fin n, l i ∈ Submodule.span ℚ (Set.range g) := fun i ↦ by
    have hli_eq : l i = g (some i) + (2 * k i : ℚ) • g none := by
      have hg_none : g none = (Real.pi : ℂ) * _root_.Complex.I := by
        simpa [g, β] using _root_.Complex.log_neg_one
      rw [hk_eq i, hg_none, Rat.smul_def]
      push_cast
      simp only [g, β, Option.elim_some]
      ring
    rw [hli_eq]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨some i, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))
  -- Step 2: Extract a `ℚ`-linearly independent spanning subset `v` of principal logarithms.
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℚ g
  have : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let m : ℕ := Fintype.card κ
  let e : κ ≃ Fin m := Fintype.equivFin κ
  let α' : Fin m → ℂ := fun j ↦ β (a (e.symm j))
  have hα' : ∀ j : Fin m, IsAlgebraic ℚ (α' j) ∧ α' j ≠ 0 := fun j ↦ hβ (a (e.symm j))
  let v : Fin m → ℂ := fun j ↦ _root_.Complex.log (α' j)
  have hv_comp : v = (g ∘ a) ∘ e.symm := rfl
  have hv_li : LinearIndependent ℚ v := hv_comp ▸ ha_li.comp e.symm e.symm.injective
  have hv_ind : _root_.AlgebraicIndependent ℚ v := hP m α' hα' hv_li
  have hv_span : Submodule.span ℚ (Set.range v) = Submodule.span ℚ (Set.range g) := by
    rw [hv_comp, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact ha_span
  -- Step 3: Write `l = A v` with linearly independent rows and transport algebraic independence.
  have hl_span_v : ∀ i : Fin n, l i ∈ Submodule.span ℚ (Set.range v) := fun i ↦
    hv_span ▸ hl_span i
  have hexA : ∀ i : Fin n, ∃ c : Fin m → ℚ, ∑ j : Fin m, c j • v j = l i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hl_span_v i)
  choose A hA_eq using hexA
  have hA_comp : (Fintype.linearCombination ℚ v) ∘ A = l := by
    ext i
    simp [Fintype.linearCombination_apply, hA_eq i]
  have hA_li : LinearIndependent ℚ A :=
    (hA_comp ▸ hli).of_comp (Fintype.linearCombination ℚ v)
  have hl_comb : (fun i ↦ ∑ j : Fin m, algebraMap ℚ ℂ (A i j) * v j) = l := by
    ext i
    simpa [Rat.smul_def, Algebra.algebraMap_eq_smul_one] using hA_eq i
  exact hl_comb ▸ AlgebraicIndependent.linearCombination_of_linearIndependent hv_ind hA_li

/-- Schanuel's conjecture on $\mathbb{C}$ implies weak Schanuel's conjecture on $\mathbb{C}$. -/
theorem SchanuelConjecture.weakSchanuelConjecture (hS : _root_.Complex.SchanuelConjecture) :
    WeakSchanuelConjecture :=
  weakSchanuelConjecture_iff.mpr
    (AddChar.IsSchanuelExp.isWeakSchanuel (_root_.Complex.schanuelConjecture_iff.mp hS))

/-- Under `PaperLib.Complex.WeakSchanuelConjecture`, every $\mathbb{Q}$-linearly independent
family in `TauCeti.algebraicLogs` is algebraically independent over $\mathbb{Q}$. -/
theorem WeakSchanuelConjecture.algebraicIndependent_rat (hW : WeakSchanuelConjecture)
    {ι : Type*} {l : ι → ℂ} (hl : ∀ i, l i ∈ TauCeti.algebraicLogs)
    (hli : LinearIndependent ℚ l) :
    _root_.AlgebraicIndependent ℚ l :=
  (weakSchanuelConjecture_iff.mp hW).algebraicIndependent_rat
    (fun i ↦ _root_.Complex.algebraicLogs_expAddChar.symm ▸ hl i) hli

/-- Under `PaperLib.Complex.WeakSchanuelConjecture`, every $\mathbb{Q}$-linearly independent
family in `TauCeti.algebraicLogs` is algebraically independent over `integralClosure ℚ ℂ`. -/
theorem WeakSchanuelConjecture.algebraicIndependent_integralClosure (hW : WeakSchanuelConjecture)
    {ι : Type*} {l : ι → ℂ} (hl : ∀ i, l i ∈ TauCeti.algebraicLogs)
    (hli : LinearIndependent ℚ l) :
    _root_.AlgebraicIndependent (integralClosure ℚ ℂ) l :=
  (hW.algebraicIndependent_rat hl hli).integralClosure

/-- Under `PaperLib.Complex.WeakSchanuelConjecture`, for every family of algebraic complex numbers
whose principal logarithms `Complex.log (α i)` are $\mathbb{Q}$-linearly independent, those
logarithms are algebraically independent over $\mathbb{Q}$. -/
theorem WeakSchanuelConjecture.algebraicIndependent_log (hW : WeakSchanuelConjecture)
    {ι : Type*} {α : ι → ℂ} (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hli : LinearIndependent ℚ (fun i ↦ _root_.Complex.log (α i))) :
    _root_.AlgebraicIndependent ℚ (fun i ↦ _root_.Complex.log (α i)) :=
  hW.algebraicIndependent_rat (fun i ↦ TauCeti.log_mem_algebraicLogs_iff.mpr (hα i)) hli

/-- Under `PaperLib.Complex.WeakSchanuelConjecture`, for every family of real algebraic numbers
whose real logarithms `Real.log (x i)` are $\mathbb{Q}$-linearly independent, those real logarithms
are algebraically independent over $\mathbb{Q}$. -/
theorem WeakSchanuelConjecture.algebraicIndependent_real_log (hW : WeakSchanuelConjecture)
    {ι : Type*} {x : ι → ℝ} (hx : ∀ i, IsAlgebraic ℚ (x i))
    (hli : LinearIndependent ℚ (fun i ↦ Real.log (x i))) :
    _root_.AlgebraicIndependent ℚ (fun i ↦ Real.log (x i)) := by
  let j : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hcomp : j ∘ (fun i ↦ Real.log (x i)) = fun i ↦ (Real.log (x i) : ℂ) := rfl
  have hliC : LinearIndependent ℚ (fun i ↦ (Real.log (x i) : ℂ)) :=
    hli.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr _root_.Complex.ofReal_injective)
  have hindC := hW.algebraicIndependent_rat
    (fun i ↦ TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr (hx i)) hliC
  exact (hcomp ▸ hindC).of_comp j

/-- Under `PaperLib.Complex.WeakSchanuelConjecture`, for every family of real algebraic numbers
whose real logarithms `Real.log (x i)` are $\mathbb{Q}$-linearly independent, those real logarithms
are algebraically independent over `integralClosure ℚ ℝ`. -/
theorem WeakSchanuelConjecture.algebraicIndependent_integralClosure_real_log
    (hW : WeakSchanuelConjecture) {ι : Type*} {x : ι → ℝ} (hx : ∀ i, IsAlgebraic ℚ (x i))
    (hli : LinearIndependent ℚ (fun i ↦ Real.log (x i))) :
    _root_.AlgebraicIndependent (integralClosure ℚ ℝ) (fun i ↦ Real.log (x i)) :=
  (hW.algebraicIndependent_real_log hx hli).integralClosure

/-- `PaperLib.Complex.WeakSchanuelConjecture` implies Baker's inhomogeneous linear-logarithm
property on `Complex.expAddChar`. -/
theorem WeakSchanuelConjecture.isInhomogeneousBaker (hW : WeakSchanuelConjecture) :
    _root_.Complex.expAddChar.IsInhomogeneousBaker :=
  (weakSchanuelConjecture_iff.mp hW).isInhomogeneousBaker

/-- `PaperLib.Complex.WeakSchanuelConjecture` implies Baker's homogeneous linear-logarithm property
on `Complex.expAddChar`. -/
theorem WeakSchanuelConjecture.isHomogeneousBaker (hW : WeakSchanuelConjecture) :
    _root_.Complex.expAddChar.IsHomogeneousBaker :=
  (weakSchanuelConjecture_iff.mp hW).isHomogeneousBaker

/-- Negative witness on $\mathbb{C}$: the trivial additive character `1 : AddChar ℂ ℂ` fails
`PaperLib.AddChar.IsWeakSchanuel`. -/
theorem not_isWeakSchanuel_one : ¬ AddChar.IsWeakSchanuel (1 : _root_.AddChar ℂ ℂ) :=
  fun hW ↦ _root_.Complex.not_isInhomogeneousBaker_one hW.isInhomogeneousBaker

end Complex

end PaperLib
