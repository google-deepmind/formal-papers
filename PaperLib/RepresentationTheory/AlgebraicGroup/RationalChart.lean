module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension

import PaperLib.RepresentationTheory.AlgebraicGroup.PrincipalRationalChart
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType

/-!
# Dense Rational Charts at the Identity for Connected Algebraic Groups

This module formalizes dense rational charts at the identity of an affine algebraic group over a
field `C`, represented by a finite-type commutative Hopf algebra `H` over `C`. A dense rational
chart at the identity consists of:

1. a regular function `f ∈ H` nonvanishing at the identity (`IsUnit (Coalgebra.counit f)`) whose
   localization map `H → H_f` is injective (so `Spec H_f ↪ Spec H` is schematically dense);
2. a polynomial `q ∈ C[T₀, …, T_{d-1}]` in `d = dim_C Lie(H)` variables with `q(0)` a unit; and
3. a `C`-algebra isomorphism `φ : H_f ≃ₐ[C] C[T]_q` sending the identity point `ε : H_f → C` to
   evaluation at the origin `0 : C^d`.

## Main Declarations

* `AlgebraicGroup.evalZeroLoc`: evaluation at `0` on `C[T₀, …, T_{n-1}]_q`.
* `AlgebraicGroup.counitLoc`: the counit extended to `H_f`.
* `AlgebraicGroup.HasDenseRationalChartAtIdentity`: existence of a dense rational chart at `1_G`.
* `AlgebraicGroup.chartPartialDerivation`: pulls back `∂/∂T_j|_0` along a rational chart.
* `AlgebraicGroup.linearIndependent_chartPartialDerivation` and `AlgebraicGroup.chartLieBasis`:
  the chart partial derivatives form a basis of the tangent Lie algebra `Lie(H)`.
* `AlgebraicGroup.conormalSubspace_eq_bot_of_chartPartialDerivation_vanish` and
  `AlgebraicGroup.hopfIdeal_eq_bot_of_chartPartialDerivation_vanish`: a closed subgroup whose
  defining Hopf ideal is killed by all chart partial derivatives has zero conormal space, and is
  trivial when smooth and connected.
* `AlgebraicGroup.hasDenseRationalChartAtIdentity_of_connected`: every connected affine algebraic
  group over an algebraically closed field of characteristic zero admits a dense rational chart at
  the identity (Chevalley, 1954, Cor. 2; Borel, 1991, §14.14; Springer, 1998, Thm. 8.3.6 &
  Cor. 8.5.4; Milne, 2017, Thm. 21.84 & Cor. 21.85).
* `AlgebraicGroup.hasDenseRationalChartAtIdentity_gl` (`_glOne`): standard-axioms `GL_n` cases.
* `AlgebraicGroup.not_hasDenseRationalChartAtIdentity_muTwo`: standard-axioms sharpness
  counterexample showing that connectedness cannot be dropped (`μ₂` in characteristic zero).

## References

* Ruyong Feng, *Inverse problem in difference Galois theory*, arXiv:2611.11397 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace AlgebraicGroup

open TauCeti

universe u v

section LocalizationEvaluation

/-- Evaluation at `0 : Fin n → C` on the localization `C[T₀, …, T_{n-1}]_q`, defined whenever
`q(0)` is a unit in `C`. -/
noncomputable def evalZeroLoc {C : Type u} [CommRing C] {n : ℕ}
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q)) :
    Localization.Away q →ₐ[C] C :=
  IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval (0 : Fin n → C)) q
    (by simpa [MvPolynomial.eval] using hq)

/-- Unapplied definitional equation for `evalZeroLoc`. -/
theorem evalZeroLoc_def {C : Type u} [CommRing C] {n : ℕ}
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q)) :
    evalZeroLoc q hq =
      IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval (0 : Fin n → C)) q
        (by simpa [MvPolynomial.eval] using hq) := by
  apply IsLocalization.algHom_ext (Submonoid.powers q)
  apply MvPolynomial.algHom_ext
  intro i
  simp [evalZeroLoc]

/-- `evalZeroLoc` restricts to evaluation at `0` on `MvPolynomial (Fin n) C`. -/
@[simp]
theorem evalZeroLoc_algebraMap {C : Type u} [CommRing C] {n : ℕ}
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (p : MvPolynomial (Fin n) C) :
    evalZeroLoc q hq (algebraMap (MvPolynomial (Fin n) C) (Localization.Away q) p) =
      MvPolynomial.eval 0 p := by
  rw [evalZeroLoc_def, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  simp [MvPolynomial.eval]

/-- Precomposing `evalZeroLoc` with the canonical localization map gives `MvPolynomial.aeval 0`. -/
@[simp]
theorem evalZeroLoc_comp_algebraMap {C : Type u} [CommRing C] {n : ℕ}
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q)) :
    (evalZeroLoc q hq).comp
        (IsScalarTower.toAlgHom C (MvPolynomial (Fin n) C) (Localization.Away q)) =
      MvPolynomial.aeval (0 : Fin n → C) := by
  ext p
  simp [MvPolynomial.eval]

/-- The counit of a commutative bialgebra `H` extended to the localization `H_f`, defined whenever
`ε(f)` is a unit in `C`. -/
noncomputable def counitLoc {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Bialgebra C H] (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f)) :
    Localization.Away f →ₐ[C] C :=
  IsLocalization.Away.liftAlgHom (f := Bialgebra.counitAlgHom C H) f
    (by simpa [Bialgebra.counitAlgHom_apply] using hf)

/-- Unapplied definitional equation for `counitLoc`. -/
theorem counitLoc_def {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Bialgebra C H] (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f)) :
    counitLoc f hf =
      IsLocalization.Away.liftAlgHom (f := Bialgebra.counitAlgHom C H) f
        (by simpa [Bialgebra.counitAlgHom_apply] using hf) := by
  apply IsLocalization.algHom_ext (Submonoid.powers f)
  ext x
  simp [counitLoc]

/-- `counitLoc` restricts to the counit on `H`. -/
@[simp]
theorem counitLoc_algebraMap {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Bialgebra C H] (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f)) (x : H) :
    counitLoc f hf (algebraMap H (Localization.Away f) x) =
      Coalgebra.counit (R := C) x := by
  rw [counitLoc_def, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  simp [Bialgebra.counitAlgHom_apply]

/-- Precomposing `counitLoc` with the canonical localization map recovers `counitAlgHom`. -/
@[simp]
theorem counitLoc_comp_algebraMap {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Bialgebra C H] (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f)) :
    (counitLoc f hf).comp (IsScalarTower.toAlgHom C H (Localization.Away f)) =
      Bialgebra.counitAlgHom C H := by
  ext x
  simp [Bialgebra.counitAlgHom_apply]

end LocalizationEvaluation

section Definition

/-- A finite-type commutative Hopf algebra `H` over a field `C` admits a dense rational chart at
the identity if some localization `H_f` with `ε(f)` a unit and `H → H_f` injective is
`C`-algebra isomorphic to `C[T₀, …, T_{d-1}]_q` (where `d = dim_C Lie(H)` and `q(0)` is a unit),
intertwining `counitLoc` with `evalZeroLoc`. -/
def HasDenseRationalChartAtIdentity (C : Type u) [Field C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, v} C) : Prop :=
  let d := Module.finrank C
    (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))
  ∃ (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin d) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q),
    Function.Injective (algebraMap H (Localization.Away f)) ∧
      (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf

/-- Characterization of `HasDenseRationalChartAtIdentity`. -/
theorem hasDenseRationalChartAtIdentity_iff {C : Type u} [Field C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, v} C) :
    HasDenseRationalChartAtIdentity C H ↔
      ∃ (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
        (q : MvPolynomial
          (Fin (Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)
        (hq : IsUnit (MvPolynomial.eval 0 q))
        (φ : Localization.Away f ≃ₐ[C] Localization.Away q),
        Function.Injective (algebraMap H (Localization.Away f)) ∧
          (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf :=
  Iff.rfl

end Definition

section PartialDerivations

open TrivSqZeroExt

private noncomputable def coordJetPolyHom {C : Type u} [CommRing C] {n : ℕ} (j : Fin n) :
    MvPolynomial (Fin n) C →ₐ[C] DualNumber C :=
  MvPolynomial.aeval fun i => if i = j then (DualNumber.eps : DualNumber C) else 0

private lemma fst_coordJetPolyHom {C : Type u} [CommRing C] {n : ℕ} (j : Fin n)
    (p : MvPolynomial (Fin n) C) :
    fst (coordJetPolyHom j p) = MvPolynomial.eval 0 p := by
  have hcomp :
      (fstHom C C C).comp (coordJetPolyHom j) = MvPolynomial.aeval (0 : Fin n → C) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [coordJetPolyHom]
    split_ifs <;> simp
  have h := AlgHom.congr_fun hcomp p
  simpa [MvPolynomial.eval] using h

private lemma isUnit_coordJetPolyHom {C : Type u} [CommRing C] {n : ℕ}
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q)) (j : Fin n) :
    IsUnit (coordJetPolyHom j q) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_coordJetPolyHom]
  exact hq

private noncomputable def coordJetLocHom {C : Type u} [CommRing C] {n : ℕ}
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q)) (j : Fin n) :
    Localization.Away q →ₐ[C] DualNumber C :=
  IsLocalization.Away.liftAlgHom q (isUnit_coordJetPolyHom q hq j)

private lemma fstHom_comp_coordJetLocHom {C : Type u} [CommRing C] {n : ℕ}
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q)) (j : Fin n) :
    (fstHom C C C).comp (coordJetLocHom q hq j) = evalZeroLoc q hq := by
  apply IsLocalization.algHom_ext (Submonoid.powers q)
  apply MvPolynomial.algHom_ext
  intro i
  change fst (coordJetLocHom q hq j
      (algebraMap (MvPolynomial (Fin n) C) (Localization.Away q) (MvPolynomial.X i))) =
    evalZeroLoc q hq
      (algebraMap (MvPolynomial (Fin n) C) (Localization.Away q) (MvPolynomial.X i))
  simp only [coordJetLocHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
    evalZeroLoc_algebraMap]
  change fst (coordJetPolyHom j (MvPolynomial.X i)) = MvPolynomial.eval 0 (MvPolynomial.X i)
  rw [fst_coordJetPolyHom]

private noncomputable def chartJetAlgHom {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Bialgebra C H] {n : ℕ} (f : H)
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q) (j : Fin n) :
    H →ₐ[C] DualNumber C :=
  ((coordJetLocHom q hq j).comp φ.toAlgHom).comp
    (IsScalarTower.toAlgHom C H (Localization.Away f))

private lemma fst_chartJetAlgHom {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Bialgebra C H] {n : ℕ} (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf)
    (j : Fin n) (x : H) :
    fst (chartJetAlgHom f q hq φ j x) = Coalgebra.counit (R := C) x := by
  have h := AlgHom.congr_fun hcompat (algebraMap H (Localization.Away f) x)
  have h1 : fst (chartJetAlgHom f q hq φ j x) =
      (evalZeroLoc q hq) (φ (algebraMap H (Localization.Away f) x)) := by
    have h2 := AlgHom.congr_fun (fstHom_comp_coordJetLocHom q hq j)
      (φ (algebraMap H (Localization.Away f) x))
    simpa [chartJetAlgHom] using h2
  rw [h1]
  simpa [counitLoc_algebraMap] using h

/-- Pulling back the `j`-th coordinate partial derivative `∂/∂T_j|_0` along a rational chart
`φ : H_f ≃ₐ[C] C[T]_q` yields a counit-valued derivation of `H` over `C`, i.e., a tangent vector in
`Lie(H)`. -/
noncomputable def chartPartialDerivation {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Bialgebra C H] {n : ℕ} (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf) (j : Fin n) :
    Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C) :=
  Derivation.mk'
    { toFun := fun x => (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).symm
        (snd (chartJetAlgHom f q hq φ j x))
      map_add' := fun x y => by
        rw [map_add, snd_add, map_add]
      map_smul' := fun c x => by
        simp only [map_smul, snd_smul, RingHom.id_apply] }
    fun x y => by
      apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).injective
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, AlgEquiv.apply_symm_apply,
        TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul]
      rw [map_mul, snd_mul, fst_chartJetAlgHom f hf q hq φ hcompat j x,
        fst_chartJetAlgHom f hf q hq φ hcompat j y, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, add_comm]

private lemma algEquivSelf_chartPartialDerivation_apply {C : Type u} [CommRing C] {H : Type v}
    [CommRing H] [Bialgebra C H] {n : ℕ} (f : H)
    (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf) (j : Fin n) (x : H) :
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
        (chartPartialDerivation f hf q hq φ hcompat j x) =
      snd (chartJetAlgHom f q hq φ j x) := by
  change (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C)
      ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).symm
        (snd (chartJetAlgHom f q hq φ j x))) = _
  exact (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).apply_symm_apply _

private lemma exists_numerator_coord {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Algebra C H] {n : ℕ} (f : H) (q : MvPolynomial (Fin n) C)
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q) (i : Fin n) :
    ∃ (m : ℕ) (h : H),
      algebraMap H (Localization.Away f) h =
        φ.symm (algebraMap (MvPolynomial (Fin n) C) (Localization.Away q) (MvPolynomial.X i)) *
          algebraMap H (Localization.Away f) f ^ m := by
  obtain ⟨m, h, hh⟩ := IsLocalization.Away.surj f
    (φ.symm (algebraMap (MvPolynomial (Fin n) C) (Localization.Away q) (MvPolynomial.X i)))
  exact ⟨m, h, hh.symm⟩

/-- Evaluating the `j`-th chart partial derivative on an element `h ∈ H` representing
`T_i · f^m` in `H_f` returns `ε(f)^m` when `i = j` and `0` when `i ≠ j`. -/
theorem chartPartialDerivation_coord_numerator {C : Type u} [CommRing C] {H : Type v} [CommRing H]
    [Bialgebra C H] {n : ℕ} (f : H)
    (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf)
    {i j : Fin n} {m : ℕ} {h : H}
    (hh : algebraMap H (Localization.Away f) h =
      φ.symm (algebraMap (MvPolynomial (Fin n) C) (Localization.Away q) (MvPolynomial.X i)) *
        algebraMap H (Localization.Away f) f ^ m) :
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
        (chartPartialDerivation f hf q hq φ hcompat j h) =
      if i = j then Coalgebra.counit (R := C) f ^ m else 0 := by
  rw [algEquivSelf_chartPartialDerivation_apply]
  have hjet : chartJetAlgHom f q hq φ j h =
      coordJetPolyHom j (MvPolynomial.X i) *
        (chartJetAlgHom f q hq φ j f) ^ m := by
    simp only [chartJetAlgHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    rw [hh, map_mul, map_pow, map_mul, map_pow, φ.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    simp [coordJetLocHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rw [hjet, snd_mul]
  have hf_fst : fst ((chartJetAlgHom f q hq φ j f) ^ m) =
      Coalgebra.counit (R := C) f ^ m := by
    rw [fst_pow, fst_chartJetAlgHom f hf q hq φ hcompat j f]
  have hX : coordJetPolyHom j (MvPolynomial.X i) =
      if i = j then (DualNumber.eps : DualNumber C) else 0 := by
    simp [coordJetPolyHom]
  rw [hf_fst, hX]
  split_ifs with hij
  · simp [DualNumber.fst_eps, DualNumber.snd_eps]
  · simp

private lemma derivation_finset_sum_apply {R A M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M]
    {ι : Type*} (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => simp [hj, ih]

/-- The chart partial derivatives `chartPartialDerivation … j` (`j : Fin n`) are `C`-linearly
independent in `Derivation C H (Bialgebra.CounitAlgebra C H C)`. -/
theorem linearIndependent_chartPartialDerivation {C : Type u} [Field C] {H : Type v}
    [CommRing H] [Bialgebra C H] {n : ℕ} (f : H)
    (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial (Fin n) C) (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf) :
    LinearIndependent C (chartPartialDerivation f hf q hq φ hcompat) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨m, h, hh⟩ := exists_numerator_coord f q φ i
  have heval := congrArg
    (fun d : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C) =>
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C (d h)) hc
  rw [derivation_finset_sum_apply, map_sum] at heval
  have hzero : (0 : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) h = 0 := rfl
  rw [hzero, map_zero] at heval
  have heval' : (∑ j : Fin n,
      c j * TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
        (chartPartialDerivation f hf q hq φ hcompat j h)) = 0 := by
    refine Eq.trans ?_ heval
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply]
    exact (map_smul (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C).toLinearMap (c j) _).symm
  have hterm :
      (∑ j : Fin n,
        c j * TauCeti.Bialgebra.CounitAlgebra.algEquivSelf C H C
          (chartPartialDerivation f hf q hq φ hcompat j h)) =
        c i * (Coalgebra.counit (R := C) f ^ m) := by
    rw [Finset.sum_eq_single i]
    · rw [chartPartialDerivation_coord_numerator f hf q hq φ hcompat hh,
        ite_eq_left_iff.mpr fun hne => absurd rfl hne]
    · intro j _ hji
      rw [chartPartialDerivation_coord_numerator f hf q hq φ hcompat hh,
        ite_eq_right_iff.mpr fun heq => absurd heq.symm hji, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hterm] at heval'
  have hunit : Coalgebra.counit (R := C) f ^ m ≠ 0 := (hf.pow m).ne_zero
  exact (mul_eq_zero.mp heval').resolve_right hunit

/-- When the chart dimension `d` equals `dim_C Lie(H)` for a finite-type Hopf algebra `H`, the
chart partial derivatives form a `C`-basis of `Derivation C H (Bialgebra.CounitAlgebra C H C)`. -/
noncomputable def chartLieBasis {C : Type u} [Field C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, v} C)
    (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial
      (Fin (Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)
    (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf) :
    Module.Basis
      (Fin (Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C))))
      C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) :=
  let _ : FiniteDimensional C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) :=
    inferInstance
  basisOfLinearIndependentOfCardEqFinrank'
    (chartPartialDerivation f hf q hq φ hcompat)
    (linearIndependent_chartPartialDerivation f hf q hq φ hcompat)
    (Fintype.card_fin _)

/-- The `j`-th basis element of `chartLieBasis` is `chartPartialDerivation … j`. -/
@[simp]
theorem chartLieBasis_apply {C : Type u} [Field C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, v} C)
    (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial
      (Fin (Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)
    (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf)
    (j : Fin (Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) :
    chartLieBasis H f hf q hq φ hcompat j =
      chartPartialDerivation f hf q hq φ hcompat j := by
  let _ : FiniteDimensional C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) :=
    inferInstance
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _
    (linearIndependent_chartPartialDerivation f hf q hq φ hcompat) (Fintype.card_fin _)) j

/-- If every chart partial derivative vanishes on a Hopf ideal `I`, then `conormalSubspace I = ⊥`
(equivalently, `quotientLieHom I` is surjective). -/
theorem conormalSubspace_eq_bot_of_chartPartialDerivation_vanish {C : Type u} [Field C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, v} C)
    (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial
      (Fin (Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)
    (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf)
    (I : TauCeti.HopfIdeal C H)
    (hvan : ∀ j (x : H), x ∈ I.toIdeal →
      chartPartialDerivation f hf q hq φ hcompat j x = 0) :
    TauCeti.HopfIdeal.conormalSubspace I = ⊥ := by
  rw [← TauCeti.HopfIdeal.quotientLieHom_surjective_iff_conormalSubspace_eq_bot]
  intro d
  have hmem : d ∈ I.lieSubalgebra (B := C) := by
    let b := chartLieBasis H f hf q hq φ hcompat
    have hspan : d ∈ Submodule.span C (Set.range b) := by
      rw [b.span_eq]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨j, rfl⟩
      rw [TauCeti.HopfIdeal.mem_lieSubalgebra_iff]
      intro x hx
      rw [chartLieBasis_apply]
      exact hvan j x hx
    · exact (I.lieSubalgebra (B := C)).zero_mem
    · intro a b _ _ ha hb
      exact (I.lieSubalgebra (B := C)).add_mem ha hb
    · intro c a _ ha
      exact (I.lieSubalgebra (B := C)).smul_mem c ha
  refine ⟨(TauCeti.HopfIdeal.quotientLieEquiv (B := C) I).symm ⟨d, hmem⟩, ?_⟩
  rw [← TauCeti.HopfIdeal.quotientLieEquiv_apply_coe, LieEquiv.apply_symm_apply]

/-- Over a field of characteristic zero, if `H` is connected and a Hopf ideal `I` defines a
connected quotient `H ⧸ I` on which all chart partial derivatives vanish, then `I = ⊥`. -/
theorem hopfIdeal_eq_bot_of_chartPartialDerivation_vanish {C : Type u} [Field C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hH_conn : ConnectedSpace (PrimeSpectrum H))
    (f : H) (hf : IsUnit (Coalgebra.counit (R := C) f))
    (q : MvPolynomial
      (Fin (Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)))) C)
    (hq : IsUnit (MvPolynomial.eval 0 q))
    (φ : Localization.Away f ≃ₐ[C] Localization.Away q)
    (hcompat : (evalZeroLoc q hq).comp φ.toAlgHom = counitLoc f hf)
    (I : TauCeti.HopfIdeal C H)
    (hI_conn : ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal)))
    (hvan : ∀ j (x : H), x ∈ I.toIdeal →
      chartPartialDerivation f hf q hq φ hcompat j x = 0) :
    I = ⊥ := by
  have hconormal :=
    conormalSubspace_eq_bot_of_chartPartialDerivation_vanish H f hf q hq φ hcompat I hvan
  have hH_smooth : TauCeti.smoothCommHopfAlgProperty C (_root_.CommHopfAlgCat.of C H) :=
    TauCeti.smoothCommHopfAlgProperty_of_charZero C (_root_.CommHopfAlgCat.of C H)
  have _ : Algebra.FiniteType C (H ⧸ I.toIdeal) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective C I.toIdeal)
  have hI_smooth :
      TauCeti.smoothCommHopfAlgProperty C (_root_.CommHopfAlgCat.of C (H ⧸ I.toIdeal)) :=
    TauCeti.smoothCommHopfAlgProperty_of_charZero C
      (_root_.CommHopfAlgCat.of C (H ⧸ I.toIdeal))
  let π := _root_.Bialgebra.Quotient.mkBialgHom (R := C) I.toIdeal
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker_eq : TauCeti.HopfIdeal.ker π = I := by
    apply TauCeti.HopfIdeal.ext
    intro x
    rw [TauCeti.HopfIdeal.mem_ker, _root_.Bialgebra.Quotient.mkBialgHom_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    rfl
  rw [← hker_eq]
  exact TauCeti.HopfIdeal.ker_eq_bot_of_smooth_of_connected_of_conormalSubspace_eq_bot
    π hπ_surj hH_smooth hH_conn hI_smooth hI_conn (hker_eq.symm ▸ hconormal)

end PartialDerivations

section MainTheorem

/-- **Existence of dense rational charts at the identity (Chevalley, 1954, Cor. 2; Borel, 1991,
§14.14; van der Put–Singer, 1997, Prop. 3.3(2); Springer, 1998, Thm. 8.3.6 & Cor. 8.5.4; Milne,
2017, Thm. 21.84 & Cor. 21.85).** Every connected affine algebraic group over an algebraically
closed field of characteristic zero is a rational variety of dimension `dim Lie(G)` and admits a
principal affine open neighborhood of the identity isomorphic to a principal affine open
neighborhood of the origin in affine space (proved using only standard Lean axioms). -/
theorem hasDenseRationalChartAtIdentity_of_connected
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hconn : ConnectedSpace (PrimeSpectrum H)) :
    HasDenseRationalChartAtIdentity C H := by
  obtain ⟨e⟩ := PaperLib.AlgebraicGroup.connected_fractionRing_algEquiv_mvPolynomial H hconn
  obtain ⟨f, hf, q, hq, φ, hinj, hcompat⟩ :=
    PaperLib.AlgebraicGroup.exists_principal_chart_at_counit_of_fractionRing_algEquiv H hconn e
  refine ⟨f, hf, q, hq, φ, hinj, ?_⟩
  let hq' : IsUnit ((MvPolynomial.aeval (0 : Fin _ → C)).toRingHom q) := by
    simpa only [← MvPolynomial.coe_aeval_eq_eval, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using hq
  let hf' : IsUnit ((Bialgebra.counitAlgHom C H).toRingHom f) := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Bialgebra.counitAlgHom_apply] using hf
  have hev : evalZeroLoc q hq =
      IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval (0 : Fin _ → C)) q hq' := by
    apply IsLocalization.algHom_ext (Submonoid.powers q)
    apply MvPolynomial.algHom_ext
    intro i
    change evalZeroLoc q hq (algebraMap _ (Localization.Away q) (MvPolynomial.X i)) =
      (IsLocalization.Away.liftAlgHom (f := MvPolynomial.aeval (0 : Fin _ → C)) q hq')
        (algebraMap _ (Localization.Away q) (MvPolynomial.X i))
    rw [evalZeroLoc_algebraMap, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    simp [MvPolynomial.eval]
  have hcou : counitLoc f hf =
      IsLocalization.Away.liftAlgHom (f := Bialgebra.counitAlgHom C H) f hf' := by
    apply IsLocalization.algHom_ext (Submonoid.powers f)
    ext x
    change counitLoc f hf (algebraMap H (Localization.Away f) x) =
      (IsLocalization.Away.liftAlgHom (f := Bialgebra.counitAlgHom C H) f hf')
        (algebraMap H (Localization.Away f) x)
    rw [counitLoc_algebraMap, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  rw [hev, hcou]
  exact hcompat

end MainTheorem

section Witnesses

private noncomputable def bialgEquivOfCommHopfEq {C : Type u} [CommRing C]
    {A B : _root_.CommHopfAlgCat.{v} C} (h : A = B) :
    A ≃ₐc[C] B :=
  let iso := CategoryTheory.eqToIso h
  { iso.hom.hom with
    invFun := iso.inv.hom
    left_inv := fun x => by
      change iso.inv.hom (iso.hom.hom x) = x
      exact congrArg (fun f : A ⟶ A => f.hom x) iso.hom_inv_id
    right_inv := fun y => by
      change iso.hom.hom (iso.inv.hom y) = y
      exact congrArg (fun f : B ⟶ B => f.hom y) iso.inv_hom_id }

private noncomputable def derivationEquivOfBialgEquiv {C : Type u} [Field C]
    {A B : Type v} [CommRing A] [Bialgebra C A] [CommRing B] [Bialgebra C B]
    (e : A ≃ₐc[C] B) :
    Derivation C B (TauCeti.Bialgebra.CounitAlgebra C B C) ≃ₗ[C]
      Derivation C A (TauCeti.Bialgebra.CounitAlgebra C A C) where
  toFun := TauCeti.derivationComp (B := C) e.toBialgHom
  invFun := TauCeti.derivationComp (B := C) e.symm.toBialgHom
  left_inv d := by
    ext a
    simp
  right_inv d := by
    ext b
    simp
  map_add' d₁ d₂ := map_add _ d₁ d₂
  map_smul' c d := map_smul _ c d

private lemma finrank_lie_gl {C : Type u} [Field C] (n : ℕ) :
    Module.finrank C
      (Derivation C (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra C n)
        (TauCeti.Bialgebra.CounitAlgebra C
          (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra C n) C)) = n * n := by
  let e : (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra C n).obj ≃ₐc[C]
      TauCeti.GeneralLinear.coordinateHopfAlgebra C n :=
    bialgEquivOfCommHopfEq (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra_obj C n)
  have h1 :
      Module.finrank C
          (Derivation C (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra C n)
            (TauCeti.Bialgebra.CounitAlgebra C
              (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra C n) C)) =
        Module.finrank C
          (Derivation C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
            (TauCeti.Bialgebra.CounitAlgebra C
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) C)) :=
    (derivationEquivOfBialgEquiv e).symm.finrank_eq
  have h2 :
      Module.finrank C
          (Derivation C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)
            (TauCeti.Bialgebra.CounitAlgebra C
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) C)) =
        Module.finrank C (Matrix (Fin n) (Fin n) C) :=
    (TauCeti.GeneralLinear.tangentLinearEquivMatrix (R := C) (B := C) n).finrank_eq
  rw [h1, h2, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]

private noncomputable def mvPolyGLEquiv {C : Type u} [CommRing C] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) C ≃ₐ[C] MvPolynomial (Fin (n * n)) C :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun ij : Fin n × Fin n =>
      (if ij.1 = ij.2 then (1 : MvPolynomial (Fin (n * n)) C) else 0) +
        MvPolynomial.X (finProdFinEquiv ij))
    (MvPolynomial.aeval fun k : Fin (n * n) =>
      let ij := finProdFinEquiv.symm k
      MvPolynomial.X ij - (if ij.1 = ij.2 then 1 else 0))
    (by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_sub,
        Equiv.apply_symm_apply]
      split_ifs <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add,
        Equiv.symm_apply_apply]
      split_ifs <;> simp)

private lemma mvPolyGLEquiv_X {C : Type u} [CommRing C] (n : ℕ) (i j : Fin n) :
    mvPolyGLEquiv n (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) C) =
      (if i = j then (1 : MvPolynomial (Fin (n * n)) C) else 0) +
        MvPolynomial.X (finProdFinEquiv (i, j)) := by
  simp [mvPolyGLEquiv]

private lemma evalZero_mvPolyGLEquiv_det {C : Type u} [CommRing C] (n : ℕ) :
    MvPolynomial.eval 0
      (mvPolyGLEquiv n (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) C))) = 1 := by
  let ψ : MvPolynomial (Fin n × Fin n) C →+* C :=
    (MvPolynomial.eval (0 : Fin (n * n) → C)).comp (mvPolyGLEquiv n).toAlgHom.toRingHom
  change ψ (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) C)) = 1
  rw [RingHom.map_det]
  have hmat : ψ.mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) C) = 1 := by
    ext i j
    change MvPolynomial.eval 0 (mvPolyGLEquiv n (MvPolynomial.X (i, j))) =
      (1 : Matrix (Fin n) (Fin n) C) i j
    rw [mvPolyGLEquiv_X, Matrix.one_apply]
    split_ifs <;> simp
  rw [hmat, Matrix.det_one]

/-- **General linear group base cases (`GL_n`)**: for every `n : ℕ` and every field `C`, the
general linear group `GL_n` admits an explicit dense rational chart at the identity given by
`X_{i,j} ↦ δ_{i,j} + T_{e(i,j)}` on `C[T₀, …, T_{n²-1}]_{det(I + T)}` (proved using only standard
Lean axioms). -/
theorem hasDenseRationalChartAtIdentity_gl {C : Type u} [Field C] (n : ℕ) :
    HasDenseRationalChartAtIdentity C
      (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra C n) := by
  rw [hasDenseRationalChartAtIdentity_iff]
  rw [finrank_lie_gl n]
  let H₀ := (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra C n).obj
  let eObj : H₀ ≃ₐc[C] TauCeti.GeneralLinear.coordinateHopfAlgebra C n :=
    bialgEquivOfCommHopfEq (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra_obj C n)
  have hf : IsUnit (Coalgebra.counit (R := C) (1 : H₀)) := by
    simp
  let detX : MvPolynomial (Fin n × Fin n) C :=
    Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) C)
  let q : MvPolynomial (Fin (n * n)) C := mvPolyGLEquiv n detX
  have hq : IsUnit (MvPolynomial.eval 0 q) := by
    rw [evalZero_mvPolyGLEquiv_det]
    exact isUnit_one
  have heq_q : (mvPolyGLEquiv n).toAlgHom detX = q := rfl
  have heq_detX : (mvPolyGLEquiv n).symm.toAlgHom q = detX := by
    change (mvPolyGLEquiv n).symm (mvPolyGLEquiv n detX) = detX
    exact (mvPolyGLEquiv n).symm_apply_apply detX
  have hloc_q :
      IsLocalization.Away ((mvPolyGLEquiv n).toAlgHom detX) (Localization.Away q) := by
    rw [heq_q]
    infer_instance
  have hloc_detX :
      IsLocalization.Away ((mvPolyGLEquiv n).symm.toAlgHom q) (Localization.Away detX) := by
    rw [heq_detX]
    infer_instance
  let fwd : Localization.Away detX →ₐ[C] Localization.Away q :=
    IsLocalization.Away.mapₐ (Localization.Away detX) (Localization.Away q)
      (mvPolyGLEquiv n).toAlgHom detX
  let bwd : Localization.Away q →ₐ[C] Localization.Away detX :=
    IsLocalization.Away.mapₐ (Localization.Away q) (Localization.Away detX)
      (mvPolyGLEquiv n).symm.toAlgHom q
  let φCoord : Localization.Away detX ≃ₐ[C] Localization.Away q :=
    AlgEquiv.ofAlgHom fwd bwd
      (by
        apply IsLocalization.algHom_ext (Submonoid.powers q)
        apply MvPolynomial.algHom_ext
        intro k
        change fwd (bwd (algebraMap _ _ (MvPolynomial.X k))) = algebraMap _ _ (MvPolynomial.X k)
        have h1 :
            bwd (algebraMap (MvPolynomial (Fin (n * n)) C) (Localization.Away q)
              (MvPolynomial.X k)) =
              algebraMap (MvPolynomial (Fin n × Fin n) C) (Localization.Away detX)
                ((mvPolyGLEquiv n).symm (MvPolynomial.X k)) := by
          simp only [bwd, IsLocalization.Away.mapₐ, IsLocalization.Away.map, AlgHom.coe_mk,
            IsLocalization.map_eq]
          rfl
        have h2 :
            fwd (algebraMap (MvPolynomial (Fin n × Fin n) C) (Localization.Away detX)
              ((mvPolyGLEquiv n).symm (MvPolynomial.X k))) =
              algebraMap (MvPolynomial (Fin (n * n)) C) (Localization.Away q)
                (mvPolyGLEquiv n ((mvPolyGLEquiv n).symm (MvPolynomial.X k))) := by
          simp only [fwd, IsLocalization.Away.mapₐ, IsLocalization.Away.map, AlgHom.coe_mk,
            IsLocalization.map_eq]
          rfl
        rw [h1, h2, AlgEquiv.apply_symm_apply])
      (by
        apply IsLocalization.algHom_ext (Submonoid.powers detX)
        apply MvPolynomial.algHom_ext
        rintro ⟨i, j⟩
        change bwd (fwd (algebraMap _ _ (MvPolynomial.X (i, j)))) =
          algebraMap _ _ (MvPolynomial.X (i, j))
        have h1 :
            fwd (algebraMap (MvPolynomial (Fin n × Fin n) C) (Localization.Away detX)
              (MvPolynomial.X (i, j))) =
              algebraMap (MvPolynomial (Fin (n * n)) C) (Localization.Away q)
                (mvPolyGLEquiv n (MvPolynomial.X (i, j))) := by
          simp only [fwd, IsLocalization.Away.mapₐ, IsLocalization.Away.map, AlgHom.coe_mk,
            IsLocalization.map_eq]
          rfl
        have h2 :
            bwd (algebraMap (MvPolynomial (Fin (n * n)) C) (Localization.Away q)
              (mvPolyGLEquiv n (MvPolynomial.X (i, j)))) =
              algebraMap (MvPolynomial (Fin n × Fin n) C) (Localization.Away detX)
                ((mvPolyGLEquiv n).symm (mvPolyGLEquiv n (MvPolynomial.X (i, j)))) := by
          simp only [bwd, IsLocalization.Away.mapₐ, IsLocalization.Away.map, AlgHom.coe_mk,
            IsLocalization.map_eq]
          rfl
        rw [h1, h2, AlgEquiv.symm_apply_apply])
  let eAtOne : H₀ ≃ₐ[C] Localization.Away (1 : H₀) :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom C H₀ (Localization.Away (1 : H₀)))
      (IsLocalization.atOne H₀ (Localization.Away (1 : H₀))).bijective
  let φ : Localization.Away (1 : H₀) ≃ₐ[C] Localization.Away q :=
    eAtOne.symm.trans
      (eObj.toAlgEquiv.trans
        ((TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C n).symm.trans φCoord))
  refine ⟨1, hf, q, hq, φ, ?_, ?_⟩
  · have hbij : Function.Bijective (algebraMap H₀ (Localization.Away (1 : H₀))) :=
      (IsLocalization.atOne H₀ (Localization.Away (1 : H₀))).bijective
    exact hbij.injective
  · apply IsLocalization.algHom_ext (Submonoid.powers (1 : H₀))
    have hcomp_eq :
        ((evalZeroLoc q hq).comp φ.toAlgHom).comp
            ((IsScalarTower.toAlgHom C H₀ (Localization.Away (1 : H₀))).comp
              eObj.symm.toBialgHom.toAlgHom) =
          (counitLoc (1 : H₀) hf).comp
            ((IsScalarTower.toAlgHom C H₀ (Localization.Away (1 : H₀))).comp
              eObj.symm.toBialgHom.toAlgHom) := by
      apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext C n
      intro i j
      let x₀ := TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C n
        (TauCeti.GeneralLinear.coordinateRingMap C n (MvPolynomial.X (i, j)))
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', counitLoc_algebraMap]
      have hcounit :
          Coalgebra.counit (R := C) (eObj.symm.toBialgHom x₀) = if i = j then 1 else 0 := by
        have hc := CoalgHomClass.counit_comp_apply eObj.symm.toBialgHom x₀
        exact hc.trans (by simp [x₀, TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_X])
      have hlhs :
          (evalZeroLoc q hq)
            (φ (algebraMap H₀ (Localization.Away (1 : H₀)) (eObj.symm.toBialgHom x₀))) =
            if i = j then 1 else 0 := by
        have h1 :
            eAtOne.symm (algebraMap H₀ (Localization.Away (1 : H₀)) (eObj.symm.toBialgHom x₀)) =
              eObj.symm.toBialgHom x₀ :=
          eAtOne.symm_apply_apply _
        simp only [φ, AlgEquiv.trans_apply]
        rw [h1]
        have h2 : eObj.toAlgEquiv (eObj.symm.toBialgHom x₀) = x₀ := eObj.apply_symm_apply x₀
        rw [h2]
        dsimp only [x₀]
        rw [AlgEquiv.symm_apply_apply, TauCeti.GeneralLinear.coordinateRingMap_apply]
        have hfwd :
            fwd (algebraMap (MvPolynomial (Fin n × Fin n) C) (Localization.Away detX)
              (MvPolynomial.X (i, j))) =
              algebraMap (MvPolynomial (Fin (n * n)) C) (Localization.Away q)
                (mvPolyGLEquiv n (MvPolynomial.X (i, j))) := by
          simp only [fwd, IsLocalization.Away.mapₐ, IsLocalization.Away.map, AlgHom.coe_mk,
            IsLocalization.map_eq]
          rfl
        change evalZeroLoc q hq
            (fwd (algebraMap (MvPolynomial (Fin n × Fin n) C) (Localization.Away detX)
              (MvPolynomial.X (i, j)))) = if i = j then 1 else 0
        rw [hfwd, evalZeroLoc_algebraMap, mvPolyGLEquiv_X]
        by_cases h : i = j <;> simp [h]
      exact hlhs.trans hcounit.symm
    ext y
    have h := AlgHom.congr_fun hcomp_eq (eObj y)
    change (evalZeroLoc q hq) (φ (algebraMap H₀ (Localization.Away 1) y)) =
      counitLoc (1 : H₀) hf (algebraMap H₀ (Localization.Away 1) y)
    rw [counitLoc_algebraMap]
    simpa [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] using h

/-- **Base case for `GL₁`**: the multiplicative group `GL₁` over any field `C` admits an explicit
dense rational chart at the identity given by `X_{0,0} ↦ 1 + T₀` on `C[T₀]_{1 + T₀}` (proved
using only standard Lean axioms). -/
theorem hasDenseRationalChartAtIdentity_glOne {C : Type u} [Field C] :
    HasDenseRationalChartAtIdentity C
      (TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra C 1) :=
  hasDenseRationalChartAtIdentity_gl 1

/-- Any finite-type commutative Hopf algebra over a field admitting a dense rational chart at the
identity is an integral domain, since `H` embeds into `H_f ≃ₐ[C] C[T]_q` with `q(0) ≠ 0`
(proved using only standard Lean axioms). -/
theorem isDomain_of_hasDenseRationalChartAtIdentity
    {C : Type u} [Field C] (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (hchart : HasDenseRationalChartAtIdentity C H) :
    IsDomain H.obj.X := by
  rw [hasDenseRationalChartAtIdentity_iff] at hchart
  obtain ⟨f, _, q, hq, φ, hinj, _⟩ := hchart
  have hq0 : q ≠ 0 := by
    intro hzero
    subst hzero
    simp at hq
  have : IsDomain (Localization.Away q) :=
    IsLocalization.Away.isDomain (Localization.Away q) hq0
  let emb : H.obj.X →+* Localization.Away q :=
    φ.toAlgHom.toRingHom.comp (algebraMap H.obj.X (Localization.Away f))
  exact Function.Injective.isDomain emb (φ.injective.comp hinj)

/-- **Sharpness counterexample (`μ₂`)**: connectedness cannot be dropped in characteristic zero.
The group `μ₂` over a field `C` of characteristic zero is smooth and finite-type, yet fails
`HasDenseRationalChartAtIdentity` (proved using only standard Lean axioms). -/
theorem not_hasDenseRationalChartAtIdentity_muTwo
    {C : Type u} [Field C] [CharZero C] :
    ¬ HasDenseRationalChartAtIdentity C
        (TauCeti.FiniteTypeCommHopfAlgCat.of C
          (MonoidAlgebra C (Multiplicative (ZMod 2)))) := by
  intro h
  have hdom : IsDomain (MonoidAlgebra C (Multiplicative (ZMod 2))) :=
    isDomain_of_hasDenseRationalChartAtIdentity _ h
  let H := MonoidAlgebra C (Multiplicative (ZMod 2))
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let T : H := MonoidAlgebra.single g 1
  have hT2 : T ^ 2 = 1 := TauCeti.RootsOfUnityGroup.single_generator_pow_eq_one 2
  have hprod : (1 + T) * (1 - T) = 0 := by
    calc
      (1 + T) * (1 - T) = 1 - T ^ 2 := by ring
      _ = 0 := by rw [hT2, sub_self]
  have hg1 : g ≠ 1 := by
    intro h1
    have hadd := congrArg Multiplicative.toAdd h1
    simp [g] at hadd
  have hg2 : g * g = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_one, g]
    decide
  let triv : H →ₐ[C] C := MonoidAlgebra.lift C C (Multiplicative (ZMod 2)) 1
  have h1pT : (1 + T) ≠ 0 := by
    intro h0
    have hc := congrArg triv h0
    have hT1 : triv T = 1 := by
      dsimp only [triv, T]
      rw [MonoidAlgebra.lift_single, one_smul, MonoidHom.one_apply]
    rw [map_add, map_one, hT1, one_add_one_eq_two, map_zero] at hc
    exact two_ne_zero hc
  let sgn : Multiplicative (ZMod 2) →* C :=
    { toFun := fun x => if x = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => by
        have ha : a = 1 ∨ a = g := by
          rcases a with a
          fin_cases a
          · left; rfl
          · right; rfl
        have hb : b = 1 ∨ b = g := by
          rcases b with b
          fin_cases b
          · left; rfl
          · right; rfl
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hg1, hg2] }
  let ev : H →ₐ[C] C := MonoidAlgebra.lift C C (Multiplicative (ZMod 2)) sgn
  have h1mT : (1 - T) ≠ 0 := by
    intro h0
    have hc := congrArg ev h0
    have hTev : ev T = -1 := by
      dsimp only [ev, T]
      rw [MonoidAlgebra.lift_single, one_smul]
      change (if g = 1 then (1 : C) else -1) = -1
      exact ite_eq_right_iff.mpr fun h => absurd h hg1
    rw [map_sub, map_one, hTev, sub_neg_eq_add, one_add_one_eq_two, map_zero] at hc
    exact two_ne_zero hc
  rcases mul_eq_zero.mp hprod with hzero | hzero
  · exact h1pT hzero
  · exact h1mT hzero

end Witnesses

end AlgebraicGroup
