module

public import Mathlib.Algebra.Lie.SemiDirect
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Multi-Variable Heisenberg and Oscillator Semidirect-Sum Lie Algebras

This module constructs the multi-variable Heisenberg Lie algebra
`PaperLib.LieAlgebra.HeisenbergLie R I` and the oscillator semidirect-sum Lie algebra
`PaperLib.LieAlgebra.OscillatorLie R I` over an arbitrary commutative ring `R` and finite index
type `I`, establishes their free module bases, ranks, nilpotency/solvability/non-reductivity
properties, singleton matrix realization, and universal Lie homomorphism lifting properties.

## Main declarations

* `PaperLib.LieAlgebra.HeisenbergLie`: the multi-variable Heisenberg Lie algebra `R^I × R^I × R`
  with alternating central bracket `⁅x, y⁆ = ⟨0, 0, ∑ i, (x.e i * y.f i - y.e i * x.f i)⟩` and
  coordinate equivalence `toCoordProdLinearEquiv` (with compat alias `toProdLinearEquiv`).
* `PaperLib.LieAlgebra.HeisenbergLie.eGen`, `PaperLib.LieAlgebra.HeisenbergLie.fGen`,
  `PaperLib.LieAlgebra.HeisenbergLie.cGen`: standard Heisenberg generators and their bracket
  relations.
* `PaperLib.LieAlgebra.HeisenbergLie.basis`, `PaperLib.LieAlgebra.HeisenbergLie.finrank_eq`:
  free `R`-basis indexed by `I ⊕ I ⊕ Unit` and rank `2 * Fintype.card I + 1`.
* `PaperLib.LieAlgebra.HeisenbergLie.lie_lie_right`,
  `PaperLib.LieAlgebra.HeisenbergLie.instIsNilpotent`,
  `PaperLib.LieAlgebra.HeisenbergLie.not_isLieAbelian`: two-step nilpotency and non-abelianness.
* `PaperLib.LieAlgebra.HeisenbergLie.finOneLieEquiv`: canonical Lie algebra isomorphism
  `HeisenbergLie R (Fin 1) ≃ₗ⁅R⁆ TauCeti.heisenberg R` with strictly upper-triangular `3 × 3`
  matrices.
* `PaperLib.LieAlgebra.HeisenbergLie.liftLieHom`: universal Lie algebra homomorphism out of
  `HeisenbergLie R I`.
* `PaperLib.LieAlgebra.AbelianTorusLie`: the abelian torus/Cartan Lie algebra `R^I` with global
  zero Lie bracket instances.
* `PaperLib.LieAlgebra.oscillatorDerivHom`, `PaperLib.LieAlgebra.OscillatorLie`: coordinate
  grading derivation homomorphism
  `AbelianTorusLie R I →ₗ⁅R⁆ LieDerivation R (HeisenbergLie R I) (HeisenbergLie R I)` and the
  oscillator semidirect-sum Lie algebra
  `HeisenbergLie R I ⋊⁅oscillatorDerivHom R I⁆ AbelianTorusLie R I`.
* `PaperLib.LieAlgebra.OscillatorLie.eGen`, `PaperLib.LieAlgebra.OscillatorLie.fGen`,
  `PaperLib.LieAlgebra.OscillatorLie.hGen`, `PaperLib.LieAlgebra.OscillatorLie.cGen`,
  `PaperLib.LieAlgebra.OscillatorLie.basis`, `PaperLib.LieAlgebra.OscillatorLie.finrank_eq`:
  standard oscillator generators, commutation table, free `R`-basis indexed by
  `(I ⊕ I ⊕ Unit) ⊕ I`, and rank `3 * Fintype.card I + 1`.
* `PaperLib.LieAlgebra.OscillatorLie.derivedSeries_three_eq_bot`,
  `PaperLib.LieAlgebra.OscillatorLie.instIsSolvable`,
  `PaperLib.LieAlgebra.OscillatorLie.not_isNilpotent`,
  `PaperLib.LieAlgebra.OscillatorLie.not_hasCentralRadical`: three-step solvability,
  non-nilpotency, and non-reductivity of the oscillator Lie algebra.
* `PaperLib.LieAlgebra.OscillatorLie.liftLieHom`: universal Lie algebra homomorphism out of
  `OscillatorLie R I` into any `R`-Lie algebra `L` (in particular `Module.End R V`).

## References

* A. A. Gerasimov, D. R. Lebedev, S. V. Oblezin, *On a matrix element representation of special
  functions associated with toric varieties*, arXiv:2112.15013 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib

namespace LieAlgebra

open _root_.LieAlgebra

/-! ### 1. Multi-variable Heisenberg Lie algebra -/

/-- The multi-variable Heisenberg Lie algebra `𝔥_I(R) = R^I × R^I × R` over a ring `R` and index
type `I`, consisting of triples `(e, f, c)` with coordinate families `e, f : I → R` and central
scalar `c : R`. -/
@[ext]
structure HeisenbergLie (R I : Type*) where
  /-- Raising coordinate family `I → R`. -/
  e : I → R
  /-- Lowering coordinate family `I → R`. -/
  f : I → R
  /-- Central scalar coordinate in `R`. -/
  c : R

namespace HeisenbergLie

section ModuleStructure

variable {R I : Type*}

/-- Zero element `⟨0, 0, 0⟩` of `HeisenbergLie R I`. -/
instance instZero [Zero R] : Zero (HeisenbergLie R I) :=
  ⟨⟨0, 0, 0⟩⟩

/-- Default inhabitant `0` of `HeisenbergLie R I`. -/
instance instInhabited [Zero R] : Inhabited (HeisenbergLie R I) :=
  ⟨0⟩

/-- Componentwise addition on `HeisenbergLie R I`. -/
instance instAdd [Add R] : Add (HeisenbergLie R I) :=
  ⟨fun x y ↦ ⟨x.e + y.e, x.f + y.f, x.c + y.c⟩⟩

/-- Componentwise negation on `HeisenbergLie R I`. -/
instance instNeg [Neg R] : Neg (HeisenbergLie R I) :=
  ⟨fun x ↦ ⟨-x.e, -x.f, -x.c⟩⟩

/-- Componentwise subtraction on `HeisenbergLie R I`. -/
instance instSub [Sub R] : Sub (HeisenbergLie R I) :=
  ⟨fun x y ↦ ⟨x.e - y.e, x.f - y.f, x.c - y.c⟩⟩

/-- Componentwise scalar multiplication on `HeisenbergLie R I`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (HeisenbergLie R I) :=
  ⟨fun r x ↦ ⟨r • x.e, r • x.f, r • x.c⟩⟩

@[simp, grind =] theorem zero_e [Zero R] : (0 : HeisenbergLie R I).e = 0 := rfl

@[simp, grind =] theorem zero_f [Zero R] : (0 : HeisenbergLie R I).f = 0 := rfl

@[simp, grind =] theorem zero_c [Zero R] : (0 : HeisenbergLie R I).c = 0 := rfl

@[simp, grind =] theorem mk_zero [Zero R] : (⟨0, 0, 0⟩ : HeisenbergLie R I) = 0 := rfl

@[simp, grind =] theorem add_e [Add R] (x y : HeisenbergLie R I) : (x + y).e = x.e + y.e := rfl

@[simp, grind =] theorem add_f [Add R] (x y : HeisenbergLie R I) : (x + y).f = x.f + y.f := rfl

@[simp, grind =] theorem add_c [Add R] (x y : HeisenbergLie R I) : (x + y).c = x.c + y.c := rfl

@[simp, grind =] theorem neg_e [Neg R] (x : HeisenbergLie R I) : (-x).e = -x.e := rfl

@[simp, grind =] theorem neg_f [Neg R] (x : HeisenbergLie R I) : (-x).f = -x.f := rfl

@[simp, grind =] theorem neg_c [Neg R] (x : HeisenbergLie R I) : (-x).c = -x.c := rfl

@[simp, grind =] theorem sub_e [Sub R] (x y : HeisenbergLie R I) : (x - y).e = x.e - y.e := rfl

@[simp, grind =] theorem sub_f [Sub R] (x y : HeisenbergLie R I) : (x - y).f = x.f - y.f := rfl

@[simp, grind =] theorem sub_c [Sub R] (x y : HeisenbergLie R I) : (x - y).c = x.c - y.c := rfl

@[simp, grind =]
theorem smul_e {S : Type*} [SMul S R] (r : S) (x : HeisenbergLie R I) : (r • x).e = r • x.e := rfl

@[simp, grind =]
theorem smul_f {S : Type*} [SMul S R] (r : S) (x : HeisenbergLie R I) : (r • x).f = r • x.f := rfl

@[simp, grind =]
theorem smul_c {S : Type*} [SMul S R] (r : S) (x : HeisenbergLie R I) : (r • x).c = r • x.c := rfl

/-- Componentwise additive commutative group structure on `HeisenbergLie R I`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (HeisenbergLie R I) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n x := n • x
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul z x := z • x
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

@[simp, grind =]
theorem sum_e {ι : Type*} [AddCommGroup R] (s : Finset ι) (g : ι → HeisenbergLie R I) :
    (∑ a ∈ s, g a).e = ∑ a ∈ s, (g a).e := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem sum_f {ι : Type*} [AddCommGroup R] (s : Finset ι) (g : ι → HeisenbergLie R I) :
    (∑ a ∈ s, g a).f = ∑ a ∈ s, (g a).f := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem sum_c {ι : Type*} [AddCommGroup R] (s : Finset ι) (g : ι → HeisenbergLie R I) :
    (∑ a ∈ s, g a).c = ∑ a ∈ s, (g a).c := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Componentwise `R`-module structure on `HeisenbergLie R I`. -/
instance instModule [CommRing R] : Module R (HeisenbergLie R I) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact MulZeroClass.mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

variable (R I) in
/-- Canonical `R`-linear equivalence `HeisenbergLie R I ≃ₗ[R] (I → R) × (I → R) × R` reading off
the three coordinate components `(e, f, c)`. -/
@[expose]
def toCoordProdLinearEquiv [CommRing R] : HeisenbergLie R I ≃ₗ[R] (I → R) × (I → R) × R where
  toFun x := (x.e, x.f, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toCoordProdLinearEquiv_def [CommRing R] (x : HeisenbergLie R I) :
    toCoordProdLinearEquiv R I x = (x.e, x.f, x.c) := rfl

@[simp, grind =] theorem toCoordProdLinearEquiv_apply [CommRing R] (x : HeisenbergLie R I) :
    toCoordProdLinearEquiv R I x = (x.e, x.f, x.c) := rfl

@[simp, grind =] theorem toCoordProdLinearEquiv_symm_apply [CommRing R]
    (p : (I → R) × (I → R) × R) : (toCoordProdLinearEquiv R I).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
variable (R I) in
/-- Transparent compatibility alias for
`PaperLib.LieAlgebra.HeisenbergLie.toCoordProdLinearEquiv`, distinct from
`LieAlgebra.SpecialLinearSemidirect.toProdLinearEquiv`. -/
abbrev toProdLinearEquiv [CommRing R] : HeisenbergLie R I ≃ₗ[R] (I → R) × (I → R) × R :=
  toCoordProdLinearEquiv R I

theorem toProdLinearEquiv_def [CommRing R] (x : HeisenbergLie R I) :
    toProdLinearEquiv R I x = (x.e, x.f, x.c) := rfl

theorem toProdLinearEquiv_apply [CommRing R] (x : HeisenbergLie R I) :
    toProdLinearEquiv R I x = (x.e, x.f, x.c) := rfl

theorem toProdLinearEquiv_symm_apply [CommRing R] (p : (I → R) × (I → R) × R) :
    (toProdLinearEquiv R I).symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

end ModuleStructure

section LieStructure

variable {R I : Type*} [CommRing R] [Fintype I]

/-- The alternating central Lie bracket on `HeisenbergLie R I`, given by
`⁅x, y⁆ = ⟨0, 0, ∑ i, (x.e i * y.f i - y.e i * x.f i)⟩`. -/
instance instBracket : Bracket (HeisenbergLie R I) (HeisenbergLie R I) where
  bracket x y := ⟨0, 0, ∑ i, (x.e i * y.f i - y.e i * x.f i)⟩

theorem lie_def (x y : HeisenbergLie R I) :
    ⁅x, y⁆ = ⟨0, 0, ∑ i, (x.e i * y.f i - y.e i * x.f i)⟩ := rfl

@[simp, grind =]
theorem lie_e (x y : HeisenbergLie R I) : (⁅x, y⁆).e = 0 := rfl

@[simp, grind =]
theorem lie_f (x y : HeisenbergLie R I) : (⁅x, y⁆).f = 0 := rfl

@[simp, grind =]
theorem lie_c (x y : HeisenbergLie R I) :
    (⁅x, y⁆).c = ∑ i, (x.e i * y.f i - y.e i * x.f i) := rfl

/-- `LieRing` instance on `HeisenbergLie R I`. -/
instance instLieRing : LieRing (HeisenbergLie R I) where
  add_lie x y z := by
    ext
    · exact (zero_add 0).symm
    · exact (zero_add 0).symm
    · simp only [lie_c, add_e, add_f, Pi.add_apply, add_c, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  lie_add x y z := by
    ext
    · exact (zero_add 0).symm
    · exact (zero_add 0).symm
    · simp only [lie_c, add_e, add_f, Pi.add_apply, add_c, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  lie_self x := by
    ext <;> simp
  leibniz_lie x y z := by
    ext <;> simp

/-- `LieAlgebra R` instance on `HeisenbergLie R I`. -/
instance instLieAlgebra : LieAlgebra R (HeisenbergLie R I) where
  lie_smul r x y := by
    ext
    · exact (MulZeroClass.mul_zero r).symm
    · exact (MulZeroClass.mul_zero r).symm
    · simp only [lie_c, smul_e, smul_f, Pi.smul_apply, smul_eq_mul, smul_c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

end LieStructure

section Generators

/-- The `i`-th raising generator `ℰ_i = ⟨Pi.single i 1, 0, 0⟩` of `HeisenbergLie R I`. -/
@[expose]
def eGen (R : Type*) [CommRing R] {I : Type*} [DecidableEq I] (i : I) : HeisenbergLie R I :=
  ⟨Pi.single i 1, 0, 0⟩

/-- The `i`-th lowering generator `ℱ_i = ⟨0, Pi.single i 1, 0⟩` of `HeisenbergLie R I`. -/
@[expose]
def fGen (R : Type*) [CommRing R] {I : Type*} [DecidableEq I] (i : I) : HeisenbergLie R I :=
  ⟨0, Pi.single i 1, 0⟩

/-- The central generator `𝒞 = ⟨0, 0, 1⟩` of `HeisenbergLie R I`. -/
@[expose]
def cGen (R I : Type*) [CommRing R] : HeisenbergLie R I :=
  ⟨0, 0, 1⟩

section Coords

variable {R I : Type*} [CommRing R]

theorem cGen_def : cGen R I = ⟨0, 0, 1⟩ := rfl

@[simp, grind =] theorem cGen_e : (cGen R I).e = 0 := rfl

@[simp, grind =] theorem cGen_f : (cGen R I).f = 0 := rfl

@[simp, grind =] theorem cGen_c : (cGen R I).c = 1 := rfl

@[simp, grind =]
theorem smul_cGen_eq_zero_iff {r : R} : r • cGen R I = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  simpa using congrArg HeisenbergLie.c h

/-- Over a nontrivial ring, the central generator `cGen R I` is nonzero. -/
theorem cGen_ne_zero [Nontrivial R] : cGen R I ≠ 0 := by
  intro h
  exact one_ne_zero (α := R) (by simpa using congrArg HeisenbergLie.c h)

variable [DecidableEq I]

theorem eGen_def (i : I) : eGen R i = ⟨Pi.single i 1, 0, 0⟩ := rfl

theorem fGen_def (i : I) : fGen R i = ⟨0, Pi.single i 1, 0⟩ := rfl

@[simp, grind =] theorem eGen_e (i : I) : (eGen R i).e = Pi.single i 1 := rfl

@[simp, grind =] theorem eGen_f (i : I) : (eGen R i).f = 0 := rfl

@[simp, grind =] theorem eGen_c (i : I) : (eGen R i).c = 0 := rfl

@[simp, grind =] theorem fGen_e (i : I) : (fGen R i).e = 0 := rfl

@[simp, grind =] theorem fGen_f (i : I) : (fGen R i).f = Pi.single i 1 := rfl

@[simp, grind =] theorem fGen_c (i : I) : (fGen R i).c = 0 := rfl

/-- Over a nontrivial ring, every raising generator `eGen R i` is nonzero. -/
theorem eGen_ne_zero [Nontrivial R] (i : I) : eGen R i ≠ 0 := by
  intro h
  have hi := congrFun (congrArg HeisenbergLie.e h) i
  simp at hi

/-- Over a nontrivial ring, every lowering generator `fGen R i` is nonzero. -/
theorem fGen_ne_zero [Nontrivial R] (i : I) : fGen R i ≠ 0 := by
  intro h
  have hi := congrFun (congrArg HeisenbergLie.f h) i
  simp at hi

end Coords

section Brackets

variable {R I : Type*} [CommRing R] [Fintype I]

/-- Every bracket in `HeisenbergLie R I` is an explicit scalar multiple of `cGen R I`. -/
theorem lie_eq_smul_cGen (x y : HeisenbergLie R I) :
    ⁅x, y⁆ = (∑ i, (x.e i * y.f i - y.e i * x.f i)) • cGen R I := by
  ext <;> simp

@[simp, grind =]
theorem lie_cGen_left (x : HeisenbergLie R I) : ⁅cGen R I, x⁆ = 0 := by
  ext <;> simp

@[simp, grind =]
theorem lie_cGen_right (x : HeisenbergLie R I) : ⁅x, cGen R I⁆ = 0 := by
  ext <;> simp

/-- Every element of `HeisenbergLie R I` expands uniquely in the standard generators. -/
theorem eq_sum_eGen_add_sum_fGen_add_smul_cGen [DecidableEq I] (x : HeisenbergLie R I) :
    x = ∑ i, x.e i • eGen R i + ∑ i, x.f i • fGen R i + x.c • cGen R I := by
  ext j
  · simp [Finset.sum_apply, Pi.single_apply]
  · simp [Finset.sum_apply, Pi.single_apply]
  · simp

@[simp, grind =]
theorem lie_eGen_fGen [DecidableEq I] (i j : I) :
    ⁅eGen R i, fGen R j⁆ = if i = j then cGen R I else 0 := by
  ext k
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · simp only [lie_c, eGen_e, fGen_f, fGen_e, Pi.zero_apply, eGen_f, MulZeroClass.mul_zero,
      sub_zero, Pi.single_apply]
    split_ifs <;> simp_all [eq_comm]

@[simp, grind =]
theorem lie_fGen_eGen [DecidableEq I] (i j : I) :
    ⁅fGen R i, eGen R j⁆ = if i = j then -cGen R I else 0 := by
  rw [← lie_skew, lie_eGen_fGen]
  split_ifs <;> simp_all

@[simp, grind =]
theorem lie_eGen_eGen [DecidableEq I] (i j : I) : ⁅eGen R i, eGen R j⁆ = 0 := by
  ext <;> simp

@[simp, grind =]
theorem lie_fGen_fGen [DecidableEq I] (i j : I) : ⁅fGen R i, fGen R j⁆ = 0 := by
  ext <;> simp

end Brackets

end Generators

section BasisAndRank

/-- Free `R`-basis of `HeisenbergLie R I` indexed by `I ⊕ I ⊕ Unit`, mapping `Sum.inl i` to
`eGen R i`, `Sum.inr (Sum.inl i)` to `fGen R i`, and `Sum.inr (Sum.inr ())` to `cGen R I`. -/
@[expose]
noncomputable def basis (R I : Type*) [CommRing R] [Fintype I] :
    Module.Basis (I ⊕ I ⊕ Unit) R (HeisenbergLie R I) :=
  Module.Basis.ofRepr
    { toFun := fun x ↦
        Finsupp.equivFunOnFinite.symm (Sum.elim x.e (Sum.elim x.f (fun _ ↦ x.c)))
      invFun := fun l ↦
        ⟨fun i ↦ l (Sum.inl i), fun i ↦ l (Sum.inr (Sum.inl i)),
          l (Sum.inr (Sum.inr ()))⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun l ↦ by
        ext s
        rcases s with i | (i | ⟨⟩) <;> rfl
      map_add' := fun x y ↦ by
        ext s
        rcases s with i | (i | ⟨⟩) <;> rfl
      map_smul' := fun r x ↦ by
        ext s
        rcases s with i | (i | ⟨⟩) <;> rfl }

section BasisSimp

variable {R I : Type*} [CommRing R] [Fintype I]

@[simp, grind =]
theorem basis_repr_inl (x : HeisenbergLie R I) (i : I) :
    (basis R I).repr x (Sum.inl i) = x.e i := rfl

@[simp, grind =]
theorem basis_repr_inr_inl (x : HeisenbergLie R I) (i : I) :
    (basis R I).repr x (Sum.inr (Sum.inl i)) = x.f i := rfl

@[simp, grind =]
theorem basis_repr_inr_inr (x : HeisenbergLie R I) (u : Unit) :
    (basis R I).repr x (Sum.inr (Sum.inr u)) = x.c := rfl

@[simp, grind =]
theorem basis_inr_inr (u : Unit) : basis R I (Sum.inr (Sum.inr u)) = cGen R I := by
  apply (basis R I).repr.injective
  ext s
  rcases s with j | (j | ⟨⟩) <;> simp [Module.Basis.repr_self]

variable [DecidableEq I]

@[simp, grind =]
theorem basis_inl (i : I) : basis R I (Sum.inl i) = eGen R i := by
  apply (basis R I).repr.injective
  ext s
  rcases s with j | (j | ⟨⟩) <;>
    simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]

@[simp, grind =]
theorem basis_inr_inl (i : I) : basis R I (Sum.inr (Sum.inl i)) = fGen R i := by
  apply (basis R I).repr.injective
  ext s
  rcases s with j | (j | ⟨⟩) <;>
    simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]

end BasisSimp

/-- `HeisenbergLie R I` is a free `R`-module when `I` is finite. -/
instance instModuleFree (R I : Type*) [CommRing R] [Finite I] :
    Module.Free R (HeisenbergLie R I) := by
  let _ := Fintype.ofFinite I
  exact Module.Free.of_basis (basis R I)

/-- `HeisenbergLie R I` is a finitely generated `R`-module when `I` is finite. -/
instance instModuleFinite (R I : Type*) [CommRing R] [Finite I] :
    Module.Finite R (HeisenbergLie R I) := by
  let _ := Fintype.ofFinite I
  exact Module.Finite.of_basis (basis R I)

/-- Over a commutative ring satisfying the strong rank condition, `HeisenbergLie R I` has rank
`2 * Fintype.card I + 1`. -/
@[simp, grind =]
theorem finrank_eq (R I : Type*) [CommRing R] [StrongRankCondition R] [Fintype I] :
    Module.finrank R (HeisenbergLie R I) = 2 * Fintype.card I + 1 := by
  rw [Module.finrank_eq_card_basis (basis R I)]
  simp [two_mul, add_assoc]

end BasisAndRank

section Nilpotency

variable {R I : Type*} [CommRing R] [Fintype I]

/-- Every right-nested triple bracket vanishes in `HeisenbergLie R I`. -/
@[simp, grind =]
theorem lie_lie_right (x y z : HeisenbergLie R I) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  rw [lie_eq_smul_cGen y z, lie_smul, lie_cGen_right, smul_zero]

/-- Every left-nested triple bracket vanishes in `HeisenbergLie R I`. -/
theorem lie_lie_left (x y z : HeisenbergLie R I) : ⁅⁅x, y⁆, z⁆ = 0 := by
  rw [lie_eq_smul_cGen x y, smul_lie, lie_cGen_left, smul_zero]

variable (R I)

/-- The second term of the lower central series of `HeisenbergLie R I` vanishes. -/
theorem lowerCentralSeries_two :
    LieModule.lowerCentralSeries R (HeisenbergLie R I) (HeisenbergLie R I) 2 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero, LieSubmodule.lie_eq_bot_iff]
  intro x _ y hy
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, -, b, -, rfl⟩ := hz
    exact lie_lie_right x a b
  | zero => exact lie_zero x
  | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
  | smul r u _ hu => rw [lie_smul, hu, smul_zero]

/-- `HeisenbergLie R I` is nilpotent (of class at most `2`). -/
instance instIsNilpotent :
    LieModule.IsNilpotent (HeisenbergLie R I) (HeisenbergLie R I) :=
  (LieModule.isNilpotent_iff R _ _).mpr ⟨2, lowerCentralSeries_two R I⟩

/-- The center of `HeisenbergLie R I` is the `R`-submodule spanned by `cGen R I`. -/
theorem center_toSubmodule_eq_span_cGen :
    (LieAlgebra.center R (HeisenbergLie R I)).toSubmodule = R ∙ cGen R I := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hx
    have he : x.e = 0 := by
      ext i
      have hi := congrArg HeisenbergLie.c (hx (fGen R i))
      simpa [Pi.single_apply] using hi
    have hf : x.f = 0 := by
      ext i
      have hi := congrArg HeisenbergLie.c (hx (eGen R i))
      simpa [Pi.single_apply] using hi
    rw [Submodule.mem_span_singleton]
    refine ⟨x.c, ?_⟩
    ext <;> simp [he, hf]
  · rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      LieModule.mem_maxTrivSubmodule]
    exact lie_cGen_right

/-- Over a nontrivial ring and nonempty index type, `HeisenbergLie R I` is not abelian. -/
theorem not_isLieAbelian [Nontrivial R] [Nonempty I] :
    ¬ IsLieAbelian (HeisenbergLie R I) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  intro h
  have h0 : ⁅eGen R i₀, fGen R i₀⁆ = 0 := h.trivial _ _
  simp only [lie_eGen_fGen, ↓reduceIte] at h0
  exact cGen_ne_zero h0

end Nilpotency

section FinOneEquiv

/-- Canonical `R`-Lie algebra isomorphism between the one-variable Heisenberg Lie algebra
`HeisenbergLie R (Fin 1)` and `TauCeti.heisenberg R` (strictly upper-triangular `3 × 3` matrices),
sending `eGen 0 ↦ E₀₁`, `fGen 0 ↦ E₁₂`, and `cGen ↦ E₀₂`. -/
@[expose]
def finOneLieEquiv (R : Type*) [CommRing R] :
    HeisenbergLie R (Fin 1) ≃ₗ⁅R⁆ TauCeti.heisenberg R where
  toFun x :=
    x.e 0 • TauCeti.heisenbergX R + x.f 0 • TauCeti.heisenbergY R +
      x.c • TauCeti.heisenbergZ R
  invFun A :=
    ⟨fun _ ↦ (A : Matrix (Fin 3) (Fin 3) R) 0 1,
      fun _ ↦ (A : Matrix (Fin 3) (Fin 3) R) 1 2,
      (A : Matrix (Fin 3) (Fin 3) R) 0 2⟩
  map_add' x y := by
    simp only [add_e, add_f, Pi.add_apply, add_c, add_smul]
    abel
  map_smul' r x := by
    simp only [smul_e, smul_f, Pi.smul_apply, smul_eq_mul, smul_c, RingHom.id_apply, smul_add,
      mul_smul]
  map_lie' {x y} := by
    rw [TauCeti.lie_eq_smul_heisenbergZ]
    simp
  left_inv x := by
    ext i
    · rw [Subsingleton.elim i 0]
      simp
    · rw [Subsingleton.elim i 0]
      simp
    · simp
  right_inv A :=
    (TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A).symm

section FinOneLemmas

variable {R : Type*} [CommRing R]

theorem finOneLieEquiv_apply (x : HeisenbergLie R (Fin 1)) :
    finOneLieEquiv R x =
      x.e 0 • TauCeti.heisenbergX R + x.f 0 • TauCeti.heisenbergY R +
        x.c • TauCeti.heisenbergZ R := rfl

theorem finOneLieEquiv_symm_apply (A : TauCeti.heisenberg R) :
    (finOneLieEquiv R).symm A =
      ⟨fun _ ↦ (A : Matrix (Fin 3) (Fin 3) R) 0 1,
        fun _ ↦ (A : Matrix (Fin 3) (Fin 3) R) 1 2,
        (A : Matrix (Fin 3) (Fin 3) R) 0 2⟩ := rfl

@[simp, grind =]
theorem finOneLieEquiv_eGen (i : Fin 1) :
    finOneLieEquiv R (eGen R i) = TauCeti.heisenbergX R := by
  rw [Subsingleton.elim i 0, finOneLieEquiv_apply]
  simp

@[simp, grind =]
theorem finOneLieEquiv_fGen (i : Fin 1) :
    finOneLieEquiv R (fGen R i) = TauCeti.heisenbergY R := by
  rw [Subsingleton.elim i 0, finOneLieEquiv_apply]
  simp

@[simp, grind =]
theorem finOneLieEquiv_cGen :
    finOneLieEquiv R (cGen R (Fin 1)) = TauCeti.heisenbergZ R := by
  rw [finOneLieEquiv_apply]
  simp

@[simp, grind =]
theorem finOneLieEquiv_symm_heisenbergX :
    (finOneLieEquiv R).symm (TauCeti.heisenbergX R) = eGen R 0 := by
  apply (finOneLieEquiv R).injective
  simp

@[simp, grind =]
theorem finOneLieEquiv_symm_heisenbergY :
    (finOneLieEquiv R).symm (TauCeti.heisenbergY R) = fGen R 0 := by
  apply (finOneLieEquiv R).injective
  simp

@[simp, grind =]
theorem finOneLieEquiv_symm_heisenbergZ :
    (finOneLieEquiv R).symm (TauCeti.heisenbergZ R) = cGen R (Fin 1) := by
  apply (finOneLieEquiv R).injective
  simp

end FinOneLemmas

end FinOneEquiv

section UniversalProperty

variable {R I L : Type*} [CommRing R] [Fintype I] [DecidableEq I] [LieRing L] [LieAlgebra R L]

/-- Universal Lie algebra homomorphism `HeisenbergLie R I →ₗ⁅R⁆ L` sending `eGen R i ↦ E i`,
`fGen R i ↦ F i`, and `cGen R I ↦ C` for any family `(E, F, C)` in `L` satisfying the Heisenberg
commutation relations. -/
@[expose]
def liftLieHom (E F : I → L) (C : L)
    (hEE : ∀ i j, ⁅E i, E j⁆ = 0)
    (hFF : ∀ i j, ⁅F i, F j⁆ = 0)
    (hEF : ∀ i j, ⁅E i, F j⁆ = if i = j then C else 0)
    (hEC : ∀ i, ⁅E i, C⁆ = 0)
    (hFC : ∀ i, ⁅F i, C⁆ = 0) :
    HeisenbergLie R I →ₗ⁅R⁆ L where
  toFun x := ∑ i, x.e i • E i + ∑ i, x.f i • F i + x.c • C
  map_add' x y := by
    simp only [add_e, add_f, Pi.add_apply, add_c, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [smul_e, smul_f, Pi.smul_apply, smul_eq_mul, smul_c, RingHom.id_apply, smul_add,
      Finset.smul_sum, mul_smul]
  map_lie' {x y} := by
    have hCE : ∀ i, ⁅C, E i⁆ = 0 := fun i ↦ by rw [← lie_skew, hEC i, neg_zero]
    have hCF : ∀ i, ⁅C, F i⁆ = 0 := fun i ↦ by rw [← lie_skew, hFC i, neg_zero]
    have hFE : ∀ i j, ⁅F i, E j⁆ = if i = j then -C else 0 := fun i j ↦ by
      rw [← lie_skew, hEF j i]
      split_ifs <;> simp_all
    simp only [lie_e, Pi.zero_apply, zero_smul, Finset.sum_const_zero, lie_f, add_zero, zero_add,
      lie_c]
    simp only [add_lie, lie_add, sum_lie, lie_sum, smul_lie, lie_smul, hEE, hFF, hEC, hFC, hCE,
      hCF, lie_self, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have h1 :
        ∑ j, y.e j • ∑ i, x.f i • ⁅F i, E j⁆ = -∑ j, (y.e j * x.f j) • C := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hFE, mul_smul]
    have h2 :
        ∑ j, y.f j • ∑ i, x.e i • ⁅E i, F j⁆ = ∑ j, (x.e j * y.f j) • C := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hEF, ← mul_smul, mul_comm]
    rw [h1, h2, neg_add_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul]

section LiftLemmas

variable (E F : I → L) (C : L)
  (hEE : ∀ i j, ⁅E i, E j⁆ = 0) (hFF : ∀ i j, ⁅F i, F j⁆ = 0)
  (hEF : ∀ i j, ⁅E i, F j⁆ = if i = j then C else 0)
  (hEC : ∀ i, ⁅E i, C⁆ = 0) (hFC : ∀ i, ⁅F i, C⁆ = 0)

theorem liftLieHom_def (x : HeisenbergLie R I) :
    liftLieHom E F C hEE hFF hEF hEC hFC x =
      ∑ i, x.e i • E i + ∑ i, x.f i • F i + x.c • C := rfl

@[simp, grind =]
theorem liftLieHom_eGen (i : I) :
    liftLieHom E F C hEE hFF hEF hEC hFC (eGen R i) = E i := by
  simp [liftLieHom_def, Pi.single_apply]

@[simp, grind =]
theorem liftLieHom_fGen (i : I) :
    liftLieHom E F C hEE hFF hEF hEC hFC (fGen R i) = F i := by
  simp [liftLieHom_def, Pi.single_apply]

@[simp, grind =]
theorem liftLieHom_cGen :
    liftLieHom E F C hEE hFF hEF hEC hFC (cGen R I) = C := by
  simp [liftLieHom_def]

/-- Uniqueness of `HeisenbergLie.liftLieHom`: any `R`-Lie algebra homomorphism matching `E`, `F`,
and `C` on the standard generators equals `liftLieHom`. -/
theorem liftLieHom_unique (φ : HeisenbergLie R I →ₗ⁅R⁆ L)
    (hφE : ∀ i, φ (eGen R i) = E i) (hφF : ∀ i, φ (fGen R i) = F i)
    (hφC : φ (cGen R I) = C) :
    φ = liftLieHom E F C hEE hFF hEF hEC hFC := by
  ext x
  conv_lhs => rw [eq_sum_eGen_add_sum_fGen_add_smul_cGen x]
  simp [map_add, map_sum, map_smul, hφE, hφF, hφC, liftLieHom_def]

end LiftLemmas

end UniversalProperty

end HeisenbergLie

/-! ### 2. Abelian torus Lie algebra and oscillator semidirect-sum Lie algebra -/

/-- The abelian torus (or Cartan grading) Lie algebra `𝔱_I(R) = R^I` with componentwise module
operations and global identically zero Lie bracket instances. -/
@[ext]
structure AbelianTorusLie (R I : Type*) where
  /-- Coordinate family `I → R` of a torus element. -/
  coeff : I → R

namespace AbelianTorusLie

section AlgebraInstances

variable {R I : Type*}

/-- Zero element `⟨0⟩` of `AbelianTorusLie R I`. -/
instance instZero [Zero R] : Zero (AbelianTorusLie R I) := ⟨⟨0⟩⟩

/-- Default inhabitant `0` of `AbelianTorusLie R I`. -/
instance instInhabited [Zero R] : Inhabited (AbelianTorusLie R I) := ⟨0⟩

/-- Componentwise addition on `AbelianTorusLie R I`. -/
instance instAdd [Add R] : Add (AbelianTorusLie R I) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

/-- Componentwise negation on `AbelianTorusLie R I`. -/
instance instNeg [Neg R] : Neg (AbelianTorusLie R I) := ⟨fun x ↦ ⟨-x.coeff⟩⟩

/-- Componentwise subtraction on `AbelianTorusLie R I`. -/
instance instSub [Sub R] : Sub (AbelianTorusLie R I) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

/-- Componentwise scalar multiplication on `AbelianTorusLie R I`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (AbelianTorusLie R I) :=
  ⟨fun r x ↦ ⟨r • x.coeff⟩⟩

@[simp, grind =] theorem zero_coeff [Zero R] : (0 : AbelianTorusLie R I).coeff = 0 := rfl

@[simp, grind =] theorem mk_zero [Zero R] : (⟨0⟩ : AbelianTorusLie R I) = 0 := rfl

@[simp, grind =]
theorem add_coeff [Add R] (x y : AbelianTorusLie R I) : (x + y).coeff = x.coeff + y.coeff := rfl

@[simp, grind =] theorem neg_coeff [Neg R] (x : AbelianTorusLie R I) : (-x).coeff = -x.coeff := rfl

@[simp, grind =]
theorem sub_coeff [Sub R] (x y : AbelianTorusLie R I) : (x - y).coeff = x.coeff - y.coeff := rfl

@[simp, grind =]
theorem smul_coeff {S : Type*} [SMul S R] (r : S) (x : AbelianTorusLie R I) :
    (r • x).coeff = r • x.coeff := rfl

/-- Componentwise additive commutative group structure on `AbelianTorusLie R I`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (AbelianTorusLie R I) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := n • x
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul z x := z • x
  zsmul_zero' _ := by ext; exact zero_smul ℤ _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := by ext; exact add_comm _ _

@[simp, grind =]
theorem sum_coeff {ι : Type*} [AddCommGroup R] (s : Finset ι) (g : ι → AbelianTorusLie R I) :
    (∑ a ∈ s, g a).coeff = ∑ a ∈ s, (g a).coeff := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Componentwise `R`-module structure on `AbelianTorusLie R I`. -/
instance instModule [CommRing R] : Module R (AbelianTorusLie R I) where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact MulZeroClass.mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _

/-- Identically zero Lie bracket on `AbelianTorusLie R I`. -/
instance instBracket [AddCommGroup R] : Bracket (AbelianTorusLie R I) (AbelianTorusLie R I) where
  bracket _ _ := 0

@[simp, grind =]
theorem lie_eq_zero [AddCommGroup R] (x y : AbelianTorusLie R I) : ⁅x, y⁆ = 0 := rfl

/-- Abelian `LieRing` instance on `AbelianTorusLie R I`. -/
instance instLieRing [AddCommGroup R] : LieRing (AbelianTorusLie R I) where
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- Global `IsLieAbelian` instance on `AbelianTorusLie R I`. -/
instance instIsLieAbelian [AddCommGroup R] : IsLieAbelian (AbelianTorusLie R I) :=
  ⟨fun _ _ ↦ rfl⟩

/-- Abelian `LieAlgebra R` instance on `AbelianTorusLie R I`. -/
instance instLieAlgebra [CommRing R] : LieAlgebra R (AbelianTorusLie R I) where
  lie_smul r _ _ := (smul_zero r).symm

variable (R I) in
/-- Canonical `R`-linear equivalence `AbelianTorusLie R I ≃ₗ[R] (I → R)`. -/
@[expose]
def toPiLinearEquiv [CommRing R] : AbelianTorusLie R I ≃ₗ[R] (I → R) where
  toFun := coeff
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toPiLinearEquiv_apply [CommRing R] (h : AbelianTorusLie R I) :
    toPiLinearEquiv R I h = h.coeff := rfl

@[simp, grind =]
theorem toPiLinearEquiv_symm_apply [CommRing R] (v : I → R) :
    (toPiLinearEquiv R I).symm v = ⟨v⟩ := rfl

/-- Standard coordinate basis of `AbelianTorusLie R I` indexed by `I`. -/
noncomputable def basis (R I : Type*) [CommRing R] [Fintype I] :
    Module.Basis I R (AbelianTorusLie R I) :=
  (Pi.basisFun R I).map (toPiLinearEquiv R I).symm

@[simp, grind =]
theorem basis_apply [CommRing R] [Fintype I] [DecidableEq I] (i : I) :
    basis R I i = ⟨Pi.single i 1⟩ := by
  simp [basis]

/-- `AbelianTorusLie R I` is a free `R`-module when `I` is finite. -/
instance instModuleFree (R I : Type*) [CommRing R] [Finite I] :
    Module.Free R (AbelianTorusLie R I) := by
  let _ := Fintype.ofFinite I
  exact Module.Free.of_basis (basis R I)

/-- `AbelianTorusLie R I` is a finitely generated `R`-module when `I` is finite. -/
instance instModuleFinite (R I : Type*) [CommRing R] [Finite I] :
    Module.Finite R (AbelianTorusLie R I) := by
  let _ := Fintype.ofFinite I
  exact Module.Finite.of_basis (basis R I)

end AlgebraInstances

end AbelianTorusLie

/-- Lie algebra homomorphism from `AbelianTorusLie R I` into Lie derivations of
`HeisenbergLie R I`, sending `h` to `(e, f, c) ↦ (-h e, h f, 0)` so that under
`Mathlib.Algebra.Lie.SemiDirect` the right adjoint action `[x, h] = -ψ(h)(x)` gives
`[ℰ_i, ℋ_j] = δ_{ij} ℰ_i` and `[ℱ_i, ℋ_j] = -δ_{ij} ℱ_i`. -/
@[expose]
def oscillatorDerivHom (R I : Type*) [CommRing R] [Fintype I] :
    AbelianTorusLie R I →ₗ⁅R⁆ LieDerivation R (HeisenbergLie R I) (HeisenbergLie R I) where
  toFun h :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨fun i ↦ -(h.coeff i * x.e i), fun i ↦ h.coeff i * x.f i, 0⟩
          map_add' := fun x y ↦ by
            ext i
            · simp only [HeisenbergLie.add_e, Pi.add_apply]
              ring
            · simp only [HeisenbergLie.add_f, Pi.add_apply]
              ring
            · exact (add_zero 0).symm
          map_smul' := fun r x ↦ by
            ext i
            · simp only [HeisenbergLie.smul_e, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              ring
            · simp only [HeisenbergLie.smul_f, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              ring
            · exact (MulZeroClass.mul_zero r).symm }
      leibniz' := fun x y ↦ by
        ext i
        · simp
        · simp
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, HeisenbergLie.lie_e, Pi.zero_apply,
            MulZeroClass.mul_zero, neg_zero, HeisenbergLie.lie_f, HeisenbergLie.sub_c,
            HeisenbergLie.lie_c, ← Finset.sum_sub_distrib]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          ring }
  map_add' h₁ h₂ := by
    ext x i
    · simp only [AbelianTorusLie.add_coeff, Pi.add_apply, LieDerivation.mk_coe, LinearMap.coe_mk,
        AddHom.coe_mk, LieDerivation.add_apply, HeisenbergLie.add_e]
      ring
    · simp only [AbelianTorusLie.add_coeff, Pi.add_apply, LieDerivation.mk_coe, LinearMap.coe_mk,
        AddHom.coe_mk, LieDerivation.add_apply, HeisenbergLie.add_f]
      ring
    · exact (add_zero 0).symm
  map_smul' r h := by
    ext x i
    · simp only [AbelianTorusLie.smul_coeff, Pi.smul_apply, smul_eq_mul, LieDerivation.mk_coe,
        LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LieDerivation.smul_apply,
        HeisenbergLie.smul_e]
      ring
    · simp only [AbelianTorusLie.smul_coeff, Pi.smul_apply, smul_eq_mul, LieDerivation.mk_coe,
        LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LieDerivation.smul_apply,
        HeisenbergLie.smul_f]
      ring
    · exact (MulZeroClass.mul_zero r).symm
  map_lie' {h₁ h₂} := by
    ext x i
    · simp only [AbelianTorusLie.lie_eq_zero, AbelianTorusLie.zero_coeff, Pi.zero_apply,
        LieDerivation.lie_apply, LieDerivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
        HeisenbergLie.sub_e, Pi.sub_apply]
      ring
    · simp only [AbelianTorusLie.lie_eq_zero, AbelianTorusLie.zero_coeff, Pi.zero_apply,
        LieDerivation.lie_apply, LieDerivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk,
        HeisenbergLie.sub_f, Pi.sub_apply]
      ring
    · simp

section OscillatorDerivLemmas

variable {R I : Type*} [CommRing R] [Fintype I]

theorem oscillatorDerivHom_apply_def (h : AbelianTorusLie R I) (x : HeisenbergLie R I) :
    oscillatorDerivHom R I h x =
      ⟨fun i ↦ -(h.coeff i * x.e i), fun i ↦ h.coeff i * x.f i, 0⟩ := rfl

@[simp, grind =]
theorem oscillatorDerivHom_apply_e (h : AbelianTorusLie R I) (x : HeisenbergLie R I) (i : I) :
    (oscillatorDerivHom R I h x).e i = -(h.coeff i * x.e i) := rfl

@[simp, grind =]
theorem oscillatorDerivHom_apply_f (h : AbelianTorusLie R I) (x : HeisenbergLie R I) (i : I) :
    (oscillatorDerivHom R I h x).f i = h.coeff i * x.f i := rfl

@[simp, grind =]
theorem oscillatorDerivHom_apply_c (h : AbelianTorusLie R I) (x : HeisenbergLie R I) :
    (oscillatorDerivHom R I h x).c = 0 := rfl

@[simp, grind =]
theorem oscillatorDerivHom_cGen (h : AbelianTorusLie R I) :
    oscillatorDerivHom R I h (HeisenbergLie.cGen R I) = 0 := by
  ext <;> simp

@[simp, grind =]
theorem oscillatorDerivHom_single_eGen [DecidableEq I] (j i : I) :
    oscillatorDerivHom R I ⟨Pi.single j 1⟩ (HeisenbergLie.eGen R i) =
      if i = j then -HeisenbergLie.eGen R i else 0 := by
  ext k
  · simp only [oscillatorDerivHom_apply_e, HeisenbergLie.eGen_e, Pi.single_apply]
    split_ifs <;> simp_all
  · split_ifs <;> simp
  · split_ifs <;> simp

@[simp, grind =]
theorem oscillatorDerivHom_single_fGen [DecidableEq I] (j i : I) :
    oscillatorDerivHom R I ⟨Pi.single j 1⟩ (HeisenbergLie.fGen R i) =
      if i = j then HeisenbergLie.fGen R i else 0 := by
  ext k
  · split_ifs <;> simp
  · simp only [oscillatorDerivHom_apply_f, HeisenbergLie.fGen_f, Pi.single_apply]
    split_ifs <;> simp_all
  · split_ifs <;> simp

end OscillatorDerivLemmas

/-- The multi-variable oscillator Lie algebra `ℒ_I(R) = 𝔥_I(R) ⋊_ψ 𝔱_I(R)`, constructed as the
external semidirect sum of `HeisenbergLie R I` and `AbelianTorusLie R I` along
`oscillatorDerivHom R I`. -/
abbrev OscillatorLie (R I : Type*) [CommRing R] [Fintype I] : Type _ :=
  LieAlgebra.SemiDirectSum (HeisenbergLie R I) (AbelianTorusLie R I) (oscillatorDerivHom R I)

namespace OscillatorLie

section Generators

/-- The `i`-th raising generator `ℰ_i` of `OscillatorLie R I`. -/
@[expose]
def eGen (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    OscillatorLie R I :=
  SemiDirectSum.inl (oscillatorDerivHom R I) (HeisenbergLie.eGen R i)

/-- The `i`-th lowering generator `ℱ_i` of `OscillatorLie R I`. -/
@[expose]
def fGen (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    OscillatorLie R I :=
  SemiDirectSum.inl (oscillatorDerivHom R I) (HeisenbergLie.fGen R i)

/-- The central generator `𝒞` of `OscillatorLie R I`. -/
@[expose]
def cGen (R I : Type*) [CommRing R] [Fintype I] : OscillatorLie R I :=
  SemiDirectSum.inl (oscillatorDerivHom R I) (HeisenbergLie.cGen R I)

/-- The `i`-th Cartan/Euler generator `ℋ_i` of `OscillatorLie R I`. -/
@[expose]
def hGen (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    OscillatorLie R I :=
  SemiDirectSum.inr (oscillatorDerivHom R I) ⟨Pi.single i 1⟩

section GeneratorCoords

variable {R I : Type*} [CommRing R] [Fintype I]

theorem cGen_def :
    cGen R I = SemiDirectSum.inl (oscillatorDerivHom R I) (HeisenbergLie.cGen R I) := rfl

@[simp, grind =]
theorem cGen_left : (cGen R I).left = HeisenbergLie.cGen R I := rfl

@[simp, grind =]
theorem cGen_right : (cGen R I).right = 0 := rfl

/-- Over a nontrivial ring, the central generator `cGen R I` of `OscillatorLie R I` is nonzero. -/
theorem cGen_ne_zero [Nontrivial R] : cGen R I ≠ 0 := by
  intro h
  exact HeisenbergLie.cGen_ne_zero (by simpa using congrArg SemiDirectSum.left h)

variable [DecidableEq I]

theorem eGen_def (i : I) :
    eGen R i = SemiDirectSum.inl (oscillatorDerivHom R I) (HeisenbergLie.eGen R i) := rfl

theorem fGen_def (i : I) :
    fGen R i = SemiDirectSum.inl (oscillatorDerivHom R I) (HeisenbergLie.fGen R i) := rfl

theorem hGen_def (i : I) :
    hGen R i = SemiDirectSum.inr (oscillatorDerivHom R I) ⟨Pi.single i 1⟩ := rfl

@[simp, grind =] theorem eGen_left (i : I) : (eGen R i).left = HeisenbergLie.eGen R i := rfl

@[simp, grind =] theorem eGen_right (i : I) : (eGen R i).right = 0 := rfl

@[simp, grind =] theorem fGen_left (i : I) : (fGen R i).left = HeisenbergLie.fGen R i := rfl

@[simp, grind =] theorem fGen_right (i : I) : (fGen R i).right = 0 := rfl

@[simp, grind =] theorem hGen_left (i : I) : (hGen R i).left = 0 := rfl

@[simp, grind =] theorem hGen_right (i : I) : (hGen R i).right = ⟨Pi.single i 1⟩ := rfl

/-- Over a nontrivial ring, every raising generator `eGen R i` of `OscillatorLie R I` is nonzero. -/
theorem eGen_ne_zero [Nontrivial R] (i : I) : eGen R i ≠ 0 := by
  intro h
  exact HeisenbergLie.eGen_ne_zero i (by simpa using congrArg SemiDirectSum.left h)

/-- Every element of `OscillatorLie R I` decomposes uniquely in the standard generators. -/
theorem eq_sum_generators (z : OscillatorLie R I) :
    z = ∑ i, z.left.e i • eGen R i + ∑ i, z.left.f i • fGen R i +
      z.left.c • cGen R I + ∑ i, z.right.coeff i • hGen R i := by
  have hL : ∀ g : I → OscillatorLie R I, (∑ i, g i).left = ∑ i, (g i).left := fun g ↦
    map_sum (SemiDirectSum.projl (oscillatorDerivHom R I)) g Finset.univ
  have hR : ∀ g : I → OscillatorLie R I, (∑ i, g i).right = ∑ i, (g i).right := fun g ↦
    map_sum (SemiDirectSum.projr (oscillatorDerivHom R I)).toLinearMap g Finset.univ
  refine SemiDirectSum.ext ?_ ?_
  · simp only [SemiDirectSum.add_eq_mk, SemiDirectSum.smul_eq_mk, hL, eGen_left, fGen_left,
      cGen_left, hGen_left, smul_zero, Finset.sum_const_zero, add_zero]
    exact HeisenbergLie.eq_sum_eGen_add_sum_fGen_add_smul_cGen z.left
  · simp only [SemiDirectSum.add_eq_mk, SemiDirectSum.smul_eq_mk, hR, eGen_right, fGen_right,
      cGen_right, hGen_right, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]

end GeneratorCoords

section BracketTable

variable {R I : Type*} [CommRing R] [Fintype I]

/-- The central generator `cGen R I` commutes on the left with every element of
`OscillatorLie R I`. -/
@[grind =]
theorem lie_cGen_left (z : OscillatorLie R I) : ⁅cGen R I, z⁆ = 0 := by
  simp

/-- The central generator `cGen R I` commutes on the right with every element of
`OscillatorLie R I`. -/
@[grind =]
theorem lie_cGen_right (z : OscillatorLie R I) : ⁅z, cGen R I⁆ = 0 := by
  simp

variable [DecidableEq I]

/-- Commutation relation `⁅ℰ_i, ℋ_j⁆ = δ_{ij} ℰ_i` in `OscillatorLie R I`. -/
@[grind =]
theorem lie_eGen_hGen (i j : I) :
    ⁅eGen R i, hGen R j⁆ = if i = j then eGen R i else 0 := by
  ext k <;> split_ifs <;> simp_all

/-- Commutation relation `⁅ℱ_i, ℋ_j⁆ = -δ_{ij} ℱ_i` in `OscillatorLie R I`. -/
@[grind =]
theorem lie_fGen_hGen (i j : I) :
    ⁅fGen R i, hGen R j⁆ = if i = j then -fGen R i else 0 := by
  ext k <;> split_ifs <;> simp_all

/-- Commutation relation `⁅ℰ_i, ℱ_j⁆ = δ_{ij} 𝒞` in `OscillatorLie R I`. -/
@[grind =]
theorem lie_eGen_fGen (i j : I) :
    ⁅eGen R i, fGen R j⁆ = if i = j then cGen R I else 0 := by
  rw [eGen_def, fGen_def, ← LieHom.map_lie]
  simp only [HeisenbergLie.lie_eGen_fGen]
  split_ifs <;> simp [cGen_def]

/-- Commutation relation `⁅ℱ_i, ℰ_j⁆ = -δ_{ij} 𝒞` in `OscillatorLie R I`. -/
@[grind =]
theorem lie_fGen_eGen (i j : I) :
    ⁅fGen R i, eGen R j⁆ = if i = j then -cGen R I else 0 := by
  rw [fGen_def, eGen_def, ← LieHom.map_lie]
  simp only [HeisenbergLie.lie_fGen_eGen]
  split_ifs <;> simp [cGen_def]

/-- Commutation relation `⁅ℋ_j, ℰ_i⁆ = -δ_{ij} ℰ_i` in `OscillatorLie R I`. -/
@[grind =]
theorem lie_hGen_eGen (j i : I) :
    ⁅hGen R j, eGen R i⁆ = if i = j then -eGen R i else 0 := by
  rw [← lie_skew, lie_eGen_hGen]
  split_ifs
  · rfl
  · exact neg_zero

/-- Commutation relation `⁅ℋ_j, ℱ_i⁆ = δ_{ij} ℱ_i` in `OscillatorLie R I`. -/
@[grind =]
theorem lie_hGen_fGen (j i : I) :
    ⁅hGen R j, fGen R i⁆ = if i = j then fGen R i else 0 := by
  rw [← lie_skew, lie_fGen_hGen]
  split_ifs
  · exact neg_neg (fGen R i)
  · exact neg_zero

/-- Raising generators commute pairwise in `OscillatorLie R I`. -/
@[grind =]
theorem lie_eGen_eGen (i j : I) : ⁅eGen R i, eGen R j⁆ = 0 := by
  simp

/-- Lowering generators commute pairwise in `OscillatorLie R I`. -/
@[grind =]
theorem lie_fGen_fGen (i j : I) : ⁅fGen R i, fGen R j⁆ = 0 := by
  simp

/-- Cartan/Euler generators commute pairwise in `OscillatorLie R I`. -/
@[grind =]
theorem lie_hGen_hGen (i j : I) : ⁅hGen R i, hGen R j⁆ = 0 := by
  simp

end BracketTable

end Generators

section BasisAndRank

/-- Free `R`-basis of `OscillatorLie R I` indexed by `(I ⊕ I ⊕ Unit) ⊕ I`, combining the
Heisenberg basis on the left summand and the coordinate basis of `AbelianTorusLie R I` on the
right summand. -/
noncomputable def basis (R I : Type*) [CommRing R] [Fintype I] :
    Module.Basis ((I ⊕ I ⊕ Unit) ⊕ I) R (OscillatorLie R I) :=
  ((HeisenbergLie.basis R I).prod (AbelianTorusLie.basis R I)).map
    (SemiDirectSum.toProdl (oscillatorDerivHom R I)).symm

section BasisSimp

variable {R I : Type*} [CommRing R] [Fintype I]

@[simp, grind =]
theorem basis_inl_inr_inr (u : Unit) :
    basis R I (Sum.inl (Sum.inr (Sum.inr u))) = cGen R I := by
  ext <;> simp [basis]

variable [DecidableEq I]

@[simp, grind =]
theorem basis_inl_inl (i : I) : basis R I (Sum.inl (Sum.inl i)) = eGen R i := by
  ext <;> simp [basis]

@[simp, grind =]
theorem basis_inl_inr_inl (i : I) :
    basis R I (Sum.inl (Sum.inr (Sum.inl i))) = fGen R i := by
  ext <;> simp [basis]

@[simp, grind =]
theorem basis_inr (i : I) : basis R I (Sum.inr i) = hGen R i := by
  ext <;> simp [basis]

end BasisSimp

/-- `OscillatorLie R I` is a free `R`-module when `I` is finite. -/
instance instModuleFree (R I : Type*) [CommRing R] [Fintype I] :
    Module.Free R (OscillatorLie R I) :=
  Module.Free.of_basis (basis R I)

/-- `OscillatorLie R I` is a finitely generated `R`-module when `I` is finite. -/
instance instModuleFinite (R I : Type*) [CommRing R] [Fintype I] :
    Module.Finite R (OscillatorLie R I) :=
  Module.Finite.of_basis (basis R I)

/-- Over a commutative ring satisfying the strong rank condition, `OscillatorLie R I` has rank
`3 * Fintype.card I + 1`. -/
@[simp, grind =]
theorem finrank_eq (R I : Type*) [CommRing R] [StrongRankCondition R] [Fintype I] :
    Module.finrank R (OscillatorLie R I) = 3 * Fintype.card I + 1 := by
  rw [Module.finrank_eq_card_basis (basis R I)]
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

end BasisAndRank

section SolvabilityAndNonReductivity

/-- The first derived ideal `derivedSeries R (OscillatorLie R I) 1` lies inside the Heisenberg
kernel of `SemiDirectSum.projr`. -/
theorem derivedSeries_one_le_ker_projr (R I : Type*) [CommRing R] [Fintype I] :
    LieAlgebra.derivedSeries R (OscillatorLie R I) 1 ≤
      (SemiDirectSum.projr (oscillatorDerivHom R I)).ker := by
  change ⁅(⊤ : LieIdeal R (OscillatorLie R I)), ⊤⁆ ≤ _
  refine (LieSubmodule.lie_le_iff _ _ _).mpr fun x _ y _ ↦ ?_
  rw [LieHom.mem_ker]
  simp

/-- The second derived ideal `derivedSeries R (OscillatorLie R I) 2` lies inside the center of
`OscillatorLie R I`. -/
theorem derivedSeries_two_le_center (R I : Type*) [CommRing R] [Fintype I] :
    LieAlgebra.derivedSeries R (OscillatorLie R I) 2 ≤
      LieAlgebra.center R (OscillatorLie R I) := by
  have h1 := derivedSeries_one_le_ker_projr R I
  have hker :
      ⁅(SemiDirectSum.projr (oscillatorDerivHom R I)).ker,
        (SemiDirectSum.projr (oscillatorDerivHom R I)).ker⁆ ≤
        LieAlgebra.center R (OscillatorLie R I) := by
    refine (LieSubmodule.lie_le_iff _ _ _).mpr fun u hu v hv ↦ ?_
    rw [LieHom.mem_ker, SemiDirectSum.projr_mk] at hu hv
    rw [LieModule.mem_maxTrivSubmodule]
    intro z
    have hc : ⁅u, v⁆ = (⁅u.left, v.left⁆).c • cGen R I := by
      ext <;> simp [hu, hv]
    rw [hc, lie_smul, lie_cGen_right, smul_zero]
  calc
    LieAlgebra.derivedSeries R (OscillatorLie R I) 2
      = ⁅LieAlgebra.derivedSeries R (OscillatorLie R I) 1,
          LieAlgebra.derivedSeries R (OscillatorLie R I) 1⁆ := rfl
    _ ≤ ⁅(SemiDirectSum.projr (oscillatorDerivHom R I)).ker,
          (SemiDirectSum.projr (oscillatorDerivHom R I)).ker⁆ := LieSubmodule.mono_lie h1 h1
    _ ≤ LieAlgebra.center R (OscillatorLie R I) := hker

/-- The third derived ideal of `OscillatorLie R I` vanishes identically. -/
theorem derivedSeries_three_eq_bot (R I : Type*) [CommRing R] [Fintype I] :
    LieAlgebra.derivedSeries R (OscillatorLie R I) 3 = ⊥ := by
  rw [eq_bot_iff]
  have h2 := derivedSeries_two_le_center R I
  calc
    LieAlgebra.derivedSeries R (OscillatorLie R I) 3
      = ⁅LieAlgebra.derivedSeries R (OscillatorLie R I) 2,
          LieAlgebra.derivedSeries R (OscillatorLie R I) 2⁆ := rfl
    _ ≤ ⁅LieAlgebra.center R (OscillatorLie R I),
          LieAlgebra.center R (OscillatorLie R I)⁆ := LieSubmodule.mono_lie h2 h2
    _ ≤ ⊥ := by
      refine (LieSubmodule.lie_le_iff _ _ _).mpr fun x _ y hy ↦ ?_
      rw [LieSubmodule.mem_bot]
      exact (LieModule.mem_maxTrivSubmodule R (OscillatorLie R I) _ y).mp hy x

/-- `OscillatorLie R I` is a solvable Lie algebra (of derived length at most `3`). -/
instance instIsSolvable (R I : Type*) [CommRing R] [Fintype I] :
    LieAlgebra.IsSolvable (OscillatorLie R I) :=
  LieAlgebra.IsSolvable.mk (derivedSeries_three_eq_bot R I)

/-- Every raising generator `eGen R i` belongs to every term of the lower central series of
`OscillatorLie R I`. -/
theorem eGen_mem_lowerCentralSeries {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i : I) (k : ℕ) :
    eGen R i ∈ LieModule.lowerCentralSeries R (OscillatorLie R I) (OscillatorLie R I) k := by
  induction k with
  | zero => exact LieSubmodule.mem_top _
  | succ k ih =>
    have hbr : ⁅-hGen R i, eGen R i⁆ = eGen R i := by
      rw [neg_lie, lie_hGen_eGen]
      simp only [↓reduceIte]
      exact neg_neg (eGen R i)
    rw [← hbr, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ih

/-- Over a nontrivial ring and nonempty index type, `OscillatorLie R I` is not nilpotent. -/
theorem not_isNilpotent (R I : Type*) [CommRing R] [Nontrivial R] [Fintype I] [Nonempty I] :
    ¬ LieModule.IsNilpotent (OscillatorLie R I) (OscillatorLie R I) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  intro h
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff R _ _).mp h
  have hmem := eGen_mem_lowerCentralSeries (R := R) i₀ k
  rw [hk, LieSubmodule.mem_bot] at hmem
  exact eGen_ne_zero i₀ hmem

/-- Over a nontrivial ring and nonempty index type, `OscillatorLie R I` does not have central
radical (and in particular is non-reductive over any field). -/
theorem not_hasCentralRadical (R I : Type*) [CommRing R] [Nontrivial R] [Fintype I]
    [Nonempty I] :
    ¬ LieAlgebra.HasCentralRadical R (OscillatorLie R I) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  intro h
  have hrad : LieAlgebra.center R (OscillatorLie R I) = ⊤ := by
    rw [← h.radical_eq_center, LieAlgebra.radical_eq_top_of_isSolvable]
  have he : eGen R i₀ ∈ LieAlgebra.center R (OscillatorLie R I) := by
    rw [hrad]
    exact LieSubmodule.mem_top _
  have hbr : ⁅hGen R i₀, eGen R i₀⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule R (OscillatorLie R I) _ (eGen R i₀)).mp he (hGen R i₀)
  rw [lie_hGen_eGen] at hbr
  simp only [↓reduceIte, neg_eq_zero] at hbr
  exact eGen_ne_zero i₀ hbr

end SolvabilityAndNonReductivity

section UniversalProperty

variable {R I L : Type*} [CommRing R] [Fintype I] [DecidableEq I] [LieRing L] [LieAlgebra R L]

/-- Universal Lie algebra homomorphism `OscillatorLie R I →ₗ⁅R⁆ L` sending `eGen R i ↦ E i`,
`fGen R i ↦ F i`, `hGen R i ↦ H i`, and `cGen R I ↦ C` for any family `(E, F, H, C)` in `L`
satisfying the oscillator commutation relations. -/
@[expose]
def liftLieHom (E F H : I → L) (C : L)
    (hEE : ∀ i j, ⁅E i, E j⁆ = 0)
    (hFF : ∀ i j, ⁅F i, F j⁆ = 0)
    (hHH : ∀ i j, ⁅H i, H j⁆ = 0)
    (hEF : ∀ i j, ⁅E i, F j⁆ = if i = j then C else 0)
    (hEH : ∀ i j, ⁅E i, H j⁆ = if i = j then E i else 0)
    (hFH : ∀ i j, ⁅F i, H j⁆ = if i = j then -F i else 0)
    (hEC : ∀ i, ⁅E i, C⁆ = 0)
    (hFC : ∀ i, ⁅F i, C⁆ = 0)
    (hHC : ∀ i, ⁅H i, C⁆ = 0) :
    OscillatorLie R I →ₗ⁅R⁆ L where
  toFun z :=
    HeisenbergLie.liftLieHom E F C hEE hFF hEF hEC hFC z.left + ∑ i, z.right.coeff i • H i
  map_add' z₁ z₂ := by
    simp only [SemiDirectSum.add_eq_mk, map_add, AbelianTorusLie.add_coeff, Pi.add_apply,
      add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r z := by
    simp only [SemiDirectSum.smul_eq_mk, map_smul, AbelianTorusLie.smul_coeff, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul]
  map_lie' {z₁ z₂} := by
    set φ : HeisenbergLie R I →ₗ⁅R⁆ L :=
      HeisenbergLie.liftLieHom (R := R) E F C hEE hFF hEF hEC hFC
    have hHE : ∀ j i, ⁅H j, E i⁆ = if i = j then -E i else 0 := fun j i ↦ by
      rw [← lie_skew, hEH i j]
      split_ifs <;> simp_all
    have hHF : ∀ j i, ⁅H j, F i⁆ = if i = j then F i else 0 := fun j i ↦ by
      rw [← lie_skew, hFH i j]
      split_ifs <;> simp_all
    have hact : ∀ (h : AbelianTorusLie R I) (x : HeisenbergLie R I),
        ⁅∑ j, h.coeff j • H j, φ x⁆ = φ (oscillatorDerivHom R I h x) := by
      intro h x
      simp only [φ, HeisenbergLie.liftLieHom_def, oscillatorDerivHom_apply_c, zero_smul, add_zero,
        oscillatorDerivHom_apply_e, oscillatorDerivHom_apply_f]
      simp only [lie_add, sum_lie, lie_sum, smul_lie, lie_smul, hHC, smul_zero,
        Finset.sum_const_zero, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hHE, ← mul_smul, neg_smul, mul_comm]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hHF, ← mul_smul, mul_comm]
    have hact_right : ∀ (x : HeisenbergLie R I) (h : AbelianTorusLie R I),
        ⁅φ x, ∑ j, h.coeff j • H j⁆ = -φ (oscillatorDerivHom R I h x) := fun x h ↦ by
      rw [← lie_skew, hact h x]
    have hHH_sum :
        ⁅∑ i, z₁.right.coeff i • H i, ∑ j, z₂.right.coeff j • H j⁆ = 0 := by
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, hHH, smul_zero, Finset.sum_const_zero]
    simp only [SemiDirectSum.lie_eq_mk, AbelianTorusLie.lie_eq_zero, AbelianTorusLie.zero_coeff,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_sub, map_add,
      LieHom.map_lie]
    rw [add_lie, lie_add, lie_add, hact, hact_right, hHH_sum, add_zero]
    abel

section LiftLemmas

variable (E F H : I → L) (C : L)
  (hEE : ∀ i j, ⁅E i, E j⁆ = 0) (hFF : ∀ i j, ⁅F i, F j⁆ = 0)
  (hHH : ∀ i j, ⁅H i, H j⁆ = 0) (hEF : ∀ i j, ⁅E i, F j⁆ = if i = j then C else 0)
  (hEH : ∀ i j, ⁅E i, H j⁆ = if i = j then E i else 0)
  (hFH : ∀ i j, ⁅F i, H j⁆ = if i = j then -F i else 0)
  (hEC : ∀ i, ⁅E i, C⁆ = 0) (hFC : ∀ i, ⁅F i, C⁆ = 0) (hHC : ∀ i, ⁅H i, C⁆ = 0)

theorem liftLieHom_def (z : OscillatorLie R I) :
    liftLieHom E F H C hEE hFF hHH hEF hEH hFH hEC hFC hHC z =
      HeisenbergLie.liftLieHom E F C hEE hFF hEF hEC hFC z.left +
        ∑ i, z.right.coeff i • H i := rfl

@[simp, grind =]
theorem liftLieHom_eGen (i : I) :
    liftLieHom E F H C hEE hFF hHH hEF hEH hFH hEC hFC hHC (eGen R i) = E i := by
  simp [liftLieHom_def]

@[simp, grind =]
theorem liftLieHom_fGen (i : I) :
    liftLieHom E F H C hEE hFF hHH hEF hEH hFH hEC hFC hHC (fGen R i) = F i := by
  simp [liftLieHom_def]

@[simp, grind =]
theorem liftLieHom_hGen (i : I) :
    liftLieHom E F H C hEE hFF hHH hEF hEH hFH hEC hFC hHC (hGen R i) = H i := by
  simp [liftLieHom_def, Pi.single_apply]

@[simp, grind =]
theorem liftLieHom_cGen :
    liftLieHom E F H C hEE hFF hHH hEF hEH hFH hEC hFC hHC (cGen R I) = C := by
  simp [liftLieHom_def]

/-- Uniqueness of `OscillatorLie.liftLieHom`: any `R`-Lie algebra homomorphism matching `E`, `F`,
`H`, and `C` on the standard generators equals `liftLieHom`. -/
theorem liftLieHom_unique (ψ : OscillatorLie R I →ₗ⁅R⁆ L)
    (hψE : ∀ i, ψ (eGen R i) = E i) (hψF : ∀ i, ψ (fGen R i) = F i)
    (hψH : ∀ i, ψ (hGen R i) = H i) (hψC : ψ (cGen R I) = C) :
    ψ = liftLieHom E F H C hEE hFF hHH hEF hEH hFH hEC hFC hHC := by
  ext z
  conv_lhs => rw [eq_sum_generators z]
  rw [map_add, map_add, map_add, map_sum, map_sum, map_sum]
  simp only [map_smul, hψE, hψF, hψH, hψC, liftLieHom_def, HeisenbergLie.liftLieHom_def]

end LiftLemmas

end UniversalProperty

end OscillatorLie

end LieAlgebra

end PaperLib
