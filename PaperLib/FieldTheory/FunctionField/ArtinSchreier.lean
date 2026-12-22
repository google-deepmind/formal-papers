/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Genus
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison

import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer

/-!
# Polynomial Artin–Schreier Function Fields `y ^ p - y = f(x)`

Let `k` be a field of prime characteristic `p` and let `f ∈ k[X]` be a polynomial of degree `d`
not divisible by `p`. This file constructs the Artin–Schreier algebraic function field
`F = k(x, y)` defined by `y ^ p - y = f(x)` over `k(x)`, generalizing
`TauCeti.ArtinSchreierMonomial` from monomials `x ^ m` to arbitrary polynomials `f`, and
establishes its ramification, genus, canonical divisor, explicit monomial basis of holomorphic
differentials, and finite-field rational-place count.

## Main declarations

* `TauCeti.exists_pow_sub_self_eq_iff_trace_eq_zero`: **Additive Hilbert 90 over `ZMod p`** — for
  a finite extension `L / ZMod p`, `c` is of the form `α ^ p - α` iff `Tr_{L / ZMod p}(c) = 0`.
* `TauCeti.ArtinSchreierPoly.equationPolynomial`, `TauCeti.ArtinSchreierPoly.FunctionField`,
  `TauCeti.ArtinSchreierPoly.genX`, `TauCeti.ArtinSchreierPoly.genY`: the defining polynomial
  `Y ^ p - Y - f(x)`, the function field `F = k(x, y)`, and its coordinates `x, y`.
* `TauCeti.ArtinSchreierPoly.inftyPlace`: the unique place `P_∞` of `F` above `Place.infty k`,
  with exact pole orders `ord_{P_∞} x = -p` and `ord_{P_∞} y = -deg f`, ramification index `p`,
  different exponent `(p - 1) * (deg f + 1)`, and regularity of `x, y` at all other places.
* `TauCeti.ArtinSchreierPoly.two_mul_genus`, `TauCeti.ArtinSchreierPoly.genus_eq`, and
  `TauCeti.ArtinSchreierPoly.weilDifferentialDivisor_dx`: the genus formula
  `g = (p - 1) * (deg f - 1) / 2` and the canonical divisor `div(dx) = (2g - 2) P_∞`.
* `TauCeti.ArtinSchreierPoly.holomorphicExpFinset`,
  `TauCeti.ArtinSchreierPoly.card_holomorphicExpFinset`,
  `TauCeti.ArtinSchreierPoly.monomialWeilDiff`, and
  `TauCeti.ArtinSchreierPoly.holomorphicMonomialBasis`: explicit monomial basis
  `{x ^ i y ^ j dx | p * i + d * j + 2 ≤ (p - 1) * (d - 1)}` of `Ω_F(0)`.
* `TauCeti.ArtinSchreierPoly.natCard_degree_one_places`: over a finite field `k` of
  characteristic `p`, the number of rational places of `y ^ p - y = f(x)` is
  `1 + p * #{x ∈ k | Tr_{k / ZMod p}(f(x)) = 0}`.
* Concrete non-vacuity witnesses for `f = X ^ 4 + X ^ 2 + 1` over `ZMod 3`.

## References

* Max Schulz, *The Recursive Behavior of the Number of Irreducible Factors of Certain Rational
  Transformations over Finite Fields*, arXiv:2310.01872 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open _root_.Polynomial
open scoped _root_.IntermediateField
open AlgebraicGeometry

/-! ### Additive Hilbert 90 over `ZMod p` -/

/-- **Additive Hilbert 90 over `ZMod p`**: for a prime `p` and a finite extension `L / ZMod p`,
an element `c ∈ L` is of the form `α ^ p - α` if and only if `Tr_{L / ZMod p}(c) = 0`. -/
theorem exists_pow_sub_self_eq_iff_trace_eq_zero {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] [FiniteDimensional (ZMod p) L] (c : L) :
    (∃ α : L, α ^ p - α = c) ↔ Algebra.trace (ZMod p) L c = 0 := by
  classical
  have _ : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have _ : Finite L := Module.finite_of_finite (ZMod p)
  have _ : Algebra.IsSeparable (ZMod p) L := inferInstance
  let frobHom : L →ₐ[ZMod p] L :=
    { toFun := fun u ↦ u ^ p
      map_one' := one_pow p
      map_mul' := fun u v ↦ mul_pow u v p
      map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
      map_add' := fun u v ↦ add_pow_char u v p
      commutes' := fun a ↦ by rw [← map_pow, ZMod.pow_card a] }
  have hfrob_bij : Function.Bijective frobHom :=
    Finite.injective_iff_bijective.mp frobHom.injective
  let frobEquiv : L ≃ₐ[ZMod p] L := AlgEquiv.ofBijective frobHom hfrob_bij
  let T : L →ₗ[ZMod p] L := frobHom.toLinearMap - LinearMap.id
  have hT_apply : ∀ u : L, T u = u ^ p - u := fun _ ↦ rfl
  have htrace_frob : ∀ u : L, Algebra.trace (ZMod p) L (u ^ p) = Algebra.trace (ZMod p) L u := by
    intro u
    change Algebra.trace (ZMod p) L (frobEquiv u) = Algebra.trace (ZMod p) L u
    rw [Algebra.trace_apply, Algebra.trace_apply]
    have hconj : Algebra.lmul (ZMod p) L (frobEquiv u) =
        frobEquiv.toLinearEquiv.conj (Algebra.lmul (ZMod p) L u) := by
      ext v
      change frobEquiv u * v = frobEquiv (u * frobEquiv.symm v)
      rw [map_mul, AlgEquiv.apply_symm_apply]
    rw [hconj, LinearMap.trace_conj']
  have hle : LinearMap.range T ≤ LinearMap.ker (Algebra.trace (ZMod p) L) := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, hT_apply, map_sub, htrace_frob, sub_self]
  have hcast_eq : ∀ a : ZMod p, (ZMod.castHom (dvd_refl p) L) a = algebraMap (ZMod p) L a := by
    intro a
    exact DFunLike.congr_fun
      (Subsingleton.elim (ZMod.castHom (dvd_refl p) L) (algebraMap (ZMod p) L)) a
  have hkerT : LinearMap.ker T = LinearMap.range (Algebra.linearMap (ZMod p) L) := by
    ext u
    rw [LinearMap.mem_ker, hT_apply, sub_eq_zero, LinearMap.mem_range]
    rw [← Subfield.mem_bot_iff_pow_eq_self L p, ← ZMod.fieldRange_castHom_eq_bot p]
    simp only [RingHom.mem_fieldRange, Algebra.linearMap_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (hcast_eq a).symm.trans ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, (hcast_eq a).trans ha⟩⟩
  have hfin_kerT : Module.finrank (ZMod p) (LinearMap.ker T) = 1 := by
    rw [hkerT, LinearMap.finrank_range_of_inj (algebraMap (ZMod p) L).injective,
      Module.finrank_self]
  have htr_ne : Algebra.trace (ZMod p) L ≠ 0 := Algebra.trace_ne_zero (ZMod p) L
  have hrange_tr : LinearMap.range (Algebra.trace (ZMod p) L) = ⊤ := by
    rw [eq_top_iff]
    obtain ⟨w, hw⟩ : ∃ w : L, Algebra.trace (ZMod p) L w ≠ 0 := by
      by_contra h
      push Not at h
      exact htr_ne (LinearMap.ext h)
    intro a _
    refine ⟨(a * (Algebra.trace (ZMod p) L w)⁻¹) • w, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  have hfin_range_tr :
      Module.finrank (ZMod p) (LinearMap.range (Algebra.trace (ZMod p) L)) = 1 := by
    rw [hrange_tr, finrank_top, Module.finrank_self]
  have hrnT := LinearMap.finrank_range_add_finrank_ker T
  have hrnTr := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod p) L)
  have hfin_eq : Module.finrank (ZMod p) (LinearMap.range T) =
      Module.finrank (ZMod p) (LinearMap.ker (Algebra.trace (ZMod p) L)) := by omega
  have heq : LinearMap.range T = LinearMap.ker (Algebra.trace (ZMod p) L) :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  rw [← LinearMap.mem_ker, ← heq, LinearMap.mem_range]
  rfl

namespace ArtinSchreierPoly

/-! ### 1. Function field construction -/

section Construction

variable (k : Type*) [Field k] (p : ℕ) (f : k[X])

/-- The Artin–Schreier defining polynomial `Y ^ p - Y - f(x)` over `k(x)`. -/
def equationPolynomial : (RatFunc k)[X] :=
  X ^ p - X - C (algebraMap k[X] (RatFunc k) f)

/-- The defining equation of `equationPolynomial`. -/
theorem equationPolynomial_def :
    equationPolynomial k p f = X ^ p - X - C (algebraMap k[X] (RatFunc k) f) :=
  rfl

/-- The function field of the Artin–Schreier curve `y ^ p - y = f(x)`, obtained by adjoining a
root of `Y ^ p - Y - f(x)` to `k(x)`. It is a field when `p` is a prime not dividing `f.natDegree`
and `k` has characteristic `p`. -/
abbrev FunctionField := AdjoinRoot (equationPolynomial k p f)

/-- The `y`-coordinate: the root of the Artin–Schreier equation `Y ^ p - Y - f(x)`. -/
def genY : FunctionField k p f := AdjoinRoot.root (equationPolynomial k p f)

/-- The defining equation of `genY`. -/
theorem genY_def : genY k p f = AdjoinRoot.root (equationPolynomial k p f) := rfl

/-- The `x`-coordinate: the image of the rational-function variable `RatFunc.X`. -/
def genX : FunctionField k p f := algebraMap (RatFunc k) (FunctionField k p f) RatFunc.X

/-- The defining equation of `genX`. -/
theorem genX_def : genX k p f = algebraMap (RatFunc k) (FunctionField k p f) RatFunc.X := rfl

/-- The coordinate `y` satisfies `y ^ p - y = f(x)` as an identity over `k(x)`. -/
theorem genY_pow_sub_genY :
    genY k p f ^ p - genY k p f =
      algebraMap (RatFunc k) (FunctionField k p f) (algebraMap k[X] (RatFunc k) f) :=
  ArtinSchreier.root_pow_sub_root_of_dvd (dvd_of_eq (equationPolynomial_def k p f))

/-- **The affine curve equation**: `y ^ p - y = f(x)` evaluated at `genX`. -/
theorem genY_pow_sub_genY_eq_aeval :
    genY k p f ^ p - genY k p f = Polynomial.aeval (genX k p f) f := by
  rw [genY_pow_sub_genY, genX_def, Polynomial.aeval_algebraMap_apply,
    RatFunc.aeval_X_left_eq_algebraMap]

variable {k p f} in
/-- A polynomial whose degree is not divisible by `p` has positive degree. -/
theorem natDegree_pos_of_not_dvd (hf : ¬ p ∣ f.natDegree) : 0 < f.natDegree :=
  Nat.pos_of_ne_zero fun h ↦ hf (h ▸ dvd_zero p)

variable {k p f} in
/-- A polynomial whose degree is not divisible by `p` is nonzero. -/
theorem ne_zero_of_not_dvd (hf : ¬ p ∣ f.natDegree) : f ≠ 0 := by
  rintro rfl
  exact hf (by simp)

variable [Fact p.Prime]

/-- At infinity, `f(x)` has a pole of order `f.natDegree` (reduced with `w = 0`). -/
private theorem ord_infty_sub :
    (Place.infty k).ord
        (algebraMap k[X] (RatFunc k) f - ((0 : RatFunc k) ^ p - 0)) =
      -(f.natDegree : ℤ) := by
  rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, sub_zero, Place.ord_infty,
    RatFunc.intDegree_polynomial]

/-- At every finite place of `k(x)`, `f(x)` is regular. -/
private theorem algebraMap_mem_integers {Q : Place k (RatFunc k)} (hQ : Q ≠ Place.infty k) :
    algebraMap k[X] (RatFunc k) f - ((0 : RatFunc k) ^ p - 0) ∈ Q.integers := by
  rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, sub_zero]
  by_contra h
  exact hQ (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, h⟩)

variable {f} in
/-- At infinity, `f(x)` is a reduced Artin–Schreier representative with pole order `f.natDegree`
not divisible by `p`. -/
private theorem reduced_pole (hf : ¬ p ∣ f.natDegree) :
    (Place.infty k).ord (algebraMap k[X] (RatFunc k) f - ((0 : RatFunc k) ^ p - 0)) < 0 ∧
      ¬ (p : ℤ) ∣
        (Place.infty k).ord (algebraMap k[X] (RatFunc k) f - ((0 : RatFunc k) ^ p - 0)) := by
  rw [ord_infty_sub k p f]
  refine ⟨?_, fun h ↦ hf (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))⟩
  have := natDegree_pos_of_not_dvd hf
  omega

variable [CharP k p]

variable {f} in
/-- When `p ∤ deg f`, `f(x)` is not of the form `w ^ p - w` in `k(x)`. -/
private theorem ne_pow_sub_self (hf : ¬ p ∣ f.natDegree) :
    ∀ w : RatFunc k, w ^ p - w ≠ algebraMap k[X] (RatFunc k) f := by
  obtain ⟨hneg, hdvd⟩ := reduced_pole k p hf
  exact ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := (Place.infty k).valuation) p
    ⟨0, by simpa only [Valuation.ord_def, ← Place.ord_def] using hneg,
      by simpa only [Valuation.ord_def, ← Place.ord_def] using hdvd⟩

variable {f} in
/-- The defining polynomial `Y ^ p - Y - f(x)` is irreducible over `k(x)` when `p ∤ deg f`. -/
theorem irreducible_equationPolynomial (hf : ¬ p ∣ f.natDegree) :
    Irreducible (equationPolynomial k p f) :=
  ArtinSchreier.irreducible_X_pow_sub_X_sub_C p (ne_pow_sub_self k p hf)

variable [hf : Fact (¬ p ∣ f.natDegree)]

/-- Irreducibility supplies the field structure on `FunctionField k p f`. -/
instance instFactIrreducibleEquationPolynomial : Fact (Irreducible (equationPolynomial k p f)) :=
  ⟨irreducible_equationPolynomial k p hf.out⟩

/-- The function field is generated by `y` over `k(x)`. -/
theorem adjoin_genY_eq_top : (RatFunc k)⟮genY k p f⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top (equationPolynomial k p f)

/-- The function field has degree `p` over `k(x)`. -/
theorem finrank_eq : Module.finrank (RatFunc k) (FunctionField k p f) = p :=
  ArtinSchreier.finrank_eq (genY_pow_sub_genY k p f) (adjoin_genY_eq_top k p f)
    (ne_pow_sub_self k p hf.out)

/-- The function field is finite-dimensional over `k(x)`. -/
instance instFiniteDimensionalRatFunc : FiniteDimensional (RatFunc k) (FunctionField k p f) :=
  Module.finite_of_finrank_pos (by rw [finrank_eq]; exact (Fact.out : p.Prime).pos)

/-- The function field is Galois over `k(x)`. -/
instance instIsGaloisRatFunc : IsGalois (RatFunc k) (FunctionField k p f) :=
  ArtinSchreier.isGalois (genY_pow_sub_genY k p f) (adjoin_genY_eq_top k p f)

/-- The function field is separable over `k(x)`. -/
instance instIsSeparableRatFunc : Algebra.IsSeparable (RatFunc k) (FunctionField k p f) :=
  inferInstance

/-- `FunctionField k p f` is an algebraic function field over `k`. -/
theorem isFunctionField : IsFunctionField k (FunctionField k p f) :=
  isFunctionField_iff_functionField.mpr inferInstance

/-- **The exact constant field of `y ^ p - y = f(x)` is `k`**: the pole at infinity is totally
ramified. -/
theorem isIntegrallyClosedIn : IsIntegrallyClosedIn k (FunctionField k p f) :=
  isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole
    (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc p (adjoin_genY_eq_top k p f)
    (genY_pow_sub_genY k p f) (Place.infty k) ⟨0, reduced_pole k p hf.out⟩

/-- The coordinate `x = genX k p f` is transcendental over `k`. -/
theorem transcendental_genX : Transcendental k (genX k p f) := by
  rw [genX_def]
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) (FunctionField k p f))).mpr
    RatFunc.transcendental_X

/-- The function field is separable over `k(x)` (making `x` a separating element). -/
instance instIsSeparableAdjoinGenX : Algebra.IsSeparable k⟮genX k p f⟯ (FunctionField k p f) := by
  rw [genX_def]
  exact (isSeparable_adjoin_algebraMap_X_iff (k := k) (F := FunctionField k p f)).mpr inferInstance

/-- The coordinate `x` is nonzero. -/
theorem genX_ne_zero : genX k p f ≠ 0 :=
  (transcendental_genX k p f).ne_zero

/-! ### 2. Ramification, valuations, different, genus, and `div(dx)` -/

section Ramification

variable {k p f} {P : Place k (FunctionField k p f)}

/-- A place over infinity has ramification index `p`. -/
private theorem ramificationIdx_eq_of_restrict_eq_infty
    (hP : P.restrict k (RatFunc k) = Place.infty k) :
    Place.ramificationIdx (RatFunc k) P = p :=
  Place.ramificationIdx_eq_of_exists_reduced_artinSchreier_pole k (RatFunc k) p
    (adjoin_genY_eq_top k p f) (genY_pow_sub_genY k p f)
    (by rw [hP]; exact ⟨0, reduced_pole k p hf.out⟩)

/-- A place over infinity is wild. -/
private theorem isWild_of_restrict_eq_infty (hP : P.restrict k (RatFunc k) = Place.infty k) :
    Place.IsWild k (RatFunc k) P :=
  Place.isWild_of_exists_reduced_artinSchreier_pole k (RatFunc k) p
    (genY_pow_sub_genY k p f)
    (by rw [hP]; exact ⟨0, reduced_pole k p hf.out⟩)

/-- A place over infinity has different exponent `(p - 1) * (f.natDegree + 1)`. -/
private theorem differentExponent_eq_of_restrict_eq_infty
    (hP : P.restrict k (RatFunc k) = Place.infty k) :
    Place.differentExponent k (RatFunc k) P = (p - 1) * (f.natDegree + 1) :=
  Place.differentExponent_eq_of_sub_pow_sub_self_ord_eq_neg k (RatFunc k)
    (IsFunctionField.ratFunc k) (isFunctionField k p f) p f.natDegree
    (adjoin_genY_eq_top k p f) (genY_pow_sub_genY k p f) (w := 0)
    (by rw [hP]; exact ord_infty_sub k p f)
    (by rw [hP]; exact (reduced_pole k p hf.out).2)

variable (k p f) in
/-- **There is a unique place over infinity, and it has degree one.** -/
theorem existsUnique_restrict_eq_infty :
    ∃ P : Place k (FunctionField k p f), P.restrict k (RatFunc k) = Place.infty k ∧
      P.degree = 1 ∧ ∀ Q : Place k (FunctionField k p f),
        Q.restrict k (RatFunc k) = Place.infty k → Q = P := by
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc k) (isFunctionField k p f) (Place.infty k)
  have hP : P.restrict k (RatFunc k) = Place.infty k := hP
  have htot : Place.IsTotallyRamified (RatFunc k) P := by
    rw [Place.isTotallyRamified_iff, ramificationIdx_eq_of_restrict_eq_infty hP, finrank_eq]
  refine ⟨P, hP, ?_, fun Q hQ ↦ Place.eq_of_isTotallyRamified k (RatFunc k) htot
    (hQ.trans hP.symm)⟩
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hP,
    Place.degree_infty, Place.relativeDegree_eq_one_of_isTotallyRamified k (RatFunc k) htot]

end Ramification

/-- The unique place `P_∞` of `y ^ p - y = f(x)` lying above `Place.infty k`. -/
def inftyPlace : Place k (FunctionField k p f) :=
  (existsUnique_restrict_eq_infty k p f).choose

/-- `P_∞` restricts to `Place.infty k` on `k(x)`. -/
@[simp, grind =]
theorem restrict_inftyPlace :
    (inftyPlace k p f).restrict k (RatFunc k) = Place.infty k :=
  (existsUnique_restrict_eq_infty k p f).choose_spec.1

/-- The place at infinity `P_∞` has degree `1`. -/
@[simp, grind =]
theorem degree_inftyPlace : (inftyPlace k p f).degree = 1 :=
  (existsUnique_restrict_eq_infty k p f).choose_spec.2.1

/-- A place equals `P_∞` if and only if it restricts to `Place.infty k`. -/
theorem eq_inftyPlace_iff {P : Place k (FunctionField k p f)} :
    P = inftyPlace k p f ↔ P.restrict k (RatFunc k) = Place.infty k :=
  ⟨fun h ↦ h ▸ restrict_inftyPlace k p f,
    (existsUnique_restrict_eq_infty k p f).choose_spec.2.2 P⟩

/-- `P_∞` is totally ramified over `k(x)`: its ramification index is `p`. -/
theorem ramificationIdx_inftyPlace :
    Place.ramificationIdx (RatFunc k) (inftyPlace k p f) = p :=
  ramificationIdx_eq_of_restrict_eq_infty (restrict_inftyPlace k p f)

/-- `P_∞` is wildly ramified over `k(x)`. -/
theorem isWild_inftyPlace :
    Place.IsWild k (RatFunc k) (inftyPlace k p f) :=
  isWild_of_restrict_eq_infty (restrict_inftyPlace k p f)

/-- The different exponent at `P_∞` is `(p - 1) * (f.natDegree + 1)`. -/
theorem differentExponent_inftyPlace :
    Place.differentExponent k (RatFunc k) (inftyPlace k p f) =
      (p - 1) * (f.natDegree + 1) :=
  differentExponent_eq_of_restrict_eq_infty (restrict_inftyPlace k p f)

/-- Every place other than `P_∞` is unramified over `k(x)`. -/
theorem ramificationIdx_eq_one_of_ne_inftyPlace {P : Place k (FunctionField k p f)}
    (hP : P ≠ inftyPlace k p f) :
    Place.ramificationIdx (RatFunc k) P = 1 :=
  Place.ramificationIdx_eq_one_of_exists_sub_pow_sub_self_mem_integers k (RatFunc k) p
    (adjoin_genY_eq_top k p f) (genY_pow_sub_genY k p f)
    ⟨0, algebraMap_mem_integers k p f (mt (eq_inftyPlace_iff k p f).mpr hP)⟩

/-- The different exponent vanishes at every place other than `P_∞`. -/
theorem differentExponent_eq_zero_of_ne_inftyPlace {P : Place k (FunctionField k p f)}
    (hP : P ≠ inftyPlace k p f) :
    Place.differentExponent k (RatFunc k) P = 0 :=
  Place.differentExponent_eq_zero_of_exists_sub_pow_sub_self_mem_integers k (RatFunc k) p
    (adjoin_genY_eq_top k p f) (genY_pow_sub_genY k p f)
    ⟨0, algebraMap_mem_integers k p f (mt (eq_inftyPlace_iff k p f).mpr hP)⟩

/-- **The different divisor of `F / k(x)` is `(p - 1) * (deg f + 1) • P_∞`.** -/
theorem different_eq :
    Divisor.different k (FunctionField k p f) (IsFunctionField.ratFunc k) =
      (((p - 1) * (f.natDegree + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint (inftyPlace k p f) := by
  refine WeilDivisor.ext fun R ↦ ?_
  rw [Divisor.coeff_different, WeilDivisor.coeff_zsmul]
  rcases eq_or_ne R (inftyPlace k p f) with rfl | hR
  · rw [WeilDivisor.coeff_ofPoint_self, differentExponent_inftyPlace, mul_one]
  · rw [differentExponent_eq_zero_of_ne_inftyPlace k p f hR,
      WeilDivisor.coeff_ofPoint_of_ne hR, mul_zero, Nat.cast_zero]

/-- **Exact pole order of `x` at `P_∞`**: `ord_{P_∞}(x) = -p`. -/
@[simp, grind =]
theorem ord_inftyPlace_genX : (inftyPlace k p f).ord (genX k p f) = -(p : ℤ) := by
  rw [genX_def, Place.ord_algebraMap_restrict k (RatFunc k), ramificationIdx_inftyPlace,
    restrict_inftyPlace, Place.ord_infty, RatFunc.intDegree_X]
  ring

/-- **Exact pole order of `y` at `P_∞`**: `ord_{P_∞}(y) = -deg f`. -/
@[simp, grind =]
theorem ord_inftyPlace_genY : (inftyPlace k p f).ord (genY k p f) = -(f.natDegree : ℤ) := by
  have hp_prime : p.Prime := Fact.out
  have hord_f : ((inftyPlace k p f).restrict k (RatFunc k)).ord (algebraMap k[X] (RatFunc k) f) =
      -(f.natDegree : ℤ) := by
    rw [restrict_inftyPlace, Place.ord_infty, RatFunc.intDegree_polynomial]
  have hneg : ((inftyPlace k p f).restrict k (RatFunc k)).ord (algebraMap k[X] (RatFunc k) f) <
      0 := by
    rw [hord_f]
    have := natDegree_pos_of_not_dvd hf.out
    omega
  have hcop : Int.gcd p (((inftyPlace k p f).restrict k (RatFunc k)).ord
      (algebraMap k[X] (RatFunc k) f)) = 1 := by
    rw [hord_f]
    refine Int.isCoprime_iff_gcd_eq_one.mp
      ((Nat.prime_iff_prime_int.mp hp_prime).coprime_iff_not_dvd.mpr ?_)
    intro h
    exact hf.out (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))
  rw [Place.ord_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k (RatFunc k) hp_prime.one_lt
    (adjoin_genY_eq_top k p f) (genY_pow_sub_genY k p f) hneg hcop, hord_f]

/-- The coordinate `y` is nonzero. -/
theorem genY_ne_zero : genY k p f ≠ 0 := by
  intro h
  have hord := ord_inftyPlace_genY k p f
  rw [h, Place.ord_zero] at hord
  have := natDegree_pos_of_not_dvd hf.out
  omega

/-- At every place other than `P_∞`, the coordinate `x` is regular. -/
theorem genX_mem_integers_of_ne_inftyPlace {P : Place k (FunctionField k p f)}
    (hP : P ≠ inftyPlace k p f) :
    genX k p f ∈ P.integers := by
  rw [genX_def]
  have hne : P.restrict k (RatFunc k) ≠ Place.infty k := mt (eq_inftyPlace_iff k p f).mpr hP
  exact (Place.mem_integers_restrict_iff k (RatFunc k) P RatFunc.X).mp
    (not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hne))

/-- At every place other than `P_∞`, the coordinate `y` is regular. -/
theorem genY_mem_integers_of_ne_inftyPlace {P : Place k (FunctionField k p f)}
    (hP : P ≠ inftyPlace k p f) :
    genY k p f ∈ P.integers := by
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hf_int : algebraMap k[X] (RatFunc k) f ∈ (P.restrict k (RatFunc k)).integers := by
    have h := algebraMap_mem_integers k p f (mt (eq_inftyPlace_iff k p f).mpr hP)
    rwa [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, sub_zero] at h
  have hsub_int : genY k p f ^ p - genY k p f ∈ P.integers := by
    rw [genY_pow_sub_genY]
    exact (Place.mem_integers_restrict_iff k (RatFunc k) P _).mp hf_int
  rw [Place.mem_integers_iff_ord_nonneg] at hsub_int ⊢
  by_contra hlt
  push Not at hlt
  have hneg : P.valuation.ord (genY k p f ^ p - genY k p f) < 0 :=
    (P.valuation.ord_pow_sub_self_neg_iff hp_gt (genY k p f)).mpr
      (by simpa only [Valuation.ord_def, ← Place.ord_def] using hlt)
  rw [Valuation.ord_def, ← Place.ord_def] at hneg
  omega

/-- **The genus formula (doubled)**: `2 * g = (p - 1) * (deg f - 1)`. -/
theorem two_mul_genus :
    2 * genus k (FunctionField k p f) = (p - 1) * (f.natDegree - 1) := by
  have h := two_mul_genus_eq_of_exists_reduced_artinSchreier_pole_ratFunc p
    (adjoin_genY_eq_top k p f) (genY_pow_sub_genY k p f) (Place.infty k) f.natDegree
    ⟨0, ord_infty_sub k p f⟩ hf.out fun Q hQ ↦ ⟨0, algebraMap_mem_integers k p f hQ⟩
  rw [Place.degree_infty] at h
  have hp := (Fact.out : p.Prime).one_le
  have hd : 1 ≤ f.natDegree := natDegree_pos_of_not_dvd hf.out
  zify [hp, hd]
  linear_combination h

/-- **The genus formula**: `g = (p - 1) * (deg f - 1) / 2`. -/
theorem genus_eq :
    genus k (FunctionField k p f) = (p - 1) * (f.natDegree - 1) / 2 := by
  have h := two_mul_genus k p f
  omega

/-- The algebra structure on `FunctionField k p f` induced by the transcendental element `genX`
coincides with the canonical `RatFunc k`-algebra structure. -/
private theorem ratFuncAlgebraOfTranscendental_genX_eq :
    ratFuncAlgebraOfTranscendental (transcendental_genX k p f) =
      (inferInstance : Algebra (RatFunc k) (FunctionField k p f)) := by
  apply Algebra.algebra_ext
  intro r
  rw [algebraMap_ratFuncAlgebraOfTranscendental_apply]
  exact coe_algEquivOfTranscendental_algebraMap_X_apply r

/-- `Divisor.different` over `RatFunc k` depends only on the `RatFunc k`-algebra structure. -/
private theorem different_ratFunc_eq_of_algebra_eq {k' F : Type*} [Field k'] [Field F]
    [Algebra k' F] {alg₁ alg₂ : Algebra (RatFunc k') F} (halg : alg₁ = alg₂)
    (h1 : let _ := alg₁; IsScalarTower k' (RatFunc k') F)
    (h2 : let _ := alg₁; FiniteDimensional (RatFunc k') F)
    (h3 : let _ := alg₁; Algebra.IsSeparable (RatFunc k') F)
    (h1' : let _ := alg₂; IsScalarTower k' (RatFunc k') F)
    (h2' : let _ := alg₂; FiniteDimensional (RatFunc k') F)
    (h3' : let _ := alg₂; Algebra.IsSeparable (RatFunc k') F) :
    (let _ := alg₁; let _ := h1; let _ := h2; let _ := h3
      Divisor.different k' F (IsFunctionField.ratFunc k')) =
    (let _ := alg₂; let _ := h1'; let _ := h2'; let _ := h3'
      Divisor.different k' F (IsFunctionField.ratFunc k')) := by
  subst halg
  rfl

/-- **The divisor of `dx` is `(2g - 2) • P_∞`** (Stichtenoth, Proposition 6.4.1). -/
theorem weilDifferentialDivisor_dx :
    weilDifferentialDivisor (isFunctionField k p f) (isIntegrallyClosedIn k p f)
        (weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f)).property
        (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField k p f)
          (transcendental_genX k p f)) =
      (2 * (genus k (FunctionField k p f) : ℤ) - 2) • WeilDivisor.ofPoint (inftyPlace k p f) := by
  have hdiv := weilDifferentialDivisor_weilDifferentialOfSeparating
    (isFunctionField k p f) (isIntegrallyClosedIn k p f) (transcendental_genX k p f)
  have hdiff_eq :
      (let _ := ratFuncAlgebraOfTranscendental (transcendental_genX k p f)
       let _ := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_genX k p f)
       let _ := isFunctionField_iff_functionField.mp (isFunctionField k p f)
       let _ := isSeparable_ratFuncAlgebraOfTranscendental (transcendental_genX k p f)
       Divisor.different k (FunctionField k p f) (IsFunctionField.ratFunc k)) =
      Divisor.different k (FunctionField k p f) (IsFunctionField.ratFunc k) :=
    different_ratFunc_eq_of_algebra_eq (ratFuncAlgebraOfTranscendental_genX_eq k p f)
      (isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_genX k p f))
      (let _ := ratFuncAlgebraOfTranscendental (transcendental_genX k p f)
       let _ := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_genX k p f)
       isFunctionField_iff_functionField.mp (isFunctionField k p f))
      (isSeparable_ratFuncAlgebraOfTranscendental (transcendental_genX k p f))
      inferInstance inferInstance inferInstance
  rw [hdiff_eq, different_eq k p f] at hdiv
  have hpoles : Divisor.poles (isFunctionField k p f)
      (Units.mk0 (genX k p f) (transcendental_genX k p f).ne_zero) =
      (p : ℤ) • WeilDivisor.ofPoint (inftyPlace k p f) :=
    Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (isFunctionField k p f)
      (ord_inftyPlace_genX k p f) fun Q hQ ↦
        (Place.mem_integers_iff_ord_nonneg Q).mp (genX_mem_integers_of_ne_inftyPlace k p f hQ)
  rw [hpoles, smul_smul, ← add_smul] at hdiv
  rw [hdiv]
  congr 1
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hd : 1 ≤ f.natDegree := natDegree_pos_of_not_dvd hf.out
  have hg : (2 * (genus k (FunctionField k p f) : ℤ)) =
      ((p : ℤ) - 1) * ((f.natDegree : ℤ) - 1) := by
    have h2g := two_mul_genus k p f
    zify [hp, hd] at h2g
    exact h2g
  push_cast [hp]
  linarith

/-- The divisor of `dx`, written explicitly in terms of `p` and `f.natDegree`. -/
theorem weilDifferentialDivisor_dx_eq_natDegree :
    weilDifferentialDivisor (isFunctionField k p f) (isIntegrallyClosedIn k p f)
        (weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f)).property
        (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField k p f)
          (transcendental_genX k p f)) =
      (((p - 1) * (f.natDegree - 1) : ℕ) - 2 : ℤ) • WeilDivisor.ofPoint (inftyPlace k p f) := by
  rw [weilDifferentialDivisor_dx, ← two_mul_genus k p f]
  push_cast
  rfl

end Construction

/-! ### 3. Explicit monomial basis of holomorphic differentials -/

section HolomorphicBasis

/-- The finite index set of monomial exponents `(i, j)` such that `x ^ i y ^ j dx` is a
holomorphic differential on `y ^ p - y = f(x)` of degree `d = deg f`. -/
def holomorphicExpFinset (p d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range d ×ˢ Finset.range (p - 1)).filter
    (fun ij ↦ p * ij.1 + d * ij.2 + 2 ≤ (p - 1) * (d - 1))

/-- The defining equation of `holomorphicExpFinset`. -/
theorem holomorphicExpFinset_def (p d : ℕ) :
    holomorphicExpFinset p d =
      (Finset.range d ×ˢ Finset.range (p - 1)).filter
        (fun ij ↦ p * ij.1 + d * ij.2 + 2 ≤ (p - 1) * (d - 1)) :=
  rfl

/-- Characterization of membership in `holomorphicExpFinset p d` for `2 ≤ p`. -/
@[simp, grind =]
theorem mem_holomorphicExpFinset_iff {p d : ℕ} (hp : 2 ≤ p) {ij : ℕ × ℕ} :
    ij ∈ holomorphicExpFinset p d ↔
      ij.2 ≤ p - 2 ∧ p * ij.1 + d * ij.2 + 2 ≤ (p - 1) * (d - 1) := by
  simp only [holomorphicExpFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hj⟩, hle⟩
    exact ⟨by omega, hle⟩
  · rintro ⟨hj, hle⟩
    refine ⟨⟨?_, by omega⟩, hle⟩
    by_contra hi
    push Not at hi
    have h1 : p * d ≤ p * ij.1 := Nat.mul_le_mul_left p hi
    have h2 : (p - 1) * (d - 1) ≤ p * d := by
      exact Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le d 1)
    omega

/-- **Cardinality of the holomorphic exponent set**: when `p` is prime and `p ∤ d`, the number of
pairs `(i, j)` in `holomorphicExpFinset p d` equals the genus `(p - 1) * (d - 1) / 2`. -/
theorem card_holomorphicExpFinset {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) :
    (holomorphicExpFinset p d).card = (p - 1) * (d - 1) / 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases le_or_gt d 1 with hd1 | hd2
  · have hsub : d - 1 = 0 := by omega
    have hempty : holomorphicExpFinset p d = ∅ := by
      ext ij
      simp [mem_holomorphicExpFinset_iff hp2, hsub]
    simp [hempty, hsub]
  · set B : Finset (ℕ × ℕ) := Finset.range (d - 1) ×ˢ Finset.range (p - 1)
    set H : Finset (ℕ × ℕ) := holomorphicExpFinset p d
    have hH_sub : H ⊆ B := by
      intro ij hij
      rw [mem_holomorphicExpFinset_iff hp2] at hij
      simp only [B, Finset.mem_product, Finset.mem_range]
      refine ⟨?_, by omega⟩
      by_contra hi
      push Not at hi
      have h1 : p * (d - 1) ≤ p * ij.1 := Nat.mul_le_mul_left p hi
      have h2 : (p - 1) * (d - 1) + (d - 1) = p * (d - 1) := by
        calc (p - 1) * (d - 1) + (d - 1) = (p - 1 + 1) * (d - 1) := by ring
          _ = p * (d - 1) := by rw [Nat.sub_add_cancel hp.one_le]
      omega
    -- No pair `(i, j) ∈ B` can hit the exact midpoint `p * i + d * j = (p - 1) * (d - 1) - 1`.
    have hno_mid : ∀ ij ∈ B, p * ij.1 + d * ij.2 + 1 ≠ (p - 1) * (d - 1) := by
      intro ij hij heq
      simp only [B, Finset.mem_product, Finset.mem_range] at hij
      have hmul : d * (ij.2 + 1) = p * (d - 1 - ij.1) := by
        zify [hp.one_le, (by omega : 1 ≤ d), (by omega : ij.1 ≤ d - 1)] at heq ⊢
        linarith
      have hdvd : p ∣ d * (ij.2 + 1) := ⟨d - 1 - ij.1, hmul⟩
      rcases hp.dvd_mul.mp hdvd with hpd | hpj
      · exact hd hpd
      · have hle := Nat.le_of_dvd (Nat.succ_pos ij.2) hpj
        omega
    -- The symmetry `(i, j) ↦ (d - 2 - i, p - 2 - j)` bijects `H` onto `B \ H`.
    let ι : ℕ × ℕ → ℕ × ℕ := fun ij ↦ (d - 2 - ij.1, p - 2 - ij.2)
    have hsum_ι : ∀ ij ∈ B,
        (p * ij.1 + d * ij.2) + (p * (ι ij).1 + d * (ι ij).2) =
          2 * ((p - 1) * (d - 1)) - 2 := by
      intro ij hij
      simp only [B, Finset.mem_product, Finset.mem_range] at hij
      have h1 : 1 ≤ (p - 1) * (d - 1) := Nat.mul_pos (by omega) (by omega)
      zify [hp.one_le, (by omega : 1 ≤ d), (by omega : 2 ≤ p), (by omega : 2 ≤ d),
        (by omega : ij.1 ≤ d - 2), (by omega : ij.2 ≤ p - 2),
        (by omega : 2 ≤ 2 * ((p - 1) * (d - 1)))]
      simp only [ι]
      zify [(by omega : ij.1 ≤ d - 2), (by omega : ij.2 ≤ p - 2),
        (by omega : 2 ≤ d), (by omega : 2 ≤ p)]
      ring
    have hι_mem_B : ∀ ij ∈ B, ι ij ∈ B := by
      intro ij hij
      simp only [B, Finset.mem_product, Finset.mem_range] at hij ⊢
      dsimp only [ι]
      exact ⟨by omega, by omega⟩
    have hι_invol : ∀ ij ∈ B, ι (ι ij) = ij := by
      intro ij hij
      simp only [B, Finset.mem_product, Finset.mem_range] at hij
      ext <;> dsimp only [ι] <;> omega
    have hcard_eq : H.card = (B \ H).card := by
      refine Finset.card_bij (fun ij _ ↦ ι ij) ?_ ?_ ?_
      · intro ij hij
        have hijB := hH_sub hij
        rw [Finset.mem_sdiff]
        refine ⟨hι_mem_B ij hijB, fun hmem ↦ ?_⟩
        rw [mem_holomorphicExpFinset_iff hp2] at hij hmem
        have hs := hsum_ι ij hijB
        omega
      · intro a ha b hb hab
        have h1 := congrArg ι hab
        rw [hι_invol a (hH_sub ha), hι_invol b (hH_sub hb)] at h1
        exact h1
      · intro ij hij
        rw [Finset.mem_sdiff] at hij
        refine ⟨ι ij, ?_, hι_invol ij hij.1⟩
        rw [mem_holomorphicExpFinset_iff hp2]
        have hιB := hι_mem_B ij hij.1
        simp only [B, Finset.mem_product, Finset.mem_range] at hιB hij
        have hnot : ¬ (p * ij.1 + d * ij.2 + 2 ≤ (p - 1) * (d - 1)) := by
          intro hle
          exact hij.2 ((mem_holomorphicExpFinset_iff hp2).mpr ⟨by omega, hle⟩)
        have hnm := hno_mid ij (by simp only [B, Finset.mem_product, Finset.mem_range]; exact hij.1)
        have hs := hsum_ι ij (by simp only [B, Finset.mem_product, Finset.mem_range]; exact hij.1)
        have hpos : 1 ≤ (p - 1) * (d - 1) := Nat.mul_pos (by omega) (by omega)
        exact ⟨by omega, by omega⟩
    have hBcard : B.card = (p - 1) * (d - 1) := by
      simp only [B, Finset.card_product, Finset.card_range]
      ring
    have hadd := Finset.card_sdiff_add_card_eq_card hH_sub
    omega

variable (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable (f : k[X]) [hf : Fact (¬ p ∣ f.natDegree)]

/-- The monomial Weil differential `x ^ i y ^ j dx` in
`weilDifferentialSpace k (FunctionField k p f)`. -/
def monomialWeilDiff (ij : ℕ × ℕ) : ↥(weilDifferentialSpace k (FunctionField k p f)) :=
  let _ := weilDifferentialSpaceModule (isFunctionField k p f)
  ((genX k p f) ^ ij.1 * (genY k p f) ^ ij.2) •
    weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f)

/-- The defining equation of `monomialWeilDiff` as a repartition dual. -/
theorem monomialWeilDiff_def (ij : ℕ × ℕ) :
    (monomialWeilDiff k p f ij : Module.Dual k ↥(repartitionSpace k (FunctionField k p f))) =
      repartitionDualMul (isFunctionField k p f) ((genX k p f) ^ ij.1 * (genY k p f) ^ ij.2)
        (weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f)) :=
  coe_weilDifferentialSpaceModule_smul (isFunctionField k p f) _ _

/-- Every monomial differential `x ^ i y ^ j dx` is nonzero. -/
theorem monomialWeilDiff_ne_zero (ij : ℕ × ℕ) :
    (monomialWeilDiff k p f ij :
      Module.Dual k ↥(repartitionSpace k (FunctionField k p f))) ≠ 0 := by
  rw [monomialWeilDiff_def]
  have hxy : (genX k p f) ^ ij.1 * (genY k p f) ^ ij.2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (genX_ne_zero k p f)) (pow_ne_zero _ (genY_ne_zero k p f))
  exact repartitionDualMul_ne_zero (isFunctionField k p f) hxy
    (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField k p f) (transcendental_genX k p f))

/-- Exact order of `x ^ i y ^ j dx` at `P_∞`: `(2g - 2) - (p * i + deg f * j)`. -/
theorem weilDifferentialOrder_monomialWeilDiff_inftyPlace (ij : ℕ × ℕ) :
    weilDifferentialOrder (isFunctionField k p f) (isIntegrallyClosedIn k p f)
        (monomialWeilDiff k p f ij).property (monomialWeilDiff_ne_zero k p f ij)
          (inftyPlace k p f) =
      (2 * (genus k (FunctionField k p f) : ℤ) - 2) -
        ((p * ij.1 + f.natDegree * ij.2 : ℕ) : ℤ) := by
  rw [weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul (isFunctionField k p f)
      (isIntegrallyClosedIn k p f) (monomialWeilDiff k p f ij).property
      (monomialWeilDiff_ne_zero k p f ij)
      (weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f)).property
      (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField k p f) (transcendental_genX k p f))
      (monomialWeilDiff_def k p f ij)]
  rw [← coeff_weilDifferentialDivisor, weilDifferentialDivisor_dx, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_self, mul_one,
    (inftyPlace k p f).ord_mul (pow_ne_zero _ (genX_ne_zero k p f))
      (pow_ne_zero _ (genY_ne_zero k p f)),
    Place.ord_pow, Place.ord_pow, ord_inftyPlace_genX, ord_inftyPlace_genY]
  push_cast
  ring

/-- Away from `P_∞`, every monomial differential `x ^ i y ^ j dx` has nonnegative order. -/
theorem weilDifferentialOrder_monomialWeilDiff_nonneg_of_ne_inftyPlace (ij : ℕ × ℕ)
    {P : Place k (FunctionField k p f)} (hP : P ≠ inftyPlace k p f) :
    0 ≤ weilDifferentialOrder (isFunctionField k p f) (isIntegrallyClosedIn k p f)
      (monomialWeilDiff k p f ij).property (monomialWeilDiff_ne_zero k p f ij) P := by
  rw [weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul (isFunctionField k p f)
      (isIntegrallyClosedIn k p f) (monomialWeilDiff k p f ij).property
      (monomialWeilDiff_ne_zero k p f ij)
      (weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f)).property
      (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField k p f) (transcendental_genX k p f))
      (monomialWeilDiff_def k p f ij)]
  rw [← coeff_weilDifferentialDivisor, weilDifferentialDivisor_dx, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero, add_zero]
  exact (Place.mem_integers_iff_ord_nonneg P).mp
    (mul_mem (pow_mem (genX_mem_integers_of_ne_inftyPlace k p f hP) ij.1)
      (pow_mem (genY_mem_integers_of_ne_inftyPlace k p f hP) ij.2))

/-- `x ^ i y ^ j dx` is holomorphic (in `Ω_F(0)`) if and only if
`p * i + deg f * j + 2 ≤ (p - 1) * (deg f - 1)`. -/
theorem monomialWeilDiff_mem_filtration_zero_iff (ij : ℕ × ℕ) :
    (monomialWeilDiff k p f ij : Module.Dual k ↥(repartitionSpace k (FunctionField k p f))) ∈
        weilDifferentialFiltration (0 : Divisor k (FunctionField k p f)) ↔
      p * ij.1 + f.natDegree * ij.2 + 2 ≤ (p - 1) * (f.natDegree - 1) := by
  rw [mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg
    (isFunctionField k p f) (isIntegrallyClosedIn k p f) (monomialWeilDiff k p f ij).property
    (monomialWeilDiff_ne_zero k p f ij)]
  constructor
  · intro h
    have hinf := h (inftyPlace k p f)
    rw [weilDifferentialOrder_monomialWeilDiff_inftyPlace] at hinf
    have h2g := two_mul_genus k p f
    omega
  · intro hle P
    rcases eq_or_ne P (inftyPlace k p f) with rfl | hP
    · rw [weilDifferentialOrder_monomialWeilDiff_inftyPlace]
      have h2g := two_mul_genus k p f
      omega
    · exact weilDifferentialOrder_monomialWeilDiff_nonneg_of_ne_inftyPlace k p f ij hP

/-- Distinct elements of `holomorphicExpFinset p f.natDegree` give monomials `x ^ i y ^ j` with
pairwise distinct orders at `P_∞`. -/
private theorem injective_ord_inftyPlace_monomial :
    Function.Injective (fun ij : holomorphicExpFinset p f.natDegree ↦
      (inftyPlace k p f).ord ((genX k p f) ^ ij.val.1 * (genY k p f) ^ ij.val.2)) := by
  intro a b hab
  dsimp only at hab
  have hp_prime : p.Prime := Fact.out
  have hord (ij : ℕ × ℕ) :
      (inftyPlace k p f).ord ((genX k p f) ^ ij.1 * (genY k p f) ^ ij.2) =
        -((p * ij.1 + f.natDegree * ij.2 : ℕ) : ℤ) := by
    rw [(inftyPlace k p f).ord_mul (pow_ne_zero _ (genX_ne_zero k p f))
        (pow_ne_zero _ (genY_ne_zero k p f)),
      Place.ord_pow, Place.ord_pow, ord_inftyPlace_genX, ord_inftyPlace_genY]
    push_cast
    ring
  rw [hord, hord, neg_inj, Nat.cast_inj] at hab
  have ha := (mem_holomorphicExpFinset_iff hp_prime.two_le).mp a.property
  have hb := (mem_holomorphicExpFinset_iff hp_prime.two_le).mp b.property
  have hd_pos : 0 < f.natDegree := natDegree_pos_of_not_dvd hf.out
  have hj : a.val.2 = b.val.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul_lt : f.natDegree * a.val.2 < f.natDegree * b.val.2 :=
        Nat.mul_lt_mul_of_pos_left hlt hd_pos
      have hbi : b.val.1 ≤ a.val.1 := by
        have : p * b.val.1 < p * a.val.1 := by omega
        exact (Nat.lt_of_mul_lt_mul_left this).le
      have hdvd : p ∣ f.natDegree * (b.val.2 - a.val.2) := by
        refine ⟨a.val.1 - b.val.1, ?_⟩
        zify [(by omega : a.val.2 ≤ b.val.2), hbi]
        have : (p * a.val.1 + f.natDegree * a.val.2 : ℤ) = p * b.val.1 + f.natDegree * b.val.2 := by
          exact_mod_cast hab
        linarith
      rcases hp_prime.dvd_mul.mp hdvd with hpd | hpj
      · exact hf.out hpd
      · have hle := Nat.le_of_dvd (by omega) hpj
        omega
    · have hmul_lt : f.natDegree * b.val.2 < f.natDegree * a.val.2 :=
        Nat.mul_lt_mul_of_pos_left hgt hd_pos
      have hai : a.val.1 ≤ b.val.1 := by
        have : p * a.val.1 < p * b.val.1 := by omega
        exact (Nat.lt_of_mul_lt_mul_left this).le
      have hdvd : p ∣ f.natDegree * (a.val.2 - b.val.2) := by
        refine ⟨b.val.1 - a.val.1, ?_⟩
        zify [(by omega : b.val.2 ≤ a.val.2), hai]
        have : (p * a.val.1 + f.natDegree * a.val.2 : ℤ) = p * b.val.1 + f.natDegree * b.val.2 := by
          exact_mod_cast hab
        linarith
      rcases hp_prime.dvd_mul.mp hdvd with hpd | hpj
      · exact hf.out hpd
      · have hle := Nat.le_of_dvd (by omega) hpj
        omega
  have hi : a.val.1 = b.val.1 := by
    rw [hj] at hab
    have hmul : p * a.val.1 = p * b.val.1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hp_prime.pos hmul
  exact Subtype.ext (Prod.ext hi hj)

/-- The holomorphic monomial differentials `{x ^ i y ^ j dx | (i, j) ∈ holomorphicExpFinset p d}`
are `k`-linearly independent in `Ω_F(0)`. -/
theorem linearIndependent_holomorphicMonomial :
    LinearIndependent k
      (fun ij : holomorphicExpFinset p f.natDegree ↦
        (⟨(monomialWeilDiff k p f ij.val :
            Module.Dual k ↥(repartitionSpace k (FunctionField k p f))),
          (monomialWeilDiff_mem_filtration_zero_iff k p f ij.val).mpr
            ((mem_holomorphicExpFinset_iff (Fact.out : p.Prime).two_le).mp ij.property).2⟩ :
          ↥(weilDifferentialFiltration (0 : Divisor k (FunctionField k p f))))) := by
  have hind_F : LinearIndependent k
      (fun ij : holomorphicExpFinset p f.natDegree ↦
        (genX k p f) ^ ij.val.1 * (genY k p f) ^ ij.val.2) :=
    Place.linearIndependent_of_injective_ord (P := inftyPlace k p f)
      (fun ij ↦ mul_ne_zero (pow_ne_zero _ (genX_ne_zero k p f))
        (pow_ne_zero _ (genY_ne_zero k p f)))
      (injective_ord_inftyPlace_monomial k p f)
  -- The `k`-linear map `g ↦ g • dx` from `F` to `Dual k (repartitionSpace k F)` is injective.
  set dx : Module.Dual k ↥(repartitionSpace k (FunctionField k p f)) :=
    (weilDifferentialOfSeparating (isFunctionField k p f) (transcendental_genX k p f)).val
  have hdx : dx ≠ 0 :=
    coe_weilDifferentialOfSeparating_ne_zero (isFunctionField k p f) (transcendental_genX k p f)
  let φ : FunctionField k p f →ₗ[k]
      Module.Dual k ↥(repartitionSpace k (FunctionField k p f)) :=
    (LinearMap.applyₗ dx).comp (repartitionDualMul (isFunctionField k p f)).toLinearMap
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    exact repartitionDualMul_ne_zero (isFunctionField k p f) hg0 hdx hg
  have hind_dual : LinearIndependent k
      (fun ij : holomorphicExpFinset p f.natDegree ↦
        (monomialWeilDiff k p f ij.val :
          Module.Dual k ↥(repartitionSpace k (FunctionField k p f)))) := by
    have hfun : (φ ∘ fun ij : holomorphicExpFinset p f.natDegree ↦
        (genX k p f) ^ ij.val.1 * (genY k p f) ^ ij.val.2) =
        (fun ij ↦ (monomialWeilDiff k p f ij.val :
          Module.Dual k ↥(repartitionSpace k (FunctionField k p f)))) :=
      funext fun ij ↦ (monomialWeilDiff_def k p f ij.val).symm
    rw [← hfun]
    exact hind_F.map' φ (LinearMap.ker_eq_bot.mpr hφ_inj)
  exact LinearIndependent.of_comp
    (weilDifferentialFiltration (0 : Divisor k (FunctionField k p f))).subtype hind_dual

/-- **Explicit monomial basis of holomorphic differentials** `Ω_F(0)` on `y ^ p - y = f(x)`:
`{x ^ i y ^ j dx | (i, j) ∈ holomorphicExpFinset p (deg f)}`. -/
def holomorphicMonomialBasis :
    Module.Basis (holomorphicExpFinset p f.natDegree) k
      ↥(weilDifferentialFiltration (0 : Divisor k (FunctionField k p f))) :=
  have _ : FiniteDimensional k
      ↥(weilDifferentialFiltration (0 : Divisor k (FunctionField k p f))) :=
    finiteDimensional_weilDifferentialFiltration (isFunctionField k p f) 0
  basisOfLinearIndependentOfCardEqFinrank' _
    (linearIndependent_holomorphicMonomial k p f)
    (by
      rw [Fintype.card_coe, card_holomorphicExpFinset (Fact.out : p.Prime) hf.out,
        finrank_weilDifferentialFiltration_zero (isFunctionField k p f)
          (isIntegrallyClosedIn k p f),
        genus_eq k p f])

/-- Evaluating `holomorphicMonomialBasis` at `(i, j)` yields `x ^ i y ^ j dx`. -/
@[simp]
theorem coe_holomorphicMonomialBasis_apply (ij : holomorphicExpFinset p f.natDegree) :
    ((holomorphicMonomialBasis k p f ij :
        ↥(weilDifferentialFiltration (0 : Divisor k (FunctionField k p f)))) :
        Module.Dual k ↥(repartitionSpace k (FunctionField k p f))) =
      monomialWeilDiff k p f ij.val := by
  simp [holomorphicMonomialBasis]

end HolomorphicBasis

/-! ### 4. Rational-place count over finite fields -/

section RationalPlaces

/-- Over any field `L` with a `ZMod p`-algebra structure, `∏ t : ZMod p, (X - C (algebraMap t))`
equals `X ^ p - X`. -/
private lemma prod_X_sub_algebraMap_zmod_eq {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] :
    (∏ t : ZMod p, (X - C (algebraMap (ZMod p) L t))) = (X ^ p - X : L[X]) := by
  have hbase : (∏ t : ZMod p, (X - C t : (ZMod p)[X])) = X ^ p - X := by
    have hmonic : (X ^ p - X : (ZMod p)[X]).Monic :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
      have h := FiniteField.roots_X_pow_card_sub_X (ZMod p)
      rwa [ZMod.card p] at h
    have hcard :
        (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
      rw [hroots, ← Finset.card_def, Finset.card_univ, ZMod.card,
        natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
    simpa [hroots] using Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  have hmap := congrArg (Polynomial.map (algebraMap (ZMod p) L)) hbase
  simpa [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] using hmap

/-- The residue of a polynomial `f(x)` at the finite rational place `x = a` is `f(a)`. -/
private lemma residue_algebraMap_adicOfIrreducible_X_sub_C {k : Type*} [Field k] (f : k[X])
    (a : k) (hf_int : algebraMap k[X] (RatFunc k) f ∈
      (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers) :
    IsLocalRing.residue (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers
        ⟨algebraMap k[X] (RatFunc k) f, hf_int⟩ =
      algebraMap k (Place.adicOfIrreducible (irreducible_X_sub_C a)).ResidueField (f.eval a) := by
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hX : (RatFunc.X : RatFunc k) ∈ P.integers := Place.X_mem_integers_adicOfIrreducible _
  let inclAlg : P.integers →ₐ[k] RatFunc k :=
    { toRingHom := P.integers.subtype
      commutes' := fun _ ↦ rfl }
  have hpoly : (⟨algebraMap k[X] (RatFunc k) f, hf_int⟩ : P.integers) =
      Polynomial.aeval (⟨RatFunc.X, hX⟩ : P.integers) f := by
    apply Subtype.ext
    have heq : ((Polynomial.aeval (⟨RatFunc.X, hX⟩ : P.integers) f : P.integers) : RatFunc k) =
        Polynomial.aeval (RatFunc.X : RatFunc k) f := by
      change inclAlg (Polynomial.aeval (⟨RatFunc.X, hX⟩ : P.integers) f) = _
      rw [← Polynomial.aeval_algHom_apply]
      rfl
    rw [heq, RatFunc.aeval_X_left_eq_algebraMap]
  rw [hpoly]
  let resAlg : P.integers →ₐ[k] P.ResidueField :=
    { toRingHom := IsLocalRing.residue P.integers
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField]
        rfl }
  change resAlg (Polynomial.aeval (⟨RatFunc.X, hX⟩ : P.integers) f) = _
  rw [← Polynomial.aeval_algHom_apply]
  have hresX : resAlg ⟨RatFunc.X, hX⟩ = algebraMap k P.ResidueField a :=
    Place.residue_X_adicOfIrreducible_X_sub_C a
  rw [hresX, Polynomial.aeval_algebraMap_apply]
  simp [Polynomial.aeval_def, Polynomial.eval_eq_sum, P]

/-- Splitting of the fibre of degree-1 places over a finite rational place `x = a` of `k(x)`:
when `Tr_{k / ZMod p}(f(a)) = 0` there are `p` rational places above `x = a`; when
`Tr_{k / ZMod p}(f(a)) ≠ 0` there are none. -/
private lemma fibre_degree_one_card_adicOfIrreducible {k : Type*} [Field k] [Finite k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (f : k[X]) [hf : Fact (¬ p ∣ f.natDegree)] (a : k) :
    Nat.card {Q : Place k (FunctionField k p f) //
        Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
        Q.degree = 1} =
      if Algebra.trace (ZMod p) k (f.eval a) = 0 then p else 0 := by
  classical
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hP_ne : P ≠ Place.infty k := Place.adicOfIrreducible_ne_infty _
  have hf_int : algebraMap k[X] (RatFunc k) f ∈ P.integers := by
    have h := algebraMap_mem_integers k p f hP_ne
    rwa [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, sub_zero] at h
  have hmin : (equationPolynomial k p f) = minpoly (RatFunc k) (genY k p f) := by
    have hmonic : (equationPolynomial k p f).Monic := by
      rw [equationPolynomial_def]
      have h : (X + C (algebraMap k[X] (RatFunc k) f) : (RatFunc k)[X]).degree < ↑p := by
        rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt
      convert monic_X_pow_sub h using 1
      ring
    have hroot : Polynomial.aeval (genY k p f) (equationPolynomial k p f) = 0 := by
      rw [genY_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    exact minpoly.eq_of_irreducible_of_monic (irreducible_equationPolynomial k p hf.out)
      hroot hmonic
  let φ : P.integers[X] := X ^ p - X - C ⟨algebraMap k[X] (RatFunc k) f, hf_int⟩
  have hφ_min : φ.map (algebraMap P.integers (RatFunc k)) = minpoly (RatFunc k) (genY k p f) := by
    rw [← hmin, equationPolynomial_def]
    simp [φ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  set σ : k ≃ₐ[k] P.ResidueField :=
    P.residueFieldEquivOfDegreeEqOne (Place.degree_adicOfIrreducible_X_sub_C a)
  have hres : IsLocalRing.residue P.integers ⟨algebraMap k[X] (RatFunc k) f, hf_int⟩ =
      σ (f.eval a) := by
    rw [residue_algebraMap_adicOfIrreducible_X_sub_C f a hf_int,
      Place.residueFieldEquivOfDegreeEqOne_apply]
  have hφ_res : φ.map (IsLocalRing.residue P.integers) = X ^ p - X - C (σ (f.eval a)) := by
    simp [φ, hres, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have _ : FiniteDimensional (ZMod p) k := Module.Finite.of_finite
  let _ : Algebra (ZMod p) P.ResidueField :=
    (σ.toRingHom.comp (algebraMap (ZMod p) k)).toAlgebra
  have _ : CharP P.ResidueField p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) P.ResidueField).injective p
  by_cases htr : Algebra.trace (ZMod p) k (f.eval a) = 0
  · rw [ite_eq_left htr]
    obtain ⟨α, hα⟩ := (exists_pow_sub_self_eq_iff_trace_eq_zero (f.eval a)).mpr htr
    let γ : ZMod p → P.ResidueField[X] :=
      fun t ↦ X - C (σ α + algebraMap (ZMod p) P.ResidueField t)
    have hprod : ∏ t : ZMod p, γ t = φ.map (IsLocalRing.residue P.integers) := by
      rw [hφ_res]
      have hcomp := congrArg (fun q : P.ResidueField[X] ↦ q.comp (X - C (σ α)))
        (prod_X_sub_algebraMap_zmod_eq (p := p) (L := P.ResidueField))
      rw [Polynomial.prod_comp] at hcomp
      have hlhs : (∏ t : ZMod p, (X - C (algebraMap (ZMod p) P.ResidueField t)).comp
          (X - C (σ α))) = ∏ t : ZMod p, γ t := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        simp only [γ, sub_comp, X_comp, C_comp, map_add]
        ring
      have hrhs' : (X ^ p - X : P.ResidueField[X]).comp (X - C (σ α)) =
          X ^ p - X - C (σ (f.eval a)) := by
        simp only [sub_comp, pow_comp, X_comp]
        rw [sub_pow_char, ← C_pow, ← map_pow, ← hα, map_sub, map_sub]
        ring
      rw [← hlhs, hcomp, hrhs']
    obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
      (k' := k) (F' := FunctionField k p f) (IsFunctionField.ratFunc k) P
      (adjoin_genY_eq_top k p f) hφ_min
      (fun t ↦ monic_X_sub_C _) (fun t ↦ irreducible_X_sub_C _)
      (fun t₁ t₂ h ↦ by
        have hc := congrArg (fun q : P.ResidueField[X] ↦ q.coeff 0) h
        simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_inj,
          add_right_inj] at hc
        exact (algebraMap (ZMod p) P.ResidueField).injective hc)
      hprod
    have hdeg_e : ∀ t : ZMod p, (e t).val.degree = 1 := fun t ↦ by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) (e t).val,
        (e t).property, Place.degree_adicOfIrreducible_X_sub_C, he t, natDegree_X_sub_C, mul_one]
    let e' : ZMod p ≃
        {Q : Place k (FunctionField k p f) // Q.restrict k (RatFunc k) = P ∧ Q.degree = 1} :=
      { toFun := fun t ↦ ⟨(e t).val, (e t).property, hdeg_e t⟩
        invFun := fun Q ↦ e.symm ⟨Q.val, Q.property.1⟩
        left_inv := fun t ↦ by simp
        right_inv := fun Q ↦ by
          apply Subtype.ext
          change (e (e.symm ⟨Q.val, Q.property.1⟩)).val = Q.val
          rw [e.apply_symm_apply] }
    rw [Nat.card_congr e'.symm, Nat.card_zmod]
  · rw [ite_eq_right htr]
    have hno_root : ∀ w : P.ResidueField, w ^ p - w ≠ σ (f.eval a) := by
      intro w hw
      have hpre : (σ.symm w) ^ p - σ.symm w = f.eval a := by
        apply σ.injective
        rw [map_sub, map_pow, AlgEquiv.apply_symm_apply, hw]
      exact htr ((exists_pow_sub_self_eq_iff_trace_eq_zero (f.eval a)).mp ⟨σ.symm w, hpre⟩)
    have hirr_res : Irreducible (X ^ p - X - C (σ (f.eval a)) : P.ResidueField[X]) :=
      ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hno_root
    have hmonic_res : (X ^ p - X - C (σ (f.eval a)) : P.ResidueField[X]).Monic := by
      have h : (X + C (σ (f.eval a)) : P.ResidueField[X]).degree < ↑p := by
        rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt
      convert monic_X_pow_sub h using 1
      ring
    have hdeg_res : (X ^ p - X - C (σ (f.eval a)) : P.ResidueField[X]).natDegree = p := by
      rw [natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
    obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
      (k' := k) (F' := FunctionField k p f) (IsFunctionField.ratFunc k) P
      (adjoin_genY_eq_top k p f) hφ_min
      (ι := Unit) (γ := fun _ ↦ X ^ p - X - C (σ (f.eval a)))
      (fun _ ↦ hmonic_res) (fun _ ↦ hirr_res) (fun _ _ _ ↦ rfl) (by simp [hφ_res])
    have hempty : IsEmpty
        {Q : Place k (FunctionField k p f) // Q.restrict k (RatFunc k) = P ∧ Q.degree = 1} := by
      refine ⟨fun Q ↦ ?_⟩
      have hQeq : Q.val = (e ()).val := by
        have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨Q.val, Q.property.1⟩)
        have h2 : e.symm ⟨Q.val, Q.property.1⟩ = () := rfl
        rw [h2] at h1
        exact h1.symm
      have hdegQ : Q.val.degree = p := by
        rw [hQeq, Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) (e ()).val,
          (e ()).property, Place.degree_adicOfIrreducible_X_sub_C, he (), hdeg_res, one_mul]
      have hp1 := (Fact.out : p.Prime).one_lt
      omega
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

variable {k : Type*} [Field k] [Fintype k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable (f : k[X]) [hf : Fact (¬ p ∣ f.natDegree)]

/-- **Rational-place count for `y ^ p - y = f(x)` over a finite field `k`**: the number of
degree-1 places of `FunctionField k p f` equals
`1 + p * #{x ∈ k | Tr_{k / ZMod p}(f(x)) = 0}`. -/
theorem natCard_degree_one_places :
    Nat.card {P : Place k (FunctionField k p f) // P.degree = 1} =
      1 + p * (Finset.univ.filter (fun x : k ↦ Algebra.trace (ZMod p) k (f.eval x) = 0)).card := by
  classical
  -- Partition `{Q // Q.degree = 1}` by the restricted place `Q.restrict k (RatFunc k)`, which
  -- must also have degree 1 and hence corresponds to `Option k` via `Place.ratFuncDegreeOneEquiv`.
  have hdeg_rest : ∀ Q : {P : Place k (FunctionField k p f) // P.degree = 1},
      (Q.val.restrict k (RatFunc k)).degree = 1 := fun Q ↦ by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) Q.val
    rw [Q.property] at hmul
    exact (mul_eq_one.mp hmul.symm).1
  let fiber (o : Option k) :=
    {Q : Place k (FunctionField k p f) //
      Q.restrict k (RatFunc k) = (Place.ratFuncDegreeOneEquiv k o).val ∧ Q.degree = 1}
  let partitionEquiv : (Σ o : Option k, fiber o) ≃
      {P : Place k (FunctionField k p f) // P.degree = 1} :=
    Equiv.ofBijective (fun x ↦ ⟨x.2.val, x.2.property.2⟩)
      ⟨fun ⟨o₁, Q₁⟩ ⟨o₂, Q₂⟩ h ↦ by
          have hQ : Q₁.val = Q₂.val := congrArg Subtype.val h
          have ho : o₁ = o₂ := by
            apply (Place.ratFuncDegreeOneEquiv k).injective
            apply Subtype.ext
            rw [← Q₁.property.1, ← Q₂.property.1, hQ]
          subst ho
          exact congrArg (Sigma.mk o₁) (Subtype.ext hQ),
       fun Q ↦ ⟨⟨(Place.ratFuncDegreeOneEquiv k).symm ⟨Q.val.restrict k (RatFunc k), hdeg_rest Q⟩,
          ⟨Q.val, by simp, Q.property⟩⟩, rfl⟩⟩
  -- Every fibre is finite.
  have hfin_fiber : ∀ o : Option k, Finite (fiber o) := fun o ↦ by
    have hfin_res : Finite {Q : Place k (FunctionField k p f) //
        Q.restrict k (RatFunc k) = (Place.ratFuncDegreeOneEquiv k o).val} :=
      Set.finite_coe_iff.mpr
        (Place.finite_setOf_restrict_eq (k' := k) (F' := FunctionField k p f) k (RatFunc k) _)
    refine Finite.of_injective (fun Q : fiber o ↦ (⟨Q.val, Q.property.1⟩ :
      {Q : Place k (FunctionField k p f) //
        Q.restrict k (RatFunc k) = (Place.ratFuncDegreeOneEquiv k o).val})) ?_
    rintro ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ h
    exact Subtype.ext (by simpa using h)
  rw [Nat.card_congr partitionEquiv.symm, Nat.card_sigma]
  rw [Fintype.sum_option]
  -- Evaluate the `none` (infinity) fibre.
  have hinf_card : Nat.card (fiber none) = 1 := by
    have _ : Unique (fiber none) :=
      { default := ⟨inftyPlace k p f, by simp, degree_inftyPlace k p f⟩
        uniq := fun Q ↦ Subtype.ext ((eq_inftyPlace_iff k p f).mpr (by simpa using Q.property.1)) }
    exact Nat.card_unique
  rw [hinf_card]
  congr 1
  calc
    ∑ a : k, Nat.card (fiber (some a))
        = ∑ a : k, if Algebra.trace (ZMod p) k (f.eval a) = 0 then p else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hfiber_eq : fiber (some a) =
              {Q : Place k (FunctionField k p f) //
                Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
                Q.degree = 1} := by
            simp only [fiber, Place.ratFuncDegreeOneEquiv_some]
          rw [hfiber_eq]
          exact fibre_degree_one_card_adicOfIrreducible f a
    _ = p * (Finset.univ.filter (fun x : k ↦ Algebra.trace (ZMod p) k (f.eval x) = 0)).card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            mul_comm]

end RationalPlaces

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Multi-term witness polynomial `f(X) = X ^ 4 + X ^ 2 + 1` over `ZMod 3`. -/
def witnessPoly : (ZMod 3)[X] := X ^ 4 + X ^ 2 + 1

/-- The defining equation of `witnessPoly`. -/
theorem witnessPoly_def : witnessPoly = X ^ 4 + X ^ 2 + 1 := rfl

private theorem natDegree_witnessPoly : witnessPoly.natDegree = 4 := by
  rw [witnessPoly_def]
  compute_degree!

/-- The degree `4` of `witnessPoly` is not divisible by the characteristic `3`. -/
instance instFactNotDvdWitnessPoly : Fact (¬ 3 ∣ witnessPoly.natDegree) :=
  ⟨by rw [natDegree_witnessPoly]; decide⟩

/-- **Concrete genus witness**: `y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3` has genus `3`. -/
theorem genus_witnessPoly : genus (ZMod 3) (FunctionField (ZMod 3) 3 witnessPoly) = 3 := by
  rw [genus_eq, natDegree_witnessPoly]

/-- **Concrete holomorphic basis cardinality witness**: for `p = 3, d = 4`, there are `3`
holomorphic monomial differentials (`dx, x dx, y dx`). -/
theorem card_holomorphicExpFinset_three_four : (holomorphicExpFinset 3 4).card = 3 := by
  rw [card_holomorphicExpFinset (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 4)]

/-- **Concrete rational-place count witness**: `y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3` has
exactly `7` rational places (namely `P_∞` and `3` places over each of `x = 1, 2`, since
`f(0) = 1 ≠ 0` while `f(1) = f(2) = 0` in `ZMod 3`). -/
theorem natCard_degree_one_places_witnessPoly :
    Nat.card {P : Place (ZMod 3) (FunctionField (ZMod 3) 3 witnessPoly) // P.degree = 1} = 7 := by
  rw [natCard_degree_one_places witnessPoly]
  have hcard : (Finset.univ.filter
      (fun x : ZMod 3 ↦ Algebra.trace (ZMod 3) (ZMod 3) (witnessPoly.eval x) = 0)).card = 2 := by
    have htr : ∀ x : ZMod 3, Algebra.trace (ZMod 3) (ZMod 3) x = x := fun x ↦ by
      simp [Algebra.trace_self]
    simp_rw [htr, witnessPoly_def, eval_add, eval_pow, eval_X, eval_one]
    decide
  rw [hcard]

end Witnesses

end ArtinSchreierPoly

end TauCeti
