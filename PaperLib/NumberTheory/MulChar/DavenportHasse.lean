module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Trace.Basic
import TauCeti.RingTheory.Polynomial.Factors

/-!
# The Davenport–Hasse Relations via Monic Polynomial $L$-Series

Given a finite-dimensional field extension `E / K`, `χ : MulChar K R` lifts along `Algebra.norm K`
to `χ.normLift E : MulChar E R`, and `ψ : AddChar A R` lifts along `Algebra.trace A B` to
`ψ.traceLift B : AddChar B R`. Over a finite field `K`, twisting monic polynomials `f ∈ K[X]` by
`monicPolyWeight χ ψ f = χ((-1) ^ deg f · f(0)) · ψ(-coeff_{deg f - 1}(f))` yields a formal power
series `monicLSeries χ ψ ∈ R⟦X⟧` that collapses to `1 + C (gaussSum χ ψ) * X` when `χ ≠ 1 ∨ ψ ≠ 1`.
Equating its characteristic-free formal logarithmic derivative with the Euler product over monic
irreducibles and partitioning `E` by `minpoly K` proves
`-gaussSum (χ.normLift E) (ψ.traceLift E) = (-gaussSum χ ψ) ^ [E : K]` over any integral domain `R`,
implying the Davenport–Hasse Jacobi sum relation when `ringChar R ≠ ringChar K` and `χ₁ * χ₂ ≠ 1`.

## Main declarations

* `MulChar.normLift`, `MulChar.normLiftMonoidHom`: norm lift of multiplicative characters along a
  finite-dimensional field extension `E / K`, with injectivity, order, and quadraticity invariance.
* `AddChar.traceLift`: trace lift of additive characters along an algebra extension `B / A`, with
  injectivity and primitivity invariance over finite fields.
* `Polynomial.monicOfDegreeFinset`: the `Finset K[X]` of monic polynomials of natural degree `d`
  over a nontrivial finite commutative ring `K`, of cardinality `#K ^ d`.
* `MulChar.monicPolyWeight`, `MulChar.monicLSeries`, `MulChar.monicLSeries_eq_one_add_gaussSum`:
  twisted monic polynomial weight, formal $L$-series, and linear collapse `1 + C g(χ, ψ) * X`.
* `MulChar.neg_one_pow_mul_gaussSum_pow_eq_sum_divisors`,
  `MulChar.normLift_mul_traceLift_eq_monicPolyWeight_minpoly`: irreducible divisor-sum identity and
  tower formula for lifted Gauss-sum terms.
* `MulChar.gaussSum_normLift_traceLift`, `MulChar.neg_gaussSum_normLift_traceLift`,
  `MulChar.jacobiSum_normLift`, `MulChar.neg_jacobiSum_normLift`,
  `MulChar.jacobiSum_normLift_charZero`, `MulChar.jacobiSum_normLift_complex`: the Davenport–Hasse
  relations for Gauss sums and Jacobi sums, with `[Nontrivial]` and sharpness witnesses.
-/

public section
open scoped Polynomial IntermediateField

/-! ### 1. Norm-Lifted Multiplicative Characters & Trace-Lifted Additive Characters -/

namespace MulChar
section NormLift
variable {K : Type*} [Field K] {R : Type*} [CommMonoidWithZero R] (E : Type*) [Field E]
  [Algebra K E] [FiniteDimensional K E]

/-- Lift of `χ : MulChar K R` along `Algebra.norm K` on a finite-dimensional extension `E / K`. -/
noncomputable def normLift (χ : MulChar K R) : MulChar E R where
  toFun x := χ (Algebra.norm K x)
  map_one' := by rw [map_one, MulChar.map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_nonunit' x hx := by
    rw [isUnit_iff_ne_zero, not_ne_iff] at hx; rw [hx, Algebra.norm_zero, χ.map_zero]

/-- Pointwise evaluation of `MulChar.normLift`: `(χ.normLift E) x = χ (Algebra.norm K x)`. -/
@[simp, grind =] theorem normLift_apply (χ : MulChar K R) (x : E) :
    χ.normLift E x = χ (Algebra.norm K x) := by rfl

/-- Lifting the trivial multiplicative character yields the trivial character on `E`. -/
@[simp] theorem normLift_one : (1 : MulChar K R).normLift E = 1 := by
  ext u; exact (one_apply (isUnit_iff_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr u.ne_zero))).trans
    (one_apply_coe u).symm

/-- `MulChar.normLift` preserves pointwise products of multiplicative characters. -/
@[simp] theorem normLift_mul (χ₁ χ₂ : MulChar K R) :
    (χ₁ * χ₂).normLift E = χ₁.normLift E * χ₂.normLift E := by ext u; simp [mul_apply]

/-- Bundled monoid homomorphism `MulChar K R →* MulChar E R` sending `χ` to `χ.normLift E`. -/
noncomputable def normLiftMonoidHom : MulChar K R →* MulChar E R :=
  ⟨⟨normLift E, normLift_one E⟩, normLift_mul E⟩

/-- Evaluation of `MulChar.normLiftMonoidHom E` at `χ` is `χ.normLift E`. -/
@[simp, grind =] theorem normLiftMonoidHom_apply (χ : MulChar K R) :
    normLiftMonoidHom E χ = χ.normLift E := by rfl

/-- `MulChar.normLift` commutes with character inversion. -/
@[simp] theorem normLift_inv (χ : MulChar K R) : χ⁻¹.normLift E = (χ.normLift E)⁻¹ :=
  (normLiftMonoidHom E).map_inv χ

/-- `MulChar.normLift` commutes with natural powers of characters. -/
@[simp] theorem normLift_pow (χ : MulChar K R) (m : ℕ) : (χ ^ m).normLift E = χ.normLift E ^ m :=
  (normLiftMonoidHom E).map_pow χ m

/-- Evaluating `χ.normLift E` on `algebraMap K E a` raises `χ` to `Module.finrank K E`. -/
theorem normLift_algebraMap (χ : MulChar K R) (a : K) :
    χ.normLift E (algebraMap K E a) = (χ ^ Module.finrank K E) a := by
  rw [normLift_apply, Algebra.norm_algebraMap, map_pow, χ.pow_apply' Module.finrank_pos.ne']
end NormLift

section NormLiftRingHom
variable {K : Type*} [Field K] {R R' : Type*} [CommRing R] [CommRing R'] (E : Type*) [Field E]
  [Algebra K E] [FiniteDimensional K E]

/-- `MulChar.normLift` commutes with post-composition by ring homomorphisms of the target. -/
theorem normLift_ringHomComp (χ : MulChar K R) (f : R →+* R') :
    (χ.ringHomComp f).normLift E = (χ.normLift E).ringHomComp f := by ext u; simp
end NormLiftRingHom

section NormLiftFinite
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Finite E] [FiniteDimensional K E]

/-- Over a finite field extension `E / K`, `MulChar.normLift E` is injective by surjectivity of the
relative norm on unit groups (`FiniteField.unitsMap_norm_surjective`). -/
theorem normLift_injective {R : Type*} [CommMonoidWithZero R] :
    Function.Injective (normLift E (K := K) (R := R)) := fun _ _ h ↦ MulChar.ext fun u ↦ by
  obtain ⟨v, hv⟩ := FiniteField.unitsMap_norm_surjective K E u
  have heval := DFunLike.congr_fun h (v : E)
  rwa [normLift_apply, normLift_apply, show Algebra.norm K (v : E) = u from congrArg Units.val hv]
    at heval

/-- Over a finite field extension `E / K`, `χ.normLift E = 1` if and only if `χ = 1`. -/
@[simp] theorem normLift_eq_one_iff {R : Type*} [CommMonoidWithZero R] {χ : MulChar K R} :
    χ.normLift E = 1 ↔ χ = 1 := by
  rw [← normLift_one (K := K) (R := R) E]; exact normLift_injective.eq_iff

/-- Over a finite field extension `E / K`, `χ.normLift E ≠ 1` if and only if `χ ≠ 1`. -/
theorem normLift_ne_one_iff {R : Type*} [CommMonoidWithZero R] {χ : MulChar K R} :
    χ.normLift E ≠ 1 ↔ χ ≠ 1 := normLift_eq_one_iff.not

/-- Over a finite field extension `E / K`, `MulChar.normLift E` preserves character order. -/
@[simp] theorem orderOf_normLift {R : Type*} [CommMonoidWithZero R] (χ : MulChar K R) :
    orderOf (χ.normLift E) = orderOf χ :=
  orderOf_injective (normLiftMonoidHom E) normLift_injective χ

/-- Over a finite field extension `E / K`, `χ.normLift E` is quadratic iff `χ` is quadratic. -/
@[simp] theorem isQuadratic_normLift_iff {R : Type*} [CommRing R] {χ : MulChar K R} :
    (χ.normLift E).IsQuadratic ↔ χ.IsQuadratic :=
  ⟨fun h a ↦ by obtain ⟨x, rfl⟩ := FiniteField.norm_surjective K E a; exact h x,
    fun h x ↦ h (Algebra.norm K x)⟩
end NormLiftFinite
end MulChar

namespace AddChar
section TraceLift
variable {A : Type*} [CommRing A] (B : Type*) [CommRing B] [Algebra A B]

/-- Lift of `ψ : AddChar A R` along `Algebra.trace A B` on a commutative `A`-algebra `B`. -/
noncomputable def traceLift {R : Type*} [Monoid R] (ψ : AddChar A R) : AddChar B R :=
  ψ.compAddMonoidHom (Algebra.trace A B).toAddMonoidHom

/-- Pointwise evaluation of `AddChar.traceLift`: `(ψ.traceLift B) x = ψ (Algebra.trace A B x)`. -/
@[simp, grind =] theorem traceLift_apply {R : Type*} [Monoid R] (ψ : AddChar A R) (x : B) :
    ψ.traceLift B x = ψ (Algebra.trace A B x) := by rfl

/-- Lifting the trivial additive character yields the trivial additive character on `B`. -/
@[simp] theorem traceLift_one {R : Type*} [Monoid R] : (1 : AddChar A R).traceLift B = 1 := by
  ext; simp

/-- `AddChar.traceLift` preserves products of additive characters. -/
@[simp] theorem traceLift_mul {R : Type*} [CommMonoid R] (ψ₁ ψ₂ : AddChar A R) :
    (ψ₁ * ψ₂).traceLift B = ψ₁.traceLift B * ψ₂.traceLift B := by ext x; simp

/-- Bundled monoid homomorphism `AddChar A R →* AddChar B R` sending `ψ` to `ψ.traceLift B`. -/
noncomputable def traceLiftMonoidHom {R : Type*} [CommMonoid R] : AddChar A R →* AddChar B R :=
  ⟨⟨traceLift B, traceLift_one B⟩, traceLift_mul B⟩

/-- Evaluation of `AddChar.traceLiftMonoidHom B` at `ψ` is `ψ.traceLift B`. -/
@[simp, grind =] theorem traceLiftMonoidHom_apply {R : Type*} [CommMonoid R] (ψ : AddChar A R) :
    traceLiftMonoidHom B ψ = ψ.traceLift B := by rfl

/-- `AddChar.traceLift` commutes with inversion of additive characters. -/
@[simp] theorem traceLift_inv {R : Type*} [CommMonoid R] (ψ : AddChar A R) :
    ψ⁻¹.traceLift B = (ψ.traceLift B)⁻¹ := (traceLiftMonoidHom B).map_inv ψ

/-- Shifting `ψ.traceLift B` by `algebraMap A B a` equals `(ψ.mulShift a).traceLift B`. -/
theorem traceLift_mulShift {R : Type*} [CommMonoid R] (ψ : AddChar A R) (a : A) :
    (ψ.traceLift B).mulShift (algebraMap A B a) = (ψ.mulShift a).traceLift B := by
  ext x; simp [← Algebra.smul_def, smul_eq_mul]

/-- Over a finite free algebra `B / A`, `ψ.traceLift B (algebraMap A B a) = ψ (finrank A B • a)`. -/
theorem traceLift_algebraMap [Module.Finite A B] [Module.Free A B] {R : Type*} [Monoid R]
    (ψ : AddChar A R) (a : A) : ψ.traceLift B (algebraMap A B a) = ψ (Module.finrank A B • a) := by
  classical rcases subsingleton_or_nontrivial A with _ | _
  · rw [traceLift_apply, Subsingleton.elim (Algebra.trace A B _) (Module.finrank A B • a)]
  · rw [traceLift_apply, Algebra.trace_eq_matrix_trace (Module.Free.chooseBasis A B),
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, Matrix.trace_smul, Matrix.trace_one,
      Module.finrank_eq_card_chooseBasisIndex A B, nsmul_eq_mul, mul_comm, smul_eq_mul]
end TraceLift
section TraceLiftFinite
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Finite E]

/-- Over a finite field extension `E / K`, `AddChar.traceLift E` is injective by surjectivity of
`Algebra.trace K E` (`FiniteField.trace_surjective`). -/
theorem traceLift_injective {R : Type*} [Monoid R] :
    Function.Injective (traceLift E (A := K) (R := R)) :=
  compAddMonoidHom_injective_left (Algebra.trace K E).toAddMonoidHom FiniteField.trace_surjective

/-- Over a finite field extension `E / K`, `ψ.traceLift E = 1` if and only if `ψ = 1`. -/
@[simp] theorem traceLift_eq_one_iff {R : Type*} [Monoid R] {ψ : AddChar K R} :
    ψ.traceLift E = 1 ↔ ψ = 1 := by
  rw [← traceLift_one (A := K) (R := R) E]; exact traceLift_injective.eq_iff

/-- Over a finite field extension `E / K`, `ψ.traceLift E ≠ 1` if and only if `ψ ≠ 1`. -/
theorem traceLift_ne_one_iff {R : Type*} [Monoid R] {ψ : AddChar K R} :
    ψ.traceLift E ≠ 1 ↔ ψ ≠ 1 := traceLift_eq_one_iff.not

/-- Over a finite field extension `E / K`, `AddChar.traceLift E` preserves character order. -/
@[simp] theorem orderOf_traceLift {R : Type*} [CommMonoid R] (ψ : AddChar K R) :
    orderOf (ψ.traceLift E) = orderOf ψ :=
  orderOf_injective (traceLiftMonoidHom E) traceLift_injective ψ

private lemma isPrimitive_iff_ne_one_field {F R : Type*} [Field F] [CommMonoid R]
    {φ : AddChar F R} : φ.IsPrimitive ↔ φ ≠ 1 :=
  ⟨fun h h1 ↦ by subst h1; exact h one_ne_zero (by simp), IsPrimitive.of_ne_one⟩

/-- Over a finite field extension `E / K`, `ψ.traceLift E` is primitive iff `ψ` is primitive. -/
@[simp] theorem isPrimitive_traceLift_iff {R : Type*} [CommMonoid R] {ψ : AddChar K R} :
    (ψ.traceLift E).IsPrimitive ↔ ψ.IsPrimitive := by
  rw [isPrimitive_iff_ne_one_field, isPrimitive_iff_ne_one_field, traceLift_ne_one_iff]
end TraceLiftFinite
end AddChar

/-! ### 2. Monic Polynomials of Prescribed Degree & Twisted Monic Polynomial Weight -/

namespace Polynomial
section MonicOfDegreeFinset
/-- The `Finset K[X]` of monic polynomials of natural degree `d` over a finite commutative ring `K`,
constructed as the image of `Fin d → K` under `monicOfCoeff`. -/
noncomputable def monicOfDegreeFinset (K : Type*) [CommRing K] [Fintype K] (d : ℕ) : Finset K[X] :=
  Finset.univ.map ⟨TauCeti.Polynomial.monicOfCoeff (R := K) (n := d),
    fun _ _ h ↦ (TauCeti.Polynomial.monicOfCoeff_inj _ _).mp h⟩

/-- Defining `Finset.map` presentation of `Polynomial.monicOfDegreeFinset`. -/
theorem monicOfDegreeFinset_def (K : Type*) [CommRing K] [Fintype K] (d : ℕ) :
    monicOfDegreeFinset K d = Finset.univ.map ⟨TauCeti.Polynomial.monicOfCoeff (R := K) (n := d),
      fun _ _ h ↦ (TauCeti.Polynomial.monicOfCoeff_inj _ _).mp h⟩ := by rfl

/-- Over a nontrivial finite commutative ring `K`, a polynomial lies in `monicOfDegreeFinset K d`
iff it is monic of natural degree `d`. -/
@[simp, grind =] theorem mem_monicOfDegreeFinset {K : Type*} [CommRing K] [Nontrivial K]
    [Fintype K] {d : ℕ} {f : K[X]} :
    f ∈ monicOfDegreeFinset K d ↔ f.Monic ∧ f.natDegree = d := by
  simp only [monicOfDegreeFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ ⟨TauCeti.Polynomial.monic_monicOfCoeff c,
      TauCeti.Polynomial.natDegree_monicOfCoeff c⟩,
    fun ⟨hf, hdeg⟩ ↦ ⟨fun i ↦ f.coeff i, TauCeti.Polynomial.monicOfCoeff_coeff hf hdeg⟩⟩

/-- There are `#K ^ d` monic polynomials of natural degree `d` over `K`. -/
@[simp] theorem card_monicOfDegreeFinset (K : Type*) [CommRing K] [Fintype K] (d : ℕ) :
    (monicOfDegreeFinset K d).card = Fintype.card K ^ d := by simp [monicOfDegreeFinset]

/-- Over a nontrivial finite commutative ring `K`, the only degree-`0` monic polynomial is `1`. -/
@[simp] theorem monicOfDegreeFinset_zero (K : Type*) [CommRing K] [Nontrivial K] [Fintype K] :
    monicOfDegreeFinset K 0 = {1} := by
  ext f; rw [mem_monicOfDegreeFinset, Finset.mem_singleton]
  exact ⟨fun ⟨hf, hd⟩ ↦ by
      rw [eq_C_of_natDegree_eq_zero hd, ← hd, ← leadingCoeff, hf.leadingCoeff, map_one],
    fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
end MonicOfDegreeFinset
end Polynomial

namespace MulChar
section MonicPolyWeight
variable {K R : Type*} [CommRing K] [CommRing R]

/-- Twisted monic polynomial weight associated to `χ : MulChar K R` and `ψ : AddChar K R`, mapping
degree-`0` polynomials to `1` and `f` of positive degree `d` to
`χ ((-1) ^ d * f.coeff 0) * ψ (-f.coeff (d - 1))`. -/
noncomputable def monicPolyWeight (χ : MulChar K R) (ψ : AddChar K R) (f : K[X]) : R :=
  if f.natDegree = 0 then 1
  else χ ((-1 : K) ^ f.natDegree * f.coeff 0) * ψ (-f.coeff (f.natDegree - 1))

/-- Defining formula for `MulChar.monicPolyWeight`. -/
theorem monicPolyWeight_def (χ : MulChar K R) (ψ : AddChar K R) (f : K[X]) :
    monicPolyWeight χ ψ f = if f.natDegree = 0 then 1
      else χ ((-1 : K) ^ f.natDegree * f.coeff 0) * ψ (-f.coeff (f.natDegree - 1)) := by rfl

/-- `MulChar.monicPolyWeight χ ψ` evaluates to `1` at `1 : K[X]`. -/
@[simp, grind =] theorem monicPolyWeight_one (χ : MulChar K R) (ψ : AddChar K R) :
    monicPolyWeight χ ψ (1 : K[X]) = 1 := by simp [monicPolyWeight]

private lemma monicPolyWeight_eq_mul_nextCoeff (χ : MulChar K R) (ψ : AddChar K R) {f : K[X]}
    (hf : 0 < f.natDegree) :
    monicPolyWeight χ ψ f = χ ((-1 : K) ^ f.natDegree * f.coeff 0) * ψ (-f.nextCoeff) := by
  simp [monicPolyWeight, hf.ne', Polynomial.nextCoeff_of_natDegree_pos hf]

/-- Over a nontrivial commutative ring `K`, `monicPolyWeight χ ψ (X - C a) = χ a * ψ a`. -/
@[simp, grind =] theorem monicPolyWeight_X_sub_C [Nontrivial K] (χ : MulChar K R)
    (ψ : AddChar K R) (a : K) :
    monicPolyWeight χ ψ (Polynomial.X - Polynomial.C a) = χ a * ψ a := by
  rw [monicPolyWeight, Polynomial.natDegree_X_sub_C]; simp [sub_eq_add_neg]

/-- `MulChar.monicPolyWeight χ ψ` is multiplicative on products of monic polynomials over any
commutative ring `K`. -/
theorem monicPolyWeight_mul_of_monic (χ : MulChar K R) (ψ : AddChar K R) {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) :
    monicPolyWeight χ ψ (f * g) = monicPolyWeight χ ψ f * monicPolyWeight χ ψ g := by
  rcases subsingleton_or_nontrivial K with _ | _
  · simp [Subsingleton.elim f 1, Subsingleton.elim g 1]
  have h1 : ∀ {p : K[X]}, p.Monic → p.natDegree = 0 → p = 1 := fun hp hd ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, ← hd, ← Polynomial.leadingCoeff,
      hp.leadingCoeff, map_one]
  by_cases hfd : f.natDegree = 0; · rw [h1 hf hfd, one_mul, monicPolyWeight_one, one_mul]
  by_cases hgd : g.natDegree = 0; · rw [h1 hg hgd, mul_one, monicPolyWeight_one, mul_one]
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := hf.natDegree_mul hg
  rw [monicPolyWeight_eq_mul_nextCoeff χ ψ (by rw [hdeg]; omega),
    monicPolyWeight_eq_mul_nextCoeff χ ψ (Nat.pos_of_ne_zero hfd),
    monicPolyWeight_eq_mul_nextCoeff χ ψ (Nat.pos_of_ne_zero hgd), hdeg, pow_add,
    Polynomial.mul_coeff_zero, hf.nextCoeff_mul hg, neg_add, ψ.map_add_eq_mul,
    show (-1 : K) ^ f.natDegree * (-1 : K) ^ g.natDegree * (f.coeff 0 * g.coeff 0) =
      ((-1 : K) ^ f.natDegree * f.coeff 0) * ((-1 : K) ^ g.natDegree * g.coeff 0) by ring, map_mul]
  ring

/-- `MulChar.monicPolyWeight χ ψ` commutes with finite products of monic polynomials. -/
theorem monicPolyWeight_prod_of_monic (χ : MulChar K R) (ψ : AddChar K R) {ι : Type*}
    (s : Finset ι) (f : ι → K[X]) (hf : ∀ i ∈ s, (f i).Monic) :
    monicPolyWeight χ ψ (∏ i ∈ s, f i) = ∏ i ∈ s, monicPolyWeight χ ψ (f i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      monicPolyWeight_mul_of_monic χ ψ (hf a (Finset.mem_insert_self a s))
        (Polynomial.monic_prod_of_monic s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `MulChar.monicPolyWeight χ ψ` commutes with natural powers of a monic polynomial. -/
theorem monicPolyWeight_pow_of_monic (χ : MulChar K R) (ψ : AddChar K R) {f : K[X]}
    (hf : f.Monic) (m : ℕ) :
    monicPolyWeight χ ψ (f ^ m) = monicPolyWeight χ ψ f ^ m := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ, pow_succ, monicPolyWeight_mul_of_monic χ ψ (hf.pow m) hf, ih]
end MonicPolyWeight

/-! ### 3. Formal $L$-Series Over Monic Polynomials & Linear Collapse -/

section MonicLSeries
variable {K R : Type*} [CommRing K] [Nontrivial K] [Fintype K] [CommRing R]

/-- Summing `monicPolyWeight χ ψ` over monic polynomials of degree `0` yields `1`. -/
theorem sum_monicOfDegreeFinset_zero (χ : MulChar K R) (ψ : AddChar K R) :
    ∑ f ∈ Polynomial.monicOfDegreeFinset K 0, monicPolyWeight χ ψ f = 1 := by
  rw [Polynomial.monicOfDegreeFinset_zero, Finset.sum_singleton, monicPolyWeight_one]

/-- Summing `monicPolyWeight χ ψ` over monic polynomials of degree `1` yields `gaussSum χ ψ`. -/
@[simp] theorem sum_monicOfDegreeFinset_one (χ : MulChar K R) (ψ : AddChar K R) :
    ∑ f ∈ Polynomial.monicOfDegreeFinset K 1, monicPolyWeight χ ψ f = gaussSum χ ψ := by
  rw [Polynomial.monicOfDegreeFinset, Finset.sum_map, gaussSum]
  refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) K).trans (Equiv.neg K)) _ _ fun c ↦ ?_
  change monicPolyWeight χ ψ (TauCeti.Polynomial.monicOfCoeff c) = χ (-c 0) * ψ (-c 0)
  have hc0 : (TauCeti.Polynomial.monicOfCoeff c).coeff 0 = c 0 :=
    TauCeti.Polynomial.coeff_monicOfCoeff c (0 : Fin 1)
  rw [monicPolyWeight, TauCeti.Polynomial.natDegree_monicOfCoeff c]; simp [hc0]

/-- For `d ≥ 2`, if `R` is an integral domain and `χ ≠ 1 ∨ ψ ≠ 1`, the sum of
`monicPolyWeight χ ψ` over `monicOfDegreeFinset K d` vanishes by character orthogonality. -/
theorem sum_monicOfDegreeFinset_of_two_le [IsDomain R] {d : ℕ} (hd : 2 ≤ d)
    {χ : MulChar K R} {ψ : AddChar K R} (h : χ ≠ 1 ∨ ψ ≠ 1) :
    ∑ f ∈ Polynomial.monicOfDegreeFinset K d, monicPolyWeight χ ψ f = 0 := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨d - 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun heq ↦ by have hv := congrArg Fin.val heq; simp [i₀, i₁] at hv; omega
  rw [Polynomial.monicOfDegreeFinset, Finset.sum_map]
  change ∑ c : Fin d → K, monicPolyWeight χ ψ (TauCeti.Polynomial.monicOfCoeff c) = 0
  have hterm : ∀ c : Fin d → K, monicPolyWeight χ ψ (TauCeti.Polynomial.monicOfCoeff c) =
      χ ((-1 : K) ^ d * c i₀) * ψ (-c i₁) := fun c ↦ by
    rw [monicPolyWeight, TauCeti.Polynomial.natDegree_monicOfCoeff c]
    simp [show d ≠ 0 by omega, ← TauCeti.Polynomial.coeff_monicOfCoeff c i₀,
      ← TauCeti.Polynomial.coeff_monicOfCoeff c i₁, i₀, i₁]
  let j₁ : {j : Fin d // j ≠ i₀} := ⟨i₁, hne.symm⟩
  let e : (Fin d → K) ≃ K × K × ({k : {j : Fin d // j ≠ i₀} // k ≠ j₁} → K) :=
    (Equiv.piSplitAt i₀ (fun _ ↦ K)).trans
      (Equiv.prodCongr (Equiv.refl K) (Equiv.piSplitAt j₁ (fun _ ↦ K)))
  simp_rw [hterm, ← e.symm.sum_comp]
  have hrew : ∀ x : K × K × ({k : {j : Fin d // j ≠ i₀} // k ≠ j₁} → K),
      χ ((-1 : K) ^ d * e.symm x i₀) * ψ (-e.symm x i₁) =
        χ ((-1 : K) ^ d * x.1) * ψ (-x.2.1) := by
    rintro ⟨a, b, r⟩; simp [e, j₁, hne.symm]
  simp_rw [hrew, Fintype.sum_prod_type]
  let N : R := (Fintype.card ({k : {j : Fin d // j ≠ i₀} // k ≠ j₁} → K) : R)
  have hfact : (∑ a : K, ∑ b : K, ∑ _ : ({k : {j : Fin d // j ≠ i₀} // k ≠ j₁} → K),
      χ ((-1 : K) ^ d * a) * ψ (-b)) =
      (∑ a : K, χ ((-1 : K) ^ d * a)) * (∑ b : K, ψ (-b)) * N := by
    trans ∑ a : K, ∑ b : K, (χ ((-1 : K) ^ d * a) * ψ (-b)) * N
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    · simp_rw [← Finset.sum_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  rw [hfact]
  have hchi : ∑ a : K, χ ((-1 : K) ^ d * a) = ∑ a : K, χ a :=
    Fintype.sum_equiv (isUnit_one.neg.pow d).unit.mulLeft _ _ fun _ ↦ rfl
  have hpsi : ∑ b : K, ψ (-b) = ∑ b : K, ψ b := Fintype.sum_equiv (Equiv.neg K) _ _ fun _ ↦ rfl
  rcases h with hχ | hψ <;>
    [rw [hchi, MulChar.sum_eq_zero_of_ne_one hχ, zero_mul, zero_mul];
     rw [hpsi, AddChar.sum_eq_zero_of_ne_one hψ, mul_zero, zero_mul]]
end MonicLSeries

/-- Formal $L$-series `∑_{d ≥ 0} (∑_{f monic, deg f = d} monicPolyWeight χ ψ f) X^d`. -/
noncomputable def monicLSeries {K R : Type*} [CommRing K] [Fintype K] [CommRing R]
    (χ : MulChar K R) (ψ : AddChar K R) : PowerSeries R :=
  PowerSeries.mk fun d ↦ ∑ f ∈ Polynomial.monicOfDegreeFinset K d, monicPolyWeight χ ψ f

/-- Defining `PowerSeries.mk` presentation of `MulChar.monicLSeries`. -/
theorem monicLSeries_def {K R : Type*} [CommRing K] [Fintype K] [CommRing R]
    (χ : MulChar K R) (ψ : AddChar K R) : monicLSeries χ ψ = PowerSeries.mk fun d ↦
      ∑ f ∈ Polynomial.monicOfDegreeFinset K d, monicPolyWeight χ ψ f := by rfl

/-- The `d`-th coefficient of `MulChar.monicLSeries χ ψ` sums `monicPolyWeight χ ψ f` over monic
polynomials of natural degree `d`. -/
@[simp, grind =] theorem coeff_monicLSeries {K R : Type*} [CommRing K] [Fintype K] [CommRing R]
    (χ : MulChar K R) (ψ : AddChar K R) (d : ℕ) : PowerSeries.coeff d (monicLSeries χ ψ) =
      ∑ f ∈ Polynomial.monicOfDegreeFinset K d, monicPolyWeight χ ψ f := PowerSeries.coeff_mk d _

/-- Over a nontrivial finite commutative ring `K`, `MulChar.monicLSeries χ ψ` has constant
coefficient `1`. -/
@[simp] theorem constantCoeff_monicLSeries {K R : Type*} [CommRing K] [Nontrivial K] [Fintype K]
    [CommRing R] (χ : MulChar K R) (ψ : AddChar K R) :
    PowerSeries.constantCoeff (monicLSeries χ ψ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_monicLSeries, sum_monicOfDegreeFinset_zero]

/-- **Linear Collapse of the Twisted Monic $L$-Series**: when `χ ≠ 1 ∨ ψ ≠ 1` with values in an
integral domain `R`, `monicLSeries χ ψ = 1 + C (gaussSum χ ψ) * X`. -/
theorem monicLSeries_eq_one_add_gaussSum {K R : Type*} [CommRing K] [Nontrivial K] [Fintype K]
    [CommRing R] [IsDomain R] {χ : MulChar K R} {ψ : AddChar K R} (h : χ ≠ 1 ∨ ψ ≠ 1) :
    monicLSeries χ ψ = 1 + PowerSeries.C (gaussSum χ ψ) * PowerSeries.X := by
  ext d; rw [coeff_monicLSeries, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  rcases d with _ | _ | d <;> [simp; simp;
    simp [sum_monicOfDegreeFinset_of_two_le (d := d + 2) (by omega) h]]

/-! ### 4. Characteristic-Free Formal Logarithmic Derivative & Irreducible Divisor Sum -/

section FormalLogDerivEuler
private noncomputable def unitOfConstOne {R : Type*} [CommRing R] (F : PowerSeries R)
    (hF : PowerSeries.constantCoeff F = 1) : (PowerSeries R)ˣ :=
  ⟨F, PowerSeries.invOfUnit F 1, PowerSeries.mul_invOfUnit F 1 hF, PowerSeries.invOfUnit_mul F 1 hF⟩

private noncomputable def logDerivConstOne {R : Type*} [CommRing R] (F : PowerSeries R) :
    PowerSeries R := PowerSeries.X * PowerSeries.derivative F * PowerSeries.invOfUnit F 1

private lemma logDerivConstOne_mul {R : Type*} [CommRing R] {F G : PowerSeries R}
    (hF : PowerSeries.constantCoeff F = 1) (hG : PowerSeries.constantCoeff G = 1) :
    logDerivConstOne (F * G) = logDerivConstOne F + logDerivConstOne G := by
  have hFG : PowerSeries.constantCoeff (F * G) = 1 := by rw [map_mul, hF, hG, mul_one]
  have hu : unitOfConstOne (F * G) hFG = unitOfConstOne F hF * unitOfConstOne G hG := by ext; rfl
  have hinv : PowerSeries.invOfUnit (F * G) 1 =
      PowerSeries.invOfUnit G 1 * PowerSeries.invOfUnit F 1 := by
    change ((unitOfConstOne (F * G) hFG)⁻¹ : (PowerSeries R)ˣ).val =
      ((unitOfConstOne G hG)⁻¹ : (PowerSeries R)ˣ).val *
        ((unitOfConstOne F hF)⁻¹ : (PowerSeries R)ˣ).val
    rw [hu, mul_inv_rev, Units.val_mul]
  simp only [logDerivConstOne, Derivation.leibniz, smul_eq_mul, hinv]
  calc PowerSeries.X * (F * PowerSeries.derivative G + G * PowerSeries.derivative F) *
        (PowerSeries.invOfUnit G 1 * PowerSeries.invOfUnit F 1)
      = PowerSeries.X * PowerSeries.derivative F * PowerSeries.invOfUnit F 1 *
          (G * PowerSeries.invOfUnit G 1) +
        PowerSeries.X * PowerSeries.derivative G * PowerSeries.invOfUnit G 1 *
          (F * PowerSeries.invOfUnit F 1) := by ring
    _ = PowerSeries.X * PowerSeries.derivative F * PowerSeries.invOfUnit F 1 +
        PowerSeries.X * PowerSeries.derivative G * PowerSeries.invOfUnit G 1 := by
          rw [PowerSeries.mul_invOfUnit G 1 hG, PowerSeries.mul_invOfUnit F 1 hF, mul_one, mul_one]

private lemma logDerivConstOne_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries R) (hF : ∀ i ∈ s, PowerSeries.constantCoeff (F i) = 1) :
    logDerivConstOne (∏ i ∈ s, F i) = ∑ i ∈ s, logDerivConstOne (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDerivConstOne] | insert a s ha ih =>
    have hc : PowerSeries.constantCoeff (∏ i ∈ s, F i) = 1 := by
      rw [map_prod, Finset.prod_eq_one fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      logDerivConstOne_mul (hF a (Finset.mem_insert_self a s)) hc,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma logDerivConstOne_invOfUnit {R : Type*} [CommRing R] {F : PowerSeries R}
    (hF : PowerSeries.constantCoeff F = 1) :
    logDerivConstOne (PowerSeries.invOfUnit F 1) = -logDerivConstOne F := by
  have h0 := (logDerivConstOne_mul hF (by simp :
    PowerSeries.constantCoeff (PowerSeries.invOfUnit F 1) = 1)).symm
  rw [PowerSeries.mul_invOfUnit F 1 hF, show logDerivConstOne (1 : PowerSeries R) = 0 by
    simp [logDerivConstOne]] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma constantCoeff_one_sub_C_mul_X_pow {R : Type*} [CommRing R] (a : R) {k : ℕ}
    (hk : 0 < k) : PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X ^ k) = 1 := by
  rw [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hk.ne',
    mul_zero, sub_zero]

private lemma coeff_invOfUnit_one_sub_C_mul_X_pow {R : Type*} [CommRing R] (a : R) {k : ℕ}
    (hk : 0 < k) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X ^ k) 1) =
      if k ∣ n then a ^ (n / k) else 0 := by
  let G : PowerSeries R := PowerSeries.mk fun m ↦ if k ∣ m then a ^ (m / k) else 0
  have hG : (1 - PowerSeries.C a * PowerSeries.X ^ k) * G = 1 := by
    ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one,
      show PowerSeries.C a * PowerSeries.X ^ k * G = PowerSeries.X ^ k * (PowerSeries.C a * G)
        by ring, PowerSeries.coeff_X_pow_mul']
    by_cases hm0 : m = 0
    · subst hm0; simp [G, show ¬ k ≤ 0 by omega]
    · simp only [hm0, ↓reduceIte]
      by_cases hkm : k ≤ m
      · simp only [hkm, ↓reduceIte, PowerSeries.coeff_C_mul, G, PowerSeries.coeff_mk]
        by_cases hdvd : k ∣ m
        · obtain ⟨q, rfl⟩ := hdvd
          have hq : 1 ≤ q := by rcases q with _ | q' <;> [exact (hm0 (mul_zero k)).elim; omega]
          have hsub : k * q - k = k * (q - 1) := by
            rcases q with _ | q' <;> [omega; simp [Nat.mul_succ]]
          simp only [dvd_mul_right k q, ↓reduceIte, hsub, dvd_mul_right k (q - 1),
            Nat.mul_div_cancel_left _ hk]
          conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
          exact sub_self (a * a ^ (q - 1))
        · simp [hdvd, show ¬ k ∣ m - k from fun hd ↦ hdvd
            (by simpa [Nat.sub_add_cancel hkm] using Nat.dvd_add hd (dvd_refl k))]
      · simp [G, hkm, show ¬ k ∣ m from fun hd ↦ hkm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd)]
  have heq : G = PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X ^ k) 1 := by
    calc G = 1 * G := (one_mul G).symm
      _ = PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X ^ k) 1 *
            ((1 - PowerSeries.C a * PowerSeries.X ^ k) * G) := by
          rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_one_sub_C_mul_X_pow a hk)]
      _ = PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X ^ k) 1 := by rw [hG, mul_one]
  rw [← heq, PowerSeries.coeff_mk]

private lemma coeff_logDerivConstOne_invOfUnit_one_sub {R : Type*} [CommRing R] (a : R) {k : ℕ}
    (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n
      (logDerivConstOne (PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X ^ k) 1)) =
      if k ∣ n then (k : R) * a ^ (n / k) else 0 := by
  rw [logDerivConstOne_invOfUnit (constantCoeff_one_sub_C_mul_X_pow a hk), map_neg]
  have hpow : PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X ^ k) =
      -(PowerSeries.X ^ k * PowerSeries.C ((k : R) * a)) := by
    have hk1 : (PowerSeries.X : PowerSeries R) * PowerSeries.X ^ (k - 1) = PowerSeries.X ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
    calc PowerSeries.X * -(PowerSeries.C a * ((k : PowerSeries R) * PowerSeries.X ^ (k - 1)))
        = -((k : PowerSeries R) * PowerSeries.C a *
            (PowerSeries.X * PowerSeries.X ^ (k - 1))) := by ring
      _ = -(PowerSeries.X ^ k * PowerSeries.C ((k : R) * a)) := by
            rw [hk1, map_mul, map_natCast]; ring
  rw [logDerivConstOne, hpow, neg_mul, map_neg, neg_neg, mul_assoc, PowerSeries.coeff_X_pow_mul']
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte, PowerSeries.coeff_C_mul,
      coeff_invOfUnit_one_sub_C_mul_X_pow a hk (n - k)]
    by_cases hdvd : k ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hm : 1 ≤ m := by rcases m with _ | m' <;> [exact (hn.ne' (mul_zero k)).elim; omega]
      have hsub : k * m - k = k * (m - 1) := by
        rcases m with _ | m' <;> [omega; simp [Nat.mul_succ]]
      simp only [hsub, dvd_mul_right k (m - 1), ↓reduceIte, dvd_mul_right k m,
        Nat.mul_div_cancel_left _ hk, mul_assoc]
      congr 1; conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    · simp [hdvd, show ¬ k ∣ n - k from fun hd ↦ hdvd
        (by simpa [Nat.sub_add_cancel hkn] using Nat.dvd_add hd (dvd_refl k))]
  · simp [hkn, show ¬ k ∣ n from fun hd ↦ hkn (Nat.le_of_dvd hn hd)]

private lemma coeff_logDerivConstOne_one_add_C_mul_X {R : Type*} [CommRing R] (g : R) {n : ℕ}
    (hn : 0 < n) :
    PowerSeries.coeff n (logDerivConstOne (1 + PowerSeries.C g * PowerSeries.X)) =
      (-1 : R) ^ (n - 1) * g ^ n := by
  have heq : (1 + PowerSeries.C g * PowerSeries.X : PowerSeries R) =
      1 - PowerSeries.C (-g) * PowerSeries.X ^ 1 := by simp [sub_eq_add_neg]
  have hinv := coeff_logDerivConstOne_invOfUnit_one_sub (-g) one_pos hn
  rw [logDerivConstOne_invOfUnit (constantCoeff_one_sub_C_mul_X_pow (-g) one_pos),
    show (if 1 ∣ n then ((1 : ℕ) : R) * (-g) ^ (n / 1) else 0) = (-g) ^ n by simp, map_neg] at hinv
  rw [heq, neg_eq_iff_eq_neg.mp hinv, neg_eq_neg_one_mul ((-g) ^ n), neg_eq_neg_one_mul g,
    mul_pow, ← mul_assoc]
  conv_lhs =>
    rw [show (-1 : R) ^ n = (-1 : R) * (-1 : R) ^ (n - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']]
  ring

private lemma coeff_logDerivConstOne_eq_of_trunc_eq {R : Type*} [CommRing R]
    {F G : PowerSeries R} {n : ℕ}
    (htrunc : ∀ k ≤ n, PowerSeries.coeff k F = PowerSeries.coeff k G) :
    PowerSeries.coeff n (logDerivConstOne F) = PowerSeries.coeff n (logDerivConstOne G) := by
  have hinv : ∀ k ≤ n, PowerSeries.coeff k (PowerSeries.invOfUnit F 1) =
      PowerSeries.coeff k (PowerSeries.invOfUnit G 1) := fun k ↦ by
    induction k using Nat.strongRecOn with | ind k ih =>
      intro hkn; rw [PowerSeries.coeff_invOfUnit, PowerSeries.coeff_invOfUnit]
      split_ifs with hk0; · rfl
      congr 1; refine Finset.sum_congr rfl fun uv huv ↦ ?_
      split_ifs with hlt; swap; · rfl
      have hu_le : uv.1 ≤ n := by have := Finset.mem_antidiagonal.mp huv; omega
      rw [htrunc uv.1 hu_le, ih uv.2 hlt (by omega)]
  rcases n with _ | m
  · simp [logDerivConstOne]
  · rw [logDerivConstOne, logDerivConstOne, mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv_sum := Finset.mem_antidiagonal.mp huv
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      htrunc (uv.1 + 1) (by omega), hinv uv.2 (by omega)]

private lemma normalizedFactors_finset_prod_pow {K : Type*} [Field K] [DecidableEq K]
    {S : Finset K[X]} (hmon : ∀ P ∈ S, P.Monic) (hirr : ∀ P ∈ S, Irreducible P) (e : K[X] → ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ S, P ^ e P) =
      ∑ P ∈ S, e P • ({P} : Multiset K[X]) := by
  have hprod : ∏ P ∈ S, P ^ e P = (∑ P ∈ S, e P • ({P} : Multiset K[X])).prod := by
    rw [Multiset.prod_sum]
    exact Finset.prod_congr rfl fun P _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
  have hmem : ∀ {q : K[X]}, q ∈ ∑ P ∈ S, e P • ({P} : Multiset K[X]) → q ∈ S := fun hq ↦ by
    obtain ⟨P, hPS, hqP⟩ := Multiset.mem_sum.mp hq
    exact (Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hqP)) ▸ hPS
  rw [hprod, UniqueFactorizationMonoid.normalizedFactors_prod_eq _ fun q hq ↦ hirr q (hmem hq)]
  simpa using Multiset.map_congr rfl fun q hq ↦ (hmon q (hmem hq)).normalize_eq_self

private lemma coeff_prod_euler_monic {K R : Type*} [Field K] [Fintype K] [CommRing R]
    [DecidableEq K[X]] {w : K[X] → R} (hw1 : w 1 = 1)
    (hw_mul : ∀ {f g : K[X]}, f.Monic → g.Monic → w (f * g) = w f * w g)
    (N : ℕ) {d : ℕ} (hd : d ≤ N) :
    PowerSeries.coeff d
      (∏ P ∈ (Finset.Icc 1 N).biUnion (Polynomial.monicIrreduciblesFinset K),
        PowerSeries.invOfUnit (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree) 1) =
      ∑ f ∈ Polynomial.monicOfDegreeFinset K d, w f := by
  classical
  set S : Finset K[X] := (Finset.Icc 1 N).biUnion (Polynomial.monicIrreduciblesFinset K)
  have hS_mem : ∀ {P : K[X]}, P ∈ S ↔
      P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ N := fun {P} ↦ by
    simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Polynomial.mem_monicIrreduciblesFinset]
    exact ⟨fun ⟨_, ⟨hk1, hkn⟩, hmon, hirr, rfl⟩ ↦ ⟨hmon, hirr, hk1, hkn⟩,
      fun ⟨hmon, hirr, hk1, hkn⟩ ↦ ⟨P.natDegree, ⟨hk1, hkn⟩, hmon, hirr, rfl⟩⟩
  have hw_pow : ∀ {P : K[X]}, P.Monic → ∀ c : ℕ, w (P ^ c) = w P ^ c := fun hP c ↦ by
    induction c with | zero => simp [hw1] | succ c ih =>
      rw [pow_succ, pow_succ, hw_mul (hP.pow c) hP, ih]
  have hw_prod : ∀ (T : Finset K[X]) (e : K[X] → ℕ),
      (∀ P ∈ T, P.Monic) → w (∏ P ∈ T, P ^ e P) = ∏ P ∈ T, w P ^ e P := fun T e hT ↦ by
    induction T using Finset.induction_on with | empty => simp [hw1] | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul ((hT a (Finset.mem_insert_self a T)).pow _)
          (Polynomial.monic_prod_of_monic T _ fun b hb ↦
            (hT b (Finset.mem_insert_of_mem hb)).pow _),
        hw_pow (hT a (Finset.mem_insert_self a T)),
        ih fun b hb ↦ hT b (Finset.mem_insert_of_mem hb)]
  rw [PowerSeries.coeff_prod]
  let Tgood := (Finset.finsuppAntidiag S d).filter (fun l ↦ ∀ P ∈ S, P.natDegree ∣ l P)
  have hrest : ∑ l ∈ Finset.finsuppAntidiag S d,
      (∏ P ∈ S, PowerSeries.coeff (l P)
        (PowerSeries.invOfUnit (1 - PowerSeries.C (w P) * PowerSeries.X ^ P.natDegree) 1)) =
      ∑ l ∈ Tgood, ∏ P ∈ S, w P ^ (l P / P.natDegree) := by
    rw [← Finset.sum_filter_of_ne (p := fun l ↦ ∀ P ∈ S, P.natDegree ∣ l P)]
    swap
    · intro l _ hne; by_contra hnot; push Not at hnot; obtain ⟨P, hPS, hndvd⟩ := hnot
      refine hne (Finset.prod_eq_zero hPS ?_)
      rw [coeff_invOfUnit_one_sub_C_mul_X_pow (w P)
        (by have := (hS_mem.mp hPS).2.2.1; omega) (l P)]; simp [hndvd]
    exact Finset.sum_congr rfl fun l hl ↦ Finset.prod_congr rfl fun P hPS ↦ by
      rw [coeff_invOfUnit_one_sub_C_mul_X_pow (w P)
        (by have := (hS_mem.mp hPS).2.2.1; omega) (l P)]
      simp [(Finset.mem_filter.mp hl).2 P hPS]
  rw [hrest]
  refine Finset.sum_bij (fun l _ ↦ ∏ P ∈ S, P ^ (l P / P.natDegree)) ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨hl_anti, hl_dvd⟩ := Finset.mem_filter.mp hl
    have hmon_each : ∀ P ∈ S, (P ^ (l P / P.natDegree)).Monic := fun P hP ↦ (hS_mem.mp hP).1.pow _
    refine Polynomial.mem_monicOfDegreeFinset.mpr ⟨Polynomial.monic_prod_of_monic S _ hmon_each, ?_⟩
    rw [Polynomial.natDegree_prod_of_monic S _ hmon_each,
      ← (Finset.mem_finsuppAntidiag.mp hl_anti).1]
    exact Finset.sum_congr rfl fun P hP ↦ by
      rw [(hS_mem.mp hP).1.natDegree_pow, Nat.div_mul_cancel (hl_dvd P hP)]
  · intro l₁ hl₁ l₂ hl₂ heq
    obtain ⟨hl₁_anti, hl₁_dvd⟩ := Finset.mem_filter.mp hl₁
    obtain ⟨hl₂_anti, hl₂_dvd⟩ := Finset.mem_filter.mp hl₂
    have hnf_eq := congrArg UniqueFactorizationMonoid.normalizedFactors heq
    rw [normalizedFactors_finset_prod_pow (fun P hP ↦ (hS_mem.mp hP).1)
        (fun P hP ↦ (hS_mem.mp hP).2.1),
      normalizedFactors_finset_prod_pow (fun P hP ↦ (hS_mem.mp hP).1)
        (fun P hP ↦ (hS_mem.mp hP).2.1)] at hnf_eq
    ext P; by_cases hPS : P ∈ S
    · have hc := congrArg (fun M : Multiset K[X] ↦ M.count P) hnf_eq
      simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton,
        mul_boole, Finset.sum_ite_eq, hPS, ↓reduceIte] at hc
      rw [← Nat.div_mul_cancel (hl₁_dvd P hPS), ← Nat.div_mul_cancel (hl₂_dvd P hPS), hc]
    · have h0_of : ∀ {l : K[X] →₀ ℕ}, l ∈ Finset.finsuppAntidiag S d → l P = 0 := fun hl ↦ by
        by_contra h0
        exact hPS ((Finset.mem_finsuppAntidiag.mp hl).2 (Finsupp.mem_support_iff.mpr h0))
      rw [h0_of hl₁_anti, h0_of hl₂_anti]
  · intro f hf
    obtain ⟨hf_mon, hf_deg⟩ := Polynomial.mem_monicOfDegreeFinset.mp hf
    let nf := UniqueFactorizationMonoid.normalizedFactors f
    have hnf_sub : nf.toFinset ⊆ S := fun P hP ↦ by
      obtain ⟨hirr, hmon, hdvd⟩ :=
        (Polynomial.mem_normalizedFactors_iff hf_mon.ne_zero).mp (Multiset.mem_toFinset.mp hP)
      exact hS_mem.mpr ⟨hmon, hirr, hirr.natDegree_pos,
        (hmon.natDegree_le_of_dvd hf_mon.ne_zero hdvd).trans (hf_deg ▸ hd)⟩
    let l : K[X] →₀ ℕ := Finsupp.onFinset S (fun P ↦ if P ∈ S then nf.count P * P.natDegree else 0)
      (fun P hne ↦ by by_contra hPS; simp [hPS] at hne)
    have hl_apply : ∀ P ∈ S, l P = nf.count P * P.natDegree := fun P hPS ↦ by simp [l, hPS]
    have hprod_nf : ∏ P ∈ S, P ^ (l P / P.natDegree) = f := by
      rw [Finset.prod_congr rfl fun P hPS ↦ by
          rw [hl_apply P hPS, Nat.mul_div_cancel _ (by have := (hS_mem.mp hPS).2.2.1; omega)],
        ← Finset.prod_subset hnf_sub (fun P _ hnot ↦ by
          rw [Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp hnot), pow_zero])]
      have hmult : ∏ P ∈ nf.toFinset, P ^ nf.count P = nf.prod := by
        conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq nf]
        rw [Multiset.prod_sum]
        exact Finset.prod_congr rfl fun P _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
      exact hmult.trans (Polynomial.eq_of_monic_of_associated
        (by simpa using Polynomial.monic_multiset_prod_of_monic nf id fun p hp ↦
          ((Polynomial.mem_normalizedFactors_iff hf_mon.ne_zero).mp hp).2.1) hf_mon
        (UniqueFactorizationMonoid.prod_normalizedFactors hf_mon.ne_zero))
    refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_,
      Finsupp.support_onFinset_subset⟩, fun P hPS ↦ hl_apply P hPS ▸ dvd_mul_left _ _⟩, hprod_nf⟩
    have hdeg_eq := congrArg Polynomial.natDegree hprod_nf
    rw [hf_deg, Polynomial.natDegree_prod_of_monic S _
      (fun P hP ↦ (hS_mem.mp hP).1.pow _)] at hdeg_eq
    exact hdeg_eq.symm ▸ Finset.sum_congr rfl fun P hPS ↦ by
      rw [(hS_mem.mp hPS).1.natDegree_pow, hl_apply P hPS,
        Nat.mul_div_cancel _ (by have := (hS_mem.mp hPS).2.2.1; omega)]
  · exact fun l _ ↦ (hw_prod S (fun P ↦ l P / P.natDegree) fun P hP ↦ (hS_mem.mp hP).1).symm

/-- **Irreducible Divisor-Sum Formula for Gauss Sums**: over a finite field `K` and an integral
domain `R`, for any `n ≥ 1` and `χ ≠ 1 ∨ ψ ≠ 1`, `(-1) ^ (n - 1) * gaussSum χ ψ ^ n` equals
`∑_{k ∣ n} ∑_{P monic irred, deg P = k} k * (monicPolyWeight χ ψ P) ^ (n / k)`. -/
theorem neg_one_pow_mul_gaussSum_pow_eq_sum_divisors {K R : Type*} [Field K] [Fintype K]
    [CommRing R] [IsDomain R] {χ : MulChar K R} {ψ : AddChar K R} (h : χ ≠ 1 ∨ ψ ≠ 1)
    {n : ℕ} (hn : 0 < n) :
    (-1 : R) ^ (n - 1) * gaussSum χ ψ ^ n =
      ∑ k ∈ n.divisors, ∑ P ∈ Polynomial.monicIrreduciblesFinset K k,
        (k : R) * monicPolyWeight χ ψ P ^ (n / k) := by
  classical
  set S : Finset K[X] := (Finset.Icc 1 n).biUnion (Polynomial.monicIrreduciblesFinset K)
  let Eprod : PowerSeries R := ∏ P ∈ S, PowerSeries.invOfUnit
    (1 - PowerSeries.C (monicPolyWeight χ ψ P) * PowerSeries.X ^ P.natDegree) 1
  have hlog_eq : PowerSeries.coeff n (logDerivConstOne (monicLSeries χ ψ)) =
      PowerSeries.coeff n (logDerivConstOne Eprod) :=
    coeff_logDerivConstOne_eq_of_trunc_eq fun d hd ↦ (coeff_monicLSeries χ ψ d).trans
      (coeff_prod_euler_monic (monicPolyWeight_one χ ψ)
        (fun hf hg ↦ monicPolyWeight_mul_of_monic χ ψ hf hg) n hd).symm
  rw [monicLSeries_eq_one_add_gaussSum h,
    coeff_logDerivConstOne_one_add_C_mul_X (gaussSum χ ψ) hn] at hlog_eq
  rw [hlog_eq, logDerivConstOne_prod S _ (fun _ _ ↦ by simp), map_sum,
    Finset.sum_biUnion fun _ _ _ _ hne ↦ Polynomial.disjoint_monicIrreduciblesFinset hne]
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun k hk ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) hn,
      Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hk)⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun P hP ↦ ?_
    rw [(Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2,
      coeff_logDerivConstOne_invOfUnit_one_sub _
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) hn) hn]
    simp [Nat.dvd_of_mem_divisors hk]
  · intro k hkIcc hkndiv
    rw [Finset.mem_Icc] at hkIcc
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    rw [(Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2,
      coeff_logDerivConstOne_invOfUnit_one_sub _ (by omega : 0 < k) hn]
    simp [show ¬ k ∣ n from fun hdvd ↦ hkndiv (Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩)]
end FormalLogDerivEuler

/-! ### 5. The Davenport–Hasse Gauss Sum and Jacobi Sum Relations -/

section DavenportHasse
private lemma norm_eq_minpoly_coeff_zero_pow {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (α : E) :
    Algebra.norm K α =
      ((-1 : K) ^ (minpoly K α).natDegree * (minpoly K α).coeff 0) ^
        (Module.finrank K E / (minpoly K α).natDegree) := by
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hnorm_gen : Algebra.norm K (IntermediateField.AdjoinSimple.gen K α) =
      (-1 : K) ^ (minpoly K α).natDegree * (minpoly K α).coeff 0 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
      (IntermediateField.adjoin.powerBasis hint)
    rwa [IntermediateField.adjoin.powerBasis_gen hint,
      IntermediateField.adjoin.powerBasis_dim hint, IntermediateField.minpoly_gen] at h
  have hmul := Module.finrank_mul_finrank K K⟮α⟯ E
  rw [IntermediateField.adjoin.finrank hint] at hmul
  rw [Algebra.norm_eq_norm_adjoin K α, hnorm_gen, ← hmul,
    Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hint)]

private lemma trace_eq_minpoly_coeff_nsmul {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (α : E) :
    Algebra.trace K E α =
      (Module.finrank K E / (minpoly K α).natDegree) •
        (-(minpoly K α).coeff ((minpoly K α).natDegree - 1)) := by
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hdpos : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hint
  have hmul := Module.finrank_mul_finrank K K⟮α⟯ E
  rw [IntermediateField.adjoin.finrank hint] at hmul
  rw [trace_eq_trace_adjoin K α, trace_adjoinSimpleGen hint, ← hmul,
    Nat.mul_div_cancel_left _ hdpos, Polynomial.nextCoeff_of_natDegree_pos hdpos]

/-- For every `α : E` in a finite-dimensional extension `E / K`,
`χ.normLift E α * ψ.traceLift E α = monicPolyWeight χ ψ (minpoly K α) ^ ([E : K] / deg minpoly)`. -/
theorem normLift_mul_traceLift_eq_monicPolyWeight_minpoly {K E R : Type*} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] [CommRing R] (χ : MulChar K R) (ψ : AddChar K R)
    (α : E) :
    χ.normLift E α * ψ.traceLift E α =
      monicPolyWeight χ ψ (minpoly K α) ^ (Module.finrank K E / (minpoly K α).natDegree) := by
  have hdpos : 0 < (minpoly K α).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  rw [normLift_apply, AddChar.traceLift_apply, norm_eq_minpoly_coeff_zero_pow α,
    trace_eq_minpoly_coeff_nsmul α, map_pow, ψ.map_nsmul_eq_pow, ← mul_pow]
  simp [monicPolyWeight, hdpos.ne']

private lemma sum_extension_by_minpoly {K E R : Type*} [Field K] [Finite K] [Field E] [Fintype E]
    [Algebra K E] [CommRing R] (w : K[X] → R) :
    ∑ α : E, w (minpoly K α) ^ (Module.finrank K E / (minpoly K α).natDegree) =
      ∑ k ∈ (Module.finrank K E).divisors,
        ∑ P ∈ Polynomial.monicIrreduciblesFinset K k,
          (k : R) * w P ^ (Module.finrank K E / k) := by
  classical
  have : FiniteDimensional K E := Module.Finite.of_finite
  set n := Module.finrank K E
  have hn : 0 < n := Module.finrank_pos
  have hmaps : ∀ α ∈ (Finset.univ : Finset E),
      minpoly K α ∈ n.divisors.biUnion (Polynomial.monicIrreduciblesFinset K) := fun α _ ↦ by
    have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
    refine Finset.mem_biUnion.mpr ⟨(minpoly K α).natDegree, Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩,
      Polynomial.mem_monicIrreduciblesFinset.mpr
        ⟨minpoly.monic hint, minpoly.irreducible hint, rfl⟩⟩
    rw [← IntermediateField.adjoin.finrank hint]
    exact ⟨Module.finrank K⟮α⟯ E, (Module.finrank_mul_finrank K K⟮α⟯ E).symm⟩
  rw [(Finset.sum_fiberwise_of_maps_to hmaps
      (fun α ↦ w (minpoly K α) ^ (n / (minpoly K α).natDegree))).symm,
    Finset.sum_biUnion fun _ _ _ _ hne ↦ Polynomial.disjoint_monicIrreduciblesFinset hne]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨hmon, hirr, hdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
  have hdvd : P ∣ Polynomial.X ^ Nat.card K ^ n - Polynomial.X :=
    hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hdeg ▸ Nat.dvd_of_mem_divisors hk)
  have hEcard : Fintype.card E = Nat.card K ^ n := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K) (V := E)]
  have hbig : ((Polynomial.X ^ Nat.card K ^ n - Polynomial.X : K[X]).map (algebraMap K E)).Splits :=
    by rw [← hEcard]; exact (FiniteField.isSplittingField_sub E K).splits
  have hsplits_P : (P.map (algebraMap K E)).Splits :=
    hbig.of_dvd (Polynomial.map_ne_zero
      (Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hn.ne' Finite.one_lt_card)))
      (Polynomial.map_dvd _ hdvd)
  have hfib_eq : (Finset.univ.filter fun α : E ↦ minpoly K α = P) = (P.rootSet E).toFinset := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Polynomial.mem_rootSet_of_ne hirr.ne_zero]
    exact ⟨fun h ↦ h ▸ minpoly.aeval K α,
      fun haeval ↦ (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm⟩
  have hsum_congr : ∑ α ∈ Finset.univ.filter (fun α : E ↦ minpoly K α = P),
      w (minpoly K α) ^ (n / (minpoly K α).natDegree) =
      ∑ _ ∈ (P.rootSet E).toFinset, w P ^ (n / k) := by
    rw [← hfib_eq]
    exact Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2, hdeg]
  rw [hsum_congr, Finset.sum_const, Set.toFinset_card,
    Polynomial.card_rootSet_eq_natDegree
      ((Polynomial.separable_X_pow_natCard_pow_sub_X K hn).of_dvd hdvd) hsplits_P,
    hdeg, nsmul_eq_mul]

section GaussAndJacobi
variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [FiniteDimensional K E]

/-- **Davenport–Hasse Relation for Gauss Sums**: for any finite field extension `E / K`, any
integral domain `R`, and any `χ : MulChar K R` and `ψ : AddChar K R` with `χ ≠ 1 ∨ ψ ≠ 1`,
`gaussSum (χ.normLift E) (ψ.traceLift E) = (-1) ^ ([E : K] - 1) * gaussSum χ ψ ^ [E : K]`. -/
theorem gaussSum_normLift_traceLift {R : Type*} [CommRing R] [IsDomain R]
    {χ : MulChar K R} {ψ : AddChar K R} (h : χ ≠ 1 ∨ ψ ≠ 1) :
    gaussSum (χ.normLift E) (ψ.traceLift E) =
      (-1 : R) ^ (Module.finrank K E - 1) * gaussSum χ ψ ^ Module.finrank K E := by
  rw [gaussSum, Finset.sum_congr rfl fun α _ ↦
    normLift_mul_traceLift_eq_monicPolyWeight_minpoly χ ψ α,
    sum_extension_by_minpoly (monicPolyWeight χ ψ),
    ← neg_one_pow_mul_gaussSum_pow_eq_sum_divisors h Module.finrank_pos]

/-- Negated form of the **Davenport–Hasse Relation for Gauss Sums**. -/
theorem neg_gaussSum_normLift_traceLift {R : Type*} [CommRing R] [IsDomain R]
    {χ : MulChar K R} {ψ : AddChar K R} (h : χ ≠ 1 ∨ ψ ≠ 1) :
    -gaussSum (χ.normLift E) (ψ.traceLift E) = (-gaussSum χ ψ) ^ Module.finrank K E := by
  rw [gaussSum_normLift_traceLift h, neg_eq_neg_one_mul (gaussSum χ ψ), mul_pow,
    neg_eq_neg_one_mul, ← mul_assoc]; congr 1
  conv_rhs => rw [← Nat.sub_add_cancel (Module.finrank_pos : 1 ≤ Module.finrank K E), pow_succ']

private lemma jacobiSum_normLift_field {F' : Type*} [Field F'] (hchar : ringChar F' ≠ ringChar K)
    {χ₁ χ₂ : MulChar K F'} (hχ : χ₁ * χ₂ ≠ 1) :
    jacobiSum (χ₁.normLift E) (χ₂.normLift E) =
      (-1 : F') ^ (Module.finrank K E - 1) * jacobiSum χ₁ χ₂ ^ Module.finrank K E := by
  obtain ⟨m, hp, hc⟩ := FiniteField.card K (ringChar K)
  let ψ := AddChar.FiniteField.primitiveChar K F' hchar
  let FF' := CyclotomicField ψ.n F'
  let ι : F' →+* FF' := algebraMap F' FF'
  have hinj : Function.Injective ι := ι.injective
  apply hinj
  rw [map_mul, map_pow, map_pow, map_neg, map_one, ← jacobiSum_ringHomComp,
    ← jacobiSum_ringHomComp, ← normLift_ringHomComp, ← normLift_ringHomComp]
  let χ₁' : MulChar K FF' := χ₁.ringHomComp ι
  let χ₂' : MulChar K FF' := χ₂.ringHomComp ι
  have hχ' : χ₁' * χ₂' ≠ 1 := by rw [← ringHomComp_mul]; exact (ringHomComp_ne_one_iff hinj).mpr hχ
  have hχE' : χ₁'.normLift E * χ₂'.normLift E ≠ 1 := by
    rw [← normLift_mul]; exact normLift_ne_one_iff.mpr hχ'
  have hψ_ne : ψ.char ≠ 1 := fun h1 ↦ ψ.prim one_ne_zero (by simp [h1])
  have hK_card : (Fintype.card K : FF') ≠ 0 := fun h0 ↦ by
    simp only [hc, Nat.cast_pow, ne_eq, PNat.ne_zero, not_false_eq_true, pow_eq_zero_iff] at h0
    exact hchar ((Algebra.ringChar_eq F' FF').trans (CharP.ringChar_of_prime_eq_zero hp h0))
  have hE_card : (Fintype.card E : FF') ≠ 0 := by
    have heq : Fintype.card E = Fintype.card K ^ Module.finrank K E := by
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
        Module.natCard_eq_pow_finrank (K := K) (V := E)]
    rw [heq, Nat.cast_pow]; exact pow_ne_zero _ hK_card
  rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hE_card hχE'
      ((AddChar.isPrimitive_traceLift_iff (K := K) (E := E)).mpr ψ.prim),
    jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hK_card hχ' ψ.prim, ← normLift_mul,
    gaussSum_normLift_traceLift (Or.inr hψ_ne), gaussSum_normLift_traceLift (Or.inr hψ_ne),
    gaussSum_normLift_traceLift (Or.inr hψ_ne), div_pow, mul_pow]
  have hs_ne : (-1 : FF') ^ (Module.finrank K E - 1) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hg_ne : gaussSum (χ₁' * χ₂') ψ.char ^ Module.finrank K E ≠ 0 :=
    pow_ne_zero _ (gaussSum_ne_zero_of_nontrivial hK_card hχ' ψ.prim)
  field_simp [hs_ne, hg_ne]

/-- **Davenport–Hasse Relation for Jacobi Sums**: for any finite field extension `E / K`, any
integral domain `R` with `ringChar R ≠ ringChar K`, and any `χ₁, χ₂ : MulChar K R` with
`χ₁ * χ₂ ≠ 1`,
`jacobiSum (χ₁.normLift E) (χ₂.normLift E) = (-1) ^ ([E : K] - 1) * jacobiSum χ₁ χ₂ ^ [E : K]`. -/
theorem jacobiSum_normLift {R : Type*} [CommRing R] [IsDomain R] (hchar : ringChar R ≠ ringChar K)
    {χ₁ χ₂ : MulChar K R} (hχ : χ₁ * χ₂ ≠ 1) :
    jacobiSum (χ₁.normLift E) (χ₂.normLift E) =
      (-1 : R) ^ (Module.finrank K E - 1) * jacobiSum χ₁ χ₂ ^ Module.finrank K E := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hinj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  have hcharF' : ringChar (FractionRing R) ≠ ringChar K := by
    rwa [ringChar.eq_iff.mpr (charP_of_injective_algebraMap hinj (ringChar R))]
  have hχF' : χ₁.ringHomComp ι * χ₂.ringHomComp ι ≠ 1 := by
    rw [← ringHomComp_mul]; exact (ringHomComp_ne_one_iff hinj).mpr hχ
  apply hinj
  rw [map_mul, map_pow, map_pow, map_neg, map_one, ← jacobiSum_ringHomComp,
    ← jacobiSum_ringHomComp, ← normLift_ringHomComp, ← normLift_ringHomComp]
  exact jacobiSum_normLift_field hcharF' hχF'

/-- Negated form of the **Davenport–Hasse Relation for Jacobi Sums**. -/
theorem neg_jacobiSum_normLift {R : Type*} [CommRing R] [IsDomain R]
    (hchar : ringChar R ≠ ringChar K) {χ₁ χ₂ : MulChar K R} (hχ : χ₁ * χ₂ ≠ 1) :
    -jacobiSum (χ₁.normLift E) (χ₂.normLift E) = (-jacobiSum χ₁ χ₂) ^ Module.finrank K E := by
  rw [jacobiSum_normLift hchar hχ, neg_eq_neg_one_mul (jacobiSum χ₁ χ₂), mul_pow,
    neg_eq_neg_one_mul, ← mul_assoc]; congr 1
  conv_rhs => rw [← Nat.sub_add_cancel (Module.finrank_pos : 1 ≤ Module.finrank K E), pow_succ']

/-- Characteristic-zero specialization of `MulChar.jacobiSum_normLift`. -/
theorem jacobiSum_normLift_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ₁ χ₂ : MulChar K R} (hχ : χ₁ * χ₂ ≠ 1) : jacobiSum (χ₁.normLift E) (χ₂.normLift E) =
      (-1 : R) ^ (Module.finrank K E - 1) * jacobiSum χ₁ χ₂ ^ Module.finrank K E :=
  jacobiSum_normLift (by rw [ringChar.eq_zero]; exact (CharP.ringChar_ne_zero_of_finite K).symm) hχ

/-- Complex specialization of `MulChar.jacobiSum_normLift` for `ℂ`-valued characters. -/
theorem jacobiSum_normLift_complex {χ₁ χ₂ : MulChar K ℂ} (hχ : χ₁ * χ₂ ≠ 1) :
    jacobiSum (χ₁.normLift E) (χ₂.normLift E) =
      (-1 : ℂ) ^ (Module.finrank K E - 1) * jacobiSum χ₁ χ₂ ^ Module.finrank K E :=
  jacobiSum_normLift_charZero hχ
end GaussAndJacobi
end DavenportHasse

/-! ### 6. Concrete Non-Vacuity & Hypothesis-Sharpness Witnesses -/
section Witnesses
/-- Active `[Nontrivial]` non-vacuity witness: lifting `quadraticChar (ZMod 3)` along
`GaloisField 3 2 / ZMod 3` yields a nontrivial quadratic character on a field of size `9`. -/
theorem normLift_quadraticChar_zmod_three_galoisField_ne_one :
    (quadraticChar (ZMod 3)).normLift (GaloisField 3 2) ≠ 1 ∧
      ((quadraticChar (ZMod 3)).normLift (GaloisField 3 2)).IsQuadratic := by
  have hchar3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  exact ⟨normLift_ne_one_iff.mpr (quadraticChar_ne_one hchar3),
    isQuadratic_normLift_iff.mpr (quadraticChar_isQuadratic (ZMod 3))⟩

/-- Sharpness of `χ ≠ 1 ∨ ψ ≠ 1` in `MulChar.gaussSum_normLift_traceLift`: over a quadratic
extension of `ZMod 2` in `ℤ`, `χ = 1` and `ψ = 1` give `3 ≠ -1`. -/
theorem gaussSum_normLift_traceLift_one_one_counterexample :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (_ : FiniteDimensional (ZMod 2) E), Module.finrank (ZMod 2) E = 2 ∧
        gaussSum ((1 : MulChar (ZMod 2) ℤ).normLift E) ((1 : AddChar (ZMod 2) ℤ).traceLift E) ≠
          (-1 : ℤ) ^ (Module.finrank (ZMod 2) E - 1) *
            gaussSum (1 : MulChar (ZMod 2) ℤ) (1 : AddChar (ZMod 2) ℤ) ^
              Module.finrank (ZMod 2) E := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  refine ⟨GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
    GaloisField.finrank 2 two_ne_zero, ?_⟩
  rw [normLift_one, AddChar.traceLift_one, gaussSum_one_one, gaussSum_one_one,
    GaloisField.finrank 2 two_ne_zero, Nat.card_units, GaloisField.card 2 2 two_ne_zero,
    Nat.card_units, Nat.card_zmod]; norm_num

/-- Sharpness of `χ₁ * χ₂ ≠ 1` in `MulChar.jacobiSum_normLift`: over a quadratic extension of
`ZMod 2` in `ℤ` (`ringChar ℤ = 0 ≠ 2`), `χ₁ = 1` and `χ₂ = 1` give `2 ≠ 0`. -/
theorem jacobiSum_normLift_one_one_counterexample :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (_ : FiniteDimensional (ZMod 2) E), Module.finrank (ZMod 2) E = 2 ∧
        jacobiSum ((1 : MulChar (ZMod 2) ℤ).normLift E) ((1 : MulChar (ZMod 2) ℤ).normLift E) ≠
          (-1 : ℤ) ^ (Module.finrank (ZMod 2) E - 1) *
            jacobiSum (1 : MulChar (ZMod 2) ℤ) (1 : MulChar (ZMod 2) ℤ) ^
              Module.finrank (ZMod 2) E := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  refine ⟨GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
    GaloisField.finrank 2 two_ne_zero, ?_⟩
  rw [normLift_one, jacobiSum_one_one, jacobiSum_one_one, GaloisField.finrank 2 two_ne_zero,
    Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero, ZMod.card]; norm_num
end Witnesses
end MulChar
