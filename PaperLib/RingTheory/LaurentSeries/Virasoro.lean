module

public import TauCeti.Algebra.Lie.Cochain
public import TauCeti.Algebra.Lie.Extension.Basic
public import TauCeti.RingTheory.LaurentSeries.ContinuousDerivation

/-!
# Witt Mode Derivations and the Division-Free Gelfand–Fuks Virasoro Cocycle

Every formal Laurent vector field `f • D` (`f ∈ R⸨X⸩`, where `D` is the formal derivative
`TauCeti.laurentSeriesDerivation R`) is an `R`-derivation of `R⸨X⸩`, with commutator
`⁅f • D, g • D⁆ = (f * D g - g * D f) • D`. Transporting this commutator bracket to `R⸨X⸩` defines
the formal Witt Lie algebra `FormalWitt R` over an arbitrary commutative ring `R`, with continuous
vector-field isomorphism `FormalWitt.continuousDerivationsLieEquiv` over any field `K`.

Using the third Hasse derivative `LaurentSeries.hasseDeriv R 3` in place of `(1 / 6) • D^[3]`, we
construct the division-free Gelfand–Fuks `R`-bilinear form `FormalWitt.gelfandFuksForm R` sending
`(f, g)` to `(f.toLaurent * LaurentSeries.hasseDeriv R 3 g.toLaurent).coeff (-1)` over an arbitrary
commutative ring `R` without inverting `2`, `3`, or `6`. Via universal integer binomial identities
for `Ring.choose · 3`, we prove that `FormalWitt.gelfandFuksForm R` is strictly alternating,
evaluates on the Witt generators `FormalWitt.gen R n = ofLaurent (- single (n + 1) 1)` as
`((Ring.choose (n + 1) 3 : ℤ) : R)` along `m + n = 0` and `0` otherwise, vanishes identically on
`FormalWitt.sl2Subalgebra R`, and satisfies the cyclic Jacobi `2`-cocycle identity in all
characteristics.

Bundling `FormalWitt.gelfandFuksForm R` as `FormalWitt.gelfandFuksTwoCocycle R` constructs the
integral Virasoro central extension `VirasoroLieAlgebra R` and `virasoroExtension R` via
`LieAlgebra.ofTwoCocycle` and `LieAlgebra.Extension.ofTwoCocycle`. Evaluating the coboundary
relation simultaneously on `(gen R 1, gen R (-1))` and `(gen R 2, gen R (-2))` proves that
`FormalWitt.gelfandFuksTwoCocycle R` is a coboundary if and only if `Subsingleton R`, so its second
cohomology class is nonzero over every nontrivial commutative ring `R` (including `ℤ`, `ZMod 2`, and
`ZMod 3`).

## Main declarations

* `FormalWitt`, `FormalWitt.ofLaurent`, `FormalWitt.ofLaurentLinearEquiv`: the formal Witt Lie
  algebra carrier over `R⸨X⸩` with its additive, `R`-linear, `LieRing`, and `LieAlgebra R`
  structures.
* `FormalWitt.gen`, `LaurentSeries.wittDerivation`, `FormalWitt.toDerivation`,
  `FormalWitt.continuousDerivationsLieEquiv`, `FormalWitt.sl2Subalgebra`: Witt generators `ℓ_n`,
  mode derivations `L_n`, the embedding into `Derivation R R⸨X⸩ R⸨X⸩`, the continuous-derivation
  isomorphism over fields, and `span_R {ℓ_{-1}, ℓ_0, ℓ_1}`.
* `FormalWitt.gelfandFuksForm`, `FormalWitt.gelfandFuksTwoCochain`,
  `FormalWitt.gelfandFuksTwoCocycle`, `VirasoroLieAlgebra`, `virasoroExtension`: the division-free
  Gelfand–Fuks form, its `2`-cocycle, and the integral Virasoro central extension.
* `FormalWitt.gelfandFuksTwoCocycle_mem_range_d₁₂_iff`,
  `FormalWitt.exists_linearMap_gelfandFuksForm_eq_neg_lie_iff`,
  `FormalWitt.gelfandFuksTwoCocycle_notMem_range_d₁₂`: universal non-coboundary theorem in all
  characteristics (with `ℤ`, `ZMod 2`, and `ZMod 3` specializations).

## References

* Majidkhan Azizov, *Anti-Rota-Baxter operators on Witt and Virasoro algebras*, arXiv:2411.14731
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open HahnSeries LieAlgebra LieModule.Cohomology
open scoped LaurentSeries

namespace Ring

private lemma int_choose_three_mul_six (j : ℤ) :
    6 * Ring.choose j 3 = j * (j - 1) * (j - 2) := by
  have h := (Ring.descPochhammer_eq_factorial_smul_choose j 3).symm
  rw [descPochhammer_succ_right ℤ 2, descPochhammer_succ_right ℤ 1,
      descPochhammer_succ_right ℤ 0, descPochhammer_zero,
      show (Nat.factorial 3 : ℕ) = 6 from rfl] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, pow_one, one_mul] at h
  have h2 : (2 : Polynomial ℤ).smeval j = 2 := by
    rw [show (2 : Polynomial ℤ) = 1 + 1 by norm_num, Polynomial.smeval_add, Polynomial.smeval_one]
    norm_num
  rw [h2] at h; push_cast at h; linarith

/-- Reflection antisymmetry for degree-`3` integer binomial coefficients:
`Ring.choose (2 - j) 3 + Ring.choose j 3 = 0` for every `j : ℤ`. -/
theorem choose_two_sub_three_add_int (j : ℤ) :
    Ring.choose (2 - j) 3 + Ring.choose j 3 = 0 := by
  have h6 : (6 : ℤ) * (Ring.choose (2 - j) 3 + Ring.choose j 3) = 0 := by
    linear_combination int_choose_three_mul_six (2 - j) + int_choose_three_mul_six j
  exact (mul_eq_zero.mp h6).resolve_left (by decide)

/-- Equivalently, `Ring.choose (2 - j) 3 = - Ring.choose j 3` for every `j : ℤ`. -/
theorem choose_two_sub_three_int (j : ℤ) :
    Ring.choose (2 - j) 3 = -Ring.choose j 3 :=
  eq_neg_of_add_eq_zero_left (choose_two_sub_three_add_int j)

/-- The degree-`3` integer binomial coefficient vanishes at `1`. -/
@[simp, grind =] theorem choose_one_three_int : Ring.choose (1 : ℤ) 3 = 0 := by
  have h := int_choose_three_mul_six 1; omega

/-- The degree-`3` integer binomial coefficient vanishes at `2`. -/
@[simp, grind =] theorem choose_two_three_int : Ring.choose (2 : ℤ) 3 = 0 := by
  have h := int_choose_three_mul_six 2; omega

/-- The degree-`3` integer binomial coefficient evaluates to `1` at `3`. -/
@[simp, grind =] theorem choose_three_three_int : Ring.choose (3 : ℤ) 3 = 1 := by
  have h := int_choose_three_mul_six 3; omega

/-- Cyclic degree-`3` integer binomial identity underlying the Jacobi `2`-cocycle law: whenever
`i + j + k = 3` in `ℤ`, `(j - i) * choose k 3 + (k - j) * choose i 3 + (i - k) * choose j 3 = 0`. -/
theorem jacobi_choose_three_int {i j k : ℤ} (h : i + j + k = 3) :
    (j - i) * Ring.choose k 3 + (k - j) * Ring.choose i 3 + (i - k) * Ring.choose j 3 = 0 := by
  have hi := int_choose_three_mul_six i
  have hj := int_choose_three_mul_six j
  have hk := int_choose_three_mul_six k
  have h6 : (6 : ℤ) * ((j - i) * Ring.choose k 3 + (k - j) * Ring.choose i 3 +
      (i - k) * Ring.choose j 3) = 0 := by
    have hk' : k = 3 - i - j := by omega
    subst hk'; linear_combination (j - i) * hk + (3 - i - 2 * j) * hi + (2 * i + j - 3) * hj
  exact (mul_eq_zero.mp h6).resolve_left (by decide)

end Ring

namespace TrivialLieModule

section AbelianLieAlgebra
variable (R L M : Type*) [AddCommGroup M]
/-- Abelian `LieRing` structure on `TrivialLieModule R L M` with zero Lie bracket. -/
instance instLieRing : LieRing (TrivialLieModule R L M) :=
  { (inferInstance : AddCommGroup (TrivialLieModule R L M)) with
    bracket _ _ := 0, add_lie _ _ _ := by simp, lie_add _ _ _ := by simp,
    lie_self _ := rfl, leibniz_lie _ _ _ := by simp }

/-- `TrivialLieModule R L M` has trivial self-bracket. -/
instance instIsLieAbelian : IsLieAbelian (TrivialLieModule R L M) := ⟨fun _ _ ↦ rfl⟩

/-- Abelian `LieAlgebra R` structure on `TrivialLieModule R L M`. -/
instance instLieAlgebra [CommRing R] [Module R M] : LieAlgebra R (TrivialLieModule R L M) :=
  { (inferInstance : Module R (TrivialLieModule R L M)) with
    lie_smul _ _ _ := by simp [trivial_lie_zero] }
end AbelianLieAlgebra

end TrivialLieModule

/-- The formal Witt Lie algebra carrier `𝒲(R)` over `R`, wrapping formal Laurent series `R⸨X⸩` so
that its Lie bracket `[f, g]_W = f * D g - g * D f` does not collide with the associative
commutator bracket on `R⸨X⸩`. -/
@[ext]
structure FormalWitt (R : Type*) [Zero R] where
  /-- Underlying formal Laurent series in `R⸨X⸩`. -/
  toLaurent : R⸨X⸩

namespace FormalWitt

section Zero

variable {R : Type*} [Zero R]

/-- Canonical equivalence between `R⸨X⸩` and `FormalWitt R`. -/
def ofLaurent : R⸨X⸩ ≃ FormalWitt R := ⟨mk, toLaurent, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `FormalWitt.ofLaurent`. -/
lemma ofLaurent_def (f : R⸨X⸩) : ofLaurent f = ⟨f⟩ := rfl

/-- Unwrapping `ofLaurent f` recovers `f`. -/
@[simp, grind =] lemma toLaurent_ofLaurent (f : R⸨X⸩) : (ofLaurent f).toLaurent = f := rfl

/-- The inverse of `ofLaurent` extracts the underlying Laurent series `f.toLaurent`. -/
@[simp, grind =]
lemma ofLaurent_symm_apply (f : FormalWitt R) : ofLaurent.symm f = f.toLaurent := rfl

/-- Re-wrapping `f.toLaurent` via `ofLaurent` recovers `f`. -/
@[simp, grind =] lemma ofLaurent_toLaurent (f : FormalWitt R) : ofLaurent f.toLaurent = f := rfl

/-- Zero element of `FormalWitt R`. -/
instance instZero : Zero (FormalWitt R) := ofLaurent.symm.zero

/-- The underlying Laurent series of `0 : FormalWitt R` is `0`. -/
@[simp, grind =] lemma toLaurent_zero : (0 : FormalWitt R).toLaurent = 0 := rfl

/-- `ofLaurent` sends `0 : R⸨X⸩` to `0 : FormalWitt R`. -/
@[simp, grind =] lemma ofLaurent_zero : ofLaurent (0 : R⸨X⸩) = 0 := rfl

/-- Default zero element on `FormalWitt R`. -/
instance instInhabited : Inhabited (FormalWitt R) := ⟨0⟩

/-- `FormalWitt R` is a subsingleton over a subsingleton coefficient type. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (FormalWitt R) :=
  ofLaurent.symm.injective.subsingleton

end Zero

section AddCommGroup

variable {R : Type*} [AddCommGroup R]

/-- Coordinatewise additive commutative group structure on `FormalWitt R`. -/
instance instAddCommGroup : AddCommGroup (FormalWitt R) := ofLaurent.symm.addCommGroup

/-- `toLaurent` commutes with addition. -/
@[simp, grind =]
lemma toLaurent_add (f g : FormalWitt R) : (f + g).toLaurent = f.toLaurent + g.toLaurent := rfl

/-- `toLaurent` commutes with negation. -/
@[simp, grind =] lemma toLaurent_neg (f : FormalWitt R) : (-f).toLaurent = -f.toLaurent := rfl

/-- `toLaurent` commutes with subtraction. -/
@[simp, grind =]
lemma toLaurent_sub (f g : FormalWitt R) : (f - g).toLaurent = f.toLaurent - g.toLaurent := rfl

/-- `toLaurent` commutes with natural-number scalar multiplication. -/
@[simp, grind =]
lemma toLaurent_nsmul (n : ℕ) (f : FormalWitt R) : (n • f).toLaurent = n • f.toLaurent := rfl

/-- `toLaurent` commutes with integer scalar multiplication. -/
@[simp, grind =]
lemma toLaurent_zsmul (n : ℤ) (f : FormalWitt R) : (n • f).toLaurent = n • f.toLaurent := rfl

/-- `ofLaurent` commutes with addition. -/
@[simp, grind =] lemma ofLaurent_add (f g : R⸨X⸩) : ofLaurent (f + g) = ofLaurent f + ofLaurent g :=
  rfl

/-- `ofLaurent` commutes with negation. -/
@[simp, grind =] lemma ofLaurent_neg (f : R⸨X⸩) : ofLaurent (-f) = -ofLaurent f := rfl

/-- `ofLaurent` commutes with subtraction. -/
@[simp, grind =] lemma ofLaurent_sub (f g : R⸨X⸩) : ofLaurent (f - g) = ofLaurent f - ofLaurent g :=
  rfl

/-- `ofLaurent` commutes with natural-number scalar multiplication. -/
@[simp, grind =] lemma ofLaurent_nsmul (n : ℕ) (f : R⸨X⸩) : ofLaurent (n • f) = n • ofLaurent f :=
  rfl

/-- `ofLaurent` commutes with integer scalar multiplication. -/
@[simp, grind =] lemma ofLaurent_zsmul (n : ℤ) (f : R⸨X⸩) : ofLaurent (n • f) = n • ofLaurent f :=
  rfl

variable (R) in
/-- Additive equivalence between `R⸨X⸩` and `FormalWitt R`. -/
def ofLaurentAddEquiv : R⸨X⸩ ≃+ FormalWitt R := { ofLaurent with map_add' _ _ := rfl }

variable (R) in
/-- The underlying equivalence of `ofLaurentAddEquiv R` is `ofLaurent`. -/
lemma ofLaurentAddEquiv_def : (ofLaurentAddEquiv R : R⸨X⸩ ≃ FormalWitt R) = ofLaurent := rfl

/-- Evaluating `ofLaurentAddEquiv R` agrees with `ofLaurent`. -/
@[simp, grind =]
lemma ofLaurentAddEquiv_apply (f : R⸨X⸩) : ofLaurentAddEquiv R f = ofLaurent f := rfl

/-- The inverse of `ofLaurentAddEquiv R` extracts `f.toLaurent`. -/
@[simp, grind =]
lemma ofLaurentAddEquiv_symm_apply (f : FormalWitt R) :
    (ofLaurentAddEquiv R).symm f = f.toLaurent := rfl

/-- `FormalWitt R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (FormalWitt R) :=
  (ofLaurent (R := R)).injective.nontrivial

end AddCommGroup

section Module

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- Coefficientwise scalar action on `FormalWitt M`. -/
instance instModule : Module R (FormalWitt M) := (ofLaurentAddEquiv M).symm.module R

/-- `toLaurent` commutes with scalar multiplication. -/
@[simp, grind =]
lemma toLaurent_smul (r : R) (f : FormalWitt M) : (r • f).toLaurent = r • f.toLaurent := rfl

/-- `ofLaurent` commutes with scalar multiplication. -/
@[simp, grind =]
lemma ofLaurent_smul (r : R) (f : M⸨X⸩) : ofLaurent (r • f) = r • ofLaurent f := rfl

variable (R M) in
/-- `R`-linear equivalence between `M⸨X⸩` and `FormalWitt M`. -/
def ofLaurentLinearEquiv : M⸨X⸩ ≃ₗ[R] FormalWitt M :=
  { ofLaurentAddEquiv M with map_smul' _ _ := rfl }

variable (R M) in
/-- The underlying additive equivalence of `ofLaurentLinearEquiv R M` is `ofLaurentAddEquiv M`. -/
lemma ofLaurentLinearEquiv_def : (ofLaurentLinearEquiv R M).toAddEquiv = ofLaurentAddEquiv M := rfl

/-- Evaluating `ofLaurentLinearEquiv R M` agrees with `ofLaurent`. -/
@[simp, grind =]
lemma ofLaurentLinearEquiv_apply (f : M⸨X⸩) : ofLaurentLinearEquiv R M f = ofLaurent f := rfl

/-- The inverse of `ofLaurentLinearEquiv R M` extracts `f.toLaurent`. -/
@[simp, grind =]
lemma ofLaurentLinearEquiv_symm_apply (f : FormalWitt M) :
    (ofLaurentLinearEquiv R M).symm f = f.toLaurent := rfl

end Module

section LieAlgebra

variable {R : Type*} [CommRing R]

/-- The Witt Lie bracket `[f, g]_W = f * D g - g * D f` on `FormalWitt R`. -/
instance instBracket : Bracket (FormalWitt R) (FormalWitt R) :=
  ⟨fun f g ↦ ofLaurent (f.toLaurent * LaurentSeries.derivative R g.toLaurent -
    g.toLaurent * LaurentSeries.derivative R f.toLaurent)⟩

/-- Definitional formula for the Witt Lie bracket on `FormalWitt R`. -/
lemma bracket_def (f g : FormalWitt R) :
    ⁅f, g⁆ = ofLaurent (f.toLaurent * LaurentSeries.derivative R g.toLaurent -
      g.toLaurent * LaurentSeries.derivative R f.toLaurent) := rfl

/-- Underlying Laurent series of the Witt Lie bracket `⁅f, g⁆`. -/
@[simp, grind =]
lemma toLaurent_lie (f g : FormalWitt R) :
    ⁅f, g⁆.toLaurent = f.toLaurent * LaurentSeries.derivative R g.toLaurent -
      g.toLaurent * LaurentSeries.derivative R f.toLaurent := rfl

/-- Witt Lie bracket on wrapped Laurent series `ofLaurent f` and `ofLaurent g`. -/
@[simp, grind =]
lemma ofLaurent_lie (f g : R⸨X⸩) :
    ⁅ofLaurent f, ofLaurent g⁆ =
      ofLaurent (f * LaurentSeries.derivative R g - g * LaurentSeries.derivative R f) := rfl

/-- `FormalWitt R` is a Lie ring over any commutative ring `R`. -/
instance instLieRing : LieRing (FormalWitt R) where
  add_lie _ _ _ := by ext1; simp only [toLaurent_lie, toLaurent_add, map_add]; ring
  lie_add _ _ _ := by ext1; simp only [toLaurent_lie, toLaurent_add, map_add]; ring
  lie_self _ := by ext1; simp
  leibniz_lie _ _ _ := by
    ext1; simp only [toLaurent_lie, toLaurent_add, map_sub, LaurentSeries.derivative_mul]; ring

/-- `FormalWitt R` is an `R`-Lie algebra over any commutative ring `R`. -/
instance instLieAlgebra : LieAlgebra R (FormalWitt R) where
  lie_smul _ _ _ := by
    ext1
    simp only [toLaurent_lie, toLaurent_smul, map_smul, smul_sub, mul_smul_comm, smul_mul_assoc]

variable (R) in
/-- The `n`-th Witt generator `ℓ_n = -X^{n+1}` in `FormalWitt R` (`n ∈ ℤ`). -/
def gen (n : ℤ) : FormalWitt R := ofLaurent (-single (n + 1) (1 : R))

variable (R) in
/-- Definitional unfolding of `FormalWitt.gen R n`. -/
lemma gen_def (n : ℤ) : gen R n = ofLaurent (-single (n + 1) (1 : R)) := rfl

/-- The underlying Laurent series of `gen R n` is `-single (n + 1) 1`. -/
@[simp, grind =]
lemma toLaurent_gen (n : ℤ) : (gen R n).toLaurent = -single (n + 1) (1 : R) := rfl

end LieAlgebra

end FormalWitt

namespace LaurentSeries

variable {R : Type*} [CommRing R]

variable (R) in
/-- The `n`-th Witt mode derivation `L_n := -X^{n+1} D` on `R⸨X⸩` (`n ∈ ℤ`). -/
def wittDerivation (n : ℤ) : Derivation R R⸨X⸩ R⸨X⸩ :=
  (-single (n + 1) (1 : R)) • TauCeti.laurentSeriesDerivation R

variable (R) in
/-- Definitional unfolding of `LaurentSeries.wittDerivation R n`. -/
lemma wittDerivation_def (n : ℤ) :
    wittDerivation R n = (-single (n + 1) (1 : R)) • TauCeti.laurentSeriesDerivation R := rfl

/-- Evaluating `wittDerivation R n` on `f` yields `-X^{n+1} * derivative R f`. -/
@[grind =]
lemma wittDerivation_apply (n : ℤ) (f : R⸨X⸩) :
    wittDerivation R n f = -single (n + 1) (1 : R) * derivative R f := by simp [wittDerivation]

/-- Action of the Witt mode derivation `L_n = -X^{n+1} D` on Laurent monomials:
`L_n (a X^k) = (-k • a) X^{k + n}` for all `n, k ∈ ℤ` and `a ∈ R`. -/
@[simp, grind =]
theorem wittDerivation_single (n k : ℤ) (a : R) :
    wittDerivation R n (single k a) = single (k + n) ((-k) • a) := by
  rw [wittDerivation_apply, derivative_apply, hasseDeriv_single, Ring.choose_one_right,
    neg_mul, single_mul_single, one_mul, ← single_neg, neg_smul]
  congr 2; push_cast; omega

end LaurentSeries

namespace FormalWitt

section DerivationBridge

variable {R : Type*} [CommRing R]

variable (R) in
/-- The `R`-Lie algebra homomorphism `f ↦ f • D` embedding `FormalWitt R` into the commutator Lie
algebra `Derivation R R⸨X⸩ R⸨X⸩` of formal Laurent derivations. -/
def toDerivation : FormalWitt R →ₗ⁅R⁆ Derivation R R⸨X⸩ R⸨X⸩ where
  toFun f := f.toLaurent • TauCeti.laurentSeriesDerivation R
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [smul_assoc]
  map_lie' {_ _} := by rw [LaurentSeries.lie_smul_laurentSeriesDerivation]; simp

/-- Definitional formula for `FormalWitt.toDerivation R f`. -/
lemma toDerivation_def (f : FormalWitt R) :
    toDerivation R f = f.toLaurent • TauCeti.laurentSeriesDerivation R := rfl

/-- Evaluating `toDerivation R f` at `g` yields `f.toLaurent * derivative R g`. -/
@[simp, grind =]
lemma toDerivation_apply (f : FormalWitt R) (g : R⸨X⸩) :
    toDerivation R f g = f.toLaurent * LaurentSeries.derivative R g := by simp [toDerivation]

/-- Evaluating `toDerivation R f` on the coordinate `X` recovers `f.toLaurent`. -/
@[grind =]
lemma toDerivation_apply_single_one (f : FormalWitt R) :
    toDerivation R f (single 1 (1 : R)) = f.toLaurent := by
  simp [toDerivation_apply, LaurentSeries.derivative_apply]

/-- `FormalWitt.toDerivation R` is injective over every commutative ring `R`. -/
theorem toDerivation_injective : Function.Injective (toDerivation R) := fun _ _ h ↦
  FormalWitt.ext (TauCeti.smul_laurentSeriesDerivation_inj.mp h)

/-- `FormalWitt.toDerivation R` maps `gen R n` (`ℓ_n`) to `LaurentSeries.wittDerivation R n`
(`L_n`). -/
@[simp, grind =]
theorem toDerivation_gen (n : ℤ) :
    toDerivation R (gen R n) = LaurentSeries.wittDerivation R n := rfl

/-- Witt commutation relation in `FormalWitt R`: `⁅ℓ_m, ℓ_n⁆ = (m - n) • ℓ_{m + n}` for all
`m, n ∈ ℤ` over any commutative ring `R`. -/
@[simp, grind =]
theorem lie_gen (m n : ℤ) :
    ⁅gen R m, gen R n⁆ = (m - n) • gen R (m + n) := by
  ext k
  rw [toLaurent_lie, toLaurent_zsmul, toLaurent_gen, toLaurent_gen, toLaurent_gen,
    LaurentSeries.derivative_apply, LaurentSeries.derivative_apply, map_neg, map_neg,
    LaurentSeries.hasseDeriv_single, LaurentSeries.hasseDeriv_single,
    Ring.choose_one_right, Ring.choose_one_right]
  simp only [Nat.cast_one, neg_mul_neg, single_mul_single, one_mul]
  have heq1 : m + 1 + (n + 1 - 1) = m + n + 1 := by omega
  have heq2 : n + 1 + (m + 1 - 1) = m + n + 1 := by omega
  rw [heq1, heq2, coeff_sub, coeff_smul, coeff_neg, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
  by_cases hk : k = m + n + 1
  · subst hk; simp only [coeff_single_same]; push_cast; ring
  · simp [coeff_single_of_ne hk]

/-- Specializing `lie_gen` at `(1, -1)`: `⁅ℓ_1, ℓ_{-1}⁆ = 2 • ℓ_0`. -/
theorem lie_gen_one_neg_one : ⁅gen R 1, gen R (-1)⁆ = (2 : ℤ) • gen R 0 := by rw [lie_gen]; norm_num

/-- Specializing `lie_gen` at `(0, 1)`: `⁅ℓ_0, ℓ_1⁆ = - ℓ_1`. -/
theorem lie_gen_zero_one : ⁅gen R 0, gen R 1⁆ = -gen R 1 := by
  rw [lie_gen, zero_sub, zero_add, neg_one_smul]

/-- Specializing `lie_gen` at `(0, -1)`: `⁅ℓ_0, ℓ_{-1}⁆ = ℓ_{-1}`. -/
theorem lie_gen_zero_neg_one : ⁅gen R 0, gen R (-1)⁆ = gen R (-1) := by
  rw [lie_gen, sub_neg_eq_add, zero_add, zero_add, one_smul]

/-- Over a nontrivial commutative ring `R`, the Witt generators `gen R n` are pairwise distinct. -/
theorem gen_injective [Nontrivial R] : Function.Injective (gen R) := fun m n h ↦ by
  have hc := congrArg (fun f : FormalWitt R ↦ f.toLaurent.coeff (m + 1)) h
  simp only [toLaurent_gen, coeff_neg, coeff_single_same] at hc
  by_contra hmn; rw [coeff_single_of_ne (by omega : m + 1 ≠ n + 1), neg_zero] at hc
  exact neg_ne_zero.mpr one_ne_zero hc

/-- Over a nontrivial commutative ring `R`, every Witt generator `gen R n` is nonzero. -/
theorem gen_ne_zero [Nontrivial R] (n : ℤ) : gen R n ≠ 0 := fun h ↦ by
  simpa using congrArg (fun f : FormalWitt R ↦ f.toLaurent.coeff (n + 1)) h

end DerivationBridge

section ContinuousDerivations

variable (K : Type*) [Field K]

/-- Over any field `K`, `FormalWitt K` is canonically isomorphic as a `K`-Lie algebra to the Lie
subalgebra `TauCeti.continuousDerivationsLieSubalgebra K` of `X`-adically continuous
`K`-derivations of `K⸨X⸩`. -/
def continuousDerivationsLieEquiv :
    FormalWitt K ≃ₗ⁅K⁆ TauCeti.continuousDerivationsLieSubalgebra K where
  toFun f := ⟨toDerivation K f, TauCeti.mem_continuousDerivationsLieSubalgebra.mpr
    (TauCeti.continuous_smul_laurentSeriesDerivation f.toLaurent)⟩
  invFun δ := ofLaurent ((δ : Derivation K K⸨X⸩ K⸨X⸩) (single 1 1))
  map_add' f g := Subtype.ext (map_add (toDerivation K) f g)
  map_smul' c f := Subtype.ext (map_smul (toDerivation K) c f)
  map_lie' {f g} := Subtype.ext (LieHom.map_lie (toDerivation K) f g)
  left_inv f := by ext1; simp
  right_inv δ := Subtype.ext
    (δ.val.eq_smul_laurentSeriesDerivation
      (TauCeti.mem_continuousDerivationsLieSubalgebra.mp δ.property)).symm

/-- Coercing `continuousDerivationsLieEquiv K f` to a derivation recovers `toDerivation K f`. -/
@[simp, grind =]
lemma coe_continuousDerivationsLieEquiv_apply (f : FormalWitt K) :
    (continuousDerivationsLieEquiv K f : Derivation K K⸨X⸩ K⸨X⸩) = toDerivation K f := rfl

/-- The inverse of `continuousDerivationsLieEquiv K` evaluates a continuous derivation at `X`. -/
@[simp, grind =]
lemma continuousDerivationsLieEquiv_symm_apply (δ : TauCeti.continuousDerivationsLieSubalgebra K) :
    (continuousDerivationsLieEquiv K).symm δ =
      ofLaurent ((δ : Derivation K K⸨X⸩ K⸨X⸩) (single 1 1)) := rfl

end ContinuousDerivations

section Sl2Subalgebra

variable (R : Type*) [CommRing R]

private lemma mem_sl2Set_exists {u : FormalWitt R}
    (hu : u ∈ ({gen R (-1), gen R 0, gen R 1} : Set (FormalWitt R))) :
    ∃ a ∈ ({-1, 0, 1} : Set ℤ), u = gen R a := by
  rcases hu with rfl | rfl | hu
  · exact ⟨-1, by simp, rfl⟩
  · exact ⟨0, by simp, rfl⟩
  · exact ⟨1, by simp, Set.mem_singleton_iff.mp hu⟩

/-- The projective `𝔰𝔩₂`-subalgebra `span_R {ℓ_{-1}, ℓ_0, ℓ_1}` of `FormalWitt R`. -/
def sl2Subalgebra : LieSubalgebra R (FormalWitt R) where
  __ := Submodule.span R ({gen R (-1), gen R 0, gen R 1} : Set (FormalWitt R))
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨a, ha, rfl⟩ := mem_sl2Set_exists R hu
        obtain ⟨b, hb, rfl⟩ := mem_sl2Set_exists R hv
        rw [lie_gen]
        rcases ha with rfl | rfl | ha' <;> rcases hb with rfl | rfl | hb'
        · simp
        · exact zsmul_mem (Submodule.subset_span (by simp)) _
        · rw [Set.mem_singleton_iff.mp hb']; exact zsmul_mem (Submodule.subset_span (by simp)) _
        · exact zsmul_mem (Submodule.subset_span (by simp)) _
        · simp
        · rw [Set.mem_singleton_iff.mp hb']; exact zsmul_mem (Submodule.subset_span (by simp)) _
        · rw [Set.mem_singleton_iff.mp ha']; exact zsmul_mem (Submodule.subset_span (by simp)) _
        · rw [Set.mem_singleton_iff.mp ha']; exact zsmul_mem (Submodule.subset_span (by simp)) _
        · rw [Set.mem_singleton_iff.mp ha', Set.mem_singleton_iff.mp hb']; simp
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

/-- The underlying `R`-submodule of `sl2Subalgebra R` is the span of `{ℓ_{-1}, ℓ_0, ℓ_1}`. -/
lemma sl2Subalgebra_toSubmodule : (sl2Subalgebra R).toSubmodule =
    Submodule.span R ({gen R (-1), gen R 0, gen R 1} : Set (FormalWitt R)) := rfl

/-- Membership in `sl2Subalgebra R` holds iff `x` lies in the `R`-span of `{ℓ_{-1}, ℓ_0, ℓ_1}`. -/
@[simp, grind =]
lemma mem_sl2Subalgebra_iff {x : FormalWitt R} : x ∈ sl2Subalgebra R ↔
    x ∈ Submodule.span R ({gen R (-1), gen R 0, gen R 1} : Set (FormalWitt R)) := Iff.rfl

/-- The Witt generator `ℓ_{-1}` belongs to `sl2Subalgebra R`. -/
lemma gen_neg_one_mem_sl2Subalgebra : gen R (-1) ∈ sl2Subalgebra R :=
  Submodule.subset_span (by simp)

/-- The Witt generator `ℓ_0` belongs to `sl2Subalgebra R`. -/
lemma gen_zero_mem_sl2Subalgebra : gen R 0 ∈ sl2Subalgebra R := Submodule.subset_span (by simp)

/-- The Witt generator `ℓ_1` belongs to `sl2Subalgebra R`. -/
lemma gen_one_mem_sl2Subalgebra : gen R 1 ∈ sl2Subalgebra R := Submodule.subset_span (by simp)

end Sl2Subalgebra

/-- Witt mode derivations satisfy `[L_m, L_n] = (m - n) • L_{m + n}` in
`Derivation R R⸨X⸩ R⸨X⸩` for all `m, n ∈ ℤ` over any commutative ring `R`. -/
@[simp, grind =]
theorem _root_.LaurentSeries.lie_wittDerivation {R : Type*} [CommRing R] (m n : ℤ) :
    ⁅LaurentSeries.wittDerivation R m, LaurentSeries.wittDerivation R n⁆ =
      (m - n) • LaurentSeries.wittDerivation R (m + n) := by
  rw [← toDerivation_gen, ← toDerivation_gen, ← LieHom.map_lie, lie_gen, map_zsmul,
    toDerivation_gen]

section GelfandFuks

variable (R : Type*) [CommRing R]

/-- The division-free Gelfand–Fuks `R`-bilinear form on `FormalWitt R`, defined over any
commutative ring `R` using the third Hasse derivative by `[X⁻¹](f * ∂^{(3)}(g))`. -/
def gelfandFuksForm : LinearMap.BilinForm R (FormalWitt R) :=
  (((LinearMap.mul R R⸨X⸩).compl₁₂ (ofLaurentLinearEquiv R R).symm.toLinearMap
      ((LaurentSeries.hasseDeriv R 3).comp (ofLaurentLinearEquiv R R).symm.toLinearMap)).compr₂
    (HahnSeries.coeff.linearMap (-1)))

/-- Definitional unfolding of `FormalWitt.gelfandFuksForm R`. -/
lemma gelfandFuksForm_def :
    gelfandFuksForm R = (((LinearMap.mul R R⸨X⸩).compl₁₂ (ofLaurentLinearEquiv R R).symm.toLinearMap
      ((LaurentSeries.hasseDeriv R 3).comp (ofLaurentLinearEquiv R R).symm.toLinearMap)).compr₂
      (HahnSeries.coeff.linearMap (-1))) := rfl

variable {R}

/-- Evaluating `gelfandFuksForm R f g` yields `[X⁻¹](f.toLaurent * ∂^{(3)} g.toLaurent)`. -/
@[grind =]
lemma gelfandFuksForm_apply (f g : FormalWitt R) :
    gelfandFuksForm R f g = (f.toLaurent * LaurentSeries.hasseDeriv R 3 g.toLaurent).coeff (-1) :=
  rfl

private lemma order_le_orderTop_laurent (f : R⸨X⸩) : (f.order : WithTop ℤ) ≤ f.orderTop := by
  by_cases hf : f = 0 <;> simp [hf, order_eq_orderTop_of_ne_zero]

private lemma le_orderTop_toLaurent_lie {M : ℤ} {f g : FormalWitt R}
    (hf : (M : WithTop ℤ) ≤ f.toLaurent.orderTop)
    (hg : (M : WithTop ℤ) ≤ g.toLaurent.orderTop) :
    ((2 * M - 1 : ℤ) : WithTop ℤ) ≤ ⁅f, g⁆.toLaurent.orderTop := by
  have hmul (u v : R⸨X⸩) (hu : (M : WithTop ℤ) ≤ u.orderTop)
      (hv : (M : WithTop ℤ) ≤ v.orderTop) :
      ((2 * M - 1 : ℤ) : WithTop ℤ) ≤ (u * LaurentSeries.derivative R v).orderTop := by
    have hdv : ((M - 1 : ℤ) : WithTop ℤ) ≤ (LaurentSeries.derivative R v).orderTop := by
      refine le_orderTop_iff_forall.mpr fun m hm ↦ ?_
      have hm' : m + 1 < M := by
        have hlt : m < M - 1 := by exact_mod_cast hm
        omega
      rw [LaurentSeries.coeff_derivative,
        coeff_eq_zero_of_lt_orderTop (hv.trans_lt' (by exact_mod_cast hm')), smul_zero]
    have hsum : ((2 * M - 1 : ℤ) : WithTop ℤ) = (M : WithTop ℤ) + ((M - 1 : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]; congr 1; omega
    exact hsum.le.trans ((add_le_add hu hdv).trans orderTop_add_le_mul)
  rw [toLaurent_lie]
  exact (le_min (hmul _ _ hf hg) (hmul _ _ hg hf)).trans min_orderTop_le_orderTop_sub

private lemma coeff_mul_hasseDeriv_eq_sum_Icc (k : ℕ) {M N : ℤ} {u v : R⸨X⸩}
    (hu : (M : WithTop ℤ) ≤ u.orderTop) (hv : (N : WithTop ℤ) ≤ v.orderTop) (n : ℤ) :
    (u * LaurentSeries.hasseDeriv R k v).coeff n =
      ∑ j ∈ Finset.Icc N (n + k - M),
        Ring.choose j k • (u.coeff (n + k - j) * v.coeff j) := by
  rw [coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ ↦ ij.2 + k) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij _
    obtain ⟨hi, hj, hij⟩ := Finset.mem_antidiagonal.mp hij
    refine Finset.mem_Icc.mpr ⟨by by_contra! h; exact hj (by rw [LaurentSeries.hasseDeriv_coeff,
      coeff_eq_zero_of_lt_orderTop (hv.trans_lt' (by exact_mod_cast h)), smul_zero]),
      by by_contra! h; exact hi (coeff_eq_zero_of_lt_orderTop
        (hu.trans_lt' (by exact_mod_cast (by omega : i < M))))⟩
  · rintro ⟨_, _⟩ hij _ ⟨_, _⟩ hij' _ h
    rw [Finset.mem_antidiagonal] at hij hij'; simp only at h; ext <;> simp only <;> omega
  · intro j _ hj
    refine ⟨(n + k - j, j - k), Finset.mem_antidiagonal.mpr
      ⟨fun h ↦ hj (by simp [h]), fun h ↦ hj ?_,
      by omega⟩, ?_, by omega⟩
    · rw [LaurentSeries.hasseDeriv_coeff, sub_add_cancel] at h; rw [← mul_smul_comm, h, mul_zero]
    · rwa [LaurentSeries.hasseDeriv_coeff, sub_add_cancel, mul_smul_comm]
  · rintro ⟨i, j⟩ hij _
    rw [Finset.mem_antidiagonal] at hij
    rw [LaurentSeries.hasseDeriv_coeff, show i = n + k - (j + k) by omega, mul_smul_comm]

private lemma coeff_toLaurent_lie_eq_sum_Icc {M : ℤ} {f g : FormalWitt R}
    (hf : (M : WithTop ℤ) ≤ f.toLaurent.orderTop)
    (hg : (M : WithTop ℤ) ≤ g.toLaurent.orderTop) (n : ℤ) :
    ⁅f, g⁆.toLaurent.coeff n =
      ∑ i ∈ Finset.Icc M (n + 1 - M),
        (n + 1 - 2 * i) • (f.toLaurent.coeff i * g.toLaurent.coeff (n + 1 - i)) := by
  have h1 := coeff_mul_hasseDeriv_eq_sum_Icc 1 hf hg n
  have h2 := coeff_mul_hasseDeriv_eq_sum_Icc 1 hg hf n
  simp only [Nat.cast_one, Ring.choose_one_right] at h1 h2
  have h1' : (f.toLaurent * LaurentSeries.hasseDeriv R 1 g.toLaurent).coeff n =
      ∑ i ∈ Finset.Icc M (n + 1 - M),
        (n + 1 - i) • (f.toLaurent.coeff i * g.toLaurent.coeff (n + 1 - i)) := by
    rw [h1]
    exact Finset.sum_bij (fun j _ ↦ n + 1 - j)
      (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨n + 1 - i, by rw [Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
      (fun j _ ↦ by rw [show n + 1 - (n + 1 - j) = j by omega])
  rw [toLaurent_lie, LaurentSeries.derivative_apply, LaurentSeries.derivative_apply, coeff_sub,
    h1', h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (g.toLaurent.coeff _), ← sub_smul, show n + 1 - i - i = n + 1 - 2 * i by ring]

/-- Finite-interval coefficient expansion of `gelfandFuksForm`: whenever `(M : WithTop ℤ)` bounds
the orders of `f` and `g` from below, only indices `j ∈ [M, 2 - M]` contribute to
`gelfandFuksForm R f g`. -/
theorem gelfandFuksForm_eq_sum_Icc {M : ℤ} {f g : FormalWitt R}
    (hf : (M : WithTop ℤ) ≤ f.toLaurent.orderTop)
    (hg : (M : WithTop ℤ) ≤ g.toLaurent.orderTop) :
    gelfandFuksForm R f g =
      ∑ j ∈ Finset.Icc M (2 - M),
        Ring.choose j 3 • (f.toLaurent.coeff (2 - j) * g.toLaurent.coeff j) := by
  rw [gelfandFuksForm_apply]
  simpa [show (-1 : ℤ) + (3 : ℕ) = 2 by omega] using coeff_mul_hasseDeriv_eq_sum_Icc 3 hf hg (-1)

/-- Over every commutative ring `R` (including characteristics `2` and `3`), the division-free
Gelfand–Fuks form is strictly alternating: `gelfandFuksForm R f f = 0`. -/
@[simp, grind =]
theorem gelfandFuksForm_self (f : FormalWitt R) :
    gelfandFuksForm R f f = 0 := by
  have hf := order_le_orderTop_laurent f.toLaurent
  rw [gelfandFuksForm_eq_sum_Icc hf hf]
  refine Finset.sum_involution (fun j _ ↦ 2 - j) ?_ ?_ ?_ ?_
  · intro j _
    rw [show 2 - (2 - j) = j by omega, mul_comm (f.toLaurent.coeff j), ← add_smul,
      add_comm (Ring.choose j 3), Ring.choose_two_sub_three_add_int, zero_smul]
  · intro j _ hne heq
    have hj : j = 1 := by omega
    subst hj; exact (hne (by rw [Ring.choose_one_three_int, zero_smul])).elim
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro j _; omega

/-- Skew-symmetry of `gelfandFuksForm` over every commutative ring `R`. -/
theorem gelfandFuksForm_swap (f g : FormalWitt R) :
    gelfandFuksForm R f g = -gelfandFuksForm R g f := by
  have h := gelfandFuksForm_self (f + g)
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, gelfandFuksForm_self,
    gelfandFuksForm_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Mode evaluation of `gelfandFuksForm` on Witt generators `(gen R m, gen R n)`: equals
`((Ring.choose (n + 1) 3 : ℤ) : R)` when `m + n = 0` and `0` otherwise. -/
@[simp, grind =]
theorem gelfandFuksForm_gen (m n : ℤ) :
    gelfandFuksForm R (gen R m) (gen R n) =
      if m + n = 0 then ((Ring.choose (n + 1) 3 : ℤ) : R) else 0 := by
  rw [gelfandFuksForm_apply, toLaurent_gen, toLaurent_gen, map_neg, neg_mul_neg,
    LaurentSeries.hasseDeriv_single, coeff_single_mul, one_mul, Nat.cast_ofNat, zsmul_one]
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, show -1 - (m + 1) = n + 1 - 3 by omega, coeff_single_same]
  · rw [ite_eq_right hmn, coeff_single_of_ne (by omega : -1 - (m + 1) ≠ n + 1 - 3)]

/-- Along the antidiagonal `m + n = 0`, `gelfandFuksForm R (gen R m) (gen R n)` equals
`-((Ring.choose (m + 1) 3 : ℤ) : R)`. -/
theorem gelfandFuksForm_gen_of_add_eq_zero {m n : ℤ} (hmn : m + n = 0) :
    gelfandFuksForm R (gen R m) (gen R n) = -((Ring.choose (m + 1) 3 : ℤ) : R) := by
  rw [gelfandFuksForm_gen, ite_eq_left hmn, show n + 1 = 2 - (m + 1) by omega,
    Ring.choose_two_sub_three_int, Int.cast_neg]

/-- `gelfandFuksForm R` vanishes identically on `sl2Subalgebra R = span_R {ℓ_{-1}, ℓ_0, ℓ_1}`. -/
theorem gelfandFuksForm_eq_zero_of_mem_sl2Subalgebra {x y : FormalWitt R}
    (hx : x ∈ sl2Subalgebra R) (hy : y ∈ sl2Subalgebra R) :
    gelfandFuksForm R x y = 0 := by
  rw [mem_sl2Subalgebra_iff] at hx hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha, rfl⟩ := mem_sl2Set_exists R hu
      obtain ⟨b, _, rfl⟩ := mem_sl2Set_exists R hv
      rw [gelfandFuksForm_gen]
      split_ifs with hab
      · rcases ha with rfl | rfl | ha'
        · obtain rfl : b = 1 := by omega
          simp
        · obtain rfl : b = 0 := by omega
          simp
        · rw [Set.mem_singleton_iff.mp ha'] at hab
          obtain rfl : b = -1 := by omega
          simp
      · rfl
    | zero => exact map_zero _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [map_smul, ih, smul_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
  | smul c _ _ ih => rw [map_smul, LinearMap.smul_apply, ih, smul_zero]

private lemma gelfandFuksForm_lie_eq_double_sum {M : ℤ} (hM : M ≤ 0) {f g h : FormalWitt R}
    (hf : (M : WithTop ℤ) ≤ f.toLaurent.orderTop)
    (hg : (M : WithTop ℤ) ≤ g.toLaurent.orderTop)
    (hh : (M : WithTop ℤ) ≤ h.toLaurent.orderTop) :
    gelfandFuksForm R ⁅f, g⁆ h =
      ∑ x ∈ Finset.Icc M (3 - 2 * M) ×ˢ Finset.Icc M (3 - 2 * M),
        ((x.2 - x.1) * Ring.choose (3 - x.1 - x.2) 3) •
          (f.toLaurent.coeff x.1 * g.toLaurent.coeff x.2 *
            h.toLaurent.coeff (3 - x.1 - x.2)) := by
  have hfg := le_orderTop_toLaurent_lie hf hg
  have hhN : ((2 * M - 1 : ℤ) : WithTop ℤ) ≤ h.toLaurent.orderTop :=
    le_trans (by exact_mod_cast (by omega : 2 * M - 1 ≤ M)) hh
  rw [gelfandFuksForm_eq_sum_Icc hfg hhN]
  have hterm (k : ℤ) :
      Ring.choose k 3 • (⁅f, g⁆.toLaurent.coeff (2 - k) * h.toLaurent.coeff k) =
        ∑ i ∈ Finset.Icc M (3 - k - M),
          ((3 - k - 2 * i) * Ring.choose k 3) •
            (f.toLaurent.coeff i * g.toLaurent.coeff (3 - k - i) * h.toLaurent.coeff k) := by
    rw [coeff_toLaurent_lie_eq_sum_Icc hf hg (2 - k), show 2 - k + 1 - M = 3 - k - M by omega,
      Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show 2 - k + 1 - 2 * i = 3 - k - 2 * i by omega,
      show 2 - k + 1 - i = 3 - k - i by omega, smul_mul_assoc, smul_smul,
      mul_comm (Ring.choose k 3)]
  simp_rw [hterm]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun ki _ _ ↦ (ki.2, 3 - ki.1 - ki.2)) ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hki hne
    rw [Finset.mem_sigma] at hki
    have hkI : 2 * M - 1 ≤ k ∧ k ≤ 2 - (2 * M - 1) := Finset.mem_Icc.mp hki.1
    have hiI : M ≤ i ∧ i ≤ 3 - k - M := Finset.mem_Icc.mp hki.2
    have hMk : M ≤ k := by
      by_contra! hlt
      exact hne (by dsimp; rw [coeff_eq_zero_of_lt_orderTop
        (hh.trans_lt' (by exact_mod_cast hlt)), mul_zero, smul_zero])
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; dsimp; omega
  · rintro ⟨k₁, i₁⟩ _ _ ⟨k₂, i₂⟩ _ _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    dsimp at h1 h2; have hk : k₁ = k₂ := by omega
    subst h1 hk; rfl
  · rintro ⟨i, j⟩ hij hne
    have hiI := Finset.mem_Icc.mp (Finset.mem_product.mp hij).1
    have hjI := Finset.mem_Icc.mp (Finset.mem_product.mp hij).2
    have hMk : M ≤ 3 - i - j := by
      by_contra! hlt
      exact hne (by dsimp; rw [coeff_eq_zero_of_lt_orderTop
        (hh.trans_lt' (by exact_mod_cast hlt)), mul_zero, smul_zero])
    refine ⟨⟨3 - i - j, i⟩, ?_, ?_, by simp only [Prod.mk.injEq, true_and]; omega⟩
    · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]; dsimp; omega
    · dsimp
      rwa [show 3 - (3 - i - j) - 2 * i = j - i by omega,
        show 3 - (3 - i - j) - i = j by omega]
  · rintro ⟨k, i⟩ _ _
    dsimp
    rw [show 3 - k - i - i = 3 - k - 2 * i by omega, show 3 - i - (3 - k - i) = k by omega]

private lemma double_sum_cycle_relabel {M : ℤ} (c : ℤ → ℤ → ℤ) (A B C : R⸨X⸩)
    (hC : (M : WithTop ℤ) ≤ C.orderTop) (hB : (M : WithTop ℤ) ≤ B.orderTop) :
    (∑ x ∈ Finset.Icc M (3 - 2 * M) ×ˢ Finset.Icc M (3 - 2 * M),
        c x.1 x.2 • (A.coeff x.1 * B.coeff x.2 * C.coeff (3 - x.1 - x.2))) =
      ∑ x ∈ Finset.Icc M (3 - 2 * M) ×ˢ Finset.Icc M (3 - 2 * M),
        c x.2 (3 - x.1 - x.2) •
          (C.coeff x.1 * A.coeff x.2 * B.coeff (3 - x.1 - x.2)) := by
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ (3 - x.1 - x.2, x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hjk hne
    have hjI := Finset.mem_Icc.mp (Finset.mem_product.mp hjk).1
    have hkI := Finset.mem_Icc.mp (Finset.mem_product.mp hjk).2
    have hMC : M ≤ 3 - j - k := by
      by_contra! hlt
      exact hne (by dsimp; rw [coeff_eq_zero_of_lt_orderTop
        (hC.trans_lt' (by exact_mod_cast hlt)), mul_zero, smul_zero])
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), (Finset.mem_product.mp hjk).1⟩
  · rintro ⟨j₁, k₁⟩ _ _ ⟨j₂, k₂⟩ _ _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    dsimp at h1 h2; have hk : k₁ = k₂ := by omega
    subst h2 hk; rfl
  · rintro ⟨i, j⟩ hij hne
    have hiI := Finset.mem_Icc.mp (Finset.mem_product.mp hij).1
    have hjI := Finset.mem_Icc.mp (Finset.mem_product.mp hij).2
    have hMB : M ≤ 3 - i - j := by
      by_contra! hlt
      exact hne (by dsimp; rw [coeff_eq_zero_of_lt_orderTop
        (hB.trans_lt' (by exact_mod_cast hlt)), mul_zero, smul_zero])
    refine ⟨(j, 3 - i - j), Finset.mem_product.mpr ⟨(Finset.mem_product.mp hij).2,
      Finset.mem_Icc.mpr (by omega)⟩, ?_, by simp only [Prod.mk.injEq, and_true]; omega⟩
    dsimp; rw [show 3 - j - (3 - i - j) = i by omega]
    intro h0; apply hne; dsimp
    rw [show C.coeff i * A.coeff j * B.coeff (3 - i - j) =
        A.coeff j * B.coeff (3 - i - j) * C.coeff i by ring]
    exact h0
  · rintro ⟨j, k⟩ _ _
    dsimp; rw [show 3 - (3 - j - k) - j = k by omega]; congr 1; ring

/-- **Cyclic Jacobi `2`-cocycle identity** for `gelfandFuksForm` over *every* commutative ring `R`
(including characteristics `2` and `3`):
`gelfandFuksForm R ⁅f, g⁆ h + gelfandFuksForm R ⁅g, h⁆ f + gelfandFuksForm R ⁅h, f⁆ g = 0`. -/
theorem gelfandFuksForm_jacobi (f g h : FormalWitt R) :
    gelfandFuksForm R ⁅f, g⁆ h + gelfandFuksForm R ⁅g, h⁆ f + gelfandFuksForm R ⁅h, f⁆ g = 0 := by
  let M : ℤ := min (min f.toLaurent.order g.toLaurent.order) (min h.toLaurent.order 0)
  have hM0 : M ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
  have hf : (M : WithTop ℤ) ≤ f.toLaurent.orderTop := le_trans
    (by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)) (order_le_orderTop_laurent _)
  have hg : (M : WithTop ℤ) ≤ g.toLaurent.orderTop := le_trans
    (by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)) (order_le_orderTop_laurent _)
  have hh : (M : WithTop ℤ) ≤ h.toLaurent.orderTop := le_trans
    (by exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)) (order_le_orderTop_laurent _)
  let c : ℤ → ℤ → ℤ := fun u v ↦ (v - u) * Ring.choose (3 - u - v) 3
  rw [gelfandFuksForm_lie_eq_double_sum hM0 hf hg hh,
    gelfandFuksForm_lie_eq_double_sum hM0 hg hh hf,
    gelfandFuksForm_lie_eq_double_sum hM0 hh hf hg,
    double_sum_cycle_relabel c g.toLaurent h.toLaurent f.toLaurent hf hh,
    double_sum_cycle_relabel c h.toLaurent f.toLaurent g.toLaurent hg hf,
    double_sum_cycle_relabel (fun u v ↦ c v (3 - u - v)) g.toLaurent h.toLaurent f.toLaurent hf hh,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  dsimp only [c]
  rw [← add_smul, ← add_smul,
    show 3 - x.2 - (3 - x.1 - x.2) = x.1 by omega,
    show 3 - (3 - x.1 - x.2) - x.1 = x.2 by omega,
    Ring.jacobi_choose_three_int (i := x.1) (j := x.2) (k := 3 - x.1 - x.2) (by omega),
    zero_smul]

end GelfandFuks

section Cocycle

variable (R : Type*) [CommRing R]

/-- The division-free Gelfand–Fuks bilinear form bundled as an alternating `2`-cochain on
`FormalWitt R` with values in `TrivialLieModule R (FormalWitt R) R`. -/
def gelfandFuksTwoCochain :
    twoCochain R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R) where
  val := (gelfandFuksForm R).compr₂ (TrivialLieModule.equiv R (FormalWitt R) R).symm.toLinearMap
  property := mem_twoCochain_iff.mpr fun _ ↦ by
    rw [LinearMap.compr₂_apply, gelfandFuksForm_self, map_zero]

/-- Underlying bilinear map of `gelfandFuksTwoCochain R`. -/
lemma gelfandFuksTwoCochain_def : (gelfandFuksTwoCochain R).val =
    (gelfandFuksForm R).compr₂ (TrivialLieModule.equiv R (FormalWitt R) R).symm.toLinearMap := rfl

/-- Evaluating `gelfandFuksTwoCochain R` on `(f, g)` embeds `gelfandFuksForm R f g` into
`TrivialLieModule R (FormalWitt R) R`. -/
@[simp, grind =]
lemma gelfandFuksTwoCochain_apply (f g : FormalWitt R) : gelfandFuksTwoCochain R f g =
    (TrivialLieModule.equiv R (FormalWitt R) R).symm (gelfandFuksForm R f g) := rfl

/-- The division-free Gelfand–Fuks `2`-cocycle in
`twoCocycle R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R)`. -/
def gelfandFuksTwoCocycle :
    twoCocycle R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R) where
  val := gelfandFuksTwoCochain R
  property := by
    rw [mem_twoCocycle_iff_of_trivial]
    intro f g h
    apply (TrivialLieModule.equiv R (FormalWitt R) R).injective
    simp only [gelfandFuksTwoCochain_apply, map_add, LinearEquiv.apply_symm_apply]
    have hjac := gelfandFuksForm_jacobi (R := R) f g h
    have h1 := gelfandFuksForm_swap f ⁅g, h⁆
    have h2 : gelfandFuksForm R g ⁅f, h⁆ = gelfandFuksForm R ⁅h, f⁆ g := by
      rw [gelfandFuksForm_swap g ⁅f, h⁆, ← lie_skew h f, map_neg, LinearMap.neg_apply]
    linear_combination -hjac + h1 - h2

/-- The underlying `2`-cochain of `gelfandFuksTwoCocycle R` is `gelfandFuksTwoCochain R`. -/
@[simp, grind =]
lemma coe_gelfandFuksTwoCocycle :
    (gelfandFuksTwoCocycle R).val = gelfandFuksTwoCochain R := rfl

/-- Evaluating `(gelfandFuksTwoCocycle R).val` on `(f, g)` embeds `gelfandFuksForm R f g` into
`TrivialLieModule R (FormalWitt R) R`. -/
@[grind =]
lemma gelfandFuksTwoCocycle_apply (f g : FormalWitt R) :
    (gelfandFuksTwoCocycle R).val f g =
      (TrivialLieModule.equiv R (FormalWitt R) R).symm (gelfandFuksForm R f g) := rfl

end Cocycle

/-- The **integral Virasoro Lie algebra** `𝒲̂(R)` over a commutative ring `R`, defined as the
central extension `FormalWitt R × R` sheared by `FormalWitt.gelfandFuksTwoCocycle R`. -/
abbrev _root_.VirasoroLieAlgebra (R : Type*) [CommRing R] :=
  LieAlgebra.ofTwoCocycle (gelfandFuksTwoCocycle R)

/-- The bundled central Lie algebra extension
`0 → TrivialLieModule R (FormalWitt R) R → VirasoroLieAlgebra R → FormalWitt R → 0` associated to
the division-free Gelfand–Fuks `2`-cocycle over `R`. -/
def _root_.virasoroExtension (R : Type*) [CommRing R] :
    LieAlgebra.Extension R (TrivialLieModule R (FormalWitt R) R) (FormalWitt R) :=
  LieAlgebra.Extension.ofTwoCocycle (gelfandFuksTwoCocycle R)

/-- Definitional unfolding of `virasoroExtension R` via `LieAlgebra.Extension.ofTwoCocycle`. -/
lemma _root_.virasoroExtension_def (R : Type*) [CommRing R] :
    virasoroExtension R = LieAlgebra.Extension.ofTwoCocycle (gelfandFuksTwoCocycle R) := rfl

section NonCoboundary

variable (R : Type*) [CommRing R]

/-- Canonical `R`-Lie section of `VirasoroLieAlgebra R` over `sl2Subalgebra R`, induced by the
identical vanishing of `gelfandFuksTwoCocycle R` on `span_R {ℓ_{-1}, ℓ_0, ℓ_1}`. -/
def sl2VirasoroSection : sl2Subalgebra R →ₗ⁅R⁆ VirasoroLieAlgebra R :=
  LieAlgebra.ofTwoCocycle.sectionOfVanishing (gelfandFuksTwoCocycle R) (sl2Subalgebra R)
    fun _ hx _ hy ↦ by
      rw [gelfandFuksTwoCocycle_apply, gelfandFuksForm_eq_zero_of_mem_sl2Subalgebra hx hy,
        map_zero]

/-- Evaluating `sl2VirasoroSection R x` sends `x` to `(x, 0)` in `VirasoroLieAlgebra R`. -/
@[simp, grind =]
lemma sl2VirasoroSection_apply (x : sl2Subalgebra R) :
    sl2VirasoroSection R x = LieAlgebra.ofProd (gelfandFuksTwoCocycle R) (x, 0) :=
  LieAlgebra.ofTwoCocycle.sectionOfVanishing_apply _ _ _ x

/-- Explicit functional characterization of coboundaries: `gelfandFuksTwoCocycle R` lies in the
image of `d₁₂` if and only if there exists `lam : FormalWitt R →ₗ[R] R` satisfying
`gelfandFuksForm R f g = - lam ⁅f, g⁆` for all `f, g`. -/
theorem gelfandFuksTwoCocycle_mem_range_d₁₂_iff_exists_linearMap :
    (gelfandFuksTwoCocycle R).val ∈
      LinearMap.range (d₁₂ R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R)) ↔
      ∃ lam : FormalWitt R →ₗ[R] R, ∀ f g : FormalWitt R, gelfandFuksForm R f g = -lam ⁅f, g⁆ := by
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨(TrivialLieModule.equiv R (FormalWitt R) R).toLinearMap.comp μ, fun f g ↦ ?_⟩
    have hfg : d₁₂ R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R) μ f g =
        gelfandFuksTwoCochain R f g := by rw [hμ]; rfl
    rw [d₁₂_apply_apply_ofTrivial, gelfandFuksTwoCochain_apply] at hfg
    simpa [map_neg] using congrArg (TrivialLieModule.equiv R (FormalWitt R) R) hfg.symm
  · rintro ⟨lam, hlam⟩
    refine ⟨(TrivialLieModule.equiv R (FormalWitt R) R).symm.toLinearMap.comp lam, ?_⟩
    apply Subtype.ext; ext f g
    change d₁₂ R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R)
        ((TrivialLieModule.equiv R (FormalWitt R) R).symm.toLinearMap.comp lam) f g =
      gelfandFuksTwoCochain R f g
    rw [d₁₂_apply_apply_ofTrivial, LinearMap.comp_apply, gelfandFuksTwoCochain_apply, hlam f g,
      map_neg, LinearEquiv.coe_toLinearMap]

/-- **Universal non-coboundary theorem (functional form)**: over an arbitrary commutative ring `R`,
there exists an `R`-linear functional `lam : FormalWitt R →ₗ[R] R` with
`gelfandFuksForm R f g = - lam ⁅f, g⁆` for all `f, g` if and only if `Subsingleton R`. -/
theorem exists_linearMap_gelfandFuksForm_eq_neg_lie_iff :
    (∃ lam : FormalWitt R →ₗ[R] R,
        ∀ f g : FormalWitt R, gelfandFuksForm R f g = -lam ⁅f, g⁆) ↔
      Subsingleton R := by
  constructor
  · rintro ⟨lam, hlam⟩
    have e1 := hlam (gen R 1) (gen R (-1))
    rw [lie_gen_one_neg_one, map_zsmul, gelfandFuksForm_gen, ite_eq_left (by omega),
      show (-1 : ℤ) + 1 = 0 by omega, Ring.choose_zero_succ, Int.cast_zero] at e1
    have e2 := hlam (gen R 2) (gen R (-2))
    rw [show ⁅gen R 2, gen R (-2)⁆ = (4 : ℤ) • gen R 0 by rw [lie_gen]; norm_num, map_zsmul,
      gelfandFuksForm_gen_of_add_eq_zero (by omega), show (2 : ℤ) + 1 = 3 by omega,
      Ring.choose_three_three_int, Int.cast_one] at e2
    have h4 : (4 : ℤ) • lam (gen R 0) = (2 : ℤ) • ((2 : ℤ) • lam (gen R 0)) := by
      rw [smul_smul]; norm_num
    rw [h4, neg_eq_zero.mp e1.symm, smul_zero, neg_zero] at e2
    exact subsingleton_of_zero_eq_one (neg_eq_zero.mp e2).symm
  · exact fun _ ↦ ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- **Universal non-coboundary theorem**: over an arbitrary commutative ring `R`, the division-free
Gelfand–Fuks `2`-cocycle is a coboundary in `B^2(FormalWitt R, R)` if and only if `Subsingleton R`
(holds uniformly in all characteristics, including `2` and `3`). -/
theorem gelfandFuksTwoCocycle_mem_range_d₁₂_iff :
    (gelfandFuksTwoCocycle R).val ∈
      LinearMap.range (d₁₂ R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R)) ↔
      Subsingleton R :=
  (gelfandFuksTwoCocycle_mem_range_d₁₂_iff_exists_linearMap R).trans
    (exists_linearMap_gelfandFuksForm_eq_neg_lie_iff R)

/-- Over every nontrivial commutative ring `R`, `gelfandFuksTwoCocycle R` is not a `2`-coboundary,
so its cohomology class in `H^2(FormalWitt R, R)` is nonzero. -/
theorem gelfandFuksTwoCocycle_notMem_range_d₁₂ [Nontrivial R] :
    (gelfandFuksTwoCocycle R).val ∉
      LinearMap.range (d₁₂ R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R)) := by
  rw [gelfandFuksTwoCocycle_mem_range_d₁₂_iff]
  exact not_subsingleton R

/-- Over every nontrivial commutative ring `R`, the integral Virasoro central extension
`virasoroExtension R` admits no `R`-Lie algebra splitting `s : FormalWitt R →ₗ⁅R⁆ _`. -/
theorem not_exists_lieHom_proj_comp_eq_id [Nontrivial R] :
    ¬ ∃ s : FormalWitt R →ₗ⁅R⁆ (virasoroExtension R).L,
        ∀ f : FormalWitt R, (virasoroExtension R).proj (s f) = f := by
  rintro ⟨s, hs⟩
  let sV : FormalWitt R →ₗ⁅R⁆ VirasoroLieAlgebra R := s
  let lam : FormalWitt R →ₗ[R] R :=
    -((TrivialLieModule.equiv R (FormalWitt R) R).toLinearMap.comp
      ((LinearMap.snd R (FormalWitt R) (TrivialLieModule R (FormalWitt R) R)).comp
        ((LieAlgebra.ofProdLinearEquiv (gelfandFuksTwoCocycle R)).symm.toLinearMap.comp
          sV.toLinearMap)))
  have hcob : ∀ f g : FormalWitt R, gelfandFuksForm R f g = -lam ⁅f, g⁆ := fun f g ↦ by
    have hsnd := congrArg
      (fun v : VirasoroLieAlgebra R ↦
        TrivialLieModule.equiv R (FormalWitt R) R
          ((LieAlgebra.ofProd (gelfandFuksTwoCocycle R)).symm v).2) (sV.map_lie f g).symm
    have hf1 : ((LieAlgebra.ofProd (gelfandFuksTwoCocycle R)).symm (sV f)).1 = f := hs f
    have hg1 : ((LieAlgebra.ofProd (gelfandFuksTwoCocycle R)).symm (sV g)).1 = g := hs g
    rw [LieAlgebra.bracket_ofTwoCocycle] at hsnd
    simp only [Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero, hf1, hg1,
      twoCochain_val_apply, gelfandFuksTwoCocycle_apply, LinearEquiv.apply_symm_apply] at hsnd
    simpa [lam] using hsnd
  exact not_subsingleton R ((exists_linearMap_gelfandFuksForm_eq_neg_lie_iff R).mp ⟨lam, hcob⟩)

end NonCoboundary

/-- Over `ℤ`, the integral Gelfand–Fuks `2`-cocycle is not a coboundary. -/
theorem gelfandFuksTwoCocycle_int_notMem_range_d₁₂ :
    (gelfandFuksTwoCocycle ℤ).val ∉
      LinearMap.range (d₁₂ ℤ (FormalWitt ℤ) (TrivialLieModule ℤ (FormalWitt ℤ) ℤ)) :=
  gelfandFuksTwoCocycle_notMem_range_d₁₂ ℤ

/-- Over `ZMod 2`, the division-free Gelfand–Fuks `2`-cocycle is not a coboundary. -/
theorem gelfandFuksTwoCocycle_zmod_two_notMem_range_d₁₂ :
    (gelfandFuksTwoCocycle (ZMod 2)).val ∉
      LinearMap.range (d₁₂ (ZMod 2) (FormalWitt (ZMod 2))
        (TrivialLieModule (ZMod 2) (FormalWitt (ZMod 2)) (ZMod 2))) :=
  gelfandFuksTwoCocycle_notMem_range_d₁₂ (ZMod 2)

/-- Over `ZMod 3`, the division-free Gelfand–Fuks `2`-cocycle is not a coboundary. -/
theorem gelfandFuksTwoCocycle_zmod_three_notMem_range_d₁₂ :
    (gelfandFuksTwoCocycle (ZMod 3)).val ∉
      LinearMap.range (d₁₂ (ZMod 3) (FormalWitt (ZMod 3))
        (TrivialLieModule (ZMod 3) (FormalWitt (ZMod 3)) (ZMod 3))) :=
  gelfandFuksTwoCocycle_notMem_range_d₁₂ (ZMod 3)

end FormalWitt
