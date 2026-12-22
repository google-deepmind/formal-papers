module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Moebius

/-!
# The Multiplicative Ring of Arithmetic Functions, Formal Derivations, and Ideal Dirichlet Inverses

This module (`PaperLib.NumberTheory.ArithmeticFunction.MultiplicativeRing`) develops the
ring-theoretic structure of arithmetic functions under Dirichlet convolution and pointwise twists,
Apostol's characterization of completely multiplicative functions, derivations attached to
completely additive arithmetic weights, and the Dirichlet convolution inverse of number-field ideal
arithmetic functions:

1. **Complete multiplicativity** (re-exported from
   `PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative`):
   `ArithmeticFunction.IsCompletelyMultiplicative` over arbitrary monoids with zero, power and
   finite product rules, closure under casts and pointwise products, and positive/negative witnesses
   (`ArithmeticFunction.zeta`, `ArithmeticFunction.id`, `ArithmeticFunction.pow`,
   `ArithmeticFunction.liouville`, versus `ArithmeticFunction.moebius` and non-multiplicative
   integer arithmetic functions).
2. **Pointwise twist distributivity and generalized Möbius inversion**: proves that pointwise
   twisting by a completely multiplicative weight distributes over Dirichlet convolution, packages
   the endomorphism `PaperLib.ArithmeticFunction.pmulRingHom`, and deduces generalized Möbius
   inversion for twisted zeta and Möbius functions.
3. **Multiplicativity of the Dirichlet inverse**: re-exports
   `ArithmeticFunction.IsMultiplicative.dirichletInverse` over arbitrary commutative rings, defines
   `PaperLib.ArithmeticFunction.IsMultiplicative.inv`, and establishes its two-sided inverse,
   uniqueness, and multiplicativity properties.
4. **Apostol's five-way characterization**: proves
   `PaperLib.ArithmeticFunction.IsMultiplicative.isCompletelyMultiplicative_inv_tfae` and all
   pairwise equivalences among complete multiplicativity, prime-power multiplicativity, convolution
   inversion by $\mu \cdot f$, equality $f^{-1} = \mu \cdot f$, and vanishing of $f^{-1}(p^k)$ for
   all primes $p$ and $k \ge 2$.
5. **Additive weights and formal derivations**: re-exports `ArithmeticFunction.IsAdditive` and
   `ArithmeticFunction.IsCompletelyAdditive` with logarithmic and prime-factor counting witnesses,
   constructs the $R$-algebra derivation `PaperLib.ArithmeticFunction.derivBy` sending
   $f \mapsto f \cdot w$, and recovers $(D_{\log} \zeta) = \Lambda * \zeta$.
6. **Number-field ideal Dirichlet inverse and norm-regrouping compatibility**: defines
   `PaperLib.IdealArithmeticFunction.inv` by well-founded recursion on `Ideal.absNorm` for any
   `f : TauCeti.IdealArithmeticFunction K` with `f 1 ≠ 0`, proves two-sided ideal convolution
   inversion, uniqueness, multiplicativity preservation, and compatibility with `TauCeti.normCoeff`.

## Main declarations

- `PaperLib.ArithmeticFunction.exists_isCompletelyMultiplicative_int`,
  `PaperLib.ArithmeticFunction.exists_not_isMultiplicative_int`: integer-valued witnesses for
  complete multiplicativity and non-multiplicativity (alongside the API re-exported from
  `PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative`).
- `PaperLib.ArithmeticFunction.pmul_mul_of_isCompletelyMultiplicative`,
  `PaperLib.ArithmeticFunction.one_pmul_of_isCompletelyMultiplicative`,
  `PaperLib.ArithmeticFunction.pmulRingHom`,
  `PaperLib.ArithmeticFunction.mul_zeta_pmul_eq_iff`: distributivity of completely multiplicative
  twists and generalized Möbius inversion.
- `PaperLib.ArithmeticFunction.IsMultiplicative.inv`,
  `PaperLib.ArithmeticFunction.IsMultiplicative.mul_inv`,
  `PaperLib.ArithmeticFunction.IsMultiplicative.inv_mul`,
  `PaperLib.ArithmeticFunction.IsMultiplicative.isMultiplicative_inv`: Dirichlet inverse of a
  multiplicative arithmetic function and preservation of multiplicativity.
- `PaperLib.ArithmeticFunction.IsMultiplicative.isCompletelyMultiplicative_inv_tfae`: Apostol's
  five-way characterization of complete multiplicativity via the Dirichlet inverse
  `PaperLib.ArithmeticFunction.IsMultiplicative.inv` over any commutative ring.
- `PaperLib.ArithmeticFunction.exists_not_isAdditive_int`,
  `PaperLib.ArithmeticFunction.exists_not_isCompletelyAdditive_real`,
  `PaperLib.ArithmeticFunction.derivBy`, `PaperLib.ArithmeticFunction.derivBy_log_zeta`:
  additive witnesses, formal derivations on the Dirichlet ring, and the von Mangoldt identity.
- `PaperLib.IdealArithmeticFunction.inv`,
  `PaperLib.IdealArithmeticFunction.convolution_inv_self`,
  `PaperLib.IdealArithmeticFunction.inv_convolution_self`,
  `PaperLib.IdealArithmeticFunction.IsMultiplicative.inv`,
  `PaperLib.normCoeff_inv_mul_self`, `PaperLib.normCoeff_mul_inv_self`: ideal Dirichlet convolution
  inverse, multiplicativity preservation, and norm-regrouping compatibility.
-/

public section

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction
open scoped zeta Moebius vonMangoldt

/-! ### Complete multiplicativity witnesses -/

section CompletelyMultiplicative

/-- Non-vacuity witness: there exists a completely multiplicative integer-valued arithmetic
function. -/
theorem exists_isCompletelyMultiplicative_int :
    ∃ f : ArithmeticFunction ℤ, f.IsCompletelyMultiplicative :=
  ⟨liouville, isCompletelyMultiplicative_liouville⟩

/-- Separation witness: there exists an integer-valued arithmetic function that is not
multiplicative. -/
theorem exists_not_isMultiplicative_int :
    ∃ f : ArithmeticFunction ℤ, ¬ f.IsMultiplicative :=
  ⟨0, fun h ↦ zero_ne_one h.map_one⟩

end CompletelyMultiplicative

/-! ### Pointwise twist distributivity and generalized Möbius inversion -/

section PmulDistributive

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Twisting on the right by a completely multiplicative weight distributes over Dirichlet
convolution: $((f * g) \cdot h) = (f \cdot h) * (g \cdot h)$. -/
theorem pmul_mul_of_isCompletelyMultiplicative (f g : ArithmeticFunction R)
    {h : ArithmeticFunction R} (hh : h.IsCompletelyMultiplicative) :
    (f * g).pmul h = f.pmul h * g.pmul h := by
  simpa only [pmul_comm _ h] using hh.pmul_mul f g

/-- Pointwise multiplication on the right by a completely multiplicative function fixes the
Dirichlet convolution identity `1`. -/
theorem one_pmul_of_isCompletelyMultiplicative {h : ArithmeticFunction R}
    (hh : h.IsCompletelyMultiplicative) :
    (1 : ArithmeticFunction R).pmul h = 1 := by
  rw [pmul_comm, hh.pmul_one]

/-- Pointwise twisting `f ↦ f.pmul h` by a completely multiplicative function `h` packaged as a
ring endomorphism of `ArithmeticFunction R` under Dirichlet convolution. -/
@[expose]
def pmulRingHom (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative) :
    ArithmeticFunction R →+* ArithmeticFunction R where
  toFun f := f.pmul h
  map_one' := one_pmul_of_isCompletelyMultiplicative hh
  map_mul' f g := pmul_mul_of_isCompletelyMultiplicative f g hh
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [add_mul]

/-- Unfolded `RingHom` definition of `PaperLib.ArithmeticFunction.pmulRingHom`. -/
theorem pmulRingHom_def (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative) :
    pmulRingHom h hh =
      { toFun := fun f ↦ f.pmul h
        map_one' := one_pmul_of_isCompletelyMultiplicative hh
        map_mul' := fun f g ↦ pmul_mul_of_isCompletelyMultiplicative f g hh
        map_zero' := by ext; simp
        map_add' := fun f g ↦ by ext; simp [add_mul] } := rfl

/-- Evaluation of `PaperLib.ArithmeticFunction.pmulRingHom` on an arithmetic function `f`. -/
@[simp, grind =]
theorem pmulRingHom_apply (h : ArithmeticFunction R) (hh : h.IsCompletelyMultiplicative)
    (f : ArithmeticFunction R) :
    pmulRingHom h hh f = f.pmul h := rfl

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- For a completely multiplicative function $h$, the pointwise twists $\zeta \cdot h$ and
$\mu \cdot h$ are right inverses in the Dirichlet ring: $(\zeta \cdot h) * (\mu \cdot h) = 1$. -/
theorem zeta_pmul_mul_moebius_pmul {h : ArithmeticFunction R}
    (hh : h.IsCompletelyMultiplicative) :
    ((ζ : ArithmeticFunction R).pmul h) * ((μ : ArithmeticFunction R).pmul h) = 1 := by
  simpa only [zeta_pmul] using hh.mul_moebius_pmul

/-- For a completely multiplicative function $h$, the pointwise twists $\mu \cdot h$ and
$\zeta \cdot h$ are left inverses in the Dirichlet ring: $(\mu \cdot h) * (\zeta \cdot h) = 1$. -/
theorem moebius_pmul_mul_zeta_pmul {h : ArithmeticFunction R}
    (hh : h.IsCompletelyMultiplicative) :
    ((μ : ArithmeticFunction R).pmul h) * ((ζ : ArithmeticFunction R).pmul h) = 1 := by
  rw [mul_comm, zeta_pmul_mul_moebius_pmul hh]

/-- Generalized Möbius inversion for twists by a completely multiplicative function $h$:
$f * (\zeta \cdot h) = g$ if and only if $f = g * (\mu \cdot h)$. -/
theorem mul_zeta_pmul_eq_iff {f g h : ArithmeticFunction R}
    (hh : h.IsCompletelyMultiplicative) :
    f * ((ζ : ArithmeticFunction R).pmul h) = g ↔
      f = g * ((μ : ArithmeticFunction R).pmul h) := by
  constructor
  · rintro rfl
    rw [mul_assoc, zeta_pmul_mul_moebius_pmul hh, mul_one]
  · rintro rfl
    rw [mul_assoc, moebius_pmul_mul_zeta_pmul hh, mul_one]

end CommRing

end PmulDistributive

/-! ### Multiplicativity of the Dirichlet inverse -/

section MultiplicativeInverse

variable {R : Type*} [CommRing R]

/-- The canonical Dirichlet convolution inverse of a multiplicative arithmetic function
`f : ArithmeticFunction R` over a commutative ring `R`, using `f 1 = 1`. -/
@[expose]
def IsMultiplicative.inv {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    ArithmeticFunction R :=
  _root_.ArithmeticFunction.dirichletInverse f ⟨1, by simp [hf.map_one], by simp [hf.map_one]⟩

/-- Unfolded `dirichletInverse` definition of
`PaperLib.ArithmeticFunction.IsMultiplicative.inv`. -/
theorem IsMultiplicative.inv_def {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    IsMultiplicative.inv hf =
      _root_.ArithmeticFunction.dirichletInverse f
        ⟨1, by simp [hf.map_one], by simp [hf.map_one]⟩ := rfl

/-- Right Dirichlet inverse identity $f * f^{-1} = 1$ for a multiplicative arithmetic function. -/
@[simp, grind =]
theorem IsMultiplicative.mul_inv {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f * IsMultiplicative.inv hf = 1 :=
  self_mul_dirichletInverse f _

/-- Left Dirichlet inverse identity $f^{-1} * f = 1$ for a multiplicative arithmetic function. -/
@[simp, grind =]
theorem IsMultiplicative.inv_mul {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    IsMultiplicative.inv hf * f = 1 :=
  dirichletInverse_mul_self f _

/-- The Dirichlet inverse of a multiplicative arithmetic function evaluates to `1` at `1`. -/
@[simp, grind =]
theorem IsMultiplicative.inv_apply_one {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    IsMultiplicative.inv hf 1 = 1 := by
  rw [IsMultiplicative.inv_def]
  simp

/-- Uniqueness of the Dirichlet inverse of a multiplicative arithmetic function: any right inverse
of `f` equals `IsMultiplicative.inv hf`. -/
theorem IsMultiplicative.eq_inv_of_mul_eq_one {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (h : f * g = 1) : g = IsMultiplicative.inv hf := by
  calc g = 1 * g := (one_mul g).symm
    _ = (IsMultiplicative.inv hf * f) * g := by rw [IsMultiplicative.inv_mul hf]
    _ = IsMultiplicative.inv hf * (f * g) := mul_assoc _ _ _
    _ = IsMultiplicative.inv hf * 1 := by rw [h]
    _ = IsMultiplicative.inv hf := mul_one _

/-- An arithmetic function `g` equals `IsMultiplicative.inv hf` if and only if `f * g = 1`. -/
theorem IsMultiplicative.eq_inv_iff_mul_eq_one {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : g = IsMultiplicative.inv hf ↔ f * g = 1 :=
  ⟨by rintro rfl; exact IsMultiplicative.mul_inv hf, IsMultiplicative.eq_inv_of_mul_eq_one hf⟩

/-- The Dirichlet convolution inverse `IsMultiplicative.inv hf` of a multiplicative arithmetic
function `f` is multiplicative. -/
theorem IsMultiplicative.isMultiplicative_inv {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) : (IsMultiplicative.inv hf).IsMultiplicative :=
  hf.dirichletInverse _

end MultiplicativeInverse

/-! ### Apostol's five-way characterization of complete multiplicativity -/

section ApostolCharacterization

variable {R : Type*} [CommRing R]

private lemma map_prime_pow_of_inv_prime_pow_eq_zero {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative)
    (h5 : ∀ p k : ℕ, p.Prime → 2 ≤ k → IsMultiplicative.inv hf (p ^ k) = 0)
    (p k : ℕ) (hp : p.Prime) : f (p ^ k) = f p ^ k := by
  have hinv_p : IsMultiplicative.inv hf p = -f p := by
    have h1 : (f * IsMultiplicative.inv hf) p = 0 := by
      rw [IsMultiplicative.mul_inv hf, one_apply_ne hp.ne_one]
    rw [_root_.ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun x y ↦ f x * IsMultiplicative.inv hf y),
      hp.divisors, Finset.sum_insert (Finset.notMem_singleton.mpr hp.ne_one.symm),
      Finset.sum_singleton, Nat.div_one, Nat.div_self hp.pos, IsMultiplicative.inv_apply_one hf,
      mul_one, hf.map_one, one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  induction k with
  | zero => rw [pow_zero, pow_zero, hf.map_one]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [zero_add, pow_one, pow_one]
    · have hp_ne1 : p ^ (k + 1) ≠ 1 :=
        (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).ne'
      have hconv : (f * IsMultiplicative.inv hf) (p ^ (k + 1)) = 0 := by
        rw [IsMultiplicative.mul_inv hf, one_apply_ne hp_ne1]
      rw [_root_.ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal' (fun x y ↦ f x * IsMultiplicative.inv hf y),
        Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ'] at hconv
      have htail :
          ∑ i ∈ Finset.range k,
            f (p ^ (k + 1) / p ^ (i + 2)) * IsMultiplicative.inv hf (p ^ (i + 2)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [h5 p (i + 2) hp (by omega), mul_zero]
      have hd1 : p ^ (k + 1) / p ^ 1 = p ^ k := by
        rw [pow_succ, pow_one, Nat.mul_div_cancel _ hp.pos]
      rw [htail, zero_add, pow_zero, Nat.div_one, IsMultiplicative.inv_apply_one hf, mul_one,
        hd1, pow_one, hinv_p, ih, mul_neg, neg_add_eq_zero] at hconv
      rw [pow_succ (f p) k, hconv]

/-- A multiplicative arithmetic function $f$ satisfies $f * (\mu \cdot f) = 1$ if and only if its
Dirichlet inverse equals $\mu \cdot f$. -/
theorem IsMultiplicative.mul_moebius_pmul_eq_one_iff_inv_eq_moebius_pmul
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f * ((μ : ArithmeticFunction R).pmul f) = 1 ↔
      IsMultiplicative.inv hf = (μ : ArithmeticFunction R).pmul f :=
  ⟨fun h ↦ (IsMultiplicative.eq_inv_of_mul_eq_one hf h).symm,
    fun h ↦ h ▸ IsMultiplicative.mul_inv hf⟩

/-- A multiplicative arithmetic function is completely multiplicative if and only if
$f * (\mu \cdot f) = 1$. -/
theorem IsMultiplicative.isCompletelyMultiplicative_iff_mul_moebius_pmul_eq_one
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.IsCompletelyMultiplicative ↔ f * ((μ : ArithmeticFunction R).pmul f) = 1 := by
  constructor
  · intro hcm
    simpa [zeta_pmul] using zeta_pmul_mul_moebius_pmul hcm
  · intro hmul
    have hinv : IsMultiplicative.inv hf = (μ : ArithmeticFunction R).pmul f :=
      (IsMultiplicative.mul_moebius_pmul_eq_one_iff_inv_eq_moebius_pmul hf).mp hmul
    have h5 : ∀ p k : ℕ, p.Prime → 2 ≤ k → IsMultiplicative.inv hf (p ^ k) = 0 := by
      intro p k hp hk
      rw [hinv, pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega),
        ite_eq_right (by omega), Int.cast_zero, zero_mul]
    exact hf.isCompletelyMultiplicative_iff_prime_pow.mpr
      (map_prime_pow_of_inv_prime_pow_eq_zero hf h5)

/-- A multiplicative arithmetic function is completely multiplicative if and only if its Dirichlet
inverse is $\mu \cdot f$. -/
theorem IsMultiplicative.isCompletelyMultiplicative_iff_inv_eq_moebius_pmul
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.IsCompletelyMultiplicative ↔
      IsMultiplicative.inv hf = (μ : ArithmeticFunction R).pmul f :=
  (IsMultiplicative.isCompletelyMultiplicative_iff_mul_moebius_pmul_eq_one hf).trans
    (IsMultiplicative.mul_moebius_pmul_eq_one_iff_inv_eq_moebius_pmul hf)

/-- A multiplicative arithmetic function is completely multiplicative if and only if its Dirichlet
inverse vanishes on all prime powers $p^k$ with $k \ge 2$. -/
theorem IsMultiplicative.isCompletelyMultiplicative_iff_inv_prime_pow_eq_zero
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f.IsCompletelyMultiplicative ↔
      ∀ p k : ℕ, p.Prime → 2 ≤ k → IsMultiplicative.inv hf (p ^ k) = 0 := by
  constructor
  · intro hcm p k hp hk
    have hinv := (IsMultiplicative.isCompletelyMultiplicative_iff_inv_eq_moebius_pmul hf).mp hcm
    rw [hinv, pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega),
      ite_eq_right (by omega), Int.cast_zero, zero_mul]
  · intro h5
    exact hf.isCompletelyMultiplicative_iff_prime_pow.mpr
      (map_prime_pow_of_inv_prime_pow_eq_zero hf h5)

/-- For a multiplicative arithmetic function $f$, prime-power multiplicativity is equivalent to
$f * (\mu \cdot f) = 1$. -/
theorem IsMultiplicative.map_prime_pow_iff_mul_moebius_pmul_eq_one
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    (∀ p k : ℕ, p.Prime → f (p ^ k) = f p ^ k) ↔
      f * ((μ : ArithmeticFunction R).pmul f) = 1 :=
  hf.isCompletelyMultiplicative_iff_prime_pow.symm.trans
    (IsMultiplicative.isCompletelyMultiplicative_iff_mul_moebius_pmul_eq_one hf)

/-- For a multiplicative arithmetic function $f$, prime-power multiplicativity is equivalent to
$f^{-1} = \mu \cdot f$. -/
theorem IsMultiplicative.map_prime_pow_iff_inv_eq_moebius_pmul
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    (∀ p k : ℕ, p.Prime → f (p ^ k) = f p ^ k) ↔
      IsMultiplicative.inv hf = (μ : ArithmeticFunction R).pmul f :=
  hf.isCompletelyMultiplicative_iff_prime_pow.symm.trans
    (IsMultiplicative.isCompletelyMultiplicative_iff_inv_eq_moebius_pmul hf)

/-- For a multiplicative arithmetic function $f$, prime-power multiplicativity is equivalent to
$f^{-1}(p^k) = 0$ for all primes $p$ and $k \ge 2$. -/
theorem IsMultiplicative.map_prime_pow_iff_inv_prime_pow_eq_zero
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    (∀ p k : ℕ, p.Prime → f (p ^ k) = f p ^ k) ↔
      ∀ p k : ℕ, p.Prime → 2 ≤ k → IsMultiplicative.inv hf (p ^ k) = 0 :=
  hf.isCompletelyMultiplicative_iff_prime_pow.symm.trans
    (IsMultiplicative.isCompletelyMultiplicative_iff_inv_prime_pow_eq_zero hf)

/-- For a multiplicative arithmetic function $f$, $f * (\mu \cdot f) = 1$ is equivalent to
$f^{-1}(p^k) = 0$ for all primes $p$ and $k \ge 2$. -/
theorem IsMultiplicative.mul_moebius_pmul_eq_one_iff_inv_prime_pow_eq_zero
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    f * ((μ : ArithmeticFunction R).pmul f) = 1 ↔
      ∀ p k : ℕ, p.Prime → 2 ≤ k → IsMultiplicative.inv hf (p ^ k) = 0 :=
  (IsMultiplicative.isCompletelyMultiplicative_iff_mul_moebius_pmul_eq_one hf).symm.trans
    (IsMultiplicative.isCompletelyMultiplicative_iff_inv_prime_pow_eq_zero hf)

/-- For a multiplicative arithmetic function $f$, $f^{-1} = \mu \cdot f$ is equivalent to
$f^{-1}(p^k) = 0$ for all primes $p$ and $k \ge 2$. -/
theorem IsMultiplicative.inv_eq_moebius_pmul_iff_inv_prime_pow_eq_zero
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    IsMultiplicative.inv hf = (μ : ArithmeticFunction R).pmul f ↔
      ∀ p k : ℕ, p.Prime → 2 ≤ k → IsMultiplicative.inv hf (p ^ k) = 0 :=
  (IsMultiplicative.isCompletelyMultiplicative_iff_inv_eq_moebius_pmul hf).symm.trans
    (IsMultiplicative.isCompletelyMultiplicative_iff_inv_prime_pow_eq_zero hf)

/-- **Apostol's five-way characterization of complete multiplicativity**: for a multiplicative
arithmetic function $f : \mathbb{N} \to R$ into any commutative ring $R$, the following five
conditions are equivalent:
1. $f$ is completely multiplicative;
2. $f(p^k) = f(p)^k$ for every prime $p$ and every $k \in \mathbb{N}$;
3. $f * (\mu \cdot f) = 1$ in the Dirichlet ring;
4. the Dirichlet inverse $f^{-1}$ equals $\mu \cdot f$;
5. $f^{-1}(p^k) = 0$ for every prime $p$ and every $k \ge 2$. -/
theorem IsMultiplicative.isCompletelyMultiplicative_inv_tfae
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    [f.IsCompletelyMultiplicative,
      ∀ p k : ℕ, p.Prime → f (p ^ k) = f p ^ k,
      f * ((μ : ArithmeticFunction R).pmul f) = 1,
      IsMultiplicative.inv hf = (μ : ArithmeticFunction R).pmul f,
      ∀ p k : ℕ, p.Prime → 2 ≤ k → IsMultiplicative.inv hf (p ^ k) = 0].TFAE := by
  tfae_have 1 ↔ 2 := hf.isCompletelyMultiplicative_iff_prime_pow
  tfae_have 1 ↔ 3 := IsMultiplicative.isCompletelyMultiplicative_iff_mul_moebius_pmul_eq_one hf
  tfae_have 1 ↔ 4 := IsMultiplicative.isCompletelyMultiplicative_iff_inv_eq_moebius_pmul hf
  tfae_have 1 ↔ 5 := IsMultiplicative.isCompletelyMultiplicative_iff_inv_prime_pow_eq_zero hf
  tfae_finish

end ApostolCharacterization

/-! ### Additive arithmetic functions and formal derivations -/

section AdditiveAndDerivations

/-- Negative witness on $\mathbb{Z}$: the convolution identity `1` is not an additive arithmetic
function. -/
theorem exists_not_isAdditive_int :
    ∃ w : ArithmeticFunction ℤ, ¬ w.IsAdditive :=
  ⟨1, fun h ↦ one_ne_zero h.map_one⟩

/-- Negative witness on $\mathbb{R}$: the convolution identity `1` is not completely additive. -/
theorem exists_not_isCompletelyAdditive_real :
    ∃ w : ArithmeticFunction ℝ, ¬ w.IsCompletelyAdditive :=
  ⟨1, fun h ↦ one_ne_zero h.map_one⟩

section Derivations

variable {R : Type*} [CommSemiring R]

/-- The formal $R$-algebra derivation $D_w : f \mapsto f \cdot w$ on the Dirichlet ring
`ArithmeticFunction R` induced by a completely additive weight `w : ArithmeticFunction R`. -/
@[expose]
def derivBy (w : ArithmeticFunction R) (hw : w.IsCompletelyAdditive) :
    Derivation R (ArithmeticFunction R) (ArithmeticFunction R) where
  toLinearMap :=
    { toFun f := f.pmul w
      map_add' f g := by ext; simp [add_mul]
      map_smul' r f := by ext; simp [smul_eq_mul, mul_assoc] }
  map_one_eq_zero' := by
    ext n
    rcases eq_or_ne n 1 with rfl | hn
    · simp [hw.map_one]
    · simp [hn]
  leibniz' f g := by
    change (f * g).pmul w = f * g.pmul w + g * f.pmul w
    ext n
    have hswap : (g * f.pmul w) n = (f.pmul w * g) n := by rw [mul_comm]
    rw [add_apply, hswap]
    simp only [pmul_apply, _root_.ArithmeticFunction.mul_apply, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul (hprod ▸ hne)
    have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hprod ▸ hne)
    rw [← hprod, hw.map_mul hx1 hx2]
    ring

/-- Unfolded underlying function definition of `PaperLib.ArithmeticFunction.derivBy`. -/
theorem derivBy_def (w : ArithmeticFunction R) (hw : w.IsCompletelyAdditive) :
    (derivBy w hw : ArithmeticFunction R → ArithmeticFunction R) = fun f ↦ f.pmul w := rfl

/-- Evaluation of the formal derivation `PaperLib.ArithmeticFunction.derivBy` on an arithmetic
function. -/
@[simp, grind =]
theorem derivBy_apply (w : ArithmeticFunction R) (hw : w.IsCompletelyAdditive)
    (f : ArithmeticFunction R) :
    derivBy w hw f = f.pmul w := rfl

/-- Applying `derivBy w hw` to the convolution unit `1` yields `0`. -/
theorem derivBy_one (w : ArithmeticFunction R) (hw : w.IsCompletelyAdditive) :
    derivBy w hw 1 = 0 :=
  Derivation.map_one_eq_zero (derivBy w hw)

/-- Leibniz rule for `derivBy w hw` wrt Dirichlet convolution:
$D_w(f * g) = D_w(f) * g + f * D_w(g)$. -/
theorem derivBy_mul_eq (w : ArithmeticFunction R) (hw : w.IsCompletelyAdditive)
    (f g : ArithmeticFunction R) :
    derivBy w hw (f * g) = derivBy w hw f * g + f * derivBy w hw g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

end Derivations

/-- Applying the logarithmic derivation `derivBy log` to $\zeta$ recovers the classical
von Mangoldt convolution identity $D_{\log}(\zeta) = \Lambda * \zeta$. -/
theorem derivBy_log_zeta :
    derivBy log isCompletelyAdditive_log ζ = vonMangoldt * ζ := by
  rw [derivBy_apply, zeta_pmul, vonMangoldt_mul_zeta]

end AdditiveAndDerivations

end PaperLib.ArithmeticFunction

/-! ### Number-field ideal Dirichlet inverse and norm-regrouping compatibility -/

namespace PaperLib.IdealArithmeticFunction

open TauCeti TauCeti.IdealArithmeticFunction
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def invAux (f : IdealArithmeticFunction K) (hf : f 1 ≠ 0)
    (A : (Ideal (𝓞 K))⁰) : ℂ :=
  if Ideal.absNorm (A : Ideal (𝓞 K)) = 1 then ↑((Units.mk0 (f 1) hf)⁻¹)
  else -↑((Units.mk0 (f 1) hf)⁻¹) *
    ∑ p ∈ (TauCeti.Ideal.divisorsAntidiagonal A).filter
      (fun p ↦ Ideal.absNorm (p.2 : Ideal (𝓞 K)) < Ideal.absNorm (A : Ideal (𝓞 K))) |>.attach,
      f p.val.1 * invAux f hf p.val.2
termination_by Ideal.absNorm (A : Ideal (𝓞 K))
decreasing_by
  exact (Finset.mem_filter.mp p.property).2

/-- The Dirichlet convolution inverse of a number-field ideal arithmetic function
`f : TauCeti.IdealArithmeticFunction K` with `f 1 ≠ 0`, defined by well-founded recursion on
`Ideal.absNorm (A : Ideal (𝓞 K))`. -/
noncomputable def inv (f : IdealArithmeticFunction K) (hf : f 1 ≠ 0) :
    IdealArithmeticFunction K :=
  invAux f hf

private lemma absNorm_eq_one_iff_eq_one {A : (Ideal (𝓞 K))⁰} :
    Ideal.absNorm (A : Ideal (𝓞 K)) = 1 ↔ A = 1 := by
  rw [Ideal.absNorm_eq_one_iff, Subtype.ext_iff, Submonoid.coe_one, Ideal.one_eq_top]

/-- Evaluation of the ideal Dirichlet inverse `PaperLib.IdealArithmeticFunction.inv` at the unit
ideal `1`. -/
@[simp, grind =]
theorem inv_one (f : IdealArithmeticFunction K) (hf : f 1 ≠ 0) :
    inv f hf 1 = (f 1)⁻¹ := by
  change invAux f hf 1 = (f 1)⁻¹
  rw [invAux, ite_eq_left (absNorm_eq_one_iff_eq_one.mpr rfl),
    Units.val_inv_eq_inv_val, Units.val_mk0]

/-- Recursive formula for `PaperLib.IdealArithmeticFunction.inv` away from the unit ideal:
$f^{-1}(\mathfrak{a}) = -f(1)^{-1}
  \sum_{\mathfrak{b}\mathfrak{c} = \mathfrak{a},\, N(\mathfrak{c}) < N(\mathfrak{a})}
  f(\mathfrak{b}) f^{-1}(\mathfrak{c}).$ -/
theorem inv_apply_of_ne_one (f : IdealArithmeticFunction K) (hf : f 1 ≠ 0)
    {A : (Ideal (𝓞 K))⁰} (hA : A ≠ 1) :
    inv f hf A = -(f 1)⁻¹ *
      ∑ p ∈ TauCeti.Ideal.divisorsAntidiagonal A with
        Ideal.absNorm (p.2 : Ideal (𝓞 K)) < Ideal.absNorm (A : Ideal (𝓞 K)),
        f p.1 * inv f hf p.2 := by
  change invAux f hf A = _
  rw [invAux, ite_eq_right (mt absNorm_eq_one_iff_eq_one.mp hA),
    Units.val_inv_eq_inv_val, Units.val_mk0]
  congr 1
  exact Finset.sum_attach
    {p ∈ TauCeti.Ideal.divisorsAntidiagonal A |
      Ideal.absNorm (p.2 : Ideal (𝓞 K)) < Ideal.absNorm (A : Ideal (𝓞 K))}
    (fun p ↦ f p.1 * invAux f hf p.2)

private lemma mem_divisorsAntidiagonal_absNorm_lt_iff {A : (Ideal (𝓞 K))⁰}
    {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰} (hp : p ∈ TauCeti.Ideal.divisorsAntidiagonal A) :
    Ideal.absNorm (p.2 : Ideal (𝓞 K)) < Ideal.absNorm (A : Ideal (𝓞 K)) ↔ p ≠ (1, A) := by
  have hmul : p.1 * p.2 = A := TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp
  have hnorm : Ideal.absNorm (A : Ideal (𝓞 K)) =
      Ideal.absNorm (p.1 : Ideal (𝓞 K)) * Ideal.absNorm (p.2 : Ideal (𝓞 K)) := by
    rw [← hmul, Submonoid.coe_mul, _root_.map_mul]
  have hp1_pos : 0 < Ideal.absNorm (p.1 : Ideal (𝓞 K)) :=
    Ideal.absNorm_pos_of_nonZeroDivisors p.1
  have hp2_pos : 0 < Ideal.absNorm (p.2 : Ideal (𝓞 K)) :=
    Ideal.absNorm_pos_of_nonZeroDivisors p.2
  constructor
  · rintro hlt rfl
    simp at hlt
  · intro hne
    have hp1_ne : p.1 ≠ 1 := by
      rintro heq
      apply hne
      rcases p with ⟨B, C⟩
      dsimp at heq hmul
      subst heq
      rw [one_mul] at hmul
      rw [hmul]
    have hp1_gt : 1 < Ideal.absNorm (p.1 : Ideal (𝓞 K)) := by
      have hne1 : Ideal.absNorm (p.1 : Ideal (𝓞 K)) ≠ 1 :=
        mt absNorm_eq_one_iff_eq_one.mp hp1_ne
      omega
    rw [hnorm]
    nlinarith

/-- Right convolution inverse law: `f.convolution (inv f hf) = delta`. -/
@[simp, grind =]
theorem convolution_inv_self (f : IdealArithmeticFunction K) (hf : f 1 ≠ 0) :
    f.convolution (inv f hf) = delta := by
  classical
  ext A
  by_cases hA : A = 1
  · subst hA
    rw [convolution_apply_one, inv_one, mul_inv_cancel₀ hf, delta_one]
  · rw [delta_of_ne_one hA, convolution_apply]
    have hmem : ((1 : (Ideal (𝓞 K))⁰), A) ∈ TauCeti.Ideal.divisorsAntidiagonal A := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have hfilter :
        (TauCeti.Ideal.divisorsAntidiagonal A).erase (1, A) =
          {p ∈ TauCeti.Ideal.divisorsAntidiagonal A |
            Ideal.absNorm (p.2 : Ideal (𝓞 K)) < Ideal.absNorm (A : Ideal (𝓞 K))} := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hne, hp⟩ ↦ ⟨hp, (mem_divisorsAntidiagonal_absNorm_lt_iff hp).mpr hne⟩,
        fun ⟨hp, hlt⟩ ↦ ⟨(mem_divisorsAntidiagonal_absNorm_lt_iff hp).mp hlt, hp⟩⟩
    rw [hfilter, inv_apply_of_ne_one f hf hA]
    dsimp only
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hf, neg_one_mul, neg_add_cancel]

/-- Left convolution inverse law: `(inv f hf).convolution f = delta`. -/
@[simp, grind =]
theorem inv_convolution_self (f : IdealArithmeticFunction K) (hf : f 1 ≠ 0) :
    (inv f hf).convolution f = delta := by
  rw [convolution_comm, convolution_inv_self]

/-- Uniqueness of the ideal Dirichlet inverse: if `f.convolution g = delta`, then `g = inv f hf`. -/
theorem eq_inv_of_convolution_eq_delta {f g : IdealArithmeticFunction K} (hf : f 1 ≠ 0)
    (hfg : f.convolution g = delta) : g = inv f hf := by
  calc g = delta.convolution g := (delta_convolution g).symm
    _ = ((inv f hf).convolution f).convolution g := by rw [inv_convolution_self]
    _ = (inv f hf).convolution (f.convolution g) := convolution_assoc _ _ _
    _ = (inv f hf).convolution delta := by rw [hfg]
    _ = inv f hf := convolution_delta _

/-- The ideal Dirichlet inverse of the convolution identity `delta` is `delta`. -/
@[simp, grind =]
theorem inv_delta (h : (delta : IdealArithmeticFunction K) 1 ≠ 0 := by simp) :
    inv (delta : IdealArithmeticFunction K) h = delta :=
  (eq_inv_of_convolution_eq_delta h (delta_convolution delta)).symm

/-- The ideal Dirichlet inverse of the constant-one function `1` is the ideal Möbius function
`moebius`. -/
@[simp, grind =]
theorem inv_one_eq_moebius (h : (1 : IdealArithmeticFunction K) 1 ≠ 0 := one_ne_zero) :
    inv (1 : IdealArithmeticFunction K) h = moebius :=
  (eq_inv_of_convolution_eq_delta h convolution_one_moebius).symm

private lemma prod_divisorsAntidiagonal_mul_injective
    {A B : (Ideal (𝓞 K))⁰} (hAB : IsRelPrime (A : Ideal (𝓞 K)) B)
    (p p' : ((Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰) × ((Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰))
    (hp : p ∈ TauCeti.Ideal.divisorsAntidiagonal A ×ˢ TauCeti.Ideal.divisorsAntidiagonal B)
    (hp' : p' ∈ TauCeti.Ideal.divisorsAntidiagonal A ×ˢ TauCeti.Ideal.divisorsAntidiagonal B)
    (heq : (p.1.1 * p.2.1, p.1.2 * p.2.2) = (p'.1.1 * p'.2.1, p'.1.2 * p'.2.2)) :
    p = p' := by
  have hpA := (Finset.mem_product.mp hp).1
  have hpB := (Finset.mem_product.mp hp).2
  have hpA' := (Finset.mem_product.mp hp').1
  have hpB' := (Finset.mem_product.mp hp').2
  have hab : p.1.1 * p.2.1 = p'.1.1 * p'.2.1 := congrArg Prod.fst heq
  have hab_val : (p.1.1 : Ideal (𝓞 K)) * p.2.1 = (p'.1.1 : Ideal (𝓞 K)) * p'.2.1 :=
    congrArg Subtype.val hab
  have ha : p.1.1 = p'.1.1 := by
    apply Subtype.ext
    apply le_antisymm <;> apply _root_.Ideal.dvd_iff_le.mp
    · exact ((hAB.of_dvd_left
        (TauCeti.Ideal.fst_dvd_of_mem_divisorsAntidiagonal hpA')).of_dvd_right
        (TauCeti.Ideal.fst_dvd_of_mem_divisorsAntidiagonal hpB)).dvd_of_dvd_mul_right
        (hab_val ▸ dvd_mul_right _ _)
    · exact ((hAB.of_dvd_left
        (TauCeti.Ideal.fst_dvd_of_mem_divisorsAntidiagonal hpA)).of_dvd_right
        (TauCeti.Ideal.fst_dvd_of_mem_divisorsAntidiagonal hpB')).dvd_of_dvd_mul_right
        (hab_val.symm ▸ dvd_mul_right _ _)
  have hb : p.2.1 = p'.2.1 := by
    apply Subtype.ext
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero p'.1.1)
    exact congrArg Subtype.val (ha ▸ hab)
  have hc : p.1.2 = p'.1.2 := by
    apply Subtype.ext
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero p'.1.1)
    exact congrArg Subtype.val ((ha ▸ (TauCeti.Ideal.mem_divisorsAntidiagonal.mp hpA)).trans
      (TauCeti.Ideal.mem_divisorsAntidiagonal.mp hpA').symm)
  have hd : p.2.2 = p'.2.2 := by
    apply Subtype.ext
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero p'.2.1)
    exact congrArg Subtype.val ((hb ▸ (TauCeti.Ideal.mem_divisorsAntidiagonal.mp hpB)).trans
      (TauCeti.Ideal.mem_divisorsAntidiagonal.mp hpB').symm)
  exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)

private lemma prod_divisorsAntidiagonal_mul_surjective
    {A B : (Ideal (𝓞 K))⁰} {q : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰}
    (hq : q ∈ TauCeti.Ideal.divisorsAntidiagonal (A * B)) :
    ∃ p ∈ TauCeti.Ideal.divisorsAntidiagonal A ×ˢ TauCeti.Ideal.divisorsAntidiagonal B,
      (p.1.1 * p.2.1, p.1.2 * p.2.2) = q := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul
    (TauCeti.Ideal.fst_dvd_of_mem_divisorsAntidiagonal hq)
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  have hA : a * c ≠ 0 := hc ▸ nonZeroDivisors.coe_ne_zero A
  have hB : b * d ≠ 0 := hd ▸ nonZeroDivisors.coe_ne_zero B
  let a₀ : (Ideal (𝓞 K))⁰ := ⟨a, mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul hA)⟩
  let b₀ : (Ideal (𝓞 K))⁰ := ⟨b, mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul hB)⟩
  let c₀ : (Ideal (𝓞 K))⁰ := ⟨c, mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul hA)⟩
  let d₀ : (Ideal (𝓞 K))⁰ := ⟨d, mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul hB)⟩
  have hac : a₀ * c₀ = A := Subtype.ext hc.symm
  have hbd : b₀ * d₀ = B := Subtype.ext hd.symm
  have hab₀ : a₀ * b₀ = q.1 := Subtype.ext hab.symm
  have hcd : c₀ * d₀ = q.2 := by
    apply Subtype.ext
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero (a₀ * b₀))
    have h : (a₀ * b₀) * (c₀ * d₀) = (a₀ * b₀) * q.2 := by
      rw [mul_mul_mul_comm, hac, hbd, hab₀, TauCeti.Ideal.mem_divisorsAntidiagonal.mp hq]
    exact congrArg Subtype.val h
  exact ⟨((a₀, c₀), (b₀, d₀)), by simp [hac, hbd], by simp [hab₀, hcd]⟩

/-- The ideal Dirichlet convolution inverse of a coprime-multiplicative ideal arithmetic function
is again coprime-multiplicative. -/
theorem IsMultiplicative.inv {f : IdealArithmeticFunction K}
    (hf : f.IsMultiplicative) (hf1 : f 1 ≠ 0 := by rw [hf.map_one]; exact one_ne_zero) :
    (IdealArithmeticFunction.inv f hf1).IsMultiplicative := by
  classical
  set g := IdealArithmeticFunction.inv f hf1
  have hg1 : g 1 = 1 := by simp [g, hf.map_one]
  refine ⟨hg1, fun {A B} hAB ↦ ?_⟩
  let P : ℕ → Prop := fun N ↦
    ∀ (I J : (Ideal (𝓞 K))⁰),
      Ideal.absNorm (I : Ideal (𝓞 K)) * Ideal.absNorm (J : Ideal (𝓞 K)) = N →
      IsRelPrime (I : Ideal (𝓞 K)) (J : Ideal (𝓞 K)) →
      g (I * J) = g I * g J
  suffices hP : ∀ N, P N from hP _ A B rfl hAB
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro I J hN hIJ
    by_cases hI : I = 1
    · subst hI; rw [one_mul, hg1, one_mul]
    by_cases hJ : J = 1
    · subst hJ; rw [mul_one, hg1, mul_one]
    have hIJ_ne : I * J ≠ 1 := fun hmul ↦
      hI (Subtype.ext (Ideal.eq_one_of_mul_eq_one (congrArg Subtype.val hmul)))
    have hconv_IJ : f.convolution g (I * J) = 0 := by
      rw [show f.convolution g = delta from convolution_inv_self f hf1, delta_of_ne_one hIJ_ne]
    have hconv_I : f.convolution g I = 0 := by
      rw [show f.convolution g = delta from convolution_inv_self f hf1, delta_of_ne_one hI]
    have hprod_zero : f.convolution g I * f.convolution g J = 0 := by
      rw [hconv_I, zero_mul]
    let S := TauCeti.Ideal.divisorsAntidiagonal I ×ˢ TauCeti.Ideal.divisorsAntidiagonal J
    have hbij :
        f.convolution g (I * J) =
          ∑ p ∈ S, f (p.1.1 * p.2.1) * g (p.1.2 * p.2.2) := by
      rw [convolution_apply]
      symm
      refine Finset.sum_nbij (fun p ↦ (p.1.1 * p.2.1, p.1.2 * p.2.2)) ?_
        (fun p hp p' hp' ↦ prod_divisorsAntidiagonal_mul_injective hIJ p p' hp hp')
        (fun q hq ↦ prod_divisorsAntidiagonal_mul_surjective hq)
        (fun _ _ ↦ rfl)
      intro p hp
      obtain ⟨hpI, hpJ⟩ := Finset.mem_product.mp hp
      rw [TauCeti.Ideal.mem_divisorsAntidiagonal, mul_mul_mul_comm,
        TauCeti.Ideal.mem_divisorsAntidiagonal.mp hpI,
        TauCeti.Ideal.mem_divisorsAntidiagonal.mp hpJ]
    have hprod_sum :
        f.convolution g I * f.convolution g J =
          ∑ p ∈ S, f (p.1.1 * p.2.1) * (g p.1.2 * g p.2.2) := by
      rw [convolution_apply, convolution_apply, Finset.sum_mul_sum,
        ← Finset.sum_product' (s := TauCeti.Ideal.divisorsAntidiagonal I)
          (t := TauCeti.Ideal.divisorsAntidiagonal J)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hpI, hpJ⟩ := Finset.mem_product.mp hp
      rw [hf.map_mul_of_isRelPrime <| (hIJ.of_dvd_left
        (TauCeti.Ideal.fst_dvd_of_mem_divisorsAntidiagonal hpI)).of_dvd_right
        (TauCeti.Ideal.fst_dvd_of_mem_divisorsAntidiagonal hpJ)]
      ring
    have p₀_mem : ((1, I), (1, J)) ∈ S := by simp [S]
    have herase :
        ∑ p ∈ S.erase ((1, I), (1, J)), f (p.1.1 * p.2.1) * g (p.1.2 * p.2.2) =
          ∑ p ∈ S.erase ((1, I), (1, J)), f (p.1.1 * p.2.1) * (g p.1.2 * g p.2.2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hp
      obtain ⟨hpI, hpJ⟩ := Finset.mem_product.mp hpS
      have hmul_lt :
          Ideal.absNorm (p.1.2 : Ideal (𝓞 K)) * Ideal.absNorm (p.2.2 : Ideal (𝓞 K)) < N := by
        have hlt_prod :
            Ideal.absNorm ((p.1.2 * p.2.2 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) <
              Ideal.absNorm ((I * J : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
          have hmem_IJ : (p.1.1 * p.2.1, p.1.2 * p.2.2) ∈
              TauCeti.Ideal.divisorsAntidiagonal (I * J) := by
            rw [TauCeti.Ideal.mem_divisorsAntidiagonal, mul_mul_mul_comm,
              TauCeti.Ideal.mem_divisorsAntidiagonal.mp hpI,
              TauCeti.Ideal.mem_divisorsAntidiagonal.mp hpJ]
          refine (mem_divisorsAntidiagonal_absNorm_lt_iff hmem_IJ).mpr ?_
          intro heq
          apply hne
          exact prod_divisorsAntidiagonal_mul_injective hIJ p ((1, I), (1, J)) hpS p₀_mem
            (by simpa using heq)
        simpa [Submonoid.coe_mul, _root_.map_mul, hN] using hlt_prod
      have hrel : IsRelPrime (p.1.2 : Ideal (𝓞 K)) (p.2.2 : Ideal (𝓞 K)) :=
        (hIJ.of_dvd_left (TauCeti.Ideal.snd_dvd_of_mem_divisorsAntidiagonal hpI)).of_dvd_right
          (TauCeti.Ideal.snd_dvd_of_mem_divisorsAntidiagonal hpJ)
      rw [ih _ hmul_lt p.1.2 p.2.2 rfl hrel]
    have hdiff :
        f.convolution g (I * J) - f.convolution g I * f.convolution g J =
          g (I * J) - g I * g J := by
      rw [hbij, hprod_sum, ← Finset.add_sum_erase _ _ p₀_mem,
        ← Finset.add_sum_erase S (fun p ↦ f (p.1.1 * p.2.1) * (g p.1.2 * g p.2.2)) p₀_mem,
        herase]
      dsimp only
      rw [one_mul, hf.map_one, one_mul, one_mul]
      ring
    rw [hconv_IJ, hprod_zero, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff.symm

end PaperLib.IdealArithmeticFunction

namespace PaperLib

open TauCeti

variable (K : Type*) [Field K] [NumberField K]

/-- Regrouping by absolute norm carries the left ideal-convolution inverse identity to Mathlib's
Dirichlet ring: `normCoeff K (IdealArithmeticFunction.inv f hf) * normCoeff K f = 1`. -/
@[simp, grind =]
theorem normCoeff_inv_mul_self (f : IdealArithmeticFunction K) (hf : f 1 ≠ 0) :
    normCoeff K (IdealArithmeticFunction.inv f hf) * normCoeff K f = 1 := by
  rw [← normCoeff_convolution, IdealArithmeticFunction.inv_convolution_self, normCoeff_delta]

/-- Regrouping by absolute norm carries the right ideal-convolution inverse identity to Mathlib's
Dirichlet ring: `normCoeff K f * normCoeff K (IdealArithmeticFunction.inv f hf) = 1`. -/
@[simp, grind =]
theorem normCoeff_mul_inv_self (f : IdealArithmeticFunction K) (hf : f 1 ≠ 0) :
    normCoeff K f * normCoeff K (IdealArithmeticFunction.inv f hf) = 1 := by
  rw [← normCoeff_convolution, IdealArithmeticFunction.convolution_inv_self, normCoeff_delta]

end PaperLib
