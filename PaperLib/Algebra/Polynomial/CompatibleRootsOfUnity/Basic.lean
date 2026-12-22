module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Mahler Operators, Compatible Roots of Unity, and Laurent Polynomials

Foundational definitions and algebraic properties for Mahler operators on rational functions and
Laurent polynomials over a field `K` and compatible systems of `p`-power roots of unity
`(ζ_{p^n})_{n ≥ 0}`:

1. **Compatible Systems of `p`-Power Roots of Unity**:
   `Polynomial.CompatibleRootsOfUnity K p` packages a sequence `(ζ_n)_{n ≥ 0}` of primitive
   `p ^ n`-th roots of unity in `K` satisfying `ζ_n ^ (p ^ l) = ζ_{n - l}` for `l ≤ n`. Over an
   algebraically closed field `K` of characteristic zero and `2 ≤ p`,
   `Polynomial.exists_compatibleRootsOfUnity` constructs such a system inductively, yielding
   `Polynomial.canonicalCompatibleRoots` and `Polynomial.canonicalRoot`.
2. **Mahler Endomorphism, Difference Operator, and Summability on `RatFunc K`**:
   For `1 ≤ p`, `Polynomial.mahlerOp p hp` is the `K`-algebra endomorphism `σ : K(x) →ₐ[K] K(x)`
   induced by `Polynomial.expand K p` (`f(x) ↦ f(x^p)`), `Polynomial.mahlerDelta p hp = σ - id`
   is the `K`-linear Mahler difference operator, and `Polynomial.IsMahlerSummable p hp f` holds
   when `f` lies in the range of `mahlerDelta p hp`.
3. **Laurent Polynomial Embedding and Laurent Mahler Operators**:
   `Polynomial.laurentToRatFunc` is the canonical injective `K`-algebra homomorphism
   `LaurentPolynomial K →ₐ[K] RatFunc K` sending `T n ↦ RatFunc.X ^ n`, and
   `Polynomial.laurentMahlerOp p` (`T n ↦ T (n * p)`) and `Polynomial.laurentMahlerDelta p`
   intertwine `mahlerOp` and `mahlerDelta` along `laurentToRatFunc`.

## Main declarations

* `Polynomial.CompatibleRootsOfUnity`, `Polynomial.CompatibleRootsOfUnity.rootUnit`,
  `Polynomial.CompatibleRootsOfUnity.root_succ_pow`,
  `Polynomial.CompatibleRootsOfUnity.root_pow_prime_pow_self`,
  `Polynomial.isPrimitiveRoot_of_pow_eq_primitiveRoot`: compatible `p`-power roots of unity.
* `Polynomial.exists_compatibleRootsOfUnity`, `Polynomial.canonicalCompatibleRoots`,
  `Polynomial.canonicalRoot`, `Polynomial.isPrimitiveRoot_canonicalRoot`,
  `Polynomial.canonicalRoot_pow_prime_pow`: existence and canonical choice over algebraically
  closed fields of characteristic zero.
* `Polynomial.expand_nonZeroDivisors_le`, `Polynomial.mahlerOp`, `Polynomial.mahlerOp_X`,
  `Polynomial.mahlerOp_C`, `Polynomial.mahlerOp_algebraMap_polynomial`,
  `Polynomial.mahlerOp_injective`: the Mahler endomorphism `σ` on `RatFunc K`.
* `Polynomial.mahlerDelta`, `Polynomial.mahlerDelta_apply`, `Polynomial.IsMahlerSummable`,
  `Polynomial.isMahlerSummable_iff_mem_range`, `Polynomial.isMahlerSummable_zero`,
  `Polynomial.IsMahlerSummable.add`, `Polynomial.IsMahlerSummable.sub`,
  `Polynomial.IsMahlerSummable.smul`, `Polynomial.IsMahlerSummable.mahlerOp`: the Mahler
  difference operator `Δ = σ - id` and closure properties of Mahler summable elements.
* `Polynomial.ratFuncXUnit`, `Polynomial.laurentToRatFunc`, `Polynomial.laurentToRatFunc_C`,
  `Polynomial.laurentToRatFunc_T`, `Polynomial.laurentToRatFunc_toLaurent`,
  `Polynomial.laurentToRatFunc_injective`: canonical embedding
  `LaurentPolynomial K →ₐ[K] RatFunc K`.
* `Polynomial.laurentMahlerOp`, `Polynomial.laurentMahlerOp_C`, `Polynomial.laurentMahlerOp_T`,
  `Polynomial.laurentMahlerOp_coeff_mul`, `Polynomial.laurentMahlerOp_coeff`,
  `Polynomial.laurentMahlerOp_injective`, `Polynomial.laurentMahlerDelta`,
  `Polynomial.laurentMahlerDelta_apply`, `Polynomial.laurentToRatFunc_laurentMahlerOp`,
  `Polynomial.laurentToRatFunc_laurentMahlerDelta`: Laurent Mahler operators and intertwining.

## References

* Carlos E. Arreche, Yi Zhang, *Mahler discrete residues and summability for rational
  functions*, arXiv:2202.09805 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

open RatFunc LaurentPolynomial

section RootsOfUnity

variable (K : Type*) [Field K] (p : ℕ)

/-- A compatible system of `p`-power roots of unity `(ζ_{p^n})_{n ≥ 0}` in `K`, where each
`ζ n` has primitive order `p ^ n` and `(ζ n) ^ (p ^ l) = ζ (n - l)` for `l ≤ n`. -/
structure CompatibleRootsOfUnity where
  /-- The `n`-th term `ζ_{p^n}` in the compatible system. -/
  root : ℕ → K
  /-- Each `root n` is a primitive `p ^ n`-th root of unity. -/
  isPrimitiveRoot : ∀ n : ℕ, IsPrimitiveRoot (root n) (p ^ n)
  /-- Compatibility under raising to `p ^ l` for `l ≤ n`. -/
  pow_prime_pow : ∀ {l n : ℕ}, l ≤ n → (root n) ^ (p ^ l) = root (n - l)

variable {K p}

/-- Each root in a compatible system is nonzero when `1 ≤ p`. -/
lemma CompatibleRootsOfUnity.root_ne_zero (sys : CompatibleRootsOfUnity K p) (hp : 1 ≤ p)
    (n : ℕ) : sys.root n ≠ 0 := by
  have hpos : p ^ n ≠ 0 := pow_ne_zero n (by omega)
  exact ((sys.isPrimitiveRoot n).isUnit hpos).ne_zero

/-- Each root in a compatible system as a unit of `K`. -/
noncomputable def CompatibleRootsOfUnity.rootUnit (sys : CompatibleRootsOfUnity K p)
    (hp : 1 ≤ p) (n : ℕ) : Kˣ :=
  Units.mk0 (sys.root n) (sys.root_ne_zero hp n)

@[simp]
lemma CompatibleRootsOfUnity.coe_rootUnit (sys : CompatibleRootsOfUnity K p)
    (hp : 1 ≤ p) (n : ℕ) : ((sys.rootUnit hp n : Kˣ) : K) = sys.root n :=
  rfl

/-- Raising `sys.root (n + 1)` to the `p`-th power yields `sys.root n`. -/
@[simp]
lemma CompatibleRootsOfUnity.root_succ_pow (sys : CompatibleRootsOfUnity K p) (n : ℕ) :
    (sys.root (n + 1)) ^ p = sys.root n := by
  have h := sys.pow_prime_pow (l := 1) (n := n + 1) (by omega)
  simpa using h

/-- Raising `sys.root n` to `p ^ n` gives `1`. -/
@[simp]
lemma CompatibleRootsOfUnity.root_pow_prime_pow_self (sys : CompatibleRootsOfUnity K p) (n : ℕ) :
    (sys.root n) ^ (p ^ n) = 1 :=
  (sys.isPrimitiveRoot n).pow_eq_one

/-- For `n ≥ 1` and `2 ≤ p`, any `p`-th root of a primitive `p ^ n`-th root of unity is a
primitive `p ^ (n + 1)`-th root of unity. -/
lemma isPrimitiveRoot_of_pow_eq_primitiveRoot {n : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    {ζ ξ : K} (hζ : IsPrimitiveRoot ζ (p ^ n)) (hξ : ξ ^ p = ζ) :
    IsPrimitiveRoot ξ (p ^ (n + 1)) := by
  have hpow1 : ξ ^ (p ^ (n + 1)) = 1 := by
    rw [pow_succ', pow_mul, hξ, hζ.pow_eq_one]
  refine ⟨hpow1, fun l hl ↦ ?_⟩
  have h1 : (ξ ^ p) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, hl, one_pow]
  rw [hξ] at h1
  obtain ⟨m, rfl⟩ := hζ.dvd_of_pow_eq_one l h1
  rw [pow_succ]
  refine mul_dvd_mul_left (p ^ n) ?_
  have hdvd : orderOf ξ ∣ Nat.gcd (p ^ (n + 1)) (p ^ n * m) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow1) (orderOf_dvd_of_pow_eq_one hl)
  have hgcd : Nat.gcd (p ^ (n + 1)) (p ^ n * m) = p ^ n * Nat.gcd p m := by
    rw [pow_succ, Nat.gcd_mul_left]
  rw [hgcd] at hdvd
  have hξ_pow : ξ ^ (p ^ n * Nat.gcd p m) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hζ_pow : ζ ^ (p ^ (n - 1) * Nat.gcd p m) = 1 := by
    rw [← hξ, ← pow_mul]
    have hexp : p * (p ^ (n - 1) * Nat.gcd p m) = p ^ n * Nat.gcd p m := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    rw [hexp, hξ_pow]
  have hp_dvd : p ^ n ∣ p ^ (n - 1) * Nat.gcd p m :=
    hζ.dvd_of_pow_eq_one _ hζ_pow
  have hp_dvd_g : p ∣ Nat.gcd p m := by
    have hpos : 0 < p ^ (n - 1) := pow_pos (by omega) _
    have hmul : p ^ (n - 1) * p ∣ p ^ (n - 1) * Nat.gcd p m := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
      exact hp_dvd
    exact Nat.dvd_of_mul_dvd_mul_left hpos hmul
  exact dvd_trans hp_dvd_g (Nat.gcd_dvd_right p m)

section AlgClosed

variable (K p) [CharZero K] [IsAlgClosed K]

/-- Existence of a compatible system of `p`-power roots of unity in an algebraically closed
field `K` of characteristic zero for `2 ≤ p`. -/
theorem exists_compatibleRootsOfUnity (hp : 2 ≤ p) : Nonempty (CompatibleRootsOfUnity K p) := by
  have hp0 : 0 < p := by omega
  have hpK : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  obtain ⟨ζ₁, hζ₁⟩ := IsAlgClosed.exists_isPrimitiveRoot (K := K) p
  let step : (n : ℕ) → { z : K // IsPrimitiveRoot z (p ^ n) } →
      { z : K // IsPrimitiveRoot z (p ^ (n + 1)) } := fun n x ↦
    match n with
    | 0 => ⟨ζ₁, by simpa using hζ₁⟩
    | n + 1 =>
      let h := IsAlgClosed.exists_pow_nat_eq x.val hp0
      ⟨Classical.choose h,
        isPrimitiveRoot_of_pow_eq_primitiveRoot (by omega) hp x.property (Classical.choose_spec h)⟩
  let seq : (n : ℕ) → { z : K // IsPrimitiveRoot z (p ^ n) } :=
    Nat.rec ⟨1, by simp⟩ step
  have hsucc : ∀ n : ℕ, (seq (n + 1)).val ^ p = (seq n).val := by
    intro n
    cases n with
    | zero =>
      change ζ₁ ^ p = 1
      exact hζ₁.pow_eq_one
    | succ n =>
      exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (seq (n + 1)).val hp0)
  have hpow_add : ∀ d l : ℕ, (seq (l + d)).val ^ (p ^ d) = (seq l).val := by
    intro d
    induction d with
    | zero => intro l; simp
    | succ d ih =>
      intro l
      have h1 : (seq (l + (d + 1))).val ^ p = (seq (l + d)).val := hsucc (l + d)
      calc (seq (l + (d + 1))).val ^ (p ^ (d + 1))
          = ((seq (l + (d + 1))).val ^ p) ^ (p ^ d) := by rw [pow_succ', pow_mul]
        _ = (seq (l + d)).val ^ (p ^ d) := by rw [h1]
        _ = (seq l).val := ih l
  refine ⟨⟨fun n ↦ (seq n).val, fun n ↦ (seq n).property, ?_⟩⟩
  intro l n hln
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hln
  rw [Nat.add_sub_cancel_left, Nat.add_comm l d]
  exact hpow_add l d

/-- A canonical compatible system of `p`-power roots of unity in `K`. -/
noncomputable def canonicalCompatibleRoots (hp : 2 ≤ p) : CompatibleRootsOfUnity K p :=
  Classical.choice (exists_compatibleRootsOfUnity K p hp)

/-- The canonical primitive `p ^ n`-th root of unity `ζ_{p^n}` in `K`. -/
noncomputable def canonicalRoot (hp : 2 ≤ p) (n : ℕ) : K :=
  (canonicalCompatibleRoots K p hp).root n

/-- `canonicalRoot K p hp n` is a primitive `p ^ n`-th root of unity. -/
lemma isPrimitiveRoot_canonicalRoot (hp : 2 ≤ p) (n : ℕ) :
    IsPrimitiveRoot (canonicalRoot K p hp n) (p ^ n) :=
  (canonicalCompatibleRoots K p hp).isPrimitiveRoot n

/-- Compatibility `(canonicalRoot K p hp n) ^ (p ^ l) = canonicalRoot K p hp (n - l)` for
`l ≤ n`. -/
lemma canonicalRoot_pow_prime_pow (hp : 2 ≤ p) {l n : ℕ} (hln : l ≤ n) :
    (canonicalRoot K p hp n) ^ (p ^ l) = canonicalRoot K p hp (n - l) :=
  (canonicalCompatibleRoots K p hp).pow_prime_pow hln

end AlgClosed

end RootsOfUnity

section MahlerOperators

variable {K : Type*} [Field K] (p : ℕ)

/-- Expanding a nonzero polynomial by `p ≥ 1` preserves `nonZeroDivisors K[X]`. -/
lemma expand_nonZeroDivisors_le (hp : 1 ≤ p) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors K[X]).comap (Polynomial.expand K p) := by
  intro q hq
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hq
  exact (Polynomial.expand_ne_zero (by omega)).mpr hq

/-- The Mahler operator `σ : K(x) →ₐ[K] K(x)` defined by `σ(f(x)) = f(x^p)`. -/
noncomputable def mahlerOp (hp : 1 ≤ p) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (Polynomial.expand K p) (expand_nonZeroDivisors_le p hp)

@[simp]
lemma mahlerOp_X (hp : 1 ≤ p) : mahlerOp p hp (RatFunc.X : RatFunc K) = RatFunc.X ^ p := by
  rw [mahlerOp, ← RatFunc.algebraMap_X, RatFunc.coe_mapAlgHom_eq_coe_map, RatFunc.map_apply]
  simp [Polynomial.expand_X]

@[simp]
lemma mahlerOp_C (hp : 1 ≤ p) (c : K) : mahlerOp p hp (RatFunc.C c) = RatFunc.C c :=
  AlgHom.commutes (mahlerOp p hp) c

lemma mahlerOp_algebraMap_polynomial (hp : 1 ≤ p) (q : K[X]) :
    mahlerOp p hp (algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (Polynomial.expand K p q) := by
  rw [mahlerOp, RatFunc.coe_mapAlgHom_eq_coe_map, RatFunc.map_apply]
  simp [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

lemma mahlerOp_injective (hp : 1 ≤ p) : Function.Injective (mahlerOp (K := K) p hp) :=
  RingHom.injective (mahlerOp (K := K) p hp).toRingHom

/-- The Mahler difference operator `Δ = σ - id : K(x) →ₗ[K] K(x)` given by
`Δ(f)(x) = f(x^p) - f(x)`. -/
noncomputable def mahlerDelta (hp : 1 ≤ p) : RatFunc K →ₗ[K] RatFunc K :=
  (mahlerOp p hp).toLinearMap - LinearMap.id

@[simp]
lemma mahlerDelta_apply (hp : 1 ≤ p) (f : RatFunc K) :
    mahlerDelta p hp f = mahlerOp p hp f - f :=
  rfl

/-- A rational function `f ∈ K(x)` is *Mahler summable* if `f = Δ(g)` for some `g ∈ K(x)`. -/
def IsMahlerSummable (hp : 1 ≤ p) (f : RatFunc K) : Prop :=
  ∃ g : RatFunc K, mahlerDelta p hp g = f

lemma isMahlerSummable_iff_mem_range (hp : 1 ≤ p) (f : RatFunc K) :
    IsMahlerSummable p hp f ↔ f ∈ LinearMap.range (mahlerDelta p hp) :=
  Iff.rfl

@[simp]
lemma isMahlerSummable_zero (hp : 1 ≤ p) : IsMahlerSummable p hp (0 : RatFunc K) :=
  ⟨0, map_zero _⟩

lemma IsMahlerSummable.add (hp : 1 ≤ p) {f g : RatFunc K}
    (hf : IsMahlerSummable p hp f) (hg : IsMahlerSummable p hp g) :
    IsMahlerSummable p hp (f + g) := by
  rcases hf with ⟨u, rfl⟩
  rcases hg with ⟨v, rfl⟩
  exact ⟨u + v, map_add _ u v⟩

lemma IsMahlerSummable.sub (hp : 1 ≤ p) {f g : RatFunc K}
    (hf : IsMahlerSummable p hp f) (hg : IsMahlerSummable p hp g) :
    IsMahlerSummable p hp (f - g) := by
  rcases hf with ⟨u, rfl⟩
  rcases hg with ⟨v, rfl⟩
  exact ⟨u - v, map_sub _ u v⟩

lemma IsMahlerSummable.smul (hp : 1 ≤ p) (c : K) {f : RatFunc K}
    (hf : IsMahlerSummable p hp f) :
    IsMahlerSummable p hp (c • f) := by
  rcases hf with ⟨u, rfl⟩
  exact ⟨c • u, map_smul _ c u⟩

lemma IsMahlerSummable.mahlerOp (hp : 1 ≤ p) {f : RatFunc K}
    (hf : IsMahlerSummable p hp f) :
    IsMahlerSummable p hp (Polynomial.mahlerOp p hp f) := by
  rcases hf with ⟨u, rfl⟩
  refine ⟨Polynomial.mahlerOp p hp u, ?_⟩
  simp [mahlerDelta_apply]

end MahlerOperators

section LaurentEmbedding

variable {K : Type*} [Field K]

/-- The invertible indeterminate `X` as a unit in `RatFunc K`. -/
noncomputable def ratFuncXUnit : (RatFunc K)ˣ :=
  Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero

@[simp]
lemma coe_ratFuncXUnit : ((ratFuncXUnit : (RatFunc K)ˣ) : RatFunc K) = RatFunc.X :=
  rfl

/-- Canonical `K`-algebra embedding `K[x, x⁻¹] →ₐ[K] K(x)` sending `C r ↦ RatFunc.C r` and
`T n ↦ RatFunc.X ^ n`. -/
noncomputable def laurentToRatFunc : LaurentPolynomial K →ₐ[K] RatFunc K where
  toRingHom := LaurentPolynomial.eval₂ (RatFunc.C : K →+* RatFunc K) (ratFuncXUnit (K := K))
  commutes' r := by simp

@[simp]
lemma laurentToRatFunc_C (r : K) :
    laurentToRatFunc (LaurentPolynomial.C r) = RatFunc.C r := by
  simp [laurentToRatFunc]

@[simp]
lemma laurentToRatFunc_T (n : ℤ) :
    laurentToRatFunc (LaurentPolynomial.T n) = (RatFunc.X : RatFunc K) ^ n := by
  simp [laurentToRatFunc]

@[simp]
lemma laurentToRatFunc_toLaurent (q : K[X]) :
    laurentToRatFunc (Polynomial.toLaurent q) = algebraMap K[X] (RatFunc K) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, map_mul, laurentToRatFunc_C, laurentToRatFunc_T,
      zpow_natCast, RatFunc.algebraMap_monomial]

lemma laurentToRatFunc_injective : Function.Injective (laurentToRatFunc (K := K)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  have h1 : laurentToRatFunc (Polynomial.toLaurent f') =
      laurentToRatFunc (f * LaurentPolynomial.T (n : ℤ)) :=
    congrArg laurentToRatFunc hf'
  rw [map_mul, hf, zero_mul, laurentToRatFunc_toLaurent] at h1
  have hf0 : f' = 0 := (RatFunc.algebraMap_injective K) (h1.trans (map_zero _).symm)
  rw [hf0, map_zero] at hf'
  rcases mul_eq_zero.mp hf'.symm with h0 | hT
  · exact h0
  · exact absurd hT (LaurentPolynomial.isUnit_T (R := K) (n : ℤ)).ne_zero

/-- The Mahler operator on Laurent polynomials `σ_L : K[x, x⁻¹] →ₐ[K] K[x, x⁻¹]` sending
`T n` to `T (n * p)`. -/
noncomputable def laurentMahlerOp (p : ℕ) : LaurentPolynomial K →ₐ[K] LaurentPolynomial K :=
  AddMonoidAlgebra.mapDomainAlgHom K K
    { toFun := fun n : ℤ ↦ n * (p : ℤ)
      map_zero' := zero_mul _
      map_add' := fun a b ↦ add_mul a b _ }

@[simp]
lemma laurentMahlerOp_C (p : ℕ) (r : K) :
    laurentMahlerOp p (LaurentPolynomial.C r) = LaurentPolynomial.C r :=
  AlgHom.commutes (laurentMahlerOp p) r

@[simp]
lemma laurentMahlerOp_T (p : ℕ) (n : ℤ) :
    laurentMahlerOp (K := K) p (LaurentPolynomial.T n) = LaurentPolynomial.T (n * (p : ℤ)) :=
  LaurentPolynomial.mapDomainAlgHom_mulRight_T (p : ℤ) n

lemma laurentMahlerOp_coeff_mul (p : ℕ) (hp : 1 ≤ p) (f : LaurentPolynomial K) (n : ℤ) :
    (laurentMahlerOp p f).coeff (n * (p : ℤ)) = f.coeff n := by
  have hpz : (p : ℤ) ≠ 0 := by omega
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T m a =>
    rw [map_mul (laurentMahlerOp p), laurentMahlerOp_C, laurentMahlerOp_T]
    simp only [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
      mul_eq_mul_right_iff, hpz, or_false]

lemma laurentMahlerOp_coeff (p : ℕ) (hp : 1 ≤ p) (f : LaurentPolynomial K) (m : ℤ) :
    (laurentMahlerOp p f).coeff m = if (p : ℤ) ∣ m then f.coeff (m / (p : ℤ)) else 0 := by
  have hpz : (p : ℤ) ≠ 0 := by omega
  by_cases hdiv : (p : ℤ) ∣ m
  · obtain ⟨n, rfl⟩ := hdiv
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right (p : ℤ) n) h),
      mul_comm (p : ℤ) n, Int.mul_ediv_cancel _ hpz]
    exact laurentMahlerOp_coeff_mul p hp f n
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv)]
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | C_mul_T k a =>
      rw [map_mul (laurentMahlerOp p), laurentMahlerOp_C, laurentMahlerOp_T]
      simp only [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
        mul_eq_zero, ite_eq_right_iff]
      refine Or.inr fun hkm ↦ absurd ⟨k, by linarith⟩ hdiv

lemma laurentMahlerOp_injective (p : ℕ) (hp : 1 ≤ p) :
    Function.Injective (laurentMahlerOp (K := K) p) := by
  intro f g h
  ext n
  rw [← laurentMahlerOp_coeff_mul p hp f n, ← laurentMahlerOp_coeff_mul p hp g n, h]

/-- The Mahler difference operator `Δ_L = σ_L - id` on `LaurentPolynomial K`. -/
noncomputable def laurentMahlerDelta (p : ℕ) :
    LaurentPolynomial K →ₗ[K] LaurentPolynomial K :=
  (laurentMahlerOp p).toLinearMap - LinearMap.id

@[simp]
lemma laurentMahlerDelta_apply (p : ℕ) (f : LaurentPolynomial K) :
    laurentMahlerDelta p f = laurentMahlerOp p f - f :=
  rfl

/-- `laurentToRatFunc` intertwines `laurentMahlerOp` and `mahlerOp`. -/
lemma laurentToRatFunc_laurentMahlerOp (p : ℕ) (hp : 1 ≤ p) (f : LaurentPolynomial K) :
    laurentToRatFunc (laurentMahlerOp p f) = mahlerOp p hp (laurentToRatFunc f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T n a =>
    rw [map_mul (laurentMahlerOp p), map_mul (laurentToRatFunc (K := K)),
      laurentMahlerOp_C, laurentMahlerOp_T, laurentToRatFunc_C, laurentToRatFunc_T,
      map_mul (laurentToRatFunc (K := K)), laurentToRatFunc_C, laurentToRatFunc_T,
      map_mul (mahlerOp p hp), mahlerOp_C, map_zpow₀, mahlerOp_X, ← zpow_natCast, ← zpow_mul,
      mul_comm (p : ℤ) n]

/-- `laurentToRatFunc` intertwines `laurentMahlerDelta` and `mahlerDelta`. -/
lemma laurentToRatFunc_laurentMahlerDelta (p : ℕ) (hp : 1 ≤ p) (f : LaurentPolynomial K) :
    laurentToRatFunc (laurentMahlerDelta p f) = mahlerDelta p hp (laurentToRatFunc f) := by
  rw [laurentMahlerDelta_apply, mahlerDelta_apply, map_sub, laurentToRatFunc_laurentMahlerOp]

end LaurentEmbedding

end Polynomial
