module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Keigher Hurwitz Series Rings, Shift Derivation, and Divided-Power Isomorphism

This module develops the formal theory of **Hurwitz series** `HurwitzSeries R` over a commutative
semiring or ring `R`, following Keigher: elements are coefficient sequences `(a_n)_{n ∈ ℕ}` with
pointwise addition, scalar multiplication, and the binomial Cauchy (Hurwitz) product
`(a * b)_n = ∑ k ≤ n, (n choose k) * a_k * b_{n - k}`.

The ring `HurwitzSeries R` works in arbitrary characteristic without denominators `n!`: over a
commutative `ℚ`-algebra `R`, `HurwitzSeries.toPowerSeriesEquiv` (and
`HurwitzSeries.toPowerSeriesAlgEquiv`) identifies `HurwitzSeries R` with `PowerSeries R` via
`a_n ↔ n! * coeff n f`, intertwining the shift derivation `HurwitzSeries.delta` with
`PowerSeries.derivative` and exponential sequences `HurwitzSeries.expSeq` with rescaled
`PowerSeries.exp`. Over a characteristic-zero integral domain, embedding into
`PowerSeries (FractionRing R)` proves `HurwitzSeries R` is an integral domain, whereas over `ZMod 2`
the indeterminate satisfies `X ^ 2 = 0`.

## Main declarations

- `HurwitzSeries`, `HurwitzSeries.mk`, `HurwitzSeries.coeff_mk`, `HurwitzSeries.mk_coeff`,
  `HurwitzSeries.ext_coeff`, `HurwitzSeries.toPiEquiv`, `HurwitzSeries.toPiEquiv_apply`,
  `HurwitzSeries.toPiEquiv_symm_apply`: core carrier and coefficient equivalence with `ℕ → R`.
- `HurwitzSeries.instCommSemiring`, `HurwitzSeries.instCommRing`, `HurwitzSeries.instAlgebra`,
  `HurwitzSeries.C`, `HurwitzSeries.X`, `HurwitzSeries.constantCoeff`, `HurwitzSeries.coeff_X_pow`,
  `HurwitzSeries.map`: semiring, ring, and `R`-algebra structures, distinguished elements, and
  coefficient-ring functoriality.
- `HurwitzSeries.hadamardMul`, `HurwitzSeries.hadamardOne`, `HurwitzSeries.hadamardPow`,
  `HurwitzSeries.toPiAddEquiv`, `HurwitzSeries.isHadUnit_iff`: Hadamard (termwise) multiplication
  and unit characterization.
- `HurwitzSeries.invOfUnitFun`, `HurwitzSeries.invOfUnit`, `HurwitzSeries.mul_invOfUnit`,
  `HurwitzSeries.invOfUnit_mul`, `HurwitzSeries.isUnit_iff`: recursive Hurwitz inverse and unit
  characterization by invertible constant term.
- `HurwitzSeries.expSeq`, `HurwitzSeries.expSeq_zero`, `HurwitzSeries.expSeq_add`,
  `HurwitzSeries.hadamardMul_expSeq`, `HurwitzSeries.expSeq_mul_expSeq_neg`,
  `HurwitzSeries.isUnit_expSeq`: exponential sequences `(a ^ n)_{n ∈ ℕ}`.
- `HurwitzSeries.delta`, `HurwitzSeries.coeff_delta`, `HurwitzSeries.coeff_iterate_delta`,
  `HurwitzSeries.delta_C`, `HurwitzSeries.delta_X`, `HurwitzSeries.delta_expSeq`,
  `HurwitzSeries.map_delta`, `HurwitzSeries.delta_eq_zero_iff`, `HurwitzSeries.ker_delta`:
  unilateral shift derivation and constant-ring kernel characterization.
- `HurwitzSeries.toPowerSeriesEquiv`, `HurwitzSeries.toPowerSeriesAlgEquiv`,
  `HurwitzSeries.toPowerSeriesEquiv_delta`, `HurwitzSeries.toPowerSeriesEquiv_expSeq`,
  `HurwitzSeries.toFracPowerSeriesHom`, `HurwitzSeries.toFracPowerSeriesHom_injective`,
  `HurwitzSeries.instIsDomainOfCharZero`: divided-power isomorphism with `PowerSeries R` over
  `ℚ`-algebras, `FractionRing` embedding, and characteristic-zero domain theorem.
- `HurwitzSeries.X_sq_eq_zero_zmod_two`, `HurwitzSeries.not_isDomain_zmod_two`,
  `HurwitzSeries.nontrivial_hurwitzSeries_rat`, `HurwitzSeries.expSeq_witness_rat`,
  `HurwitzSeries.isDomain_hurwitzSeries_int`: modular non-domain and characteristic-zero witnesses.

## References

* Ira M. Gessel, *On the Almkvist-Meurman theorem for Bernoulli polynomials*, arXiv:2207.11326
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- Formal Hurwitz series over `R`, represented by their coefficient sequence `coeff : ℕ → R`. -/
@[ext]
structure HurwitzSeries (R : Type*) where
  /-- The `n`-th Hurwitz coefficient of a formal Hurwitz series. -/
  coeff : ℕ → R

namespace HurwitzSeries

section Basic

variable {R : Type*}

@[simp]
theorem coeff_mk (f : ℕ → R) (n : ℕ) : (mk f).coeff n = f n := rfl

@[simp]
theorem mk_coeff (a : HurwitzSeries R) : mk a.coeff = a := rfl

/-- Two Hurwitz series with equal coefficients at every index are equal. -/
theorem ext_coeff {a b : HurwitzSeries R} (h : ∀ n, a.coeff n = b.coeff n) : a = b :=
  HurwitzSeries.ext (funext h)

/-- Canonical equivalence between `HurwitzSeries R` and coefficient sequences `ℕ → R`. -/
def toPiEquiv (R : Type*) : HurwitzSeries R ≃ (ℕ → R) where
  toFun a := a.coeff
  invFun f := mk f
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem toPiEquiv_apply (a : HurwitzSeries R) : toPiEquiv R a = a.coeff := rfl

@[simp, grind =]
theorem toPiEquiv_symm_apply (f : ℕ → R) : (toPiEquiv R).symm f = mk f := rfl

/-- Default inhabitant of `HurwitzSeries R` from `[Inhabited R]`. -/
instance instInhabited [Inhabited R] : Inhabited (HurwitzSeries R) := ⟨mk default⟩

/-- Subsingleton transfer to `HurwitzSeries R`. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (HurwitzSeries R) :=
  ⟨fun _ _ ↦ by ext n; exact Subsingleton.elim _ _⟩

/-- Nontriviality transfer to `HurwitzSeries R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (HurwitzSeries R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  refine ⟨⟨mk fun _ ↦ a, mk fun _ ↦ b, fun h ↦ hab ?_⟩⟩
  simpa using congrArg (fun x ↦ x.coeff 0) h

end Basic

/-! ### Additive, scalar, and Hadamard operations -/

section Additive

variable {R : Type*}

/-- Zero Hurwitz series. -/
instance instZero [Zero R] : Zero (HurwitzSeries R) := ⟨mk fun _ ↦ 0⟩

/-- Pointwise addition of Hurwitz series. -/
instance instAdd [Add R] : Add (HurwitzSeries R) := ⟨fun a b ↦ mk fun n ↦ a.coeff n + b.coeff n⟩

/-- Pointwise negation of Hurwitz series. -/
instance instNeg [Neg R] : Neg (HurwitzSeries R) := ⟨fun a ↦ mk fun n ↦ -a.coeff n⟩

/-- Pointwise subtraction of Hurwitz series. -/
instance instSub [Sub R] : Sub (HurwitzSeries R) := ⟨fun a b ↦ mk fun n ↦ a.coeff n - b.coeff n⟩

/-- Pointwise scalar action on Hurwitz series. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (HurwitzSeries R) :=
  ⟨fun s a ↦ mk fun n ↦ s • a.coeff n⟩

@[simp, grind =] theorem coeff_zero [Zero R] (n : ℕ) : (0 : HurwitzSeries R).coeff n = 0 := rfl

@[simp, grind =] theorem coeff_add [Add R] (a b : HurwitzSeries R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n := rfl

@[simp, grind =] theorem coeff_neg [Neg R] (a : HurwitzSeries R) (n : ℕ) :
    (-a).coeff n = -a.coeff n := rfl

@[simp, grind =] theorem coeff_sub [Sub R] (a b : HurwitzSeries R) (n : ℕ) :
    (a - b).coeff n = a.coeff n - b.coeff n := rfl

@[simp, grind =] theorem coeff_smul {S : Type*} [SMul S R] (s : S) (a : HurwitzSeries R) (n : ℕ) :
    (s • a).coeff n = s • a.coeff n := rfl

/-- Additive commutative monoid structure on `HurwitzSeries R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (HurwitzSeries R) where
  add_assoc a b c := by ext n; simp [add_assoc]
  zero_add a := by ext n; simp
  add_zero a := by ext n; simp
  nsmul := (· • ·)
  nsmul_zero a := by ext n; simp
  nsmul_succ n a := by ext k; simp [add_nsmul]
  add_comm a b := by ext n; simp [add_comm]

@[grind =] theorem coeff_nsmul [AddCommMonoid R] (k : ℕ) (a : HurwitzSeries R) (n : ℕ) :
    (k • a).coeff n = k • a.coeff n := rfl

/-- Additive commutative group structure on `HurwitzSeries R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (HurwitzSeries R) where
  zsmul := (· • ·)
  zsmul_zero' a := by ext n; simp
  zsmul_succ' n a := by
    ext k
    change ((n.succ : ℕ) : ℤ) • a.coeff k = (n : ℤ) • a.coeff k + a.coeff k
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext k
    change (Int.negSucc n) • a.coeff k = -(((n.succ : ℕ) : ℤ) • a.coeff k)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel a := by ext n; simp
  sub_eq_add_neg a b := by ext n; simp [sub_eq_add_neg]

@[grind =] theorem coeff_zsmul [AddCommGroup R] (k : ℤ) (a : HurwitzSeries R) (n : ℕ) :
    (k • a).coeff n = k • a.coeff n := rfl

/-- Module structure on `HurwitzSeries R` over any semiring acting on `R`. -/
instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (HurwitzSeries R) where
  one_smul a := by ext n; simp
  mul_smul s t a := by ext n; simp [mul_smul]
  smul_zero s := by ext n; simp
  smul_add s a b := by ext n; simp [smul_add]
  add_smul s t a := by ext n; simp [add_smul]
  zero_smul a := by ext n; simp

/-- Additive equivalence between `HurwitzSeries R` and `ℕ → R`. -/
def toPiAddEquiv (R : Type*) [AddCommMonoid R] : HurwitzSeries R ≃+ (ℕ → R) where
  toEquiv := toPiEquiv R
  map_add' _ _ := rfl

@[simp, grind =] theorem toPiAddEquiv_apply [AddCommMonoid R] (a : HurwitzSeries R) :
    toPiAddEquiv R a = a.coeff := rfl

@[simp, grind =] theorem toPiAddEquiv_symm_apply [AddCommMonoid R] (f : ℕ → R) :
    (toPiAddEquiv R).symm f = mk f := rfl

end Additive

section Hadamard

variable {R : Type*}

/-- Termwise (Hadamard) product of Hurwitz series:
`(hadamardMul a b).coeff n = a.coeff n * b.coeff n`. -/
def hadamardMul [Mul R] (a b : HurwitzSeries R) : HurwitzSeries R :=
  mk fun n ↦ a.coeff n * b.coeff n

/-- Definitional unfolding of `HurwitzSeries.hadamardMul`. -/
theorem hadamardMul_def [Mul R] (a b : HurwitzSeries R) :
    hadamardMul a b = mk fun n ↦ a.coeff n * b.coeff n := rfl

@[simp, grind =] theorem coeff_hadamardMul [Mul R] (a b : HurwitzSeries R) (n : ℕ) :
    (hadamardMul a b).coeff n = a.coeff n * b.coeff n := rfl

/-- Multiplicative identity for the Hadamard product, the constant-one sequence `(1, 1, ...)`. -/
def hadamardOne [One R] : HurwitzSeries R := mk fun _ ↦ 1

/-- Definitional unfolding of `HurwitzSeries.hadamardOne`. -/
theorem hadamardOne_def [One R] : (hadamardOne : HurwitzSeries R) = mk fun _ ↦ 1 := rfl

@[simp, grind =] theorem coeff_hadamardOne [One R] (n : ℕ) :
    (hadamardOne : HurwitzSeries R).coeff n = 1 := rfl

/-- Termwise (Hadamard) `k`-th power of a Hurwitz series. -/
def hadamardPow [Monoid R] (a : HurwitzSeries R) (k : ℕ) : HurwitzSeries R :=
  mk fun n ↦ a.coeff n ^ k

/-- Definitional unfolding of `HurwitzSeries.hadamardPow`. -/
theorem hadamardPow_def [Monoid R] (a : HurwitzSeries R) (k : ℕ) :
    hadamardPow a k = mk fun n ↦ a.coeff n ^ k := rfl

@[simp, grind =] theorem coeff_hadamardPow [Monoid R] (a : HurwitzSeries R) (k n : ℕ) :
    (hadamardPow a k).coeff n = a.coeff n ^ k := rfl

@[simp, grind =] theorem hadamardPow_zero [Monoid R] (a : HurwitzSeries R) :
    hadamardPow a 0 = hadamardOne := by ext n; simp

@[simp, grind =] theorem hadamardPow_succ [Monoid R] (a : HurwitzSeries R) (k : ℕ) :
    hadamardPow a (k + 1) = hadamardMul (hadamardPow a k) a := by ext n; simp [pow_succ]

/-- Commutativity of Hadamard multiplication. -/
theorem hadamardMul_comm [CommSemigroup R] (a b : HurwitzSeries R) :
    hadamardMul a b = hadamardMul b a := by ext n; simp [mul_comm]

/-- Associativity of Hadamard multiplication. -/
theorem hadamardMul_assoc [Semigroup R] (a b c : HurwitzSeries R) :
    hadamardMul (hadamardMul a b) c = hadamardMul a (hadamardMul b c) := by ext n; simp [mul_assoc]

@[simp, grind =] theorem hadamardMul_one [MulOneClass R] (a : HurwitzSeries R) :
    hadamardMul a hadamardOne = a := by ext n; simp

@[simp, grind =] theorem one_hadamardMul [MulOneClass R] (a : HurwitzSeries R) :
    hadamardMul hadamardOne a = a := by ext n; simp

/-- Left distributivity of Hadamard multiplication over addition. -/
theorem hadamardMul_add [Distrib R] (a b c : HurwitzSeries R) :
    hadamardMul a (b + c) = hadamardMul a b + hadamardMul a c := by ext n; simp [mul_add]

/-- Right distributivity of Hadamard multiplication over addition. -/
theorem add_hadamardMul [Distrib R] (a b c : HurwitzSeries R) :
    hadamardMul (a + b) c = hadamardMul a c + hadamardMul b c := by ext n; simp [add_mul]

@[simp, grind =] theorem hadamardMul_zero [MulZeroClass R] (a : HurwitzSeries R) :
    hadamardMul a 0 = 0 := by ext n; simp

@[simp, grind =] theorem zero_hadamardMul [MulZeroClass R] (a : HurwitzSeries R) :
    hadamardMul 0 a = 0 := by ext n; simp

/-- A Hurwitz series is invertible under the Hadamard product if and only if every coefficient is a
unit in `R`. -/
theorem isHadUnit_iff [CommMonoid R] {f : HurwitzSeries R} :
    (∃ g : HurwitzSeries R, hadamardMul f g = hadamardOne) ↔ ∀ n, IsUnit (f.coeff n) := by
  constructor
  · rintro ⟨g, hg⟩ n
    exact isUnit_iff_exists_inv.mpr ⟨g.coeff n, by simpa using congrArg (fun x ↦ x.coeff n) hg⟩
  · intro hf
    choose g hg using fun n ↦ (hf n).exists_right_inv
    exact ⟨mk g, by ext n; simpa using hg n⟩

end Hadamard

/-! ### Hurwitz product, ring structure, and distinguished elements -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Multiplicative identity for the Hurwitz product: `(1, 0, 0, ...)`. -/
instance instOne : One (HurwitzSeries R) := ⟨mk fun n ↦ if n = 0 then 1 else 0⟩

/-- Hurwitz product on `HurwitzSeries R`:
`(a * b).coeff n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a.coeff k * b.coeff (n - k)`. -/
instance instMul : Mul (HurwitzSeries R) :=
  ⟨fun a b ↦ mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a.coeff k * b.coeff (n - k)⟩

@[simp, grind =]
theorem coeff_one (n : ℕ) : (1 : HurwitzSeries R).coeff n = if n = 0 then 1 else 0 := rfl

@[grind =]
theorem coeff_one_zero : (1 : HurwitzSeries R).coeff 0 = 1 := rfl

@[grind =]
theorem coeff_one_succ (n : ℕ) : (1 : HurwitzSeries R).coeff (n + 1) = 0 := rfl

@[simp, grind =]
theorem coeff_mul (a b : HurwitzSeries R) (n : ℕ) :
    (a * b).coeff n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a.coeff k * b.coeff (n - k) := rfl

/-- Antidiagonal formulation of the Hurwitz product coefficient formula. -/
theorem coeff_mul_antidiagonal (a b : HurwitzSeries R) (n : ℕ) :
    (a * b).coeff n =
      ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : R) * a.coeff p.1 * b.coeff p.2 := by
  rw [coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : R) * a.coeff i * b.coeff j) n).symm

/-- Commutative semiring structure on `HurwitzSeries R`. -/
instance instCommSemiring : CommSemiring (HurwitzSeries R) where
  mul_assoc a b c := by
    ext n
    simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 - x.2⟩) (fun y ↦ ⟨y.1 + y.2, y.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; constructor <;> omega
    · rintro ⟨j, m⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢; constructor <;> omega
    · rintro ⟨k, j⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
      exact Sigma.ext (by dsimp; omega) (by simp)
    · rintro ⟨j, m⟩ hy; simp only [Finset.mem_sigma, Finset.mem_range] at hy
      exact Sigma.ext rfl (by simp)
    · rintro ⟨k, j⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hchR : (n.choose k : R) * (k.choose j : R) =
          (n.choose j : R) * ((n - j).choose (k - j) : R) := by
        simpa [Nat.cast_mul] using
          congrArg (Nat.cast (R := R)) (Nat.choose_mul (Nat.le_of_lt_succ hx.2))
      have hsub : n - j - (k - j) = n - k := by omega
      dsimp only; rw [hsub]
      calc (n.choose k : R) * ((k.choose j : R) * a.coeff j * b.coeff (k - j)) * c.coeff (n - k)
          = ((n.choose k : R) * (k.choose j : R)) * a.coeff j * b.coeff (k - j) *
              c.coeff (n - k) := by ring
        _ = (n.choose j : R) * a.coeff j *
              (((n - j).choose (k - j) : R) * b.coeff (k - j) * c.coeff (n - k)) := by
            rw [hchR]; ring
  one_mul a := by
    ext n; rw [coeff_mul, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  mul_one a := by
    ext n; rw [coeff_mul, Finset.sum_eq_single n]
    · simp
    · intro k hk hne
      have hsub : n - k ≠ 0 :=
        Nat.sub_ne_zero_iff_lt.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hne)
      simp [hsub]
    · simp
  mul_comm a b := by
    ext n; rw [coeff_mul, coeff_mul, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.choose_symm hkn, Nat.sub_sub_self hkn]
    ring
  zero_mul a := by ext n; simp
  mul_zero a := by ext n; simp
  left_distrib a b c := by
    ext n; simp only [coeff_add, coeff_mul, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext n; simp only [coeff_add, coeff_mul, mul_add, add_mul, Finset.sum_add_distrib]
  natCast n := mk fun k ↦ if k = 0 then (n : R) else 0
  natCast_zero := by ext k; simp
  natCast_succ n := by ext k; by_cases hk : k = 0 <;> simp [hk]

@[simp, grind =]
theorem coeff_natCast (m n : ℕ) :
    (m : HurwitzSeries R).coeff n = if n = 0 then (m : R) else 0 := rfl

/-- Constant Hurwitz series embedding `R →+* HurwitzSeries R`, placing `r` in degree `0`. -/
def C : R →+* HurwitzSeries R where
  toFun r := mk fun n ↦ if n = 0 then r else 0
  map_one' := rfl
  map_zero' := by ext n; simp
  map_add' r s := by ext n; by_cases hn : n = 0 <;> simp [hn]
  map_mul' r s := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · change (if n = 0 then r * s else 0) = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (if k = 0 then r else 0) * (if n - k = 0 then s else 0)
      rw [ite_eq_right hn]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = 0
      · subst hk; simp [hn]
      · simp [hk]

@[simp, grind =]
theorem coeff_C (r : R) (n : ℕ) : (C r).coeff n = if n = 0 then r else 0 := rfl

/-- The indeterminate `X : HurwitzSeries R`, equal to `(0, 1, 0, 0, ...)`. -/
def X : HurwitzSeries R := mk fun n ↦ if n = 1 then 1 else 0

@[simp, grind =]
theorem coeff_X (n : ℕ) : (X : HurwitzSeries R).coeff n = if n = 1 then 1 else 0 := rfl

/-- The constant-term ring homomorphism `HurwitzSeries R →+* R`. -/
def constantCoeff : HurwitzSeries R →+* R where
  toFun f := f.coeff 0
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by simp

@[grind =]
theorem constantCoeff_apply (f : HurwitzSeries R) : f.constantCoeff = f.coeff 0 := rfl

@[simp, grind =]
theorem constantCoeff_C (r : R) : (C r).constantCoeff = r := by simp [constantCoeff_apply]

@[simp, grind =]
theorem constantCoeff_X : (X : HurwitzSeries R).constantCoeff = 0 := by simp [constantCoeff_apply]

/-- `HurwitzSeries.C` is injective. -/
theorem C_injective : Function.Injective (C : R →+* HurwitzSeries R) := fun _ _ h ↦ by
  simpa using congrArg constantCoeff h

@[simp, grind =]
theorem C_inj {r s : R} : (C r : HurwitzSeries R) = C s ↔ r = s := C_injective.eq_iff

@[simp, grind =]
theorem C_mul_apply (r : R) (a : HurwitzSeries R) : C r * a = r • a := by
  ext n; rw [coeff_mul, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- Coefficientwise expansion of `(C r * a).coeff n = r * a.coeff n`. -/
theorem coeff_C_mul (r : R) (a : HurwitzSeries R) (n : ℕ) :
    (C r * a).coeff n = r * a.coeff n := by simp

/-- Coefficientwise expansion of `(X * a).coeff (n + 1) = (n + 1) * a.coeff n`. -/
@[grind =]
theorem coeff_X_mul (a : HurwitzSeries R) (n : ℕ) :
    (X * a).coeff (n + 1) = (n + 1 : R) * a.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single 1]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- Constant term of `X * a` vanishes. -/
@[grind =]
theorem coeff_X_mul_zero (a : HurwitzSeries R) : (X * a).coeff 0 = 0 := by simp

/-- The `k`-th Hurwitz power `X ^ k` has `n`-th coefficient `k!` when `n = k` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_X_pow (k n : ℕ) :
    ((X : HurwitzSeries R) ^ k).coeff n = if n = k then (k.factorial : R) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_X_mul, ih m]
      by_cases hm : m = k
      · subst hm; simp [Nat.factorial_succ, Nat.cast_mul, mul_comm]
      · simp [hm]

/-- `R`-algebra structure on `HurwitzSeries R` given by `algebraMap := C`. -/
instance instAlgebra : Algebra R (HurwitzSeries R) where
  algebraMap := C
  commutes' _ _ := mul_comm _ _
  smul_def' r a := (C_mul_apply r a).symm

@[simp, grind =]
theorem algebraMap_eq : (algebraMap R (HurwitzSeries R) : R →+* HurwitzSeries R) = C := rfl

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Commutative ring structure on `HurwitzSeries R`. -/
instance instCommRing : CommRing (HurwitzSeries R) where
  __ := instCommSemiring
  __ := instAddCommGroup
  intCast z := mk fun n ↦ if n = 0 then (z : R) else 0
  intCast_ofNat n := by ext k; by_cases hk : k = 0 <;> simp [hk]
  intCast_negSucc n := by ext k; by_cases hk : k = 0 <;> simp [hk]

@[simp, grind =] theorem coeff_intCast (z : ℤ) (n : ℕ) :
    (z : HurwitzSeries R).coeff n = if n = 0 then (z : R) else 0 := rfl

end CommRing

/-! ### Functoriality in the coefficient ring -/

section Map

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- Pushforward of Hurwitz series along a ring homomorphism `φ : R →+* S`. -/
def map (φ : R →+* S) : HurwitzSeries R →+* HurwitzSeries S where
  toFun a := mk fun n ↦ φ (a.coeff n)
  map_one' := by ext n; by_cases hn : n = 0 <;> simp [hn]
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp
  map_mul' a b := by ext n; simp only [coeff_mul, map_sum, map_mul, map_natCast]

@[simp, grind =] theorem coeff_map (φ : R →+* S) (a : HurwitzSeries R) (n : ℕ) :
    (map φ a).coeff n = φ (a.coeff n) := rfl

@[simp, grind =] theorem map_C (φ : R →+* S) (r : R) : map φ (C r) = C (φ r) := by
  ext n; by_cases hn : n = 0 <;> simp [hn]

@[simp, grind =] theorem map_X (φ : R →+* S) : map φ (X : HurwitzSeries R) = X := by
  ext n; by_cases hn : n = 1 <;> simp [hn]

@[simp, grind =] theorem map_id :
    map (RingHom.id R) = RingHom.id (HurwitzSeries R) := by ext a n; simp

/-- Composition law for coefficient-ring pushforward `HurwitzSeries.map`. -/
theorem map_comp (ψ : S →+* T) (φ : R →+* S) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by ext a n; simp

/-- `HurwitzSeries.map φ` is injective whenever `φ` is injective. -/
theorem map_injective {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (map φ) := fun _ _ hab ↦ by
  ext n; exact hφ (by simpa using congrArg (fun x ↦ x.coeff n) hab)

/-- `HurwitzSeries.map φ` is surjective whenever `φ` is surjective. -/
theorem map_surjective {φ : R →+* S} (hφ : Function.Surjective φ) :
    Function.Surjective (map φ) := fun b ↦
  ⟨mk fun n ↦ Function.surjInv hφ (b.coeff n), by ext n; simpa using Function.surjInv_eq hφ _⟩

end Map

/-! ### Multiplicative units and exponential sequences -/

section Units

variable {R : Type*} [CommRing R]

/-- Recursive coefficient sequence for the multiplicative inverse of a Hurwitz series with
invertible constant coefficient `u : Rˣ`. -/
def invOfUnitFun (f : HurwitzSeries R) (u : Rˣ) : ℕ → R
  | 0 => (↑u⁻¹ : R)
  | n + 1 => -(↑u⁻¹ : R) * ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
      ((n + 1).choose k.val : R) * f.coeff k.val * invOfUnitFun f u (n + 1 - k.val)
decreasing_by
  have hk := Finset.mem_Icc.mp k.property
  omega

@[simp, grind =] theorem invOfUnitFun_zero (f : HurwitzSeries R) (u : Rˣ) :
    invOfUnitFun f u 0 = (↑u⁻¹ : R) := by rw [invOfUnitFun]

/-- Recurrence relation for `invOfUnitFun f u (n + 1)` over `Finset.Icc 1 (n + 1)`. -/
theorem invOfUnitFun_succ (f : HurwitzSeries R) (u : Rˣ) (n : ℕ) :
    invOfUnitFun f u (n + 1) = -(↑u⁻¹ : R) * ∑ k ∈ Finset.Icc 1 (n + 1),
      ((n + 1).choose k : R) * f.coeff k * invOfUnitFun f u (n + 1 - k) := by
  rw [invOfUnitFun]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦
    ((n + 1).choose k : R) * f.coeff k * invOfUnitFun f u (n + 1 - k)

/-- Multiplicative inverse of a Hurwitz series `f` whose constant term is a unit `u : Rˣ`. -/
def invOfUnit (f : HurwitzSeries R) (u : Rˣ) : HurwitzSeries R := mk (invOfUnitFun f u)

@[simp, grind =] theorem coeff_invOfUnit (f : HurwitzSeries R) (u : Rˣ) (n : ℕ) :
    (invOfUnit f u).coeff n = invOfUnitFun f u n := rfl

@[simp, grind =] theorem constantCoeff_invOfUnit (f : HurwitzSeries R) (u : Rˣ) :
    (invOfUnit f u).constantCoeff = (↑u⁻¹ : R) := by simp [constantCoeff_apply]

/-- Right inverse property for `HurwitzSeries.invOfUnit`. -/
theorem mul_invOfUnit {f : HurwitzSeries R} (u : Rˣ) (hu : f.constantCoeff = u) :
    f * invOfUnit f u = 1 := by
  ext n; cases n with
  | zero => have hf0 : f.coeff 0 = u := hu; simp [coeff_mul, hf0]
  | succ m =>
    rw [coeff_mul, coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      Finset.sum_range_eq_add_Ico _ (by omega)]
    have hico : Finset.Ico 1 (m + 2) = Finset.Icc 1 (m + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hf0 : f.coeff 0 = u := hu
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, hf0, coeff_invOfUnit, hico]
    rw [invOfUnitFun_succ]
    set S := ∑ k ∈ Finset.Icc 1 (m + 1),
      ((m + 1).choose k : R) * f.coeff k * invOfUnitFun f u (m + 1 - k)
    calc (u : R) * (-(↑u⁻¹ : R) * S) + S = (-((u : R) * (↑u⁻¹ : R)) + 1) * S := by ring
      _ = 0 := by simp

/-- Left inverse property for `HurwitzSeries.invOfUnit`. -/
theorem invOfUnit_mul {f : HurwitzSeries R} (u : Rˣ) (hu : f.constantCoeff = u) :
    invOfUnit f u * f = 1 := by rw [mul_comm, mul_invOfUnit u hu]

/-- A Hurwitz series over a commutative ring is a unit if and only if its constant coefficient
is a unit in `R`. -/
theorem isUnit_iff {f : HurwitzSeries R} : IsUnit f ↔ IsUnit f.constantCoeff := by
  constructor
  · rintro ⟨u, hu⟩
    exact isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹ : HurwitzSeries R).constantCoeff, by
      rw [← map_mul, ← hu, Units.mul_inv, map_one]⟩
  · rintro ⟨u, hu⟩; exact isUnit_iff_exists_inv.mpr ⟨invOfUnit f u, mul_invOfUnit u hu.symm⟩

end Units

section ExpSeq

variable {R : Type*}

/-- The exponential Hurwitz sequence `expSeq a = (a ^ n)_{n ∈ ℕ}`. -/
def expSeq [Monoid R] (a : R) : HurwitzSeries R := mk fun n ↦ a ^ n

/-- Definitional unfolding of `HurwitzSeries.expSeq`. -/
theorem expSeq_def [Monoid R] (a : R) : expSeq a = mk fun n ↦ a ^ n := rfl

@[simp, grind =]
theorem coeff_expSeq [Monoid R] (a : R) (n : ℕ) : (expSeq a).coeff n = a ^ n := rfl

/-- The exponential sequence at `0` equals `1`. -/
@[simp, grind =]
theorem expSeq_zero [CommSemiring R] : expSeq (0 : R) = 1 := by ext n; cases n <;> simp

/-- Addition law for exponential Hurwitz sequences: `expSeq (a + b) = expSeq a * expSeq b`. -/
theorem expSeq_add [CommSemiring R] (a b : R) : expSeq (a + b) = expSeq a * expSeq b := by
  ext n
  rw [coeff_expSeq, coeff_mul, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [coeff_expSeq]
  ring

/-- Hadamard multiplication of exponential sequences multiplies parameters:
`hadamardMul (expSeq a) (expSeq b) = expSeq (a * b)`. -/
theorem hadamardMul_expSeq [CommMonoid R] (a b : R) :
    hadamardMul (expSeq a) (expSeq b) = expSeq (a * b) := by ext n; simp [mul_pow]

/-- Multiplicative inverse identity for exponential sequences: `expSeq a * expSeq (-a) = 1`. -/
theorem expSeq_mul_expSeq_neg [CommRing R] (a : R) : expSeq a * expSeq (-a) = 1 := by
  rw [← expSeq_add, add_neg_cancel, expSeq_zero]

/-- Every exponential Hurwitz sequence `expSeq a` over a commutative ring is a unit. -/
theorem isUnit_expSeq [CommRing R] (a : R) : IsUnit (expSeq a) :=
  isUnit_iff_exists_inv.mpr ⟨expSeq (-a), expSeq_mul_expSeq_neg a⟩

end ExpSeq

/-! ### Shift derivation `delta` -/

section Delta

/-- The unilateral shift derivation `δ((a_n)_{n ∈ ℕ}) = (a_{n+1})_{n ∈ ℕ}` on `HurwitzSeries R`. -/
def delta (R : Type*) [CommSemiring R] : Derivation R (HurwitzSeries R) (HurwitzSeries R) where
  toFun a := mk fun n ↦ a.coeff (n + 1)
  map_add' a b := by ext n; simp
  map_smul' r a := by ext n; simp
  map_one_eq_zero' := by ext n; simp
  leibniz' a b := by
    ext n
    change (a * b).coeff (n + 1) =
      (a * mk (fun k ↦ b.coeff (k + 1)) + b * mk (fun k ↦ a.coeff (k + 1))).coeff n
    rw [coeff_add, coeff_mul, coeff_mul]
    conv_rhs => arg 2; rw [mul_comm, coeff_mul]
    dsimp only
    have hsplit :
        ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R) * a.coeff k * b.coeff (n + 1 - k) =
          a.coeff 0 * b.coeff (n + 1) + ∑ j ∈ Finset.range (n + 1),
            (((n.choose j : R) + (n.choose (j + 1) : R)) * a.coeff (j + 1) * b.coeff (n - j)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
    have hleft :
        ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a.coeff k * b.coeff (n - k + 1) =
          a.coeff 0 * b.coeff (n + 1) + ∑ j ∈ Finset.range (n + 1),
            (n.choose (j + 1) : R) * a.coeff (j + 1) * b.coeff (n - j) := by
      have hpad :
          ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a.coeff k * b.coeff (n - k + 1) =
            ∑ k ∈ Finset.range (n + 2), (n.choose k : R) * a.coeff k * b.coeff (n + 1 - k) := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul,
          add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Nat.sub_add_comm (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      rw [hpad, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, Nat.add_sub_add_right,
        add_comm]
    rw [hsplit, hleft]; simp only [add_mul, Finset.sum_add_distrib]
    change _ = _ + ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a.coeff (k + 1) * b.coeff (n - k)
    ring

/-- The `n`-th coefficient of `delta R f` is `f.coeff (n + 1)`. -/
@[simp, grind =] theorem coeff_delta {R : Type*} [CommSemiring R] (f : HurwitzSeries R) (n : ℕ) :
    (delta R f).coeff n = f.coeff (n + 1) := rfl

/-- Iterating the shift derivation `k` times shifts coefficients by `k`. -/
@[simp, grind =] theorem coeff_iterate_delta {R : Type*} [CommSemiring R] (k : ℕ)
    (f : HurwitzSeries R) (n : ℕ) : ((delta R)^[k] f).coeff n = f.coeff (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', coeff_delta, ih, Nat.add_assoc, Nat.add_comm 1 k]

/-- Applying `delta R` to a constant Hurwitz series `C r` gives `0`. -/
@[simp, grind =] theorem delta_C {R : Type*} [CommSemiring R] (r : R) :
    delta R (C r) = 0 := by ext n; simp

/-- Applying `delta R` to `X` gives `1`. -/
@[simp, grind =] theorem delta_X {R : Type*} [CommSemiring R] :
    delta R (X : HurwitzSeries R) = 1 := by ext n; by_cases hn : n = 0 <;> simp [hn]

/-- The exponential sequence satisfies the differential equation `δ(expSeq a) = a • expSeq a`. -/
theorem delta_expSeq {R : Type*} [CommSemiring R] (a : R) :
    delta R (expSeq a) = a • expSeq a := by ext n; simp [pow_succ']

/-- Coefficient-ring pushforward commutes with the shift derivation `delta`. -/
theorem map_delta {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : HurwitzSeries R) : map φ (delta R f) = delta S (map φ f) := by ext n; simp

/-- A Hurwitz series has zero shift derivative if and only if it is constant. -/
theorem delta_eq_zero_iff {R : Type*} [CommSemiring R] {f : HurwitzSeries R} :
    delta R f = 0 ↔ ∃ r : R, f = C r := by
  constructor
  · intro hf
    refine ⟨f.coeff 0, ?_⟩
    ext n; cases n with
    | zero => simp
    | succ k => simpa using congrArg (fun x ↦ x.coeff k) hf
  · rintro ⟨r, rfl⟩; exact delta_C r

/-- The kernel of `delta R` coincides with the image of `R` via `Algebra.linearMap`. -/
theorem ker_delta (R : Type*) [CommSemiring R] :
    LinearMap.ker (delta R).toLinearMap =
      LinearMap.range (Algebra.linearMap R (HurwitzSeries R)) := by
  ext f
  simp only [LinearMap.mem_ker, Derivation.coeFn_coe, LinearMap.mem_range,
    Algebra.linearMap_apply, algebraMap_eq]
  rw [delta_eq_zero_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

end Delta

/-! ### Equivalence with `PowerSeries R` over `ℚ`-algebras and `FractionRing` embedding -/

section PowerSeriesEquiv

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Divided-power ring isomorphism `HurwitzSeries R ≃+* PowerSeries R` over a `ℚ`-algebra `R`,
sending `(a_n)` to `∑ a_n X^n / n!`. -/
noncomputable def toPowerSeriesEquiv : HurwitzSeries R ≃+* PowerSeries R where
  toFun a := PowerSeries.mk fun n ↦ algebraMap ℚ R (n.factorial : ℚ)⁻¹ * a.coeff n
  invFun f := mk fun n ↦ (n.factorial : R) * PowerSeries.coeff n f
  left_inv a := by
    ext n; simp only [PowerSeries.coeff_mk]
    have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hinv : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
      rw [show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp, ← map_mul,
        mul_inv_cancel₀ hne, map_one]
    rw [← mul_assoc, hinv, one_mul]
  right_inv f := by
    ext n; simp only [PowerSeries.coeff_mk]
    have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hinv : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R) = 1 := by
      rw [show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp, ← map_mul,
        inv_mul_cancel₀ hne, map_one]
    rw [← mul_assoc, hinv, one_mul]
  map_add' a b := by ext n; simp [mul_add]
  map_mul' a b := by
    ext n
    simp only [PowerSeries.coeff_mk, coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (algebraMap ℚ R (i.factorial : ℚ)⁻¹ * a.coeff i) *
        (algebraMap ℚ R (j.factorial : ℚ)⁻¹ * b.coeff j)) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hrat : (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) =
        (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hnat : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      field_simp; linarith
    have hR : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose k : R) =
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ := by
      rw [show (n.choose k : R) = algebraMap ℚ R (n.choose k : ℚ) by simp, ← map_mul, hrat, map_mul]
    calc algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ((n.choose k : R) * a.coeff k * b.coeff (n - k))
        = (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose k : R)) *
            a.coeff k * b.coeff (n - k) := by ring
      _ = (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * a.coeff k) *
            (algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ * b.coeff (n - k)) := by rw [hR]; ring

@[simp, grind =] theorem coeff_toPowerSeriesEquiv (a : HurwitzSeries R) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeriesEquiv a) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * a.coeff n := by simp [toPowerSeriesEquiv]

@[simp, grind =] theorem coeff_toPowerSeriesEquiv_symm (f : PowerSeries R) (n : ℕ) :
    (toPowerSeriesEquiv.symm f).coeff n = (n.factorial : R) * PowerSeries.coeff n f := rfl

@[simp, grind =] theorem toPowerSeriesEquiv_C (r : R) :
    toPowerSeriesEquiv (C r : HurwitzSeries R) = PowerSeries.C r := by
  ext n; by_cases hn : n = 0 <;> simp [hn, PowerSeries.coeff_C_of_ne_zero]

@[simp, grind =] theorem toPowerSeriesEquiv_X :
    toPowerSeriesEquiv (X : HurwitzSeries R) = PowerSeries.X := by
  ext n; rw [coeff_toPowerSeriesEquiv, coeff_X, PowerSeries.coeff_X]
  split_ifs with hn <;> simp [hn]

@[simp, grind =] theorem constantCoeff_toPowerSeriesEquiv (a : HurwitzSeries R) :
    PowerSeries.constantCoeff (toPowerSeriesEquiv a) = a.constantCoeff := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeriesEquiv]
  simp [constantCoeff_apply]

/-- `toPowerSeriesEquiv` intertwines the shift derivation `delta` with `PowerSeries.derivative`. -/
theorem toPowerSeriesEquiv_delta (f : HurwitzSeries R) :
    PowerSeries.derivative (toPowerSeriesEquiv f) = toPowerSeriesEquiv (delta R f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_toPowerSeriesEquiv, coeff_toPowerSeriesEquiv, coeff_delta]
  have hfac : algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * (n + 1 : R) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
    have hq : (((n + 1).factorial : ℚ)⁻¹) * ((n : ℚ) + 1) = (n.factorial : ℚ)⁻¹ := by
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; field_simp
    rw [show (n + 1 : R) = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul, hq]
  calc algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * f.coeff (n + 1) * ((n : R) + 1)
      = (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * (n + 1 : R)) * f.coeff (n + 1) := by ring
    _ = algebraMap ℚ R (n.factorial : ℚ)⁻¹ * f.coeff (n + 1) := by rw [hfac]

/-- `toPowerSeriesEquiv` sends the exponential sequence `expSeq a` to the rescaled exponential
power series `PowerSeries.rescale a (PowerSeries.exp R)`. -/
theorem toPowerSeriesEquiv_expSeq (a : R) :
    toPowerSeriesEquiv (expSeq a) = PowerSeries.rescale a (PowerSeries.exp R) := by
  ext n
  rw [coeff_toPowerSeriesEquiv, coeff_expSeq, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    one_div, mul_comm]

/-- `toPowerSeriesEquiv` preserves the `R`-algebra structure map `algebraMap R _`. -/
theorem toPowerSeriesEquiv_algebraMap (r : R) :
    toPowerSeriesEquiv (algebraMap R (HurwitzSeries R) r) = algebraMap R (PowerSeries R) r :=
  toPowerSeriesEquiv_C r

/-- Divided-power `R`-algebra isomorphism `HurwitzSeries R ≃ₐ[R] PowerSeries R` over a
commutative `ℚ`-algebra `R`. -/
noncomputable def toPowerSeriesAlgEquiv : HurwitzSeries R ≃ₐ[R] PowerSeries R :=
  AlgEquiv.ofCommutes toPowerSeriesEquiv toPowerSeriesEquiv_C

@[simp, grind =] theorem toPowerSeriesAlgEquiv_apply (a : HurwitzSeries R) :
    toPowerSeriesAlgEquiv a = toPowerSeriesEquiv a := rfl

@[simp, grind =] theorem toPowerSeriesAlgEquiv_symm_apply (f : PowerSeries R) :
    toPowerSeriesAlgEquiv.symm f = toPowerSeriesEquiv.symm f := rfl

/-- Underlying `RingEquiv` of `HurwitzSeries.toPowerSeriesAlgEquiv`. -/
theorem toPowerSeriesAlgEquiv_toRingEquiv :
    (toPowerSeriesAlgEquiv (R := R)).toRingEquiv = toPowerSeriesEquiv := rfl

end PowerSeriesEquiv

section FractionRing

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Canonical ring homomorphism embedding `HurwitzSeries R` into `PowerSeries (FractionRing R)`
over a characteristic-zero integral domain `R`. -/
noncomputable def toFracPowerSeriesHom : HurwitzSeries R →+* PowerSeries (FractionRing R) :=
  toPowerSeriesEquiv.toRingHom.comp (map (algebraMap R (FractionRing R)))

@[simp, grind =]
theorem coeff_toFracPowerSeriesHom (a : HurwitzSeries R) (n : ℕ) :
    PowerSeries.coeff n (toFracPowerSeriesHom a) =
      algebraMap ℚ (FractionRing R) (n.factorial : ℚ)⁻¹ *
        algebraMap R (FractionRing R) (a.coeff n) := by
  simp [toFracPowerSeriesHom]

/-- Over a characteristic-zero integral domain, `toFracPowerSeriesHom` is injective. -/
theorem toFracPowerSeriesHom_injective :
    Function.Injective (toFracPowerSeriesHom (R := R)) :=
  toPowerSeriesEquiv.injective.comp (map_injective (IsFractionRing.injective R (FractionRing R)))

/-- Over a characteristic-zero integral domain, `HurwitzSeries R` is an integral domain. -/
instance instIsDomainOfCharZero : IsDomain (HurwitzSeries R) :=
  (toFracPowerSeriesHom_injective (R := R)).isDomain _

end FractionRing

/-! ### Concrete modular and characteristic-zero witnesses -/

section Witnesses

/-- In characteristic `2`, the Hurwitz indeterminate satisfies `X ^ 2 = 0`, showing `IsDomain` fails
in positive characteristic. -/
theorem X_sq_eq_zero_zmod_two : (X : HurwitzSeries (ZMod 2)) ^ 2 = 0 := by
  ext n; rw [coeff_X_pow, coeff_zero]; split_ifs with hn
  · decide
  · rfl

/-- `HurwitzSeries (ZMod 2)` is not an integral domain. -/
theorem not_isDomain_zmod_two : ¬ IsDomain (HurwitzSeries (ZMod 2)) := by
  intro hdom
  have hX2 : (X : HurwitzSeries (ZMod 2)) * X = 0 := by
    simpa [sq] using X_sq_eq_zero_zmod_two
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hX2 with hX | hX <;>
    simpa using congrArg (fun a ↦ a.coeff 1) hX

/-- Witness that `HurwitzSeries ℚ` is nontrivial. -/
theorem nontrivial_hurwitzSeries_rat : Nontrivial (HurwitzSeries ℚ) := inferInstance

/-- Exponential-sequence inverse witness in `HurwitzSeries ℚ`. -/
theorem expSeq_witness_rat : expSeq (1 : ℚ) * expSeq (-1) = 1 := expSeq_mul_expSeq_neg 1

/-- Domain witness for `HurwitzSeries ℤ`. -/
theorem isDomain_hurwitzSeries_int : IsDomain (HurwitzSeries ℤ) := inferInstance

end Witnesses

end HurwitzSeries
