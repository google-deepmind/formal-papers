module

public import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Truncated Polynomial Algebras, Coordinate Vectors, Shifts, and Unit Inversion

Over an arbitrary commutative ring `R`, the truncated polynomial algebra
$R[\varepsilon]/(\varepsilon^{n+1})$ is realized on the canonical Mathlib quotient carrier
`PaperLib.TruncatedPolynomial R n := AdjoinRoot ((Polynomial.X : R[X]) ^ (n + 1))`. This provides
automatic `CommRing`, `Algebra R`, and `IsLocalRing` (via
`TauCeti.isLocalRing_adjoinRoot_X_pow`) structures together with a complete coordinate-vector,
shift-operator, unit-inversion, product-algebra, and polynomial-evaluation API.

## Main declarations

- `PaperLib.TruncatedPolynomial`, `PaperLib.TruncatedPolynomial.eps`,
  `PaperLib.TruncatedPolynomial.eps_pow_succ_eq_zero`,
  `PaperLib.TruncatedPolynomial.isNilpotent_eps`,
  `PaperLib.TruncatedPolynomial.eps_pow_eq_zero_of_lt`,
  `PaperLib.TruncatedPolynomial.mk_X_eq_eps`, `PaperLib.TruncatedPolynomial.mk_C_eq_algebraMap`,
  `PaperLib.TruncatedPolynomial.isLocalRing`, `PaperLib.TruncatedPolynomial.nontrivial`:
  canonical carrier, nilpotent generator $\varepsilon$, and locality/nontriviality bridges to
  `TauCeti` and `AdjoinRoot`.
- `PaperLib.TruncatedPolynomial.coeff`, `PaperLib.TruncatedPolynomial.coeffHom`,
  `PaperLib.TruncatedPolynomial.ofCoeff`, `PaperLib.TruncatedPolynomial.coeffVecEquiv`,
  `PaperLib.TruncatedPolynomial.coeff_mk_of_le`, `PaperLib.TruncatedPolynomial.coeff_of_lt`,
  `PaperLib.TruncatedPolynomial.eq_sum_coeff_mul_eps_pow`, `PaperLib.TruncatedPolynomial.ext`,
  `PaperLib.TruncatedPolynomial.ext_iff`, `PaperLib.TruncatedPolynomial.finrank_eq`:
  coefficient extraction, vector reconstruction, `R`-linear isomorphism with `Fin (n + 1) → R`,
  extensionality, and rank `n + 1`.
- `PaperLib.TruncatedPolynomial.coeff_zero`, `PaperLib.TruncatedPolynomial.coeff_one`,
  `PaperLib.TruncatedPolynomial.coeff_algebraMap`, `PaperLib.TruncatedPolynomial.coeff_eps`,
  `PaperLib.TruncatedPolynomial.coeff_eps_pow`, `PaperLib.TruncatedPolynomial.coeff_add`,
  `PaperLib.TruncatedPolynomial.coeff_sub`, `PaperLib.TruncatedPolynomial.coeff_neg`,
  `PaperLib.TruncatedPolynomial.coeff_smul`, `PaperLib.TruncatedPolynomial.coeff_mul_of_le`,
  `PaperLib.TruncatedPolynomial.coeff_mul_eq_sum_range`: `@[simp, grind =]` coordinate-extraction
  API and Cauchy multiplication formulas.
- `PaperLib.TruncatedPolynomial.truncMap`, `PaperLib.TruncatedPolynomial.coeff_truncMap`:
  canonical truncation projection
  $R[\varepsilon]/(\varepsilon^{n+1}) \to_R R[\varepsilon]/(\varepsilon^{m+1})$ for `m ≤ n`.
- `PaperLib.TruncatedPolynomial.rightShift`, `PaperLib.TruncatedPolynomial.leftShift`,
  `PaperLib.TruncatedPolynomial.leftShift_rightShift_eq`,
  `PaperLib.TruncatedPolynomial.rightShift_leftShift_eq_iff`: nilpotent right shift by
  $\varepsilon^k$ and truncated left shift on coordinate vectors.
- `PaperLib.TruncatedPolynomial.invCoeffAux`, `PaperLib.TruncatedPolynomial.invOfUnit`,
  `PaperLib.TruncatedPolynomial.divOfUnit`, `PaperLib.TruncatedPolynomial.mul_invOfUnit_eq_one`,
  `PaperLib.TruncatedPolynomial.invOfUnit_mul_eq_one`,
  `PaperLib.TruncatedPolynomial.isUnit_iff_isUnit_coeff_zero`,
  `PaperLib.TruncatedPolynomial.divOfUnit_mul_eq`,
  `PaperLib.TruncatedPolynomial.coeff_invOfUnit_zero`,
  `PaperLib.TruncatedPolynomial.coeff_invOfUnit_succ`: constructive recursive unit inversion and
  division modulo $X^{n+1}$.
- `PaperLib.TruncatedPolynomial.piAlgEquiv`: canonical `R`-algebra isomorphism
  `(ι → TruncatedPolynomial R n) ≃ₐ[R] TruncatedPolynomial (ι → R) n`.
- `PaperLib.TruncatedPolynomial.eval`, `PaperLib.TruncatedPolynomial.eval_mul_mod`: finite
  polynomial evaluation at `t : R` and multiplicativity modulo $t^{n+1}$.

## References

* Marat S. Mukhametzhanov, *High Precision Differentiation Techniques for Data-Driven Solution
  of Nonlinear PDEs by Physics-Informed Neural Networks*, arXiv:2210.00518 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace PaperLib

/-- The truncated polynomial algebra $R[\varepsilon]/(\varepsilon^{n+1})$ over a commutative ring
`R`, realized canonically as `AdjoinRoot ((Polynomial.X : R[X]) ^ (n + 1))`. -/
abbrev TruncatedPolynomial (R : Type*) [CommRing R] (n : ℕ) :=
  AdjoinRoot ((Polynomial.X : R[X]) ^ (n + 1))

namespace TruncatedPolynomial

section Generator

/-- The nilpotent infinitesimal generator $\varepsilon$ (residue class of $X$) in
`TruncatedPolynomial R n`. -/
@[expose]
noncomputable def eps (R : Type*) [CommRing R] (n : ℕ) : TruncatedPolynomial R n :=
  AdjoinRoot.root ((Polynomial.X : R[X]) ^ (n + 1))

/-- Definitional characterization of `TruncatedPolynomial.eps` as `AdjoinRoot.root`. -/
theorem eps_def (R : Type*) [CommRing R] (n : ℕ) :
    eps R n = AdjoinRoot.root ((Polynomial.X : R[X]) ^ (n + 1)) :=
  rfl

/-- The defining nilpotency relation $\varepsilon^{n+1} = 0$ in `TruncatedPolynomial R n`. -/
@[simp, grind =]
theorem eps_pow_succ_eq_zero (R : Type*) [CommRing R] (n : ℕ) : eps R n ^ (n + 1) = 0 := by
  rw [eps_def, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- The generator `eps R n` is nilpotent, bridged from `TauCeti.isNilpotent_root_X_pow`. -/
theorem isNilpotent_eps (R : Type*) [CommRing R] (n : ℕ) : IsNilpotent (eps R n) :=
  TauCeti.isNilpotent_root_X_pow (n + 1)

/-- The quotient class of `Polynomial.X` in `TruncatedPolynomial R n` equals `eps R n`. -/
theorem mk_X_eq_eps (R : Type*) [CommRing R] (n : ℕ) :
    AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1)) Polynomial.X = eps R n :=
  rfl

section

variable {R : Type*} [CommRing R]

/-- Every power $\varepsilon^k$ with $n < k$ vanishes in `TruncatedPolynomial R n`. -/
theorem eps_pow_eq_zero_of_lt {n k : ℕ} (hk : n < k) : eps R n ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show n.succ + m = n + 1 + m by omega, pow_add, eps_pow_succ_eq_zero, zero_mul]

/-- The quotient class of `Polynomial.C r` in `TruncatedPolynomial R n` equals
`algebraMap R (TruncatedPolynomial R n) r`. -/
theorem mk_C_eq_algebraMap (n : ℕ) (r : R) :
    AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1)) (Polynomial.C r) =
      algebraMap R (TruncatedPolynomial R n) r :=
  rfl

/-- Over a commutative local ring `R`, `TruncatedPolynomial R n` is a local ring, bridged from
`TauCeti.isLocalRing_adjoinRoot_X_pow`. -/
theorem isLocalRing [IsLocalRing R] (n : ℕ) : IsLocalRing (TruncatedPolynomial R n) :=
  TauCeti.isLocalRing_adjoinRoot_X_pow (n + 1)

/-- Over a nontrivial commutative ring `R`, `TruncatedPolynomial R n` is nontrivial. -/
theorem nontrivial [Nontrivial R] (n : ℕ) : Nontrivial (TruncatedPolynomial R n) :=
  (AdjoinRoot.lift (RingHom.id R) (0 : R) (by simp)).domain_nontrivial

end

end Generator

section Coefficients

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Extract the `k`-th coefficient of an element of `TruncatedPolynomial R n` via Euclidean
reduction modulo `X ^ (n + 1)`. -/
@[expose]
noncomputable def coeff (k : ℕ) (x : TruncatedPolynomial R n) : R :=
  (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) x).coeff k

/-- Definitional characterization of `TruncatedPolynomial.coeff` via
`AdjoinRoot.modByMonicHom`. -/
theorem coeff_def (k : ℕ) (x : TruncatedPolynomial R n) :
    coeff k x = (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) x).coeff k :=
  rfl

/-- The `k`-th coefficient of the residue class `AdjoinRoot.mk _ p` is `p.coeff k` for `k ≤ n`
and `0` for `n < k`. -/
@[simp, grind =]
theorem coeff_mk (k : ℕ) (p : R[X]) :
    coeff k (AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1)) p) =
      if k ≤ n then p.coeff k else 0 := by
  nontriviality R
  rw [coeff_def, AdjoinRoot.modByMonicHom_mk]
  split_ifs with hk
  · have hdvd := (Polynomial.X_pow_dvd_iff.mp
      (Polynomial.dvd_modByMonic_sub p ((Polynomial.X : R[X]) ^ (n + 1)))) k (by omega)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at hdvd
  · refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    refine (Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow (n + 1))).trans_le ?_
    rw [Polynomial.degree_X_pow]
    exact Nat.cast_le.mpr (by omega)

/-- For `k ≤ n`, extracting the `k`-th coefficient of `AdjoinRoot.mk _ p` recovers `p.coeff k`. -/
theorem coeff_mk_of_le (p : R[X]) {k : ℕ} (hk : k ≤ n) :
    coeff k (AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1)) p) = p.coeff k := by
  rw [coeff_mk, ite_eq_left hk]

/-- Every coefficient of degree `k > n` vanishes in `TruncatedPolynomial R n`. -/
@[simp, grind =]
theorem coeff_of_lt {k : ℕ} (hk : n < k) (x : TruncatedPolynomial R n) : coeff k x = 0 := by
  induction x using AdjoinRoot.induction_on with | ih p =>
  rw [coeff_mk, ite_eq_right (by omega)]

/-- The `k`-th coefficient extraction map `TruncatedPolynomial R n →ₗ[R] R` as an `R`-linear
functional. -/
@[expose]
noncomputable def coeffHom (k : ℕ) : TruncatedPolynomial R n →ₗ[R] R :=
  (Polynomial.lcoeff R k).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)))

/-- Definitional characterization of `TruncatedPolynomial.coeffHom`. -/
theorem coeffHom_def (k : ℕ) :
    (coeffHom (R := R) (n := n) k) =
      (Polynomial.lcoeff R k).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1))) :=
  rfl

/-- Applying `TruncatedPolynomial.coeffHom k` computes `TruncatedPolynomial.coeff k`. -/
@[simp, grind =]
theorem coeffHom_apply (k : ℕ) (x : TruncatedPolynomial R n) : coeffHom k x = coeff k x :=
  rfl

@[simp, grind =]
theorem coeff_zero (k : ℕ) : coeff k (0 : TruncatedPolynomial R n) = 0 :=
  (coeffHom k).map_zero

@[simp, grind =]
theorem coeff_add (k : ℕ) (x y : TruncatedPolynomial R n) :
    coeff k (x + y) = coeff k x + coeff k y :=
  (coeffHom k).map_add x y

@[simp, grind =]
theorem coeff_sub (k : ℕ) (x y : TruncatedPolynomial R n) :
    coeff k (x - y) = coeff k x - coeff k y :=
  (coeffHom k).map_sub x y

@[simp, grind =]
theorem coeff_neg (k : ℕ) (x : TruncatedPolynomial R n) : coeff k (-x) = -coeff k x :=
  (coeffHom k).map_neg x

@[simp, grind =]
theorem coeff_smul (k : ℕ) (r : R) (x : TruncatedPolynomial R n) :
    coeff k (r • x) = r * coeff k x :=
  (coeffHom k).map_smul r x

theorem coeff_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → TruncatedPolynomial R n) :
    coeff k (∑ i ∈ s, f i) = ∑ i ∈ s, coeff k (f i) :=
  map_sum (coeffHom k) f s

@[grind =]
theorem coeff_algebraMap (k : ℕ) (r : R) :
    coeff k (algebraMap R (TruncatedPolynomial R n) r) = if k = 0 then r else 0 := by
  rw [← mk_C_eq_algebraMap, coeff_mk, Polynomial.coeff_C]
  split_ifs with h1 h2 <;> first | rfl | omega

@[simp, grind =]
theorem coeff_of (k : ℕ) (r : R) :
    coeff k (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (n + 1)) r) = if k = 0 then r else 0 := by
  rw [← AdjoinRoot.algebraMap_eq, coeff_algebraMap]

@[simp, grind =]
theorem coeff_one (k : ℕ) : coeff k (1 : TruncatedPolynomial R n) = if k = 0 then 1 else 0 := by
  rw [← map_one (algebraMap R (TruncatedPolynomial R n)), coeff_algebraMap]

@[simp, grind =]
theorem coeff_eps_pow (k d : ℕ) :
    coeff k (eps R n ^ d) = if k = d ∧ k ≤ n then 1 else 0 := by
  rw [← mk_X_eq_eps, ← map_pow, coeff_mk, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

@[simp, grind =]
theorem coeff_eps (k : ℕ) : coeff k (eps R n) = if k = 1 ∧ k ≤ n then 1 else 0 := by
  simpa using coeff_eps_pow (R := R) (n := n) k 1

/-- When `0 < n`, the coefficient of $\varepsilon^1$ in $\varepsilon$ equals `1`. -/
theorem coeff_eps_of_pos {n : ℕ} (hn : 0 < n) : coeff 1 (eps R n) = 1 := by
  rw [coeff_eps, ite_eq_left ⟨rfl, hn⟩]

/-- For `d ≤ n`, the `d`-th coefficient of $\varepsilon^d$ equals `1`. -/
theorem coeff_eps_pow_self {d : ℕ} (hd : d ≤ n) : coeff d (eps R n ^ d) = 1 := by
  rw [coeff_eps_pow, ite_eq_left ⟨rfl, hd⟩]

/-- Cauchy product formula for the `k`-th coefficient of a product when `k ≤ n`. -/
@[simp, grind =]
theorem coeff_mul_of_le {k : ℕ} (hk : k ≤ n) (x y : TruncatedPolynomial R n) :
    coeff k (x * y) = ∑ p ∈ Finset.antidiagonal k, coeff p.1 x * coeff p.2 y := by
  induction x using AdjoinRoot.induction_on with | ih p =>
  induction y using AdjoinRoot.induction_on with | ih q =>
  rw [← map_mul, coeff_mk_of_le _ hk, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hsum : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
  rw [coeff_mk_of_le _ (by omega), coeff_mk_of_le _ (by omega)]

/-- Range-sum form of the Cauchy product formula for `k ≤ n`. -/
theorem coeff_mul_eq_sum_range {k : ℕ} (hk : k ≤ n) (x y : TruncatedPolynomial R n) :
    coeff k (x * y) = ∑ j ∈ Finset.range (k + 1), coeff j x * coeff (k - j) y := by
  rw [coeff_mul_of_le hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i x * coeff j y)]

/-- Reconstruct an element of `TruncatedPolynomial R n` from its coordinate vector
`v : Fin (n + 1) → R`. -/
@[expose]
noncomputable def ofCoeff (v : Fin (n + 1) → R) : TruncatedPolynomial R n :=
  ∑ i : Fin (n + 1), algebraMap R _ (v i) * eps R n ^ (i : ℕ)

/-- Definitional characterization of `TruncatedPolynomial.ofCoeff`. -/
theorem ofCoeff_def (v : Fin (n + 1) → R) :
    ofCoeff v = ∑ i : Fin (n + 1), algebraMap R _ (v i) * eps R n ^ (i : ℕ) :=
  rfl

@[simp, grind =]
theorem ofCoeff_zero : ofCoeff (0 : Fin (n + 1) → R) = 0 := by
  simp [ofCoeff_def]

@[simp, grind =]
theorem ofCoeff_add (v w : Fin (n + 1) → R) : ofCoeff (v + w) = ofCoeff v + ofCoeff w := by
  simp [ofCoeff_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem ofCoeff_smul (r : R) (v : Fin (n + 1) → R) : ofCoeff (r • v) = r • ofCoeff v := by
  rw [ofCoeff_def, ofCoeff_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]

/-- Extracting the `k`-th coefficient of `ofCoeff v` returns `v k` for `k ≤ n` and `0` else. -/
@[simp, grind =]
theorem coeff_ofCoeff (k : ℕ) (v : Fin (n + 1) → R) :
    coeff k (ofCoeff v) = if h : k ≤ n then v ⟨k, Nat.lt_succ_of_le h⟩ else 0 := by
  rw [ofCoeff_def, coeff_sum]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
    · rw [← Algebra.smul_def, coeff_smul, coeff_eps_pow_self hk, mul_one]
    · intro j _ hj
      rw [← Algebra.smul_def, coeff_smul, coeff_eps_pow,
        ite_eq_right (fun h ↦ hj (Fin.ext h.1.symm)), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Algebra.smul_def, coeff_smul, coeff_eps_pow, ite_eq_right (fun h ↦ hk h.2), mul_zero]

/-- Extracting the `i`-th coefficient of `ofCoeff v` for `i : Fin (n + 1)` recovers `v i`. -/
theorem coeff_ofCoeff_fin (i : Fin (n + 1)) (v : Fin (n + 1) → R) :
    coeff (i : ℕ) (ofCoeff v) = v i := by
  rw [coeff_ofCoeff, dite_eq_left (Nat.le_of_lt_succ i.isLt)]

/-- Two elements of `TruncatedPolynomial R n` are equal if their coefficients agree for all
`k ≤ n`. -/
@[ext]
theorem ext {x y : TruncatedPolynomial R n} (h : ∀ k ≤ n, coeff k x = coeff k y) : x = y := by
  induction x using AdjoinRoot.induction_on with | ih p =>
  induction y using AdjoinRoot.induction_on with | ih q =>
  rw [AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  intro d hd
  have hd' := h d (by omega)
  rw [coeff_mk_of_le _ (by omega), coeff_mk_of_le _ (by omega)] at hd'
  rwa [Polynomial.coeff_sub, sub_eq_zero]

/-- Every element of `TruncatedPolynomial R n` expands uniquely along `1, ε, ..., ε^n`. -/
theorem eq_sum_coeff_mul_eps_pow (x : TruncatedPolynomial R n) :
    x = ∑ i : Fin (n + 1), algebraMap R _ (coeff (i : ℕ) x) * eps R n ^ (i : ℕ) := by
  change x = ofCoeff (fun i ↦ coeff (i : ℕ) x)
  ext k hk
  rw [coeff_ofCoeff, dite_eq_left hk]

/-- The canonical `R`-linear isomorphism `TruncatedPolynomial R n ≃ₗ[R] (Fin (n + 1) → R)` reading
off the coordinates of $1, \varepsilon, \dots, \varepsilon^n$. -/
@[expose]
noncomputable def coeffVecEquiv : TruncatedPolynomial R n ≃ₗ[R] (Fin (n + 1) → R) where
  toFun x i := coeff (i : ℕ) x
  invFun := ofCoeff
  map_add' x y := funext fun i ↦ coeff_add (i : ℕ) x y
  map_smul' r x := funext fun i ↦ coeff_smul (i : ℕ) r x
  left_inv x := (eq_sum_coeff_mul_eps_pow x).symm
  right_inv v := funext fun i ↦ coeff_ofCoeff_fin i v

@[simp, grind =]
theorem coeffVecEquiv_apply (x : TruncatedPolynomial R n) (i : Fin (n + 1)) :
    coeffVecEquiv x i = coeff (i : ℕ) x :=
  rfl

@[simp, grind =]
theorem coeffVecEquiv_symm_apply (v : Fin (n + 1) → R) :
    (coeffVecEquiv (R := R) (n := n)).symm v = ofCoeff v :=
  rfl

/-- Over a ring satisfying the strong rank condition (for instance any nontrivial commutative ring),
`TruncatedPolynomial R n` is a free `R`-module of rank `n + 1`. -/
theorem finrank_eq [StrongRankCondition R] :
    Module.finrank R (TruncatedPolynomial R n) = n + 1 := by
  rw [(coeffVecEquiv (R := R) (n := n)).finrank_eq, Module.finrank_fin_fun]

end Coefficients

section Truncation

variable {R : Type*} [CommRing R]

/-- Canonical truncation `R`-algebra homomorphism
`TruncatedPolynomial R n →ₐ[R] TruncatedPolynomial R m` for `m ≤ n`. -/
@[expose]
noncomputable def truncMap {m n : ℕ} (h : m ≤ n) :
    TruncatedPolynomial R n →ₐ[R] TruncatedPolynomial R m :=
  AdjoinRoot.algHomOfDvd R ((Polynomial.X : R[X]) ^ (n + 1)) ((Polynomial.X : R[X]) ^ (m + 1))
    (_root_.pow_dvd_pow Polynomial.X (Nat.succ_le_succ h))

/-- Definitional characterization of `TruncatedPolynomial.truncMap` via `AdjoinRoot.algHomOfDvd`. -/
theorem truncMap_def {m n : ℕ} (h : m ≤ n) :
    truncMap (R := R) h =
      AdjoinRoot.algHomOfDvd R ((Polynomial.X : R[X]) ^ (n + 1))
        ((Polynomial.X : R[X]) ^ (m + 1))
        (_root_.pow_dvd_pow Polynomial.X (Nat.succ_le_succ h)) :=
  rfl

@[simp, grind =]
theorem truncMap_eps {m n : ℕ} (h : m ≤ n) : truncMap h (eps R n) = eps R m :=
  AdjoinRoot.algHomOfDvd_root _ _ _

@[simp, grind =]
theorem truncMap_mk {m n : ℕ} (h : m ≤ n) (p : R[X]) :
    truncMap h (AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1)) p) =
      AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (m + 1)) p := by
  have heq :
      (truncMap (R := R) h).toRingHom.comp (AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1))) =
        AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (m + 1)) := by
    apply Polynomial.ringHom_ext'
    · ext r
      simp [truncMap_def, AdjoinRoot.algHomOfDvd]
    · simp [truncMap_def]
  exact RingHom.congr_fun heq p

/-- Truncating from `n` to `n` is the identity algebra homomorphism. -/
theorem truncMap_refl (n : ℕ) :
    truncMap (R := R) (le_refl n) = AlgHom.id R (TruncatedPolynomial R n) :=
  AdjoinRoot.algHom_ext (R := R) (by simp [← eps_def])

/-- Composition of truncation homomorphisms is the truncation homomorphism for the composite
bound. -/
theorem truncMap_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (truncMap (R := R) hkm).comp (truncMap hmn) = truncMap (hkm.trans hmn) :=
  AdjoinRoot.algHom_ext (R := R) (by simp [← eps_def])

/-- Every truncation homomorphism `truncMap h` is surjective. -/
theorem truncMap_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (truncMap (R := R) h) := fun y ↦ by
  induction y using AdjoinRoot.induction_on with | ih p =>
  exact ⟨AdjoinRoot.mk _ p, truncMap_mk h p⟩

/-- Extracting coefficients after `truncMap h` preserves all degrees `≤ m` and zeroes degrees
above `m`. -/
@[simp, grind =]
theorem coeff_truncMap {m n : ℕ} (h : m ≤ n) (k : ℕ) (x : TruncatedPolynomial R n) :
    coeff k (truncMap h x) = if k ≤ m then coeff k x else 0 := by
  induction x using AdjoinRoot.induction_on with | ih p =>
  rw [truncMap_mk, coeff_mk, coeff_mk]
  split_ifs with hk1 hk2 <;> first | rfl | omega

/-- For `k ≤ m ≤ n`, `truncMap h` preserves the `k`-th coefficient. -/
theorem coeff_truncMap_of_le {m n k : ℕ} (h : m ≤ n) (hk : k ≤ m)
    (x : TruncatedPolynomial R n) : coeff k (truncMap h x) = coeff k x := by
  rw [coeff_truncMap, ite_eq_left hk]

end Truncation

section Shifts

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Right shift operator on `TruncatedPolynomial R n` given by multiplication by $\varepsilon^k$. -/
@[expose]
noncomputable def rightShift (k : ℕ) (x : TruncatedPolynomial R n) : TruncatedPolynomial R n :=
  eps R n ^ k * x

/-- Definitional characterization of `TruncatedPolynomial.rightShift`. -/
theorem rightShift_def (k : ℕ) (x : TruncatedPolynomial R n) :
    rightShift k x = eps R n ^ k * x :=
  rfl

/-- Right shift moves the `j - k`-th coefficient up to degree `j` when `k ≤ j ≤ n`. -/
@[simp, grind =]
theorem coeff_rightShift (k j : ℕ) (x : TruncatedPolynomial R n) :
    coeff j (rightShift k x) = if k ≤ j ∧ j ≤ n then coeff (j - k) x else 0 := by
  induction x using AdjoinRoot.induction_on with | ih p =>
  rw [rightShift_def, ← mk_X_eq_eps, ← map_pow, ← map_mul, coeff_mk, Polynomial.coeff_X_pow_mul']
  by_cases hjn : j ≤ n <;> by_cases hkj : k ≤ j
  · rw [ite_eq_left hjn, ite_eq_left hkj, ite_eq_left ⟨hkj, hjn⟩, coeff_mk_of_le _ (by omega)]
  · rw [ite_eq_left hjn, ite_eq_right hkj, ite_eq_right (fun h ↦ hkj h.1)]
  · rw [ite_eq_right hjn, ite_eq_right (fun h ↦ hjn h.2)]
  · rw [ite_eq_right hjn, ite_eq_right (fun h ↦ hjn h.2)]

@[simp, grind =]
theorem rightShift_zero (x : TruncatedPolynomial R n) : rightShift 0 x = x := by
  rw [rightShift_def, pow_zero, one_mul]

@[simp, grind =]
theorem rightShift_add (k : ℕ) (x y : TruncatedPolynomial R n) :
    rightShift k (x + y) = rightShift k x + rightShift k y := by
  rw [rightShift_def, rightShift_def, rightShift_def, mul_add]

@[simp, grind =]
theorem rightShift_smul (k : ℕ) (r : R) (x : TruncatedPolynomial R n) :
    rightShift k (r • x) = r • rightShift k x := by
  rw [rightShift_def, rightShift_def, mul_smul_comm]

/-- Composing two right shifts adds their shift amounts. -/
theorem rightShift_rightShift (j k : ℕ) (x : TruncatedPolynomial R n) :
    rightShift j (rightShift k x) = rightShift (j + k) x := by
  rw [rightShift_def, rightShift_def, rightShift_def, ← mul_assoc, ← pow_add]

/-- Right shifting by strictly more than `n` annihilates every element of
`TruncatedPolynomial R n`. -/
theorem rightShift_eq_zero_of_lt {k : ℕ} (hk : n < k) (x : TruncatedPolynomial R n) :
    rightShift k x = 0 := by
  rw [rightShift_def, eps_pow_eq_zero_of_lt hk, zero_mul]

/-- Left shift operator on `TruncatedPolynomial R n` sending coefficient `i + k` (when `i + k ≤ n`)
to degree `i` and padding higher degrees with `0`. -/
@[expose]
noncomputable def leftShift (k : ℕ) (x : TruncatedPolynomial R n) : TruncatedPolynomial R n :=
  ofCoeff (fun i ↦ if (i : ℕ) + k ≤ n then coeff ((i : ℕ) + k) x else 0)

/-- Definitional characterization of `TruncatedPolynomial.leftShift` via `ofCoeff`. -/
theorem leftShift_def (k : ℕ) (x : TruncatedPolynomial R n) :
    leftShift k x = ofCoeff (fun i ↦ if (i : ℕ) + k ≤ n then coeff ((i : ℕ) + k) x else 0) :=
  rfl

/-- Left shift reads off coefficient `j + k` when `j + k ≤ n` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_leftShift (k j : ℕ) (x : TruncatedPolynomial R n) :
    coeff j (leftShift k x) = if j + k ≤ n then coeff (j + k) x else 0 := by
  rw [leftShift_def, coeff_ofCoeff]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exfalso; exact h1 (by omega)
  · rfl

@[simp, grind =]
theorem leftShift_zero (x : TruncatedPolynomial R n) : leftShift 0 x = x := by
  ext j hj
  rw [coeff_leftShift, add_zero, ite_eq_left hj]

@[simp, grind =]
theorem leftShift_add (k : ℕ) (x y : TruncatedPolynomial R n) :
    leftShift k (x + y) = leftShift k x + leftShift k y := by
  ext j hj
  simp only [coeff_add, coeff_leftShift]
  split_ifs <;> simp

@[simp, grind =]
theorem leftShift_smul (k : ℕ) (r : R) (x : TruncatedPolynomial R n) :
    leftShift k (r • x) = r • leftShift k x := by
  ext j hj
  simp only [coeff_smul, coeff_leftShift]
  split_ifs <;> simp

/-- Coefficient formula for `leftShift k (rightShift k x)`: coefficients with `j + k ≤ n` are
preserved and higher coefficients are truncated to `0`. -/
theorem coeff_leftShift_rightShift (k j : ℕ) (x : TruncatedPolynomial R n) :
    coeff j (leftShift k (rightShift k x)) = if j + k ≤ n then coeff j x else 0 := by
  rw [coeff_leftShift]
  split_ifs with hj
  · rw [coeff_rightShift, ite_eq_left ⟨Nat.le_add_left k j, hj⟩, Nat.add_sub_cancel]
  · rfl

/-- Shifting right by `k` and then left by `k` truncates `x` to degrees `i` with `i + k ≤ n`. -/
theorem leftShift_rightShift_eq (k : ℕ) (x : TruncatedPolynomial R n) :
    leftShift k (rightShift k x) =
      ofCoeff (fun i ↦ if (i : ℕ) + k ≤ n then coeff (i : ℕ) x else 0) := by
  ext j hj
  rw [coeff_leftShift_rightShift, coeff_ofCoeff, dite_eq_left hj]

/-- Right-then-left shift recovers `x` if and only if all coefficients above degree `n - k`
vanish. -/
theorem leftShift_rightShift_eq_self_iff (k : ℕ) (x : TruncatedPolynomial R n) :
    leftShift k (rightShift k x) = x ↔ ∀ j ≤ n, n < j + k → coeff j x = 0 := by
  rw [TruncatedPolynomial.ext_iff]
  refine ⟨fun h j hj hjk ↦ ?_, fun h j hj ↦ ?_⟩
  · have h' := h j hj
    rw [coeff_leftShift_rightShift, ite_eq_right (by omega)] at h'
    exact h'.symm
  · rw [coeff_leftShift_rightShift]
    split_ifs with hjk
    · rfl
    · exact (h j hj (by omega)).symm

/-- `leftShift k` is a generalized inverse to `rightShift k`:
`leftShift k (rightShift k (leftShift k x)) = leftShift k x`. -/
theorem leftShift_rightShift_leftShift (k : ℕ) (x : TruncatedPolynomial R n) :
    leftShift k (rightShift k (leftShift k x)) = leftShift k x := by
  rw [leftShift_rightShift_eq_self_iff]
  intro j _ hjk
  rw [coeff_leftShift, ite_eq_right (by omega)]

/-- Left-then-right shift recovers `x` if and only if all coefficients of degree strictly less
than `k` vanish. -/
theorem rightShift_leftShift_eq_iff (k : ℕ) (x : TruncatedPolynomial R n) :
    rightShift k (leftShift k x) = x ↔ ∀ j < k, coeff j x = 0 := by
  rw [TruncatedPolynomial.ext_iff]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · by_cases hjn : j ≤ n
    · have h' := h j hjn
      rw [coeff_rightShift, ite_eq_right (fun ⟨hkj, _⟩ ↦ by omega)] at h'
      exact h'.symm
    · exact coeff_of_lt (by omega) x
  · rw [coeff_rightShift]
    split_ifs with hkj
    · rw [coeff_leftShift, ite_eq_left (by rw [Nat.sub_add_cancel hkj.1]; exact hkj.2),
        Nat.sub_add_cancel hkj.1]
    · have hjk : j < k := by omega
      exact (h j hjk).symm

end Shifts

section Units

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Recursive coefficient sequence for the inverse of an element `x : TruncatedPolynomial R n`
whose constant coefficient has inverse `a : R`. -/
@[expose]
noncomputable def invCoeffAux (a : R) (x : TruncatedPolynomial R n) : ℕ → R
  | 0 => a
  | k + 1 => -a * ∑ j : Fin (k + 1), coeff (k + 1 - (j : ℕ)) x * invCoeffAux a x j
decreasing_by exact j.isLt

@[simp, grind =]
theorem invCoeffAux_zero (a : R) (x : TruncatedPolynomial R n) : invCoeffAux a x 0 = a := by
  rw [invCoeffAux]

theorem invCoeffAux_succ (a : R) (x : TruncatedPolynomial R n) (k : ℕ) :
    invCoeffAux a x (k + 1) =
      -a * ∑ j ∈ Finset.range (k + 1), coeff (k + 1 - j) x * invCoeffAux a x j := by
  rw [invCoeffAux]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j ↦ coeff (k + 1 - j) x * invCoeffAux a x j) (k + 1)

/-- Explicit multiplicative inverse of `x : TruncatedPolynomial R n` given `IsUnit (coeff 0 x)`. -/
@[expose]
noncomputable def invOfUnit (x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    TruncatedPolynomial R n :=
  ofCoeff (fun i ↦ invCoeffAux (↑hx.unit⁻¹ : R) x (i : ℕ))

/-- Definitional characterization of `TruncatedPolynomial.invOfUnit`. -/
theorem invOfUnit_def (x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    invOfUnit x hx = ofCoeff (fun i ↦ invCoeffAux (↑hx.unit⁻¹ : R) x (i : ℕ)) :=
  rfl

/-- The constant coefficient of `invOfUnit x hx` equals the inverse of `coeff 0 x` in `R`. -/
@[simp, grind =]
theorem coeff_invOfUnit_zero (x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    coeff 0 (invOfUnit x hx) = (↑hx.unit⁻¹ : R) := by
  rw [invOfUnit_def, coeff_ofCoeff, dite_eq_left (Nat.zero_le n)]
  exact invCoeffAux_zero _ _

/-- Recurrence for the `(k + 1)`-th coefficient of `invOfUnit x hx` when `k + 1 ≤ n`. -/
theorem coeff_invOfUnit_succ {k : ℕ} (hk : k + 1 ≤ n) (x : TruncatedPolynomial R n)
    (hx : IsUnit (coeff 0 x)) :
    coeff (k + 1) (invOfUnit x hx) =
      -(↑hx.unit⁻¹ : R) *
        ∑ j ∈ Finset.range (k + 1), coeff (k + 1 - j) x * coeff j (invOfUnit x hx) := by
  rw [invOfUnit_def, coeff_ofCoeff, dite_eq_left hk, invCoeffAux_succ]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := (Finset.mem_range.mp hj).le.trans hk
  rw [coeff_ofCoeff, dite_eq_left hj_le]

/-- `invOfUnit x hx` is a right inverse to `x` in `TruncatedPolynomial R n`. -/
@[simp]
theorem mul_invOfUnit_eq_one (x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    x * invOfUnit x hx = 1 := by
  ext k hk
  cases k with
  | zero =>
    rw [coeff_mul_of_le hk, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_invOfUnit_zero, coeff_one, ite_eq_left rfl]
    change (hx.unit : R) * (↑hx.unit⁻¹ : R) = 1
    exact Units.mul_inv hx.unit
  | succ m =>
    rw [coeff_mul_of_le hk]
    have hswap :
        ∑ p ∈ Finset.antidiagonal (m + 1), coeff p.1 x * coeff p.2 (invOfUnit x hx) =
          ∑ p ∈ Finset.antidiagonal (m + 1), coeff p.2 x * coeff p.1 (invOfUnit x hx) :=
      (Finset.Nat.sum_antidiagonal_swap
        (f := fun p ↦ coeff p.1 x * coeff p.2 (invOfUnit x hx))).symm
    rw [hswap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (M := R)
        (fun j i ↦ coeff i x * coeff j (invOfUnit x hx)),
      Finset.sum_range_succ, Nat.sub_self, coeff_invOfUnit_succ hk, coeff_one,
      ite_eq_right (Nat.succ_ne_zero m)]
    have hunit : coeff 0 x * (↑hx.unit⁻¹ : R) = 1 := hx.unit.mul_inv
    set S := ∑ j ∈ Finset.range (m + 1), coeff (m + 1 - j) x * coeff j (invOfUnit x hx)
    calc
      S + coeff 0 x * (-(↑hx.unit⁻¹ : R) * S)
          = S - (coeff 0 x * (↑hx.unit⁻¹ : R)) * S := by ring
      _ = S - 1 * S := by rw [hunit]
      _ = 0 := by ring

/-- `invOfUnit x hx` is a left inverse to `x` in `TruncatedPolynomial R n`. -/
@[simp]
theorem invOfUnit_mul_eq_one (x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    invOfUnit x hx * x = 1 := by
  rw [mul_comm, mul_invOfUnit_eq_one]

/-- An element of `TruncatedPolynomial R n` is a unit if and only if its constant coefficient is
a unit in `R`. -/
theorem isUnit_iff_isUnit_coeff_zero (x : TruncatedPolynomial R n) :
    IsUnit x ↔ IsUnit (coeff 0 x) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ ⟨⟨x, invOfUnit x hx, mul_invOfUnit_eq_one x hx,
    invOfUnit_mul_eq_one x hx⟩, rfl⟩⟩
  refine IsUnit.of_mul_eq_one (coeff 0 (↑u⁻¹ : TruncatedPolynomial R n)) ?_
  have h1 : coeff 0 (1 : TruncatedPolynomial R n) = 1 := by simp [coeff_one]
  rw [← h1, ← u.mul_inv, hu, coeff_mul_of_le (Nat.zero_le n), Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

/-- Uniqueness of the inverse of a unit in `TruncatedPolynomial R n`: any `z` satisfying
`x * z = 1` equals `invOfUnit x hx`. -/
theorem invOfUnit_unique {x z : TruncatedPolynomial R n} (hx : IsUnit (coeff 0 x))
    (hz : x * z = 1) : z = invOfUnit x hx := by
  calc
    z = (invOfUnit x hx * x) * z := by rw [invOfUnit_mul_eq_one, one_mul]
    _ = invOfUnit x hx * (x * z) := mul_assoc _ _ _
    _ = invOfUnit x hx := by rw [hz, mul_one]

/-- The inverse of `1 : TruncatedPolynomial R n` via `invOfUnit` is `1`. -/
@[simp]
theorem invOfUnit_one (h1 : IsUnit (coeff 0 (1 : TruncatedPolynomial R n))) :
    invOfUnit (1 : TruncatedPolynomial R n) h1 = 1 :=
  (invOfUnit_unique h1 (one_mul 1)).symm

/-- Division by a unit `x` in `TruncatedPolynomial R n`: `y * invOfUnit x hx`. -/
@[expose]
noncomputable def divOfUnit (y x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    TruncatedPolynomial R n :=
  y * invOfUnit x hx

/-- Definitional characterization of `TruncatedPolynomial.divOfUnit`. -/
theorem divOfUnit_def (y x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    divOfUnit y x hx = y * invOfUnit x hx :=
  rfl

/-- Multiplying `divOfUnit y x hx` on the right by `x` recovers `y`. -/
@[simp]
theorem divOfUnit_mul_eq (y x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    divOfUnit y x hx * x = y := by
  rw [divOfUnit_def, mul_assoc, invOfUnit_mul_eq_one, mul_one]

/-- Multiplying `divOfUnit y x hx` on the left by `x` recovers `y`. -/
@[simp]
theorem mul_divOfUnit_eq (y x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    x * divOfUnit y x hx = y := by
  rw [mul_comm, divOfUnit_mul_eq]

/-- The constant coefficient of `divOfUnit y x hx` is `coeff 0 y * ↑hx.unit⁻¹`. -/
@[simp, grind =]
theorem coeff_divOfUnit_zero (y x : TruncatedPolynomial R n) (hx : IsUnit (coeff 0 x)) :
    coeff 0 (divOfUnit y x hx) = coeff 0 y * (↑hx.unit⁻¹ : R) := by
  rw [divOfUnit_def, coeff_mul_of_le (Nat.zero_le n), Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, coeff_invOfUnit_zero]

end Units

section PiAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Canonical `R`-algebra equivalence between `ι → TruncatedPolynomial R n` and
`TruncatedPolynomial (ι → R) n`, exchanging coordinate evaluation and truncation order. -/
@[expose]
noncomputable def piAlgEquiv (ι : Type*) :
    (ι → TruncatedPolynomial R n) ≃ₐ[R] TruncatedPolynomial (ι → R) n where
  toFun f := ofCoeff (fun k i ↦ coeff (k : ℕ) (f i))
  invFun x i := ofCoeff (fun k ↦ coeff (k : ℕ) x i)
  left_inv f := funext fun i ↦ by
    apply TruncatedPolynomial.ext
    intro k hk
    rw [coeff_ofCoeff, dite_eq_left hk, coeff_ofCoeff, dite_eq_left hk]
  right_inv x := by
    apply TruncatedPolynomial.ext
    intro k hk
    funext i
    rw [coeff_ofCoeff, dite_eq_left hk, coeff_ofCoeff, dite_eq_left hk]
  map_mul' f g := by
    apply TruncatedPolynomial.ext
    intro k hk
    funext i
    rw [coeff_ofCoeff, dite_eq_left hk, coeff_mul_of_le hk, Pi.mul_apply, coeff_mul_of_le hk]
    simp only [Finset.sum_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hsum : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
    rw [coeff_ofCoeff, dite_eq_left (by omega), coeff_ofCoeff, dite_eq_left (by omega)]
  map_add' f g := by
    apply TruncatedPolynomial.ext
    intro k hk
    funext i
    simp [coeff_ofCoeff, dite_eq_left hk]
  map_smul' r f := by
    apply TruncatedPolynomial.ext
    intro k hk
    funext i
    rw [coeff_ofCoeff, dite_eq_left hk, Pi.smul_apply, coeff_smul, ← algebraMap_smul (ι → R),
      coeff_smul, coeff_ofCoeff, dite_eq_left hk, Pi.mul_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]

/-- Definitional characterization of `TruncatedPolynomial.piAlgEquiv`. -/
theorem piAlgEquiv_def (ι : Type*) (f : ι → TruncatedPolynomial R n) :
    piAlgEquiv ι f = ofCoeff (fun k i ↦ coeff (k : ℕ) (f i)) :=
  rfl

/-- Applying `piAlgEquiv` commutes with coefficient extraction at every index `i : ι`. -/
@[simp, grind =]
theorem coeff_piAlgEquiv {ι : Type*} (f : ι → TruncatedPolynomial R n) (k : ℕ) (i : ι) :
    coeff k (piAlgEquiv ι f) i = coeff k (f i) := by
  by_cases hk : k ≤ n
  · rw [piAlgEquiv_def, coeff_ofCoeff, dite_eq_left hk]
  · rw [coeff_of_lt (by omega), coeff_of_lt (by omega), Pi.zero_apply]

/-- Applying `(piAlgEquiv ι).symm` commutes with coefficient extraction at every index `i : ι`. -/
@[simp, grind =]
theorem coeff_piAlgEquiv_symm {ι : Type*} (x : TruncatedPolynomial (ι → R) n) (i : ι) (k : ℕ) :
    coeff k ((piAlgEquiv ι).symm x i) = coeff k x i := by
  by_cases hk : k ≤ n
  · change coeff k (ofCoeff (fun j ↦ coeff (j : ℕ) x i)) = coeff k x i
    rw [coeff_ofCoeff, dite_eq_left hk]
  · rw [coeff_of_lt (by omega), coeff_of_lt (by omega), Pi.zero_apply]

/-- `piAlgEquiv` maps the constant family `fun _ ↦ eps R n` to `eps (ι → R) n`. -/
@[simp]
theorem piAlgEquiv_eps_const (ι : Type*) :
    piAlgEquiv ι (fun _ ↦ eps R n) = eps (ι → R) n := by
  apply TruncatedPolynomial.ext
  intro k hk
  funext i
  rw [coeff_piAlgEquiv, coeff_eps, coeff_eps]
  split_ifs <;> rfl

/-- `(piAlgEquiv ι).symm` maps `eps (ι → R) n` to the constant family `fun _ ↦ eps R n`. -/
@[simp]
theorem piAlgEquiv_symm_eps (ι : Type*) :
    (piAlgEquiv ι).symm (eps (ι → R) n) = fun _ ↦ eps R n := by
  rw [AlgEquiv.symm_apply_eq, piAlgEquiv_eps_const]

end PiAlgebra

section Eval

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Finite polynomial evaluation of `x : TruncatedPolynomial R n` at `t : R`:
$\sum_{i=0}^n \mathrm{coeff}_i(x) t^i$. -/
@[expose]
noncomputable def eval (x : TruncatedPolynomial R n) (t : R) : R :=
  ∑ i : Fin (n + 1), coeff (i : ℕ) x * t ^ (i : ℕ)

/-- Definitional characterization of `TruncatedPolynomial.eval`. -/
theorem eval_def (x : TruncatedPolynomial R n) (t : R) :
    eval x t = ∑ i : Fin (n + 1), coeff (i : ℕ) x * t ^ (i : ℕ) :=
  rfl

@[simp, grind =]
theorem eval_zero (t : R) : eval (0 : TruncatedPolynomial R n) t = 0 := by
  simp [eval_def]

@[grind =]
theorem eval_algebraMap (r t : R) :
    eval (algebraMap R (TruncatedPolynomial R n) r) t = r := by
  rw [eval_def, Finset.sum_eq_single 0]
  · rw [coeff_algebraMap, Fin.val_zero, ite_eq_left rfl, pow_zero, mul_one]
  · intro i _ hi
    rw [coeff_algebraMap, ite_eq_right (Fin.val_eq_zero_iff.not.mpr hi), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

@[simp, grind =]
theorem eval_of (r t : R) :
    eval (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (n + 1)) r) t = r := by
  rw [← AdjoinRoot.algebraMap_eq, eval_algebraMap]

@[simp, grind =]
theorem eval_one (t : R) : eval (1 : TruncatedPolynomial R n) t = 1 := by
  rw [← map_one (algebraMap R (TruncatedPolynomial R n)), eval_algebraMap]

@[simp, grind =]
theorem eval_eps (t : R) : eval (eps R n) t = if 0 < n then t else 0 := by
  rw [eval_def]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨1, Nat.succ_lt_succ hn⟩]
    · rw [coeff_eps_of_pos hn, one_mul, pow_one]
    · intro i _ hi
      have hne : (i : ℕ) ≠ 1 := fun heq ↦ hi (Fin.ext heq)
      rw [coeff_eps, ite_eq_right (fun h ↦ hne h.1), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (i : ℕ) = 0 := by omega
    rw [coeff_eps, ite_eq_right (fun h ↦ by omega), zero_mul]

/-- When `0 < n`, evaluating `eps R n` at `t` gives `t`. -/
theorem eval_eps_of_pos {n : ℕ} (hn : 0 < n) (t : R) : eval (eps R n) t = t := by
  rw [eval_eps, ite_eq_left hn]

@[simp, grind =]
theorem eval_add (x y : TruncatedPolynomial R n) (t : R) :
    eval (x + y) t = eval x t + eval y t := by
  simp [eval_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem eval_sub (x y : TruncatedPolynomial R n) (t : R) :
    eval (x - y) t = eval x t - eval y t := by
  simp [eval_def, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem eval_neg (x : TruncatedPolynomial R n) (t : R) : eval (-x) t = -eval x t := by
  simp [eval_def]

@[simp, grind =]
theorem eval_smul (r : R) (x : TruncatedPolynomial R n) (t : R) :
    eval (r • x) t = r * eval x t := by
  simp [eval_def, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem eval_at_zero (x : TruncatedPolynomial R n) : eval x 0 = coeff 0 x := by
  rw [eval_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow (Fin.val_ne_of_ne hi), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `eval x t` agrees with evaluating the canonical remainder representative
`AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) x` at `t`. -/
theorem eval_eq_eval_modByMonicHom (x : TruncatedPolynomial R n) (t : R) :
    eval x t = (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) x).eval t := by
  nontriviality R
  have hdeg :
      (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) x).natDegree < n + 1 := by
    by_cases h0 : AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) x = 0
    · simp [h0]
    · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
      refine AdjoinRoot.induction_on _ x fun p ↦ ?_
      rw [AdjoinRoot.modByMonicHom_mk]
      refine (Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow (n + 1))).trans_le ?_
      rw [Polynomial.degree_X_pow]
  rw [eval_def, Polynomial.eval_eq_sum_range' hdeg t,
    Fin.sum_univ_eq_sum_range (fun i ↦ coeff i x * t ^ i)]
  rfl

/-- Evaluation is multiplicative modulo `t ^ (n + 1)`:
`t ^ (n + 1) ∣ eval (x * y) t - eval x t * eval y t`. -/
theorem eval_mul_mod (x y : TruncatedPolynomial R n) (t : R) :
    t ^ (n + 1) ∣ eval (x * y) t - eval x t * eval y t := by
  set mx := AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) x
  set my := AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) y
  set mxy := AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) (x * y)
  have hmk : mxy = (mx * my) %ₘ ((Polynomial.X : R[X]) ^ (n + 1)) := by
    have h1 : AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1)) mx = x :=
      AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow (n + 1)) x
    have h2 : AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1)) my = y :=
      AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow (n + 1)) y
    have hxy : x * y = AdjoinRoot.mk ((Polynomial.X : R[X]) ^ (n + 1)) (mx * my) := by
      rw [map_mul, h1, h2]
    rw [show mxy = AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (n + 1)) (x * y) from rfl,
      hxy, AdjoinRoot.modByMonicHom_mk]
  have hdiv := Polynomial.modByMonic_eq_sub_mul_div (mx * my) ((Polynomial.X : R[X]) ^ (n + 1))
  rw [← hmk] at hdiv
  have hev := congrArg (fun p : R[X] ↦ p.eval t) hdiv
  dsimp only [mx, my, mxy] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    ← eval_eq_eval_modByMonicHom] at hev
  exact ⟨-((mx * my /ₘ (Polynomial.X : R[X]) ^ (n + 1)).eval t),
    by rw [hev]; ring⟩

/-- Whenever `t ^ (n + 1) = 0`, `eval · t` is multiplicative:
`eval (x * y) t = eval x t * eval y t`. -/
theorem eval_mul_of_pow_succ_eq_zero {x y : TruncatedPolynomial R n} {t : R}
    (ht : t ^ (n + 1) = 0) : eval (x * y) t = eval x t * eval y t := by
  obtain ⟨q, hq⟩ := eval_mul_mod x y t
  rw [ht, zero_mul, sub_eq_zero] at hq
  exact hq

end Eval

end TruncatedPolynomial

end PaperLib
