module

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Data.ZMod.Basic

import PaperLib.RingTheory.PowerSeries.FrobeniusVerschiebung
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic

/-!
# General Ramanujan Theta Series, Prime-Power Euler Congruences, and Theta Dissections

1. **Formal Ramanujan general theta series `PowerSeries.ramanujanTheta`**:
   Topology-free definition over `CommSemiring R`, `HasSum`/`tsum` convergence, Jacobi triple
   product `PowerSeries.jacobi_triple_product_ramanujanTheta`, symmetry, functoriality,
   specializations (`ramanujanPhi`, `ramanujanPsi`, `pentagonalSeries`, `signedTriangularSeries`),
   and `PowerSeries.ramanujanTheta_neg_expand`.
2. **Prime-power Euler congruences (Nayaka--Naika)**:
   `PowerSeries.pow_prime_modEq_of_modEq`,
   `PowerSeries.pentagonalSeries_expand_pow_prime_pow_modEq`,
   `PowerSeries.map_zmod_pentagonalSeries_expand_pow_prime_pow`, and `ZMod (p ^ l)` forms.
3. **$2$- and $3$-dissections of Euler products (Baruah--Das)**:
   Characteristic-free identities over `CommRing R` for $f_1^{\pm 2}$, $f_1^{\pm 4}$, $f_1 f_2$,
   and $f_1^3$, together with explicit `PowerSeries.dissect` extractions.
4. **Cui--Gu $p$-dissection of the Euler pentagonal series**:
   Parameters `PowerSeries.cuiGuParamA` and `PowerSeries.cuiGuParamB`, the odd-$p$ dissection
   `PowerSeries.pentagonalSeries_dissect_odd` (`p ≥ 5`), and the exceptional-slice identities
   `PowerSeries.pentagonal_neg_exceptional` and `PowerSeries.cuiGu_ramanujanTheta_exceptional`.

## References

* Manjil P. Saikia, Abhishek Sarma, James A. Sellers, *Arithmetic properties modulo powers of
  $2$ for overpartition $k$-tuples with odd parts*, arXiv:2312.12011 (2023) (source licensed
  under CC0 1.0).
-/

@[expose] public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri_nat m

private lemma tri_add_tri_pred (n : ℕ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
  have h1 := two_mul_tri_nat n; have h2 := two_mul_tri_pred_nat n
  rcases n with _ | m <;> [rfl; (rw [Nat.add_sub_cancel] at h2 ⊢; linarith)]

private lemma negSucc_tri_add (n : ℕ) :
    n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) * (n + 1) := by
  have h := tri_add_tri_pred (n + 1)
  rw [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n] at h; exact (add_comm _ _).trans h

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-! ### 1. Formal Ramanujan General Theta Series -/

section RamanujanThetaCommSemiring
variable {R : Type*} [CommSemiring R]

/-- Ramanujan's general bilateral theta series
$f(a, b) = \sum_{k \in \mathbb{Z}} a^{k(k+1)/2} b^{k(k-1)/2}$ in `R⟦X⟧`, defined via finite
cutoff truncation `k ∈ Finset.Icc (-(n : ℤ)) n` at degree `n`. -/
noncomputable def ramanujanTheta (a b : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k)

/-- Definitional coefficient formula for `PowerSeries.ramanujanTheta`. -/
lemma ramanujanTheta_def (a b : R⟦X⟧) :
    ramanujanTheta a b =
      mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k) := rfl

/-- Coefficient extraction for `PowerSeries.ramanujanTheta`. -/
lemma coeff_ramanujanTheta (a b : R⟦X⟧) (n : ℕ) :
    coeff n (ramanujanTheta a b) =
      coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k) := coeff_mk n _

@[simp, grind =]
lemma constantCoeff_ramanujanTheta (a b : R⟦X⟧) :
    constantCoeff (ramanujanTheta a b) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ramanujanTheta]; simp

private lemma X_pow_dvd_jacobiTerm_semiring {a b : R⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (k : ℤ) :
    (X : R⟦X⟧) ^ (k.natAbs * k.natAbs) ∣ jacobiTerm a b k := by
  have hXa := X_dvd_iff.mpr ha; have hXb := X_dvd_iff.mpr hb
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, jacobiTerm_natCast, ← tri_add_tri_pred n, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hXa _) (pow_dvd_pow_of_dvd hXb _)
  | negSucc n =>
    rw [Int.natAbs_negSucc, Nat.succ_eq_add_one, jacobiTerm_negSucc, ← negSucc_tri_add n, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hXa _) (pow_dvd_pow_of_dvd hXb _)

private lemma coeff_jacobiTerm_eq_zero_of_notMem {a b : R⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {n : ℕ} {k : ℤ} (hk : k ∉ Finset.Icc (-(n : ℤ)) n) :
    coeff n (jacobiTerm a b k) = 0 := by
  have hgt : n < k.natAbs := by rw [Finset.mem_Icc] at hk; omega
  exact X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) (by nlinarith)).trans
    (X_pow_dvd_jacobiTerm_semiring ha hb k)) n (Nat.lt_succ_self n)

/-- For `n ≤ N`, when `constantCoeff a = 0` and `constantCoeff b = 0`, `coeff n (ramanujanTheta
a b)` matches the cutoff sum over `Finset.Icc (-(N : ℤ)) N`. -/
theorem coeff_ramanujanTheta_eq_sum_Icc {a b : R⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {n N : ℕ} (hn : n ≤ N) :
    coeff n (ramanujanTheta a b) =
      coeff n (∑ k ∈ Finset.Icc (-(N : ℤ)) N, jacobiTerm a b k) := by
  rw [coeff_ramanujanTheta, map_sum, map_sum]
  exact Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦
    coeff_jacobiTerm_eq_zero_of_notMem ha hb hk

/-- Bilateral series convergence `HasSum (jacobiTerm a b) (ramanujanTheta a b)` in
`PowerSeries.WithPiTopology` when `constantCoeff a = 0` and `constantCoeff b = 0`. -/
theorem hasSum_ramanujanTheta [TopologicalSpace R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    HasSum (jacobiTerm a b) (ramanujanTheta a b) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_ramanujanTheta, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ coeff_jacobiTerm_eq_zero_of_notMem ha hb hk

/-- Bilateral `tsum` expansion `ramanujanTheta a b = ∑' k : ℤ, jacobiTerm a b k` when
`constantCoeff a = 0` and `constantCoeff b = 0`. -/
theorem ramanujanTheta_eq_tsum [TopologicalSpace R] [T2Space R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    ramanujanTheta a b = ∑' k : ℤ, jacobiTerm a b k :=
  (hasSum_ramanujanTheta ha hb).tsum_eq.symm

/-- Symmetry of Ramanujan's general theta series: `ramanujanTheta a b = ramanujanTheta b a`. -/
theorem ramanujanTheta_comm (a b : R⟦X⟧) : ramanujanTheta a b = ramanujanTheta b a := by
  ext n; rw [coeff_ramanujanTheta, coeff_ramanujanTheta, map_sum, map_sum]
  exact Finset.sum_nbij' Neg.neg Neg.neg (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun _ _ ↦ by rw [jacobiTerm_neg]

/-- Compatibility of `PowerSeries.ramanujanTheta` with coefficient ring homomorphisms
`PowerSeries.map φ`. -/
theorem ramanujanTheta_map {S : Type*} [CommSemiring S] (φ : R →+* S) (a b : R⟦X⟧) :
    map φ (ramanujanTheta a b) = ramanujanTheta (map φ a) (map φ b) := by
  ext n; rw [coeff_map, coeff_ramanujanTheta, coeff_ramanujanTheta, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← coeff_map, map_jacobiTerm]

private lemma jacobiTerm_X_X_semiring (k : ℤ) :
    jacobiTerm (X : R⟦X⟧) X k = (X : R⟦X⟧) ^ k.natAbs ^ 2 := by
  cases k with
  | ofNat n => simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, Int.natAbs_natCast, ← pow_add]
               rw [tri_add_tri_pred n, sq]
  | negSucc n => simp only [jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one,
      ← pow_add]; rw [negSucc_tri_add n, sq]

private def intToTriIndexTheta : ℤ → ℕ
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

private def intEquivNatTriTheta : ℤ ≃ ℕ where
  toFun := intToTriIndexTheta
  invFun n := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
  left_inv k := by
    cases k with
    | ofNat n => simp [intToTriIndexTheta]
    | negSucc n => simp [intToTriIndexTheta, show (2 * n + 1) % 2 = 1 by omega,
        show (2 * n + 1) / 2 = n by omega]
  right_inv n := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [intToTriIndexTheta]
    · simp [intToTriIndexTheta, show (2 * m + 1) % 2 = 1 by omega,
        show (2 * m + 1) / 2 = m by omega]

private lemma jacobiTerm_X_cube_X_semiring (k : ℤ) :
    jacobiTerm ((X : R⟦X⟧) ^ 3) X k =
      (X : R⟦X⟧) ^ (intToTriIndexTheta k * (intToTriIndexTheta k + 1) / 2) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, intToTriIndexTheta, ← pow_mul, ← pow_add]
    congr 1; have h1 := two_mul_tri_nat n; have h2 := two_mul_tri_pred_nat n
    have h3 := two_mul_tri_nat (2 * n)
    rcases n with _ | m <;> [rfl; (rw [Nat.add_sub_cancel] at h2 ⊢; linarith)]
  | negSucc n =>
    simp only [jacobiTerm_negSucc, intToTriIndexTheta, ← pow_mul, ← pow_add]; congr 1
    have h1 := two_mul_tri_nat n; have h2 := two_mul_tri_nat (n + 1)
    have h3 := two_mul_tri_nat (2 * n + 1)
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_; rw [Nat.mul_add, mul_left_comm 2 3, h1, h2, h3]
    ring

/-- Specialization `ramanujanTheta X X = ramanujanPhi R`. -/
theorem ramanujanTheta_X_X : ramanujanTheta (X : R⟦X⟧) X = ramanujanPhi R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  exact (hasSum_ramanujanTheta (constantCoeff_X (R := R)) (constantCoeff_X (R := R))).unique
    ((hasSum_ramanujanPhi (R := R)).congr_fun fun k ↦ jacobiTerm_X_X_semiring k)

/-- Specialization `ramanujanTheta (X ^ 3) X = ramanujanPsi R`. -/
theorem ramanujanTheta_X_pow_three_X :
    ramanujanTheta ((X : R⟦X⟧) ^ 3) X = ramanujanPsi R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  exact (hasSum_ramanujanTheta (by rw [map_pow, constantCoeff_X]; simp)
    (constantCoeff_X (R := R))).unique
    ((intEquivNatTriTheta.hasSum_iff.mpr (hasSum_ramanujanPsi (R := R))).congr_fun
      fun k ↦ jacobiTerm_X_cube_X_semiring k)

/-- Specialization `ramanujanTheta X (X ^ 3) = ramanujanPsi R`. -/
theorem ramanujanTheta_X_X_pow_three :
    ramanujanTheta (X : R⟦X⟧) ((X : R⟦X⟧) ^ 3) = ramanujanPsi R := by
  rw [ramanujanTheta_comm, ramanujanTheta_X_pow_three_X]

end RamanujanThetaCommSemiring

section RamanujanThetaCommRing
variable {R : Type*} [CommRing R]

/-- `PowerSeries.ramanujanTheta a b` is a unit in `R⟦X⟧` over any commutative ring `R`. -/
theorem isUnit_ramanujanTheta (a b : R⟦X⟧) : IsUnit (ramanujanTheta a b) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_ramanujanTheta]; exact isUnit_one

/-- **Jacobi's Triple Product Identity** expressed in terms of `PowerSeries.ramanujanTheta`. -/
theorem jacobi_triple_product_ramanujanTheta [TopologicalSpace R] [T2Space R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) *
        (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) =
      ramanujanTheta a b := by
  rw [jacobi_triple_product ha hb, ramanujanTheta_eq_tsum ha hb]

/-- Specialization `ramanujanTheta (-X) (-X ^ 2) = pentagonalSeries R`. -/
theorem ramanujanTheta_neg_X_neg_X_sq :
    ramanujanTheta (-X : R⟦X⟧) (-X ^ 2) = pentagonalSeries R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have h := jacobi_triple_product_ramanujanTheta (a := (-X : R⟦X⟧)) (b := -X ^ 2)
    (by simp) (by simp [map_pow])
  rw [show (-X : R⟦X⟧) * (-X ^ 2) = X ^ 3 by ring,
    show (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 3) ^ (n + 1))) = expand 3 (NeZero.ne 3)
      (pentagonalSeries R) by
        rw [expand_pentagonalSeries_eq_tprod]; exact tprod_congr fun n ↦ by rw [← pow_mul],
    show (∏' n : ℕ, (1 + (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ n)) = ∏' n : ℕ, (1 - X ^ (3 * n + 1))
      from tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg],
    show (∏' n : ℕ, (1 + (-X ^ 2 : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ n)) =
      ∏' n : ℕ, (1 - X ^ (3 * n + 2)) from
        tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_add, add_comm 2, ← sub_eq_add_neg]]
    at h
  rw [← h, mul_comm (expand 3 _ _), mul_assoc, mul_comm (expand 3 _ _), ← mul_assoc,
    tprod_one_sub_mod_three_mul_expand_three]

/-- Specialization `ramanujanTheta (-X ^ 2) (-X) = pentagonalSeries R`. -/
theorem ramanujanTheta_neg_X_sq_neg_X :
    ramanujanTheta (-(X : R⟦X⟧) ^ 2) (-X) = pentagonalSeries R := by
  rw [ramanujanTheta_comm, ramanujanTheta_neg_X_neg_X_sq]

/-- Specialization `ramanujanTheta (-X) (-X) = rescale (-1) (ramanujanPhi R)`. -/
theorem ramanujanTheta_neg_X_neg_X :
    ramanujanTheta (-X : R⟦X⟧) (-X) = rescale (-1) (ramanujanPhi R) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have ha : constantCoeff (-X : R⟦X⟧) = 0 := by simp
  exact (hasSum_ramanujanTheta ha ha).unique
    ((hasSum_rescale_neg_one_ramanujanPhi (R := R)).congr_fun fun k ↦ by
      rw [jacobiTerm_neg_neg, jacobiTerm_X_X_semiring, Units.smul_def, zsmul_eq_mul,
        Int.coe_negOnePow])

/-- Specialization `ramanujanTheta (-X ^ 3) (-X) = signedTriangularSeries R`. -/
theorem ramanujanTheta_neg_X_pow_three_neg_X :
    ramanujanTheta (-(X : R⟦X⟧) ^ 3) (-X) = signedTriangularSeries R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have h := jacobi_triple_product_ramanujanTheta (a := -(X : R⟦X⟧) ^ 3) (b := -X)
    (by simp [map_pow]) (by simp)
  rw [neg_mul_neg, show (X : R⟦X⟧) ^ 3 * X = X ^ 4 by ring,
    show (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 4) ^ (n + 1))) = expand 4 (NeZero.ne 4)
      (pentagonalSeries R) by
        rw [expand_pentagonalSeries_eq_tprod]; exact tprod_congr fun n ↦ by rw [← pow_mul],
    show (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ 3) * ((X : R⟦X⟧) ^ 4) ^ n)) =
      ∏' n : ℕ, (1 - X ^ (4 * n + 3)) from
        tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_add, add_comm 3, ← sub_eq_add_neg],
    show (∏' n : ℕ, (1 + (-X : R⟦X⟧) * ((X : R⟦X⟧) ^ 4) ^ n)) = ∏' n : ℕ, (1 - X ^ (4 * n + 1))
      from tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]] at h
  rw [← h, signedTriangularSeries_eq_tprod]; ring

/-- Compatibility of `PowerSeries.ramanujanTheta` with `PowerSeries.expand` when both parameters
have constant coefficient `0`. -/
theorem expand_ramanujanTheta {p : ℕ} (hp : p ≠ 0) {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    expand p hp (ramanujanTheta a b) = ramanujanTheta (expand p hp a) (expand p hp b) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [ramanujanTheta_eq_tsum ha hb,
    ramanujanTheta_eq_tsum (by rw [constantCoeff_expand, ha]) (by rw [constantCoeff_expand, hb]),
    expand_tsum (summable_jacobiTerm ha hb) p hp]
  exact tsum_congr fun k ↦ map_jacobiTerm (expand p hp).toRingHom a b k

/-- Expansion compatibility for `PowerSeries.ramanujanTheta` at negated monomials `-X ^ (p * c₁)`
and `-X ^ (p * c₂)` when `p ≠ 0`, `c₁ ≠ 0`, and `c₂ ≠ 0`. -/
theorem ramanujanTheta_neg_expand {p c₁ c₂ : ℕ} (hp : p ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ramanujanTheta (-(X : R⟦X⟧) ^ (p * c₁)) (-(X : R⟦X⟧) ^ (p * c₂)) =
      expand p hp (ramanujanTheta (-(X : R⟦X⟧) ^ c₁) (-(X : R⟦X⟧) ^ c₂)) := by
  rw [expand_ramanujanTheta hp (by simp [hc₁] : constantCoeff (-(X : R⟦X⟧) ^ c₁) = 0)
    (by simp [hc₂] : constantCoeff (-(X : R⟦X⟧) ^ c₂) = 0)]
  simp only [map_neg, map_pow, expand_X, ← pow_mul]

end RamanujanThetaCommRing

/-! ### 2. Prime-Power Euler Congruences -/

section PrimePowerEulerCongruence

/-- If `p` is prime, `m ≥ 1`, and `f ≡ g [ZMOD p ^ m]` coefficientwise in `ℤ⟦X⟧`, then
`f ^ p ≡ g ^ p [ZMOD p ^ (m + 1)]` coefficientwise in `ℤ⟦X⟧`. -/
theorem pow_prime_modEq_of_modEq {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {f g : ℤ⟦X⟧}
    (hfg : ∀ n : ℕ, coeff n f ≡ coeff n g [ZMOD (p ^ m : ℤ)]) :
    ∀ n : ℕ, coeff n (f ^ p) ≡ coeff n (g ^ p) [ZMOD (p ^ (m + 1) : ℤ)] := by
  let h : ℤ⟦X⟧ := mk fun n ↦ (coeff n f - coeff n g) / ((p : ℤ) ^ m)
  have hfg_eq : f = g + C ((p : ℤ) ^ m) * h := by
    ext n; rw [map_add, coeff_C_mul, coeff_mk,
      Int.mul_ediv_cancel' (by simpa [Nat.cast_pow] using (hfg n).symm.dvd)]; ring
  have hdvd : C ((p : ℤ) ^ (m + 1)) ∣ f ^ p - g ^ p := by
    rw [hfg_eq, (Commute.all g (C ((p : ℤ) ^ m) * h)).add_pow p, Finset.sum_range_succ,
      Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    rw [mul_pow, ← map_pow, ← pow_mul, show (p.choose i : ℤ⟦X⟧) = C (p.choose i : ℤ) by simp]
    have hc : (p : ℤ) ^ (m + 1) ∣ (p : ℤ) ^ (m * (p - i)) * (p.choose i : ℤ) := by
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [Nat.sub_zero]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by nlinarith [hp.two_le])) _
      · simpa [pow_succ] using mul_dvd_mul (pow_dvd_pow (p : ℤ) (Nat.le_mul_of_pos_right m
          (by omega))) (by exact_mod_cast hp.dvd_choose_self hi0 hi : (p : ℤ) ∣ p.choose i)
    rcases hc with ⟨q, hq⟩
    exact ⟨g ^ i * h ^ (p - i) * C q, by
      rw [show g ^ i * (C ((p : ℤ) ^ (m * (p - i))) * h ^ (p - i)) * C (p.choose i : ℤ) =
        g ^ i * h ^ (p - i) * C ((p : ℤ) ^ (m * (p - i)) * p.choose i) by rw [map_mul]; ring,
        hq, map_mul]; ring⟩
  obtain ⟨q, hq⟩ := hdvd; intro n
  rw [Int.modEq_iff_dvd, ← map_sub, show g ^ p - f ^ p = -(f ^ p - g ^ p) by ring, hq,
    map_neg, coeff_C_mul]; simp

private lemma map_zmod_pentagonalSeries_expand_pow_prime {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    map (Int.castRingHom (ZMod p)) (expand k hk (pentagonalSeries ℤ) ^ p) =
      map (Int.castRingHom (ZMod p))
        (expand (p * k) (mul_ne_zero hp.ne_zero hk) (pentagonalSeries ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [map_pow, map_expand, ← frobeniusHom_eq_pow (k := ZMod p) (p := p), frobeniusHom_def,
    ZMod.frobenius_zmod, map_id, id_eq, ← expand_mul, map_expand]

/-- **Prime-power Euler congruence** in `ℤ⟦X⟧` (Nayaka--Naika): for every prime `p`,
`k ≠ 0`, `l ≥ 1`, and `n : ℕ`, `f_k ^ (p ^ l) ≡ f_{p k} ^ (p ^ (l - 1)) [ZMOD p ^ l]` at `[X^n]`.
-/
theorem pentagonalSeries_expand_pow_prime_pow_modEq {p k l : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (hl : 1 ≤ l) (n : ℕ) :
    coeff n (expand k hk (pentagonalSeries ℤ) ^ (p ^ l)) ≡
      coeff n (expand (p * k) (mul_ne_zero hp.ne_zero hk) (pentagonalSeries ℤ) ^
        (p ^ (l - 1))) [ZMOD (p ^ l : ℤ)] := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel]; clear hl; revert n
  induction m with
  | zero =>
    intro n; have hmap := congrArg (coeff n) (map_zmod_pentagonalSeries_expand_pow_prime hp hk)
    rw [coeff_map, coeff_map, eq_intCast, eq_intCast, ZMod.intCast_eq_intCast_iff] at hmap
    simpa using hmap
  | succ m ih =>
    intro n; simpa only [pow_succ, pow_mul] using pow_prime_modEq_of_modEq hp (by omega) ih n

/-- **Prime-power Euler congruence** in `(ZMod (p ^ l))⟦X⟧` via `PowerSeries.map`:
for `p.Prime`, `k ≠ 0`, and `l ≥ 1`, `map (Int.castRingHom (ZMod (p ^ l)))` identifies
`f_k ^ (p ^ l)` and `f_{p k} ^ (p ^ (l - 1))`. -/
theorem map_zmod_pentagonalSeries_expand_pow_prime_pow {p k l : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (hl : 1 ≤ l) :
    map (Int.castRingHom (ZMod (p ^ l))) (expand k hk (pentagonalSeries ℤ) ^ (p ^ l)) =
      map (Int.castRingHom (ZMod (p ^ l)))
        (expand (p * k) (mul_ne_zero hp.ne_zero hk) (pentagonalSeries ℤ) ^ (p ^ (l - 1))) := by
  ext n; rw [coeff_map, coeff_map, eq_intCast, eq_intCast, ZMod.intCast_eq_intCast_iff]
  exact pentagonalSeries_expand_pow_prime_pow_modEq hp hk hl n

/-- Direct `ZMod (p ^ l)` form of the prime-power Euler congruence:
`f_k ^ (p ^ l) = f_{p k} ^ (p ^ (l - 1))` in `(ZMod (p ^ l))⟦X⟧`. -/
theorem zmod_pentagonalSeries_expand_pow_prime_pow {p k l : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (hl : 1 ≤ l) :
    expand k hk (pentagonalSeries (ZMod (p ^ l))) ^ (p ^ l) =
      expand (p * k) (mul_ne_zero hp.ne_zero hk)
        (pentagonalSeries (ZMod (p ^ l))) ^ (p ^ (l - 1)) := by
  have h := map_zmod_pentagonalSeries_expand_pow_prime_pow hp hk hl
  simpa only [map_pow, map_expand, map_pentagonalSeries] using h

/-- Modulo-`2` Euler congruence $f_k^2 = f_{2k}$ in `(ZMod 2)⟦X⟧`. -/
theorem zmod_two_pentagonalSeries_expand_sq {k : ℕ} (hk : k ≠ 0) :
    expand k hk (pentagonalSeries (ZMod 2)) ^ 2 =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 2)) := by
  have h := zmod_pentagonalSeries_expand_pow_prime_pow Nat.prime_two hk (l := 1) (by decide)
  norm_num at h; exact h

/-- Modulo-`4` Euler congruence $f_k^4 = f_{2k}^2$ in `(ZMod 4)⟦X⟧`. -/
theorem zmod_four_pentagonalSeries_expand_pow_four {k : ℕ} (hk : k ≠ 0) :
    expand k hk (pentagonalSeries (ZMod 4)) ^ 4 =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 4)) ^ 2 := by
  have h := zmod_pentagonalSeries_expand_pow_prime_pow Nat.prime_two hk (l := 2) (by decide)
  norm_num at h; exact h

/-- Modulo-`8` Euler congruence $f_k^8 = f_{2k}^4$ in `(ZMod 8)⟦X⟧`. -/
theorem zmod_eight_pentagonalSeries_expand_pow_eight {k : ℕ} (hk : k ≠ 0) :
    expand k hk (pentagonalSeries (ZMod 8)) ^ 8 =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 8)) ^ 4 := by
  have h := zmod_pentagonalSeries_expand_pow_prime_pow Nat.prime_two hk (l := 3) (by decide)
  norm_num at h; exact h

/-- Modulo-`16` Euler congruence $f_k^{16} = f_{2k}^8$ in `(ZMod 16)⟦X⟧`. -/
theorem zmod_sixteen_pentagonalSeries_expand_pow_sixteen {k : ℕ} (hk : k ≠ 0) :
    expand k hk (pentagonalSeries (ZMod 16)) ^ 16 =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries (ZMod 16)) ^ 8 := by
  have h := zmod_pentagonalSeries_expand_pow_prime_pow Nat.prime_two hk (l := 4) (by decide)
  norm_num at h; exact h

end PrimePowerEulerCongruence

/-! ### 3. 2- and 3-Dissections of Euler Products -/

section DissectionsTwoThree

/-- Expansion commutes with `Ring.inverse` on unit formal power series. -/
lemma ringInverse_expand {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {f : R⟦X⟧}
    (hf : IsUnit f) : Ring.inverse (expand m hm f) = expand m hm (Ring.inverse f) :=
  (hf.map_ringInverse (expand m hm).toRingHom.toMonoidHom).symm

private lemma eq_mul_ringInverse_of_mul_eq {R : Type*} [CommRing R] {a b u : R⟦X⟧}
    (hu : IsUnit u) (h : a * u = b) : a = b * Ring.inverse u := by
  calc a = a * (u * Ring.inverse u) := by rw [Ring.mul_inverse_cancel u hu, mul_one]
    _ = (a * u) * Ring.inverse u := by ring
    _ = b * Ring.inverse u := by rw [h]

private lemma rescale_neg_one_expand_even {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    (hm2 : 2 ∣ m) (f : R⟦X⟧) : rescale (-1 : R) (expand m hm f) = expand m hm f := by
  ext n; rw [coeff_rescale]
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd; obtain ⟨t, ht⟩ := hm2
    rw [Even.neg_one_pow ⟨t * k, by rw [ht]; ring⟩, one_mul]
  · rw [coeff_expand_of_not_dvd m hm f hd, mul_zero]

private lemma ramanujanPsi_eq_expand_two_sq_mul_inv (R : Type*) [CommRing R] :
    ramanujanPsi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 * Ring.inverse (pentagonalSeries R) :=
  eq_mul_ringInverse_of_mul_eq (isUnit_pentagonalSeries R)
    (by rw [mul_comm, pentagonalSeries_mul_ramanujanPsi])

private lemma pow_mul_ringInverse_pow {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u)
    (k : ℕ) : u ^ k * Ring.inverse u ^ k = 1 := by
  rw [← mul_pow, Ring.mul_inverse_cancel u hu, one_pow]

private lemma ramanujanPhi_eq_expand_two_pow_five_mul_inv (R : Type*) [CommRing R] :
    ramanujanPhi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        Ring.inverse (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 := by
  have u1 := pow_mul_ringInverse_pow (isUnit_pentagonalSeries R) 2
  have u4 := pow_mul_ringInverse_pow (isUnit_expand_pentagonalSeries R (NeZero.ne 4)) 2
  have h := ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  linear_combination -ramanujanPhi R * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
    Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2) * u1 - ramanujanPhi R * u4 +
    (Ring.inverse (pentagonalSeries R) ^ 2 *
      Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2) * h

private lemma expand_comp_expand {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (q * p) (mul_ne_zero hq hp) f := by
  rw [← expand_mul]; congr 1; congr 1; exact mul_comm p q

private lemma expand_ramanujanPsi_eq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    expand m hm (ramanujanPsi R) =
      expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand m hm (pentagonalSeries R)) := by
  have h := congrArg (expand m hm) (ramanujanPsi_eq_expand_two_sq_mul_inv R)
  rwa [map_mul, map_pow, expand_comp_expand, ← ringInverse_expand hm (isUnit_pentagonalSeries R)]
    at h

private lemma expand_ramanujanPhi_eq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    expand m hm (ramanujanPhi R) =
      expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand m hm (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand (4 * m) (mul_ne_zero (NeZero.ne 4) hm) (pentagonalSeries R)) ^ 2 := by
  have h := congrArg (expand m hm) (ramanujanPhi_eq_expand_two_pow_five_mul_inv R)
  rwa [map_mul, map_mul, map_pow, map_pow, map_pow, expand_comp_expand,
    ← ringInverse_expand hm (isUnit_pentagonalSeries R),
    ← ringInverse_expand hm (isUnit_expand_pentagonalSeries R (NeZero.ne 4)),
    expand_comp_expand] at h

/-- Product relation $\varphi(-X) f_2 = f_1^2$ in `R⟦X⟧`. -/
theorem rescale_neg_one_ramanujanPhi_mul_expand_two (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod]
  nth_rw 3 [← tprod_one_sub_odd_mul_expand_two]; ring

private lemma expand_rescale_neg_one_ramanujanPhi_eq {R : Type*} [CommRing R] {m : ℕ}
    (hm : m ≠ 0) :
    expand m hm (rescale (-1) (ramanujanPhi R)) =
      expand m hm (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm) (pentagonalSeries R)) := by
  have h := congrArg (expand m hm) (eq_mul_ringInverse_of_mul_eq
    (isUnit_expand_pentagonalSeries R (NeZero.ne 2))
    (rescale_neg_one_ramanujanPhi_mul_expand_two R))
  rwa [map_mul, map_pow, ← ringInverse_expand hm (isUnit_expand_pentagonalSeries R (NeZero.ne 2)),
    expand_comp_expand] at h

private lemma rescale_neg_one_ramanujanPhi_eq_expand_four_sub (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) =
      expand 4 (NeZero.ne 4) (ramanujanPhi R) -
        2 * X * expand 8 (NeZero.ne 8) (ramanujanPsi R) := by
  have h := congrArg (rescale (-1)) (ramanujanPhi_eq_expand_four_add (R := R))
  rw [map_add, map_nsmul, rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩, map_mul, rescale_X,
    map_neg, map_one, rescale_neg_one_expand_even (NeZero.ne 8) ⟨4, rfl⟩, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  rw [h]; ring

private lemma coeff_ramanujanPhi_sq_eq_card {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (ramanujanPhi R ^ 2) =
      (((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        fun p ↦ p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n).card : R) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  let S : R⟦X⟧ := ∑ a ∈ Finset.Icc (-(n : ℤ)) n, (X : R⟦X⟧) ^ a.natAbs ^ 2
  have hS : ∀ k ≤ n, coeff k (ramanujanPhi R) = coeff k S := fun k hk ↦ by
    rw [show coeff k S = ∑ a ∈ Finset.Icc (-(n : ℤ)) n, coeff k ((X : R⟦X⟧) ^ a.natAbs ^ 2)
      from map_sum _ _ _]
    exact ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp (hasSum_ramanujanPhi (R := R)) k).unique
      (hasSum_sum_of_ne_finset_zero fun a ha ↦ by
        rw [Finset.mem_Icc] at ha; rw [coeff_X_pow]
        have hgt := lt_of_lt_of_le (by omega : k < a.natAbs) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
        simp [hgt.ne])
  have hsq : coeff n (ramanujanPhi R ^ 2) = coeff n (S ^ 2) := by
    rw [sq, sq, coeff_mul, coeff_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.mem_antidiagonal] at hx; rw [hS x.1 (by omega), hS x.2 (by omega)]
  rw [hsq, sq]; simp_rw [S, Finset.sum_mul, Finset.mul_sum]; rw [← Finset.sum_product']
  rw [map_sum, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [← pow_add, coeff_X_pow]
    by_cases hp : p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n
    · simp [hp]
    · simp [hp, Ne.symm hp]

private lemma even_add_sub_of_sq_add_sq_eq {a b : ℤ} {m : ℕ}
    (h : a.natAbs ^ 2 + b.natAbs ^ 2 = 2 * m) : 2 ∣ a + b ∧ 2 ∣ a - b := by
  have hsq : a ^ 2 + b ^ 2 = 2 * (m : ℤ) := by
    have := congrArg Int.ofNat h; simpa [Int.natAbs_sq] using this
  rcases Int.even_or_odd' a with ⟨x, rfl | rfl⟩ <;> rcases Int.even_or_odd' b with ⟨y, rfl | rfl⟩
  · exact ⟨⟨x + y, by ring⟩, ⟨x - y, by ring⟩⟩
  · exfalso; have : (2 * x) ^ 2 + (2 * y + 1) ^ 2 = 2 * (2 * x ^ 2 + 2 * y ^ 2 + 2 * y) + 1 := by
      ring
    omega
  · exfalso; have : (2 * x + 1) ^ 2 + (2 * y) ^ 2 = 2 * (2 * x ^ 2 + 2 * x + 2 * y ^ 2) + 1 := by
      ring
    omega
  · exact ⟨⟨x + y + 1, by ring⟩, ⟨x - y, by ring⟩⟩

private lemma card_sq_sum_even_eq (m : ℕ) :
    ((Finset.Icc (-(2 * m : ℤ)) (2 * m) ×ˢ Finset.Icc (-(2 * m : ℤ)) (2 * m)).filter
      fun p ↦ p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = 2 * m).card =
    ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter
      fun p ↦ p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = m).card := by
  refine Finset.card_nbij' (fun p ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
    (fun q ↦ (q.1 + q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := even_add_sub_of_sq_add_sq_eq hp.2
    have hsq : a ^ 2 + b ^ 2 = 2 * (m : ℤ) := by
      have := congrArg Int.ofNat hp.2; simpa [Int.natAbs_sq] using this
    have huv : u = (a + b) / 2 ∧ v = (a - b) / 2 := ⟨by omega, by omega⟩
    have hsum : u ^ 2 + v ^ 2 = (m : ℤ) := by nlinarith
    have hnat : ((a + b) / 2).natAbs ^ 2 + ((a - b) / 2).natAbs ^ 2 = m := by
      zify; rw [sq_abs, sq_abs, ← huv.1, ← huv.2]; exact hsum
    have hm : (m : ℤ) ≤ m ^ 2 := by nlinarith
    exact ⟨⟨⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩,
      ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩⟩, hnat⟩
  · rintro ⟨u, v⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    have hsq : u ^ 2 + v ^ 2 = (m : ℤ) := by
      have := congrArg Int.ofNat hq.2; simpa [Int.natAbs_sq] using this
    have hnat : (u + v).natAbs ^ 2 + (u - v).natAbs ^ 2 = 2 * m := by
      zify; rw [sq_abs, sq_abs]; linarith
    have hm2 : 2 * (m : ℤ) ≤ (2 * (m : ℤ)) ^ 2 := by nlinarith
    exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hnat⟩
  · rintro ⟨a, b⟩ hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := even_add_sub_of_sq_add_sq_eq hp.2; ext <;> dsimp <;> omega
  · rintro ⟨u, v⟩ _; ext <;> dsimp <;> omega

/-- Parity identity $\varphi(X)^2 + \varphi(-X)^2 = 2 \varphi(X^2)^2$ in `R⟦X⟧`. -/
theorem ramanujanPhi_sq_add_rescale_neg_one_sq (R : Type*) [CommRing R] :
    ramanujanPhi R ^ 2 + rescale (-1) (ramanujanPhi R) ^ 2 =
      2 * expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 := by
  ext n; rw [map_add, ← map_pow, coeff_rescale, ← map_pow,
    show (2 : R⟦X⟧) * expand 2 (NeZero.ne 2) (ramanujanPhi R ^ 2) =
      C 2 * expand 2 (NeZero.ne 2) (ramanujanPhi R ^ 2) by rw [map_ofNat], coeff_C_mul]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Even.neg_one_pow ⟨m, by ring⟩, one_mul, coeff_expand_mul, coeff_ramanujanPhi_sq_eq_card,
      coeff_ramanujanPhi_sq_eq_card]; push_cast; rw [card_sq_sum_even_eq, two_mul]
  · rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul, add_neg_cancel,
      coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega), mul_zero]

/-- $2$-dissection of $\varphi(X)^2$:
$\varphi(X)^2 = \varphi(X^2)^2 + 4 X \varphi(X^4) \psi(X^8)$ over any commutative ring `R`. -/
theorem ramanujanPhi_sq_dissect_two (R : Type*) [CommRing R] :
    ramanujanPhi R ^ 2 =
      expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 +
        4 * X * expand 4 (NeZero.ne 4) (ramanujanPhi R) *
          expand 8 (NeZero.ne 8) (ramanujanPsi R) := by
  have hint : ramanujanPhi ℤ ^ 2 = expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) ^ 2 +
      4 * X * expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
        expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) := by
    have h1 := ramanujanPhi_eq_expand_four_add (R := ℤ)
    have h2 := rescale_neg_one_ramanujanPhi_eq_expand_four_sub ℤ
    rw [nsmul_eq_mul, Nat.cast_ofNat] at h1
    have hd : ramanujanPhi ℤ - rescale (-1) (ramanujanPhi ℤ) =
        4 * X * expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) := by rw [h2]; nth_rw 1 [h1]; ring
    have hs : ramanujanPhi ℤ + rescale (-1) (ramanujanPhi ℤ) =
        2 * expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) := by rw [h2]; nth_rw 1 [h1]; ring
    ext n; have hc := congrArg (coeff n) (by
      linear_combination ramanujanPhi_sq_add_rescale_neg_one_sq ℤ + congrArg₂ (· * ·) hd hs :
        2 * ramanujanPhi ℤ ^ 2 = 2 * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) ^ 2 +
          4 * X * expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
            expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)))
    rw [show (2 : ℤ⟦X⟧) = C 2 by simp, coeff_C_mul, coeff_C_mul] at hc
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hc
  have hphi : map (Int.castRingHom R) (ramanujanPhi ℤ) = ramanujanPhi R := by
    ext n; rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]; split_ifs <;> simp
  have hpsi : map (Int.castRingHom R) (ramanujanPsi ℤ) = ramanujanPsi R := by
    ext n; rw [coeff_map, coeff_ramanujanPsi, coeff_ramanujanPsi]; dsimp; split_ifs <;> simp
  simpa [map_pow, map_add, map_mul, map_expand, map_ofNat, hphi, hpsi] using
    congrArg (map (Int.castRingHom R)) hint

/-- Baruah--Das $2$-dissection of $f_1^2$:
$f_1^2 = f_2 f_8^5 f_4^{-2} f_{16}^{-2} - 2 X f_2 f_{16}^2 f_8^{-1}$. -/
theorem pentagonalSeries_sq_dissect_two (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand 16 (NeZero.ne 16) (pentagonalSeries R)) ^ 2 -
      2 * X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) := by
  have hbase := (rescale_neg_one_ramanujanPhi_mul_expand_two R).symm
  rw [rescale_neg_one_ramanujanPhi_eq_expand_four_sub,
    expand_ramanujanPhi_eq (R := R) (NeZero.ne 4),
    expand_ramanujanPsi_eq (R := R) (NeZero.ne 8)] at hbase
  simpa only [Nat.reduceMul] using hbase.trans (by ring)

private lemma inv_pentagonalSeries_sq_eq (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R) ^ 2 =
      ramanujanPhi R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 5 := by
  have u2 := pow_mul_ringInverse_pow (isUnit_expand_pentagonalSeries R (NeZero.ne 2)) 5
  have u4 := pow_mul_ringInverse_pow (isUnit_expand_pentagonalSeries R (NeZero.ne 4)) 2
  rw [ramanujanPhi_eq_expand_two_pow_five_mul_inv]
  linear_combination
    -(Ring.inverse (pentagonalSeries R) ^ 2 *
      Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2) * u2 -
    Ring.inverse (pentagonalSeries R) ^ 2 * u4

/-- Baruah--Das $2$-dissection of $f_1^{-2}$:
$f_1^{-2} = f_8^5 f_2^{-5} f_{16}^{-2} + 2 X f_4^2 f_{16}^2 f_2^{-5} f_8^{-1}$. -/
theorem inv_pentagonalSeries_sq_dissect_two (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R) ^ 2 =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 5 *
        Ring.inverse (expand 16 (NeZero.ne 16) (pentagonalSeries R)) ^ 2 +
      2 * X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 5 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) := by
  have u4 := pow_mul_ringInverse_pow (isUnit_expand_pentagonalSeries R (NeZero.ne 4)) 2
  rw [inv_pentagonalSeries_sq_eq, ramanujanPhi_eq_expand_four_add, nsmul_eq_mul, Nat.cast_ofNat,
    expand_ramanujanPhi_eq (R := R) (NeZero.ne 4), expand_ramanujanPsi_eq (R := R) (NeZero.ne 8)]
  simp only [Nat.reduceMul]
  linear_combination (expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
    Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 5 *
    Ring.inverse (expand 16 (NeZero.ne 16) (pentagonalSeries R)) ^ 2) * u4

private lemma expand_four_phi_mul_expand_eight_psi (R : Type*) [CommRing R] :
    expand 4 (NeZero.ne 4) (ramanujanPhi R) * expand 8 (NeZero.ne 8) (ramanujanPsi R) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 := by
  have u8 := Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 8))
  have u16 := pow_mul_ringInverse_pow (isUnit_expand_pentagonalSeries R (NeZero.ne 16)) 2
  rw [expand_ramanujanPhi_eq (R := R) (NeZero.ne 4), expand_ramanujanPsi_eq (R := R) (NeZero.ne 8)]
  simp only [Nat.reduceMul]
  have h : expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) *
        (expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 16 (NeZero.ne 16) (pentagonalSeries R)) ^ 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 := by
    rw [u16, mul_one, show expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) by ring, mul_assoc, u8, mul_one]
  linear_combination Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 * h

/-- Baruah--Das $2$-dissection of $f_1^4$:
$f_1^4 = f_4^{10} f_2^{-2} f_8^{-4} - 4 X f_2^2 f_8^4 f_4^{-2}$. -/
theorem pentagonalSeries_pow_four_dissect_two (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 4 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 10 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 4 -
      4 * X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 := by
  have h1 : pentagonalSeries R ^ 4 =
      rescale (-1) (ramanujanPhi R) ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
    rw [← mul_pow, rescale_neg_one_ramanujanPhi_mul_expand_two]; ring
  have h2 := congrArg (rescale (-1)) (ramanujanPhi_sq_dissect_two R)
  rw [← map_pow, map_add, map_pow, rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩,
    show rescale (-1) (4 * X * expand 4 (NeZero.ne 4) (ramanujanPhi R) *
        expand 8 (NeZero.ne 8) (ramanujanPsi R)) =
      -(4 * X * expand 4 (NeZero.ne 4) (ramanujanPhi R) *
        expand 8 (NeZero.ne 8) (ramanujanPsi R)) by
      rw [map_mul, map_mul, map_mul, rescale_X, map_ofNat, map_neg, map_one,
        rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩,
        rescale_neg_one_expand_even (NeZero.ne 8) ⟨4, rfl⟩]; ring] at h2
  have u2 := pow_mul_ringInverse_pow (isUnit_expand_pentagonalSeries R (NeZero.ne 2)) 2
  rw [h1, h2]; nth_rw 1 [map_pow]
  rw [expand_ramanujanPhi_eq (R := R) (NeZero.ne 2), mul_assoc (4 * X) _ _,
    expand_four_phi_mul_expand_eight_psi]; simp only [Nat.reduceMul]
  linear_combination (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 10 *
    Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 *
    Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 4) * u2

/-- Baruah--Das $2$-dissection of $f_1^{-4}$:
$f_1^{-4} = f_4^{14} f_2^{-14} f_8^{-4} + 4 X f_4^2 f_8^4 f_2^{-10}$. -/
theorem inv_pentagonalSeries_pow_four_dissect_two (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R) ^ 4 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 14 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 14 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 4 +
      4 * X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 10 := by
  have hsq : Ring.inverse (pentagonalSeries R) ^ 4 =
      ramanujanPhi R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 10 := by
    rw [show Ring.inverse (pentagonalSeries R) ^ 4 =
      (Ring.inverse (pentagonalSeries R) ^ 2) ^ 2 by ring, inv_pentagonalSeries_sq_eq]; ring
  have u4 := pow_mul_ringInverse_pow (isUnit_expand_pentagonalSeries R (NeZero.ne 4)) 2
  rw [hsq, ramanujanPhi_sq_dissect_two, expand_ramanujanPhi_eq (R := R) (NeZero.ne 2),
    mul_assoc (4 * X) _ _, expand_four_phi_mul_expand_eight_psi]; simp only [Nat.reduceMul]
  linear_combination (4 * X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
    expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
    Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 10) * u4

private lemma tprod_split_three {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (g a b c : ℕ → R⟦X⟧)
    (hvan : ∀ d : ℕ, ∃ B : ℕ, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ g i - 1)
    (h0 : ∀ n, g (3 * n + 0) = a n) (h1 : ∀ n, g (3 * n + 1) = b n)
    (h2 : ∀ n, g (3 * n + 2) = c n) :
    (∏' n : ℕ, g n) = (∏' n : ℕ, a n) * (∏' n : ℕ, b n) * ∏' n : ℕ, c n := by
  have hs := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3) hvan
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hs
  rw [hs, tprod_congr h0, tprod_congr h1, tprod_congr h2]

private lemma ramanujanTheta_X_pow_three_X_pow_six (R : Type*) [CommRing R] :
    ramanujanTheta ((X : R⟦X⟧) ^ 3) ((X : R⟦X⟧) ^ 6) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hm3 : Multipliable fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1)) := by
    simpa [pow_succ'] using multipliable_one_add_mul_pow (X : R⟦X⟧) (constantCoeff_X (R := R))
  have hexp3 := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_add_succ_mul_pentagonalSeries (R := R))
  have hexp9 := congrArg (expand 9 (NeZero.ne 9)) (tprod_one_add_succ_mul_pentagonalSeries (R := R))
  rw [map_mul, expand_tprod hm3, expand_comp_expand] at hexp3 hexp9
  have hsplit := tprod_split_three (R := R)
    (fun n ↦ expand 3 (NeZero.ne 3) (1 + (X : R⟦X⟧) ^ (n + 1)))
    (fun n ↦ 1 + (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 9) ^ n)
    (fun n ↦ 1 + (X : R⟦X⟧) ^ 6 * ((X : R⟦X⟧) ^ 9) ^ n)
    (fun n ↦ expand 9 (NeZero.ne 9) (1 + (X : R⟦X⟧) ^ (n + 1)))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [map_add, map_one, map_pow, expand_X, ← pow_mul, add_sub_cancel_left]
      exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩)
    (fun n ↦ by rw [map_add, map_one, map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
      show 3 * (3 * n + 0 + 1) = 3 + 9 * n by omega])
    (fun n ↦ by rw [map_add, map_one, map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
      show 3 * (3 * n + 1 + 1) = 6 + 9 * n by omega])
    (fun n ↦ by rw [map_add, map_one, map_pow, expand_X, ← pow_mul, map_add, map_one, map_pow,
      expand_X, ← pow_mul, show 3 * (3 * n + 2 + 1) = 9 * (n + 1) by omega])
  have ht := jacobi_triple_product_ramanujanTheta (a := (X : R⟦X⟧) ^ 3) (b := (X : R⟦X⟧) ^ 6)
    (by simp [map_pow]) (by simp [map_pow])
  rw [show (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 3 * (X : R⟦X⟧) ^ 6) ^ (n + 1))) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) by
        rw [expand_pentagonalSeries_eq_tprod]
        exact tprod_congr fun n ↦ by rw [show (X : R⟦X⟧) ^ 3 * X ^ 6 = X ^ 9 by ring, ← pow_mul],
    show (X : R⟦X⟧) ^ 3 * (X : R⟦X⟧) ^ 6 = X ^ 9 by ring] at ht
  have hmul : ramanujanTheta ((X : R⟦X⟧) ^ 3) ((X : R⟦X⟧) ^ 6) *
      (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 := by
    rw [← ht, show (expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 9) ^ n)) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 6 * ((X : R⟦X⟧) ^ 9) ^ n))) *
          (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R)) =
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          ((∏' n : ℕ, expand 3 (NeZero.ne 3) (1 + (X : R⟦X⟧) ^ (n + 1))) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R)) by rw [← hexp9, hsplit]; ring,
      hexp3]; ring
  exact eq_mul_ringInverse_of_mul_eq (isUnit_expand_pentagonalSeries R (NeZero.ne 18))
    (eq_mul_ringInverse_of_mul_eq (isUnit_expand_pentagonalSeries R (NeZero.ne 3))
      (by linear_combination hmul))

private lemma ramanujanTheta_neg_X_pow_15_neg_X_pow_3 (R : Type*) [CommRing R] :
    ramanujanTheta (-(X : R⟦X⟧) ^ 15) (-(X : R⟦X⟧) ^ 3) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) *
        Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R)) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hm_odd : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1)) := by
    simpa [pow_add, pow_mul, mul_comm (X : R⟦X⟧)] using multipliable_one_sub_mul_pow
      (X : R⟦X⟧) (by simp [map_pow] : constantCoeff ((X : R⟦X⟧) ^ 2) = 0)
  have hexp3 := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_odd_mul_expand_two (R := R))
  have hexp9 := congrArg (expand 9 (NeZero.ne 9)) (tprod_one_sub_odd_mul_expand_two (R := R))
  rw [map_mul, expand_tprod hm_odd, expand_comp_expand] at hexp3 hexp9
  have hsplit := tprod_split_three (R := R)
    (fun n ↦ expand 3 (NeZero.ne 3) (1 - (X : R⟦X⟧) ^ (2 * n + 1)))
    (fun n ↦ 1 + -(X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 18) ^ n)
    (fun n ↦ expand 9 (NeZero.ne 9) (1 - (X : R⟦X⟧) ^ (2 * n + 1)))
    (fun n ↦ 1 + -(X : R⟦X⟧) ^ 15 * ((X : R⟦X⟧) ^ 18) ^ n)
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩)
    (fun n ↦ by rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, ← pow_mul, sub_eq_add_neg,
      neg_mul, ← pow_add, show 3 * (2 * (3 * n + 0) + 1) = 3 + 18 * n by omega])
    (fun n ↦ by rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, map_sub, map_one, map_pow,
      expand_X, ← pow_mul, show 3 * (2 * (3 * n + 1) + 1) = 9 * (2 * n + 1) by omega])
    (fun n ↦ by rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, ← pow_mul, sub_eq_add_neg,
      neg_mul, ← pow_add, show 3 * (2 * (3 * n + 2) + 1) = 15 + 18 * n by omega])
  have ht := jacobi_triple_product_ramanujanTheta (a := -(X : R⟦X⟧) ^ 15)
    (b := -(X : R⟦X⟧) ^ 3) (by simp [map_pow]) (by simp [map_pow])
  rw [show (∏' n : ℕ, (1 - (-(X : R⟦X⟧) ^ 15 * -(X : R⟦X⟧) ^ 3) ^ (n + 1))) =
      expand 18 (NeZero.ne 18) (pentagonalSeries R) by
        rw [expand_pentagonalSeries_eq_tprod]
        exact tprod_congr fun n ↦ by
          rw [neg_mul_neg, show (X : R⟦X⟧) ^ 15 * X ^ 3 = X ^ 18 by ring, ← pow_mul],
    neg_mul_neg, show (X : R⟦X⟧) ^ 15 * (X : R⟦X⟧) ^ 3 = X ^ 18 by ring] at ht
  have hmul : ramanujanTheta (-(X : R⟦X⟧) ^ 15) (-(X : R⟦X⟧) ^ 3) *
      (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 := by
    rw [← ht, show (expand 18 (NeZero.ne 18) (pentagonalSeries R) *
          (∏' n : ℕ, (1 + -(X : R⟦X⟧) ^ 15 * ((X : R⟦X⟧) ^ 18) ^ n)) *
          (∏' n : ℕ, (1 + -(X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 18) ^ n))) *
          (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R)) =
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          ((∏' n : ℕ, expand 3 (NeZero.ne 3) (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R)) by rw [← hexp9, hsplit]; ring,
      hexp3]; ring
  exact eq_mul_ringInverse_of_mul_eq (isUnit_expand_pentagonalSeries R (NeZero.ne 9))
    (eq_mul_ringInverse_of_mul_eq (isUnit_expand_pentagonalSeries R (NeZero.ne 6))
      (by linear_combination hmul))

private lemma dissect_X_pow_eq {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m) (n : ℕ) :
    dissect m r ((X : R⟦X⟧) ^ n) = if n % m = r then (X : R⟦X⟧) ^ (n / m) else 0 := by
  have hm0 : 0 < m := by omega
  ext d; rw [coeff_dissect, coeff_X_pow]
  by_cases h1 : n % m = r
  · simp only [h1, ↓reduceIte, coeff_X_pow]
    congr 1; exact propext ⟨fun h ↦ by subst h; rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt hr,
        add_zero], fun h ↦ by subst h; rw [← h1, Nat.div_add_mod]⟩
  · simp only [h1, ↓reduceIte, map_zero, ite_eq_right_iff]
    intro h2; exact absurd (by rw [← h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]) h1

private lemma sum_Icc_odd_mul {M : Type*} [AddCommMonoid M] (f : ℤ → M) {p : ℕ}
    (hp : p % 2 = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-((p : ℤ) * N + ((p - 1) / 2 : ℕ))) (p * N + ((p - 1) / 2 : ℕ)), f k =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        ∑ r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ), f (p * m + r) := by
  set h : ℕ := (p - 1) / 2; have hp_eq : (p : ℤ) = 2 * h + 1 := by omega
  have hp_pos : (0 : ℤ) < p := by omega
  rw [show ∑ k ∈ Finset.Icc (-((p : ℤ) * N + h)) (p * N + h), f k =
      ∑ q ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(h : ℤ)) h, f (p * q.1 + q.2) from
    (Finset.sum_nbij' (fun q ↦ (p : ℤ) * q.1 + q.2)
      (fun k ↦ ((k + h) / p, k - p * ((k + h) / p)))
      (by rintro ⟨m, r⟩ hq; simp only [Finset.mem_product, Finset.mem_Icc] at hq ⊢
          constructor <;> nlinarith)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc, Finset.mem_product] at hk ⊢
        have := Int.emod_nonneg (k + h) hp_pos.ne'; have := Int.emod_lt_of_pos (k + h) hp_pos
        have := Int.mul_ediv_add_emod (k + h) p
        have hlo : -(N : ℤ) ≤ (k + h) / p := by
          by_contra hlt; rw [not_le] at hlt
          have := mul_le_mul_of_nonneg_left (by omega : (k + h) / p ≤ -N - 1) hp_pos.le; linarith
        have hhi : (k + h) / p ≤ N := by
          by_contra hlt; rw [not_le] at hlt
          have := mul_le_mul_of_nonneg_left (by omega : (N : ℤ) + 1 ≤ (k + h) / p) hp_pos.le
          linarith
        exact ⟨⟨hlo, hhi⟩, by omega, by omega⟩)
      (by rintro ⟨m, r⟩ hq; simp only [Finset.mem_product, Finset.mem_Icc] at hq
          have hd : ((p : ℤ) * m + r + h) / p = m := by
            rw [add_assoc, Int.mul_add_ediv_left _ _ hp_pos.ne',
              Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
          ext <;> dsimp <;> [exact hd; (rw [hd]; ring)])
      (fun _ _ ↦ by dsimp; ring) (fun _ _ ↦ rfl)).symm, Finset.sum_product]

private lemma eq_sum_of_hasSum_odd_mul {R : Type*} [CommRing R] {f : ℤ → R⟦X⟧} {L : R⟦X⟧}
    {p : ℕ} (hp : p % 2 = 1) (g : ℤ → R⟦X⟧)
    (hf : let : TopologicalSpace R := ⊥; HasSum f L)
    (hg : let : TopologicalSpace R := ⊥; ∀ r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ))
      ((p - 1) / 2 : ℕ), HasSum (fun m : ℤ ↦ f (p * m + r)) (g r))
    (hvan : ∀ d : ℕ, ∃ N : ℕ, ∀ k : ℤ, N < k.natAbs → coeff d (f k) = 0) :
    L = ∑ r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ), g r := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  set h : ℕ := (p - 1) / 2; have hp_eq : (p : ℤ) = 2 * h + 1 := by omega
  ext d; obtain ⟨N, hN⟩ := hvan d; have hhN : (0 : ℤ) ≤ (h : ℤ) * N := by positivity
  have hL : coeff d L = ∑ k ∈ Finset.Icc (-((p : ℤ) * N + h)) (p * N + h), coeff d (f k) :=
    ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf d).unique
      (hasSum_sum_of_ne_finset_zero fun k hk ↦ hN k (by
        rw [Finset.mem_Icc] at hk
        have : (p : ℤ) * N + h < |k| := by
          rcases le_or_gt 0 k with hk0 | hk0 <;> [rw [abs_of_nonneg hk0]; rw [abs_of_neg hk0]] <;>
            omega
        exact Int.ofNat_lt.mp (by rw [Int.natCast_natAbs]; nlinarith)))
  have hR : ∀ r ∈ Finset.Icc (-(h : ℤ)) h,
      coeff d (g r) = ∑ m ∈ Finset.Icc (-(N : ℤ)) N, coeff d (f (p * m + r)) := fun r hr ↦
    ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp (hg r hr) d).unique
      (hasSum_sum_of_ne_finset_zero fun m hm ↦ hN (p * m + r) (by
        rw [Finset.mem_Icc] at hr hm
        have : (N : ℤ) < |p * m + r| := by
          rcases le_or_gt 0 m with hm0 | hm0
          · have := mul_le_mul_of_nonneg_left (by omega : (N : ℤ) + 1 ≤ m) (by omega : 0 ≤ (p : ℤ))
            rw [abs_of_nonneg (by nlinarith)]; nlinarith
          · have := mul_le_mul_of_nonneg_left (by omega : m ≤ -((N : ℤ) + 1))
              (by omega : 0 ≤ (p : ℤ))
            rw [abs_of_neg (by nlinarith)]; nlinarith
        exact Int.ofNat_lt.mp (by rwa [Int.natCast_natAbs])))
  rw [hL, sum_Icc_odd_mul (fun k ↦ coeff d (f k)) hp N, Finset.sum_comm, map_sum]
  exact Finset.sum_congr rfl fun r hr ↦ (hR r hr).symm

private lemma expand_pent_mul_inv (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    expand m hm (pentagonalSeries R) * Ring.inverse (expand m hm (pentagonalSeries R)) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R hm)

private lemma ramanujanPsi_eq_ramanujanTheta_add (R : Type*) [CommRing R] :
    ramanujanPsi R =
      ramanujanTheta ((X : R⟦X⟧) ^ 3) ((X : R⟦X⟧) ^ 6) +
        X * expand 9 (NeZero.ne 9) (ramanujanPsi R) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hpsi := hasSum_ramanujanPsi (R := R)
  have hth := hasSum_ramanujanTheta (a := (X : R⟦X⟧) ^ 3) (b := (X : R⟦X⟧) ^ 6)
    (by simp [map_pow]) (by simp [map_pow])
  have hle : ∀ n : ℕ, n ≤ n * (n + 1) / 2 := fun n ↦ by
    have := two_mul_tri_nat n; rcases n with _ | k <;> [simp; nlinarith]
  ext d
  have hL : coeff d (ramanujanPsi R) =
      ∑ m ∈ Finset.range (d + 1), coeff d ((X : R⟦X⟧) ^ (3 * m * (3 * m + 1) / 2) +
        (X : R⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2) / 2) +
        (X : R⟦X⟧) ^ ((3 * m + 2) * (3 * m + 3) / 2)) := by
    rw [((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hpsi d).unique
      (hasSum_sum_of_ne_finset_zero (s := Finset.range (3 * (d + 1))) fun k hk ↦ by
        rw [coeff_X_pow, ite_eq_right_iff]; intro h
        have := hle k; have := Finset.mem_range.not.mp hk; omega)]
    induction d + 1 with
    | zero => simp
    | succ N ih =>
      rw [show 3 * (N + 1) = 3 * N + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]; simp [map_add, add_assoc]
  have hT : coeff d (ramanujanTheta ((X : R⟦X⟧) ^ 3) ((X : R⟦X⟧) ^ 6)) =
      ∑ m ∈ Finset.range (d + 1), coeff d ((X : R⟦X⟧) ^ (3 * m * (3 * m + 1) / 2) +
        (X : R⟦X⟧) ^ ((3 * m + 2) * (3 * m + 3) / 2)) := by
    have hnat : HasSum (fun m : ℕ ↦
        (X : R⟦X⟧) ^ (3 * m * (3 * m + 1) / 2) + (X : R⟦X⟧) ^ ((3 * m + 2) * (3 * m + 3) / 2))
        (ramanujanTheta ((X : R⟦X⟧) ^ 3) ((X : R⟦X⟧) ^ 6)) :=
      (((Equiv.neg ℤ).hasSum_iff.mpr hth).nat_add_neg_add_one).congr_fun fun m ↦ by
        simp only [Function.comp_def, Equiv.neg_apply, neg_neg, jacobiTerm_neg,
          show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, jacobiTerm_natCast,
          ← pow_mul, ← pow_add]
        congr 2
        · exact (Nat.eq_of_mul_eq_mul_left two_pos (by
            have := two_mul_tri_nat (3 * m); have := two_mul_tri_nat m
            have := two_mul_tri_pred_nat m
            rcases m with _ | m' <;> [simp; (rw [Nat.add_sub_cancel] at *; linarith)])).symm
        · exact (Nat.eq_of_mul_eq_mul_left two_pos (by
            have := two_mul_tri_nat (3 * m + 2); have := two_mul_tri_nat (m + 1)
            have := two_mul_tri_nat m; rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m,
              show 3 * m + 3 = 3 * m + 2 + 1 by omega,
              show m + 2 = m + 1 + 1 by omega]; linarith)).symm
    exact ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hnat d).unique
      (hasSum_sum_of_ne_finset_zero (s := Finset.range (d + 1)) fun m hm ↦ by
        rw [map_add, coeff_X_pow, coeff_X_pow]
        have ha := hle (3 * m); have hb := hle (3 * m + 2)
        rw [show 3 * m + 2 + 1 = 3 * m + 3 by omega] at hb; have := Finset.mem_range.not.mp hm
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
          add_zero])
  have hM : coeff d (X * expand 9 (NeZero.ne 9) (ramanujanPsi R)) =
      ∑ m ∈ Finset.range (d + 1), coeff d ((X : R⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2) / 2)) := by
    have hm : HasSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2) / 2))
        (X * expand 9 (NeZero.ne 9) (ramanujanPsi R)) :=
      ((hpsi.map (expand 9 (NeZero.ne 9)).toAddMonoidHom
        (WithPiTopology.continuous_expand (R := R) 9 (NeZero.ne 9))).mul_left
        (X : R⟦X⟧)).congr_fun fun m ↦ by
        change (X : R⟦X⟧) ^ ((3 * m + 1) * (3 * m + 2) / 2) =
          X * expand 9 (NeZero.ne 9) ((X : R⟦X⟧) ^ (m * (m + 1) / 2))
        rw [map_pow, expand_X, ← pow_mul, ← pow_succ']
        congr 1; exact Nat.eq_of_mul_eq_mul_left two_pos (by
          have := two_mul_tri_nat (3 * m + 1); have := two_mul_tri_nat m
          rw [show 3 * m + 2 = 3 * m + 1 + 1 from rfl]; linarith)
    exact ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hm d).unique
      (hasSum_sum_of_ne_finset_zero (s := Finset.range (d + 1)) fun m hm' ↦ by
        rw [coeff_X_pow, ite_eq_right_iff]; intro h
        have hc' := hle (3 * m + 1); rw [show 3 * m + 1 + 1 = 3 * m + 2 by omega] at hc'
        have := Finset.mem_range.not.mp hm'; omega)
  rw [map_add, hL, hT, hM, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by simp only [map_add]; ring

/-- $3$-dissection of $\psi(X)$:
$\psi(X) = f_6 f_9^2 f_3^{-1} f_{18}^{-1} + X \psi(X^9)$. -/
theorem ramanujanPsi_dissect_three (R : Type*) [CommRing R] :
    ramanujanPsi R =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) +
      X * expand 9 (NeZero.ne 9) (ramanujanPsi R) := by
  nth_rw 1 [ramanujanPsi_eq_ramanujanTheta_add]; rw [ramanujanTheta_X_pow_three_X_pow_six]

private lemma three_mul_add_one_natAbs_sq (m : ℤ) :
    (3 * m + 1).natAbs ^ 2 = 1 + match m with
      | Int.ofNat r => 15 * (r * (r + 1) / 2) + 3 * (r * (r - 1) / 2)
      | Int.negSucc r => 15 * (r * (r + 1) / 2) + 3 * ((r + 1) * (r + 2) / 2) := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  cases m with
  | ofNat r =>
    dsimp only; have h1 := two_mul_tri_nat r; have h2 := two_mul_tri_pred_nat r
    rw [Nat.mul_add, Nat.mul_add, mul_left_comm 2 15, mul_left_comm 2 3, h1, h2]; zify; rw [sq_abs]
    rcases r with _ | r' <;>
      [simp; (rw [Nat.add_sub_cancel, Int.ofNat_eq_natCast]; push_cast; ring)]
  | negSucc r =>
    dsimp only; have h1 := two_mul_tri_nat r; have h2 := two_mul_tri_nat (r + 1)
    rw [Nat.mul_add, Nat.mul_add, mul_left_comm 2 15, mul_left_comm 2 3, h1, h2]
    zify; rw [sq_abs, Int.negSucc_eq]; push_cast; ring

private lemma rescale_neg_one_ramanujanPhi_eq_expand_nine_sub (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) =
      expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) -
        2 * X * ramanujanTheta (-(X : R⟦X⟧) ^ 15) (-(X : R⟦X⟧) ^ 3) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hphi := hasSum_rescale_neg_one_ramanujanPhi (R := R)
  let g : ℤ → R⟦X⟧ := fun r ↦
    if r = 0 then expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R))
    else -(X * ramanujanTheta (-(X : R⟦X⟧) ^ 15) (-(X : R⟦X⟧) ^ 3))
  have h0 : HasSum (fun m : ℤ ↦ (3 * m).negOnePow • (X : R⟦X⟧) ^ (3 * m).natAbs ^ 2) (g 0) := by
    simp only [g, ↓reduceIte]
    refine (hphi.map (expand 9 (NeZero.ne 9)).toAddMonoidHom
      (WithPiTopology.continuous_expand (R := R) 9 (NeZero.ne 9))).congr_fun fun m ↦ ?_
    have hneg : (3 * m).negOnePow = m.negOnePow := by rw [Int.negOnePow_eq_iff]; exact ⟨m, by ring⟩
    have hsq : (3 * m).natAbs ^ 2 = 9 * m.natAbs ^ 2 := by zify; rw [sq_abs, sq_abs]; ring
    change _ = expand 9 (NeZero.ne 9) (m.negOnePow • (X : R⟦X⟧) ^ m.natAbs ^ 2)
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_pow, expand_X, ← pow_mul, hneg, hsq]
  have hth := hasSum_ramanujanTheta (a := -(X : R⟦X⟧) ^ 15) (b := -(X : R⟦X⟧) ^ 3)
    (by simp [map_pow]) (by simp [map_pow])
  have h1 : HasSum (fun m : ℤ ↦ (3 * m + 1).negOnePow • (X : R⟦X⟧) ^ (3 * m + 1).natAbs ^ 2)
      (g 1) := by
    simp only [g, one_ne_zero, ↓reduceIte]
    refine (hth.mul_left (X : R⟦X⟧)).neg.congr_fun fun m ↦ ?_
    have hneg : (3 * m + 1).negOnePow = -m.negOnePow := by
      have h3m : (3 * m).negOnePow = m.negOnePow := by rw [Int.negOnePow_eq_iff]; exact ⟨m, by ring⟩
      ext; simp [Int.negOnePow_add, h3m]
    rw [jacobiTerm_neg_neg, Units.smul_def, zsmul_eq_mul, hneg, Units.val_neg, Int.cast_neg,
      show ((m.negOnePow : ℤ) : R⟦X⟧) = (-1) ^ m.natAbs by simp [Int.coe_negOnePow],
      three_mul_add_one_natAbs_sq m]
    cases m with
    | ofNat r =>
      simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, pow_add, pow_one]; ring
    | negSucc r => simp only [jacobiTerm_negSucc, ← pow_mul, pow_add, pow_one]; ring
  have h2 : HasSum (fun m : ℤ ↦ (3 * m + (-1)).negOnePow • (X : R⟦X⟧) ^ (3 * m + (-1)).natAbs ^ 2)
      (g (-1)) := by
    simp only [g, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
    refine ((Equiv.neg ℤ).hasSum_iff.mpr (by simpa [g] using h1)).congr_fun fun m ↦ ?_
    simp only [Function.comp_def, Equiv.neg_apply]
    rw [show 3 * (-m) + 1 = -(3 * m + (-1)) by ring, Int.negOnePow_neg, Int.natAbs_neg]
  have heq := eq_sum_of_hasSum_odd_mul (p := 3) (by decide) g hphi (fun r hr ↦ by
    rcases (by rw [Finset.mem_Icc] at hr; omega : r = 0 ∨ r = 1 ∨ r = -1) with rfl | rfl | rfl
    <;> [simpa using h0; simpa using h1; exact h2]) fun d ↦ ⟨d, fun k hk ↦ by
      rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* R⟦X⟧), coeff_C_mul, coeff_X_pow]
      simp [(lt_of_lt_of_le hk (Nat.le_self_pow (by decide : 2 ≠ 0) _)).ne]⟩
  have hset : Finset.Icc (-1 : ℤ) 1 = {0, 1, -1} := by decide
  norm_num only at heq; nth_rw 1 [heq]
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [g, one_ne_zero, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]; ring

/-- $3$-dissection of $\varphi(-X)$:
$\varphi(-X) = f_9^2 f_{18}^{-1} - 2 X f_3 f_{18}^2 f_6^{-1} f_9^{-1}$. -/
theorem rescale_neg_one_ramanujanPhi_dissect_three (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) -
      2 * X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) *
        Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R)) := by
  rw [rescale_neg_one_ramanujanPhi_eq_expand_nine_sub,
    expand_rescale_neg_one_ramanujanPhi_eq (R := R) (NeZero.ne 9),
    ramanujanTheta_neg_X_pow_15_neg_X_pow_3]
  simp only [Nat.reduceMul]; ring

private lemma dissect_three_cancel_f1f2 {R : Type*} [CommRing R] {f3 f6 f9 f18 : R⟦X⟧}
    (u3 : f3 * Ring.inverse f3 = 1) (u6 : f6 * Ring.inverse f6 = 1)
    (u9 : f9 * Ring.inverse f9 = 1) (u18 : f18 * Ring.inverse f18 = 1) :
    (f6 * f9 ^ 2 * Ring.inverse f3 * Ring.inverse f18 + X * (f18 ^ 2 * Ring.inverse f9)) *
        (f9 ^ 2 * Ring.inverse f18 - 2 * X * f3 * f18 ^ 2 * Ring.inverse f6 * Ring.inverse f9) =
      f6 * f9 ^ 4 * Ring.inverse f3 * Ring.inverse f18 ^ 2 - X * f9 * f18 -
        2 * X ^ 2 * f3 * f18 ^ 4 * Ring.inverse f6 * Ring.inverse f9 ^ 2 := by
  have h1 : (X * (f18 ^ 2 * Ring.inverse f9)) * (f9 ^ 2 * Ring.inverse f18) = X * f9 * f18 := by
    rw [show (X * (f18 ^ 2 * Ring.inverse f9)) * (f9 ^ 2 * Ring.inverse f18) =
      X * f9 * f18 * (f9 * Ring.inverse f9) * (f18 * Ring.inverse f18) by ring, u9, u18]; ring
  have h2 : (f6 * f9 ^ 2 * Ring.inverse f3 * Ring.inverse f18) *
      (2 * X * f3 * f18 ^ 2 * Ring.inverse f6 * Ring.inverse f9) = 2 * X * f9 * f18 := by
    rw [show (f6 * f9 ^ 2 * Ring.inverse f3 * Ring.inverse f18) *
        (2 * X * f3 * f18 ^ 2 * Ring.inverse f6 * Ring.inverse f9) =
      2 * X * f9 * f18 * (f3 * Ring.inverse f3) * (f6 * Ring.inverse f6) * (f9 * Ring.inverse f9) *
        (f18 * Ring.inverse f18) by ring, u3, u6, u9, u18]; ring
  linear_combination h1 - h2

private lemma dissect_three_cancel_f1cube {R : Type*} [CommRing R] {f3 f6 f9 f18 : R⟦X⟧}
    (u3 : f3 * Ring.inverse f3 = 1) (u6 : f6 * Ring.inverse f6 = 1)
    (u9 : f9 * Ring.inverse f9 = 1) (u18 : f18 * Ring.inverse f18 = 1) :
    (f6 * f9 ^ 4 * Ring.inverse f3 * Ring.inverse f18 ^ 2 - X * f9 * f18 -
          2 * X ^ 2 * f3 * f18 ^ 4 * Ring.inverse f6 * Ring.inverse f9 ^ 2) *
        (f9 ^ 2 * Ring.inverse f18 - 2 * X * f3 * f18 ^ 2 * Ring.inverse f6 * Ring.inverse f9) =
      f6 * f9 ^ 6 * Ring.inverse f3 * Ring.inverse f18 ^ 3 - 3 * X * f9 ^ 3 +
        4 * X ^ 3 * f3 ^ 2 * f18 ^ 6 * Ring.inverse f6 ^ 2 * Ring.inverse f9 ^ 3 := by
  have hc1 : (f6 * f9 ^ 4 * Ring.inverse f3 * Ring.inverse f18 ^ 2) *
      (2 * X * f3 * f18 ^ 2 * Ring.inverse f6 * Ring.inverse f9) = 2 * X * f9 ^ 3 := by
    rw [show (f6 * f9 ^ 4 * Ring.inverse f3 * Ring.inverse f18 ^ 2) *
        (2 * X * f3 * f18 ^ 2 * Ring.inverse f6 * Ring.inverse f9) =
      2 * X * f9 ^ 3 * (f3 * Ring.inverse f3) * (f6 * Ring.inverse f6) * (f9 * Ring.inverse f9) *
        (f18 * Ring.inverse f18) ^ 2 by ring, u3, u6, u9, u18]; ring
  have hc2 : (X * f9 * f18) * (f9 ^ 2 * Ring.inverse f18) = X * f9 ^ 3 := by
    rw [show (X * f9 * f18) * (f9 ^ 2 * Ring.inverse f18) =
      X * f9 ^ 3 * (f18 * Ring.inverse f18) by ring, u18]; ring
  have hc3 : (X * f9 * f18) * (2 * X * f3 * f18 ^ 2 * Ring.inverse f6 * Ring.inverse f9) =
      (2 * X ^ 2 * f3 * f18 ^ 4 * Ring.inverse f6 * Ring.inverse f9 ^ 2) *
        (f9 ^ 2 * Ring.inverse f18) := by
    rw [show (X * f9 * f18) * (2 * X * f3 * f18 ^ 2 * Ring.inverse f6 * Ring.inverse f9) =
      2 * X ^ 2 * f3 * f18 ^ 3 * Ring.inverse f6 * (f9 * Ring.inverse f9) by ring, u9,
      show (2 * X ^ 2 * f3 * f18 ^ 4 * Ring.inverse f6 * Ring.inverse f9 ^ 2) *
        (f9 ^ 2 * Ring.inverse f18) = 2 * X ^ 2 * f3 * f18 ^ 3 * Ring.inverse f6 *
          (f9 * Ring.inverse f9) ^ 2 * (f18 * Ring.inverse f18) by ring, u9, u18]; ring
  linear_combination -hc1 - hc2 + hc3

/-- Baruah--Das $3$-dissection of $f_1 f_2$:
$f_1 f_2 = f_6 f_9^4 f_3^{-1} f_{18}^{-2} - X f_9 f_{18} - 2 X^2 f_3 f_{18}^4 f_6^{-1} f_9^{-2}$.
-/
theorem pentagonalSeries_mul_expand_two_dissect_three (R : Type*) [CommRing R] :
    pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) ^ 2 -
      X * expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) -
      2 * X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) *
        Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R)) ^ 2 := by
  have hprod : pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      ramanujanPsi R * rescale (-1) (ramanujanPhi R) :=
    ((isUnit_pentagonalSeries R).mul (isUnit_expand_pentagonalSeries R
      (NeZero.ne 2))).mul_left_cancel (by
        have h1 := pentagonalSeries_mul_ramanujanPsi (R := R)
        have h2 := rescale_neg_one_ramanujanPhi_mul_expand_two R
        linear_combination -(pentagonalSeries R * ramanujanPsi R) * h2 -
          pentagonalSeries R ^ 2 * h1)
  rw [hprod, ramanujanPsi_dissect_three, expand_ramanujanPsi_eq (R := R) (NeZero.ne 9),
    rescale_neg_one_ramanujanPhi_dissect_three]; simp only [Nat.reduceMul]
  exact dissect_three_cancel_f1f2 (expand_pent_mul_inv R (NeZero.ne 3))
    (expand_pent_mul_inv R (NeZero.ne 6)) (expand_pent_mul_inv R (NeZero.ne 9))
    (expand_pent_mul_inv R (NeZero.ne 18))

/-- Baruah--Das $3$-dissection of $f_1^3$:
$f_1^3 = f_6 f_9^6 f_3^{-1} f_{18}^{-3} - 3 X f_9^3 + 4 X^3 f_3^2 f_{18}^6 f_6^{-2} f_9^{-3}$. -/
theorem pentagonalSeries_cube_dissect_three (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) ^ 3 -
      3 * X * expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 +
      4 * X ^ 3 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand 9 (NeZero.ne 9) (pentagonalSeries R)) ^ 3 := by
  have hprod : pentagonalSeries R ^ 3 =
      (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
        rescale (-1) (ramanujanPhi R) :=
    (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_left_cancel (by
      rw [show expand 2 (NeZero.ne 2) (pentagonalSeries R) * pentagonalSeries R ^ 3 =
        pentagonalSeries R * (pentagonalSeries R ^ 2 *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) by ring,
        ← rescale_neg_one_ramanujanPhi_mul_expand_two]; ring)
  rw [hprod, pentagonalSeries_mul_expand_two_dissect_three,
    rescale_neg_one_ramanujanPhi_dissect_three]
  exact dissect_three_cancel_f1cube (expand_pent_mul_inv R (NeZero.ne 3))
    (expand_pent_mul_inv R (NeZero.ne 6)) (expand_pent_mul_inv R (NeZero.ne 9))
    (expand_pent_mul_inv R (NeZero.ne 18))

private lemma expand_ringInverse_expand {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    expand p hp (Ring.inverse (expand q hq (pentagonalSeries R))) =
      Ring.inverse (expand (q * p) (mul_ne_zero hq hp) (pentagonalSeries R)) := by
  rw [ringInverse_expand hq (isUnit_pentagonalSeries R), expand_comp_expand,
    ← ringInverse_expand _ (isUnit_pentagonalSeries R)]

private lemma dissect_two_of_eq {R : Type*} [CommRing R] {f g h : R⟦X⟧}
    (heq : f = expand 2 (NeZero.ne 2) g + X * expand 2 (NeZero.ne 2) h) :
    dissect 2 0 f = g ∧ dissect 2 1 f = h :=
  ⟨dissect_two_zero_of_eq heq, dissect_two_one_of_eq heq⟩

/-- Extracting component `r ∈ {0, 1, 2}` from a $3$-dissection
`f = expand 3 _ g₀ + X * expand 3 _ g₁ + X ^ 2 * expand 3 _ g₂`. -/
theorem dissect_three_of_eq {R : Type*} [CommRing R] {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) :
    dissect 3 0 f = g₀ ∧ dissect 3 1 f = g₁ ∧ dissect 3 2 f = g₂ := by
  have hrun : ∀ r < 3, dissect 3 r f =
      (if r = 0 then g₀ else 0) + (if r = 1 then g₁ else 0) + (if r = 2 then g₂ else 0) := by
    intro r hr; rw [heq, dissect_add, dissect_add]
    nth_rw 1 [← one_mul (expand 3 (NeZero.ne 3) g₀)]
    rw [dissect_mul_expand (NeZero.ne 3) hr, dissect_mul_expand (NeZero.ne 3) hr,
      dissect_mul_expand (NeZero.ne 3) hr]
    rw [show dissect 3 r (1 : R⟦X⟧) = if r = 0 then 1 else 0 by
          simpa [eq_comm] using dissect_X_pow_eq (R := R) hr 0,
      show dissect 3 r (X : R⟦X⟧) = if r = 1 then 1 else 0 by
        simpa [eq_comm] using dissect_X_pow_eq (R := R) hr 1,
      show dissect 3 r ((X : R⟦X⟧) ^ 2) = if r = 2 then 1 else 0 by
        simpa [eq_comm] using dissect_X_pow_eq (R := R) hr 2]
    split_ifs <;> simp
  exact ⟨by simpa using hrun 0 (by decide), by simpa using hrun 1 (by decide),
    by simpa using hrun 2 (by decide)⟩

/-- `2`-dissection components of $f_1^2$. -/
theorem dissect_two_pentagonalSeries_sq (R : Type*) [CommRing R] :
    dissect 2 0 (pentagonalSeries R ^ 2) =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 2 ∧
    dissect 2 1 (pentagonalSeries R ^ 2) =
      -2 * pentagonalSeries R * expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
  refine dissect_two_of_eq ?_; rw [pentagonalSeries_sq_dissect_two]
  simp only [map_mul, map_pow, map_neg, map_ofNat, expand_comp_expand,
    expand_ringInverse_expand, Nat.reduceMul]; ring

/-- `2`-dissection components of $f_1^{-2}$. -/
theorem dissect_two_inv_pentagonalSeries_sq (R : Type*) [CommRing R] :
    dissect 2 0 (Ring.inverse (pentagonalSeries R) ^ 2) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        Ring.inverse (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 2 ∧
    dissect 2 1 (Ring.inverse (pentagonalSeries R) ^ 2) =
      2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
  refine dissect_two_of_eq ?_; rw [inv_pentagonalSeries_sq_dissect_two]
  simp only [map_mul, map_pow, map_ofNat, expand_comp_expand, expand_ringInverse_expand,
    ← ringInverse_expand _ (isUnit_pentagonalSeries R), Nat.reduceMul]; ring

/-- `2`-dissection components of $f_1^4$. -/
theorem dissect_two_pentagonalSeries_pow_four (R : Type*) [CommRing R] :
    dissect 2 0 (pentagonalSeries R ^ 4) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10 *
        Ring.inverse (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 4 ∧
    dissect 2 1 (pentagonalSeries R ^ 4) =
      -4 * pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by
  refine dissect_two_of_eq ?_; rw [pentagonalSeries_pow_four_dissect_two]
  simp only [map_mul, map_pow, map_neg, map_ofNat, expand_comp_expand, expand_ringInverse_expand,
    ← ringInverse_expand _ (isUnit_pentagonalSeries R), Nat.reduceMul]; ring

/-- `2`-dissection components of $f_1^{-4}$. -/
theorem dissect_two_inv_pentagonalSeries_pow_four (R : Type*) [CommRing R] :
    dissect 2 0 (Ring.inverse (pentagonalSeries R) ^ 4) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
        Ring.inverse (pentagonalSeries R) ^ 14 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 4 ∧
    dissect 2 1 (Ring.inverse (pentagonalSeries R) ^ 4) =
      4 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R) ^ 10 := by
  refine dissect_two_of_eq ?_; rw [inv_pentagonalSeries_pow_four_dissect_two]
  simp only [map_mul, map_pow, map_ofNat, expand_comp_expand, expand_ringInverse_expand,
    ← ringInverse_expand _ (isUnit_pentagonalSeries R), Nat.reduceMul]; ring

/-- `3`-dissection components of $f_1 f_2$. -/
theorem dissect_three_pentagonalSeries_mul_expand_two (R : Type*) [CommRing R] :
    dissect 3 0 (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R) *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) ^ 2 ∧
    dissect 3 1 (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      -(expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R)) ∧
    dissect 3 2 (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      -2 * pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) ^ 2 := by
  refine dissect_three_of_eq ?_; rw [pentagonalSeries_mul_expand_two_dissect_three]
  simp only [map_mul, map_pow, map_neg, map_ofNat, expand_comp_expand, expand_ringInverse_expand,
    ← ringInverse_expand _ (isUnit_pentagonalSeries R), Nat.reduceMul]; ring

/-- `3`-dissection components of $f_1^3$. -/
theorem dissect_three_pentagonalSeries_cube (R : Type*) [CommRing R] :
    dissect 3 0 (pentagonalSeries R ^ 3) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
        Ring.inverse (pentagonalSeries R) *
        Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R)) ^ 3 +
      4 * X * pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) ^ 3 ∧
    dissect 3 1 (pentagonalSeries R ^ 3) =
      -3 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 ∧
    dissect 3 2 (pentagonalSeries R ^ 3) = 0 := by
  refine dissect_three_of_eq ?_; rw [pentagonalSeries_cube_dissect_three]
  simp only [map_add, map_mul, map_pow, map_neg, map_zero, map_ofNat, expand_X,
    expand_comp_expand, expand_ringInverse_expand,
    ← ringInverse_expand _ (isUnit_pentagonalSeries R), Nat.reduceMul]; ring

end DissectionsTwoThree

/-! ### 4. Cui--Gu $p$-Dissection of the Pentagonal Series -/

section CuiGuDissection

/-- First Cui--Gu theta-step parameter $\frac{3p^2 - (6r + 1)p}{2} \in \mathbb{N}$. -/
def cuiGuParamA (p : ℕ) (r : ℤ) : ℕ := ((3 * (p : ℤ) ^ 2 - (6 * r + 1) * p) / 2).toNat

/-- Definitional formula for `PowerSeries.cuiGuParamA`. -/
lemma cuiGuParamA_def (p : ℕ) (r : ℤ) :
    cuiGuParamA p r = ((3 * (p : ℤ) ^ 2 - (6 * r + 1) * p) / 2).toNat := rfl

/-- Second Cui--Gu theta-step parameter $\frac{3p^2 + (6r + 1)p}{2} \in \mathbb{N}$. -/
def cuiGuParamB (p : ℕ) (r : ℤ) : ℕ := ((3 * (p : ℤ) ^ 2 + (6 * r + 1) * p) / 2).toNat

/-- Definitional formula for `PowerSeries.cuiGuParamB`. -/
lemma cuiGuParamB_def (p : ℕ) (r : ℤ) :
    cuiGuParamB p r = ((3 * (p : ℤ) ^ 2 + (6 * r + 1) * p) / 2).toNat := rfl

/-- At the exceptional residue $6r + 1 = \pm p$, $24 \, \mathrm{pentagonal}(-r) = p^2 - 1$. -/
theorem pentagonal_neg_exceptional {p : ℕ} {r : ℤ} (hr : 6 * r + 1 = p ∨ 6 * r + 1 = -(p : ℤ)) :
    24 * (pentagonal (-r) : ℤ) = (p : ℤ) ^ 2 - 1 := by
  have h2 := two_mul_natCast_pentagonal_neg r
  have hsq : (6 * r + 1) ^ 2 = (p : ℤ) ^ 2 := by
    rcases hr with hp | hp <;> [rw [hp]; (rw [hp]; ring)]
  linarith

private lemma two_mul_cuiGuParam_int {p : ℕ} (hp : 5 ≤ p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) :
    2 * (cuiGuParamA p r : ℤ) = 3 * (p : ℤ) ^ 2 - (6 * r + 1) * p ∧
    2 * (cuiGuParamB p r : ℤ) = 3 * (p : ℤ) ^ 2 + (6 * r + 1) * p ∧
    0 < cuiGuParamA p r ∧ 0 < cuiGuParamB p r := by
  rw [Finset.mem_Icc] at hr
  have hposA : 0 < 3 * (p : ℤ) ^ 2 - (6 * r + 1) * p := by
    have := mul_le_mul_of_nonneg_right (by omega : 6 * r + 1 ≤ 3 * (p : ℤ) - 2)
      (by omega : (0 : ℤ) ≤ p); nlinarith
  have hposB : 0 < 3 * (p : ℤ) ^ 2 + (6 * r + 1) * p := by
    have := mul_le_mul_of_nonneg_right (by omega : -(3 * (p : ℤ) - 2) ≤ 6 * r + 1)
      (by omega : (0 : ℤ) ≤ p); nlinarith
  have hevenA : (2 : ℤ) ∣ 3 * (p : ℤ) ^ 2 - (6 * r + 1) * p := by
    rcases Int.even_or_odd' (p : ℤ) with ⟨k, hk | hk⟩
    · exact ⟨6 * k ^ 2 - (6 * r + 1) * k, by rw [hk]; ring⟩
    · exact ⟨6 * k ^ 2 + 5 * k - 3 * r * (2 * k + 1) + 1, by rw [hk]; ring⟩
  obtain ⟨qA, hqA⟩ := hevenA
  have hqB : 3 * (p : ℤ) ^ 2 + (6 * r + 1) * p = 2 * (qA + (6 * r + 1) * p) := by linarith
  rw [cuiGuParamA_def, cuiGuParamB_def]; exact ⟨by omega, by omega, by omega, by omega⟩

private lemma pentagonal_neg_odd_mul_add {p : ℕ} (hp : 5 ≤ p) {r : ℤ}
    (hr : r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ)) (m : ℤ) :
    pentagonal (-(p * m + r)) = pentagonal (-r) + match m with
      | Int.ofNat n => cuiGuParamB p r * (n * (n + 1) / 2) + cuiGuParamA p r * (n * (n - 1) / 2)
      | Int.negSucc n =>
          cuiGuParamB p r * (n * (n + 1) / 2) + cuiGuParamA p r * ((n + 1) * (n + 2) / 2) := by
  obtain ⟨hA, hB, _, _⟩ := two_mul_cuiGuParam_int hp hr
  have hpL := two_mul_natCast_pentagonal_neg (p * m + r)
  have hpR := two_mul_natCast_pentagonal_neg r
  refine Int.ofNat_inj.mp (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) ?_)
  cases m with
  | ofNat n =>
    dsimp only; rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have ht1 : 2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * (n + 1) := by
      exact_mod_cast two_mul_tri_nat n
    have ht2 : 2 * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by
      exact_mod_cast two_mul_tri_pred_nat n
    rcases n with _ | n'
    · simp [Int.ofNat_eq_natCast] at hpL ⊢
    · rw [Nat.add_sub_cancel] at ht2 ⊢
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at ht1 ht2 hpL ⊢
      linear_combination 2 * hpL - 2 * hpR - ((n' : ℤ) + 1) * (n' + 2) * hB -
        (n' + 1) * n' * hA - 2 * (cuiGuParamB p r : ℤ) * ht1 - 2 * (cuiGuParamA p r : ℤ) * ht2
  | negSucc n =>
    dsimp only; rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have ht1 : 2 * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * (n + 1) := by
      exact_mod_cast two_mul_tri_nat n
    have ht2 : 2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = ((n : ℤ) + 1) * (n + 2) := by
      exact_mod_cast two_mul_tri_nat (n + 1)
    rw [Int.negSucc_eq] at hpL ⊢
    linear_combination 2 * hpL - 2 * hpR - (n : ℤ) * (n + 1) * hB - (n + 1) * (n + 2) * hA -
      2 * (cuiGuParamB p r : ℤ) * ht1 - 2 * (cuiGuParamA p r : ℤ) * ht2

/-- **Cui--Gu $p$-dissection of the Euler pentagonal series** (Cui--Gu Theorem 2.2):
for any odd integer $p \ge 5$ (in particular every prime $p \ge 5$) and any commutative ring $R$,
$$f_1 = \sum_{r = -(p-1)/2}^{(p-1)/2} (-1)^r X^{r(3r+1)/2}
  f\bigl(-X^{(3p^2 - (6r+1)p)/2},\, -X^{(3p^2 + (6r+1)p)/2}\bigr).$$ -/
theorem pentagonalSeries_dissect_odd {p : ℕ} (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p)
    (R : Type*) [CommRing R] :
    pentagonalSeries R =
      ∑ r ∈ Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) ((p - 1) / 2 : ℕ),
        r.negOnePow • ((X : R⟦X⟧) ^ pentagonal (-r) *
          ramanujanTheta (-(X : R⟦X⟧) ^ cuiGuParamA p r) (-(X : R⟦X⟧) ^ cuiGuParamB p r)) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hpent : HasSum (fun k : ℤ ↦ k.negOnePow • (X : R⟦X⟧) ^ pentagonal (-k))
      (pentagonalSeries R) :=
    ((Equiv.neg ℤ).hasSum_iff.mpr (WithPiTopology.hasSum_pentagonalSeries R)).congr_fun fun k ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, Int.negOnePow_neg, Units.smul_def,
        zsmul_eq_mul]
  refine eq_sum_of_hasSum_odd_mul hp_odd _ hpent (fun r hr ↦ ?_) fun d ↦ ⟨d, fun k hk ↦ by
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* R⟦X⟧), coeff_C_mul, coeff_X_pow]
    have hp2 := two_mul_natCast_pentagonal_neg k
    have hge : k.natAbs ≤ pentagonal (-k) := by
      zify; rcases le_or_gt 0 k with hk0 | hk0 <;>
        [rw [abs_of_nonneg hk0]; rw [abs_of_neg hk0]] <;>
        [nlinarith [sq_nonneg (k - 1)]; nlinarith [sq_nonneg (k + 1)]]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]⟩
  obtain ⟨_, _, hApos, hBpos⟩ := two_mul_cuiGuParam_int hp5 hr
  have hth := hasSum_ramanujanTheta (a := -(X : R⟦X⟧) ^ cuiGuParamB p r)
    (b := -(X : R⟦X⟧) ^ cuiGuParamA p r) (by simp [hBpos.ne']) (by simp [hApos.ne'])
  rw [ramanujanTheta_comm (-(X : R⟦X⟧) ^ cuiGuParamA p r)]
  refine ((hth.mul_left ((X : R⟦X⟧) ^ pentagonal (-r))).const_smul r.negOnePow).congr_fun fun m ↦ ?_
  have hneg : (p * m + r).negOnePow = m.negOnePow * r.negOnePow := by
    rw [Int.negOnePow_add, show ((p : ℤ) * m).negOnePow = m.negOnePow by
      rw [Int.negOnePow_eq_iff]; obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
      exact ⟨t * m, by push_cast [ht]; ring⟩]
  rw [jacobiTerm_neg_neg, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, hneg,
    Units.val_mul, Int.cast_mul, show ((m.negOnePow : ℤ) : R⟦X⟧) = (-1) ^ m.natAbs by
      simp [Int.coe_negOnePow], pentagonal_neg_odd_mul_add hp5 hr m]
  cases m with
  | ofNat n => simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, pow_add]; ring
  | negSucc n => simp only [jacobiTerm_negSucc, ← pow_mul, pow_add]; ring

/-- Exceptional-slice evaluation in Cui--Gu's $p$-dissection: when $6r + 1 = \pm p$ for $p \ge 5$,
the Ramanujan theta factor at index $r$ simplifies to $f_{p^2} = \mathrm{expand}\;p^2\,f_1$. -/
theorem cuiGu_ramanujanTheta_exceptional {p : ℕ} (hp5 : 5 ≤ p) {r : ℤ}
    (hr : 6 * r + 1 = p ∨ 6 * r + 1 = -(p : ℤ)) (R : Type*) [CommRing R] :
    ramanujanTheta (-(X : R⟦X⟧) ^ cuiGuParamA p r) (-(X : R⟦X⟧) ^ cuiGuParamB p r) =
      expand (p ^ 2) (pow_ne_zero 2 (by omega)) (pentagonalSeries R) := by
  have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  rcases hr with hp | hp
  · rw [show cuiGuParamA p r = p ^ 2 * 1 by
          rw [mul_one, cuiGuParamA_def, hp, show 3 * (p : ℤ) ^ 2 - p * p = 2 * p ^ 2 by ring,
            Int.mul_ediv_cancel_left _ (by decide)]; norm_cast,
      show cuiGuParamB p r = p ^ 2 * 2 by
        rw [cuiGuParamB_def, hp, show 3 * (p : ℤ) ^ 2 + p * p = 2 * ((p : ℤ) ^ 2 * 2) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]; norm_cast,
      ramanujanTheta_neg_expand hp0 one_ne_zero (NeZero.ne 2), pow_one,
      ramanujanTheta_neg_X_neg_X_sq]
  · rw [show cuiGuParamA p r = p ^ 2 * 2 by
          rw [cuiGuParamA_def, hp, show 3 * (p : ℤ) ^ 2 - -(p : ℤ) * p =
            2 * ((p : ℤ) ^ 2 * 2) by ring, Int.mul_ediv_cancel_left _ (by decide)]; norm_cast,
      show cuiGuParamB p r = p ^ 2 * 1 by
        rw [mul_one, cuiGuParamB_def, hp, show 3 * (p : ℤ) ^ 2 + -(p : ℤ) * p = 2 * p ^ 2 by ring,
          Int.mul_ediv_cancel_left _ (by decide)]; norm_cast,
      ramanujanTheta_neg_expand hp0 (NeZero.ne 2) one_ne_zero, pow_one,
      ramanujanTheta_neg_X_sq_neg_X]

end CuiGuDissection

end PowerSeries
