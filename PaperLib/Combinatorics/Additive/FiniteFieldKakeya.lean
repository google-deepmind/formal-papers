/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.MvPolynomial.HasseDeriv
public import PaperLib.Algebra.MvPolynomial.MultiplicityBounds
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Finite-Field Kakeya Sets: The Dvir–Kopparty–Saraf–Sudan Bound and Saraf–Sudan Construction

This module formalizes Kakeya sets in finite affine spaces `Fin n → K`, the
Dvir–Kopparty–Saraf–Sudan (DKSS) multiplicity-method lower bound, the Saraf–Sudan /
Mockenhaupt–Tao algebraic upper-bound construction over prime fields `ZMod p`, and concrete
small-field witnesses under standard Lean axioms.

1. **Affine lines and Kakeya sets (`Kakeya.affineLine`, `Kakeya.IsKakeyaSet`)**: defines affine
   lines `t ↦ a + t • b` over any semiring, proves unit-scaling invariance, cardinality bounds,
   and injectivity along nonzero directions, defines Kakeya sets over division rings, and
   characterizes them via `Projectivization`.
2. **Hasse-derivative line-to-direction lemma and DKSS lower bound
   (`Kakeya.orderAt_hasseDeriv_ge`, `Kakeya.homogeneous_le_orderAt_direction_of_line`,
   `Kakeya.card_mul_choose_ge_choose_of_isKakeyaSet`, `Kakeya.card_ge_of_isKakeyaSet`)**: proves
   that high-order vanishing along a line forces direction vanishing of the top homogeneous
   component, derives the finite-`k` binomial Kakeya lower bound via prescribed-multiplicity
   interpolation and extended Schwartz–Zippel, and passes to the asymptotic limit
   `|K| ^ n / (2 - 1 / |K|) ^ n ≤ |S|`.
3. **Saraf–Sudan / Mockenhaupt–Tao construction (`Kakeya.sarafSudanSet`,
   `Kakeya.isKakeyaSet_sarafSudanSet`, `Kakeya.card_sarafSudanSet_le`,
   `Kakeya.exists_isKakeyaSet_card_le`)**: constructs Kakeya subsets of `Fin n → ZMod p` of size
   at most `p ^ n / 2 ^ (n - 1) + 2 * p ^ (n - 1)`.
4. **Concrete witnesses (`Kakeya.sarafSudanSet_two_two_witness`,
   `Kakeya.sarafSudanSet_three_two_witness`)**: evaluates exact cardinalities and upper/lower
   bounds for `p = 2, n = 2` and `p = 3, n = 2`.

## Main declarations

* `Kakeya.affineLine`, `Kakeya.affineLine_def`, `Kakeya.mem_affineLine_iff`,
  `Kakeya.self_mem_affineLine`, `Kakeya.affineLine_smul_unit`, `Kakeya.card_affineLine_le`,
  `Kakeya.injOn_affineLine_of_ne_zero`: affine lines in `Fin n → R`.
* `Kakeya.IsKakeyaSet`, `Kakeya.isKakeyaSet_def`, `Kakeya.isKakeyaSet_iff`,
  `Kakeya.isKakeyaSet_mono`, `Kakeya.isKakeyaSet_iff_projectivization`,
  `Kakeya.nonempty_of_isKakeyaSet`: Kakeya sets and projective direction equivalence.
* `Kakeya.orderAt_hasseDeriv_ge`, `Kakeya.homogeneous_le_orderAt_direction_of_line`,
  `Kakeya.card_mul_choose_ge_choose_of_isKakeyaSet`, `Kakeya.card_ge_of_isKakeyaSet`:
  Dvir–Kopparty–Saraf–Sudan multiplicity lower bounds.
* `Kakeya.sarafSudanSet`, `Kakeya.sarafSudanSet_def`, `Kakeya.mem_sarafSudanSet_iff`,
  `Kakeya.isKakeyaSet_sarafSudanSet`, `Kakeya.card_sarafSudanSet_le`,
  `Kakeya.exists_isKakeyaSet_card_le`: Saraf–Sudan construction and upper bound.
* `Kakeya.sarafSudanSet_two_two_witness`, `Kakeya.sarafSudanSet_three_two_witness`:
  concrete small-field Kakeya witnesses.
-/

public section

namespace Kakeya

open scoped LinearAlgebra.Projectivization Topology

section AffineLines

/-- The affine line in `Fin n → R` passing through `a` in direction `b`, namely
`{a + t • b | t : R}`. -/
def affineLine {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n → R) : Set (Fin n → R) :=
  Set.range fun t : R ↦ a + t • b

/-- Definitional unfolding of `Kakeya.affineLine`. -/
theorem affineLine_def {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n → R) :
    affineLine a b = Set.range fun t : R ↦ a + t • b := by
  rfl

/-- Membership characterization for an affine line `Kakeya.affineLine a b`. -/
@[simp, grind =]
theorem mem_affineLine_iff {R : Type*} [Semiring R] {n : ℕ} (a b x : Fin n → R) :
    x ∈ affineLine a b ↔ ∃ t : R, a + t • b = x :=
  Iff.rfl

/-- The basepoint `a` always lies on the affine line `Kakeya.affineLine a b`. -/
theorem self_mem_affineLine {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n → R) :
    a ∈ affineLine a b :=
  ⟨0, by simp⟩

/-- Scaling the direction vector of an affine line by a unit `u : Rˣ` leaves the line
unchanged. -/
theorem affineLine_smul_unit {R : Type*} [Semiring R] {n : ℕ} (a b : Fin n → R) (u : Rˣ) :
    affineLine a ((u : R) • b) = affineLine a b := by
  ext x
  simp only [mem_affineLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t * (u : R), by simpa [smul_smul] using ht⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  refine ⟨t * ((u⁻¹ : Rˣ) : R), ?_⟩
  simpa [smul_smul, mul_assoc] using ht

/-- Over any finite semiring `R`, every affine line `Kakeya.affineLine a b` has cardinality at
most `Fintype.card R`. -/
theorem card_affineLine_le {R : Type*} [Semiring R] [Fintype R] {n : ℕ} (a b : Fin n → R) :
    Nat.card (affineLine a b) ≤ Fintype.card R := by
  classical
  have : Fintype (Set.range fun t : R ↦ a + t • b) := Set.fintypeRange _
  rw [affineLine_def, Nat.card_eq_fintype_card]
  exact Fintype.card_range_le _

/-- Over a division ring `K`, the parametrization `t ↦ a + t • b` of an affine line in a
nonzero direction `b ≠ 0` is injective. -/
theorem injOn_affineLine_of_ne_zero {K : Type*} [DivisionRing K] {n : ℕ}
    (a : Fin n → K) {b : Fin n → K} (hb : b ≠ 0) :
    Function.Injective fun t : K ↦ a + t • b := by
  intro t₁ t₂ ht
  have hdiff : (t₁ - t₂) • b = 0 := by
    have h1 : t₁ • b = t₂ • b := add_left_cancel ht
    rw [sub_smul, h1, sub_self]
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := Function.ne_iff.mp hb
  have hmul : (t₁ - t₂) * b i = 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hdiff i
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hi)

end AffineLines

section KakeyaSets

/-- A subset `S ⊆ (Fin n → K)` is a *Kakeya set* if for every nonzero direction `b ≠ 0`,
there exists a basepoint `a` such that the affine line `a + K • b` is contained in `S`. -/
def IsKakeyaSet {K : Type*} [DivisionRing K] {n : ℕ} (S : Set (Fin n → K)) : Prop :=
  ∀ b : Fin n → K, b ≠ 0 → ∃ a : Fin n → K, affineLine a b ⊆ S

/-- Definitional unfolding of `Kakeya.IsKakeyaSet`. -/
theorem isKakeyaSet_def {K : Type*} [DivisionRing K] {n : ℕ} (S : Set (Fin n → K)) :
    IsKakeyaSet S = (∀ b : Fin n → K, b ≠ 0 → ∃ a : Fin n → K, affineLine a b ⊆ S) := by
  rfl

/-- Logical equivalence unfolding `Kakeya.IsKakeyaSet`. -/
theorem isKakeyaSet_iff {K : Type*} [DivisionRing K] {n : ℕ} (S : Set (Fin n → K)) :
    IsKakeyaSet S ↔ ∀ b : Fin n → K, b ≠ 0 → ∃ a : Fin n → K, affineLine a b ⊆ S :=
  Iff.rfl

/-- Every superset of a Kakeya set is again a Kakeya set. -/
theorem isKakeyaSet_mono {K : Type*} [DivisionRing K] {n : ℕ} {S T : Set (Fin n → K)}
    (hST : S ⊆ T) (hS : IsKakeyaSet S) : IsKakeyaSet T := by
  intro b hb
  obtain ⟨a, ha⟩ := hS b hb
  exact ⟨a, ha.trans hST⟩

/-- A subset `S ⊆ (Fin n → K)` is a Kakeya set if and only if it contains an affine line
parallel to `b.rep` for every projective direction `b : ℙ K (Fin n → K)`. -/
theorem isKakeyaSet_iff_projectivization {K : Type*} [DivisionRing K] {n : ℕ}
    (S : Set (Fin n → K)) :
    IsKakeyaSet S ↔ ∀ b : ℙ K (Fin n → K), ∃ a : Fin n → K, affineLine a b.rep ⊆ S := by
  refine ⟨fun h b ↦ h b.rep b.rep_ne_zero, fun h b hb ↦ ?_⟩
  obtain ⟨a, ha⟩ := h (Projectivization.mk K b hb)
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K b hb
  rw [Units.smul_def] at hu
  refine ⟨a, ?_⟩
  rwa [← affineLine_smul_unit a b u, hu]

/-- Every Kakeya set in positive dimension `1 ≤ n` is nonempty. -/
theorem nonempty_of_isKakeyaSet {K : Type*} [DivisionRing K] {n : ℕ} (hn : 1 ≤ n)
    {S : Set (Fin n → K)} (hS : IsKakeyaSet S) : S.Nonempty := by
  let e₀ : Fin n → K := Pi.single ⟨0, hn⟩ (1 : K)
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [e₀] at this
  obtain ⟨a, ha⟩ := hS e₀ he₀
  exact ⟨a, ha (self_mem_affineLine a e₀)⟩

end KakeyaSets

section DvirKoppartySarafSudan

/-- Taking a Hasse derivative `MvPolynomial.hasseDeriv α f` reduces the ambient vanishing order
at `x` by at most `α.degree`. -/
theorem orderAt_hasseDeriv_ge {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {x : σ → R} {m : ℕ} (hf : (m : ℕ∞) ≤ f.orderAt x)
    (α : σ →₀ ℕ) :
    ((m - α.degree : ℕ) : ℕ∞) ≤ (MvPolynomial.hasseDeriv α f).orderAt x := by
  rw [MvPolynomial.le_orderAt_iff]
  intro β hβ
  have hβ' : β.degree < m - α.degree := ENat.natCast_lt_natCast.mp hβ
  have hdeg : ((β + α).degree : ℕ∞) < (m : ℕ∞) := by
    rw [map_add]
    exact ENat.natCast_lt_natCast.mpr (by omega)
  have hzero := MvPolynomial.le_orderAt_iff.mp hf (β + α) hdeg
  rw [MvPolynomial.coeff_taylor] at hzero ⊢
  have hcomp := LinearMap.congr_fun (MvPolynomial.hasseDeriv_comp (R := R) β α) f
  rw [LinearMap.comp_apply, LinearMap.smul_apply, nsmul_eq_mul] at hcomp
  rw [hcomp, map_mul, hzero, mul_zero]

private lemma line_to_direction_degree_ineq {q k s m : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hk_dvd : q ∣ k) (hm : m = 2 * k - k / q) (hs : s < k) :
    k * q - 1 - s < q * (m - s) := by
  obtain ⟨r, rfl⟩ := hk_dvd
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hk
  have hdiv : q * r / q = r := Nat.mul_div_right r (by omega)
  rw [hdiv] at hm
  subst hm
  have h2qr : r ≤ 2 * (q * r) := by nlinarith
  have hqr_le : q * r ≤ 2 * (q * r) - r := by zify [h2qr]; nlinarith
  have hsm : s ≤ 2 * (q * r) - r := hs.le.trans hqr_le
  have h1 : 1 ≤ q * r * q := by nlinarith
  have hskq : s ≤ q * r * q - 1 := by
    have : q * r ≤ q * r * q := Nat.le_mul_of_pos_right _ (by omega)
    omega
  zify [hsm, hskq, h1, h2qr]
  have hnonneg : (0 : ℤ) ≤ ((q : ℤ) - 1) * ((q : ℤ) * r - 1 - s) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

private lemma le_orderAt_homogeneousComponent_of_line
    {K : Type*} [Field K] [Fintype K] {n k m d : ℕ}
    (hk : 1 ≤ k) (hk_dvd : Fintype.card K ∣ k) (hm : m = 2 * k - k / Fintype.card K)
    (hkd : k ≤ d) (hd : d ≤ k * Fintype.card K - 1)
    {P : MvPolynomial (Fin n) K} (hP_deg : P.totalDegree ≤ d)
    {a b : Fin n → K} (h_line : ∀ x ∈ affineLine a b, (m : ℕ∞) ≤ P.orderAt x) :
    (k : ℕ∞) ≤ (P.homogeneousComponent d).orderAt b := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [MvPolynomial.le_orderAt_iff]
  intro α hα
  have hα_lt : α.degree < k := ENat.natCast_lt_natCast.mp hα
  have hα_le : α.degree ≤ d := hα_lt.le.trans hkd
  let g : MvPolynomial (Fin n) K := MvPolynomial.hasseDeriv α P
  have hg_deg : g.totalDegree ≤ d - α.degree :=
    (MvPolynomial.totalDegree_hasseDeriv_le α P).trans (Nat.sub_le_sub_right hP_deg α.degree)
  have hg_lt : (g.totalDegree : ℕ∞) < ∑ t : K, g.orderAt (a + t • b) := by
    have hpt : ∀ t : K, ((m - α.degree : ℕ) : ℕ∞) ≤ g.orderAt (a + t • b) := fun t ↦
      orderAt_hasseDeriv_ge (h_line (a + t • b) ⟨t, rfl⟩) α
    have hsum :
        ((Fintype.card K * (m - α.degree) : ℕ) : ℕ∞) ≤ ∑ t : K, g.orderAt (a + t • b) := by
      calc
        ((Fintype.card K * (m - α.degree) : ℕ) : ℕ∞)
          = ∑ _t : K, ((m - α.degree : ℕ) : ℕ∞) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
        _ ≤ ∑ t : K, g.orderAt (a + t • b) := Finset.sum_le_sum fun t _ ↦ hpt t
    have hineq : g.totalDegree < Fintype.card K * (m - α.degree) := by
      have hline := line_to_direction_degree_ineq hq hk hk_dvd hm hα_lt
      omega
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr hineq) hsum
  have hlr : MvPolynomial.lineRestriction a b g = 0 :=
    MvPolynomial.lineRestriction_eq_zero_of_totalDegree_lt_sum_orderAt hg_lt
  have hcoeff := MvPolynomial.coeff_lineRestriction_eq_eval_homogeneousComponent a b hg_deg
  rw [hlr, Polynomial.coeff_zero, MvPolynomial.homogeneousComponent_hasseDeriv hα_le] at hcoeff
  rw [MvPolynomial.coeff_taylor]
  exact hcoeff.symm

/-- **Dvir–Kopparty–Saraf–Sudan line-to-direction lemma**: over a finite field `K`, if `k` is a
multiple of `q = Fintype.card K`, `m = 2 * k - k / q`, and a homogeneous polynomial `f` of degree
`k * q - 1` vanishes to order at least `m` at every point of an affine line `affineLine a b`, then
`f` vanishes to order at least `k` at the direction vector `b`. -/
theorem homogeneous_le_orderAt_direction_of_line
    {K : Type*} [Field K] [Fintype K] {n k m : ℕ}
    (hk_dvd : Fintype.card K ∣ k) (hm : m = 2 * k - k / Fintype.card K)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous (k * Fintype.card K - 1))
    {a b : Fin n → K} (h_line : ∀ x ∈ affineLine a b, (m : ℕ∞) ≤ f.orderAt x) :
    (k : ℕ∞) ≤ f.orderAt b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact zero_le
  · have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hmul : 2 * k ≤ k * Fintype.card K := by
      rw [mul_comm k (Fintype.card K)]
      exact Nat.mul_le_mul_right k hq
    have hkd : k ≤ k * Fintype.card K - 1 := by omega
    have heq : f.homogeneousComponent (k * Fintype.card K - 1) = f :=
      MvPolynomial.homogeneousComponent_eq_self hf
    rw [← heq]
    exact le_orderAt_homogeneousComponent_of_line hk hk_dvd hm hkd le_rfl hf.totalDegree_le h_line

/-- **Dvir–Kopparty–Saraf–Sudan finite-degree Kakeya bound**: for any Kakeya set
`S : Finset (Fin n → K)` in positive dimension `1 ≤ n` over a finite field `K`, and any positive
multiple `k` of `q = Fintype.card K`,
`((k * q - 1 + n).choose n : ℝ) ≤ (S.card : ℝ) * ((2 * k - k / q + n - 1).choose n : ℝ)`. -/
theorem card_mul_choose_ge_choose_of_isKakeyaSet
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n → K)} (hS : IsKakeyaSet (S : Set (Fin n → K)))
    {k : ℕ} (hk : 1 ≤ k) (hk_dvd : Fintype.card K ∣ k) :
    ((k * Fintype.card K - 1 + n).choose n : ℝ) ≤
      (S.card : ℝ) * ((2 * k - k / Fintype.card K + n - 1).choose n : ℝ) := by
  by_contra! hlt
  set q := Fintype.card K
  set m := 2 * k - k / q
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcount : ∑ _x ∈ S, (m + n - 1).choose n < (k * q - 1 + n).choose n := by
    have hlt' : S.card * (m + n - 1).choose n < (k * q - 1 + n).choose n := by exact_mod_cast hlt
    simpa [Finset.sum_const, smul_eq_mul] using hlt'
  obtain ⟨P, hP0, hPdeg, hPord⟩ :=
    MvPolynomial.exists_ne_zero_totalDegree_le_orderAt_fin hn S (fun _ ↦ m) hcount
  obtain ⟨a₀, ha₀⟩ := nonempty_of_isKakeyaSet hn hS
  have ha₀' : a₀ ∈ S := Finset.mem_coe.mp ha₀
  have hm_le_d : m ≤ P.totalDegree := by
    have h1 : (m : ℕ∞) ≤ (P.totalDegree : ℕ∞) :=
      (hPord a₀ ha₀').trans (MvPolynomial.orderAt_le_totalDegree hP0 a₀)
    exact ENat.natCast_le_natCast.mp h1
  have hk_le_m : k ≤ m := by
    have : k / q ≤ k := Nat.div_le_self k q
    omega
  set d := P.totalDegree
  let Q : MvPolynomial (Fin n) K := P.homogeneousComponent d
  have hQ0 : Q ≠ 0 := MvPolynomial.homogeneousComponent_totalDegree_ne_zero P hP0
  have hQ_deg : Q.totalDegree ≤ d :=
    (MvPolynomial.homogeneousComponent_isHomogeneous d P).totalDegree_le
  have hQ_ord : ∀ b : Fin n → K, (k : ℕ∞) ≤ Q.orderAt b := by
    intro b
    have hex : ∃ a : Fin n → K, affineLine a b ⊆ (S : Set (Fin n → K)) := by
      by_cases hb : b = 0
      · subst hb
        refine ⟨a₀, fun x hx ↦ ?_⟩
        obtain ⟨t, rfl⟩ := (mem_affineLine_iff a₀ 0 x).mp hx
        simpa using ha₀
      · exact hS b hb
    obtain ⟨a, ha⟩ := hex
    exact le_orderAt_homogeneousComponent_of_line hk hk_dvd rfl (hk_le_m.trans hm_le_d) hPdeg
      le_rfl fun x hx ↦ hPord x (Finset.mem_coe.mp (ha hx))
  have hsum_ge : q ^ n * k ≤ ∑ b : Fin n → K, (Q.orderAt b).toNat := by
    have hpt (b : Fin n → K) : k ≤ (Q.orderAt b).toNat := by
      have hcoe : ((Q.orderAt b).toNat : ℕ∞) = Q.orderAt b :=
        ENat.natCast_toNat (MvPolynomial.orderAt_eq_top_iff.not.mpr hQ0)
      exact ENat.natCast_le_natCast.mp (hcoe.symm ▸ hQ_ord b)
    calc
      q ^ n * k = ∑ _b : Fin n → K, k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ b : Fin n → K, (Q.orderAt b).toNat := Finset.sum_le_sum fun b _ ↦ hpt b
  have hsz := MvPolynomial.sum_univ_toNat_orderAt_le_totalDegree_mul_pow hQ0
  rw [Fintype.card_fin] at hsz
  have hbound : q ^ n * k ≤ (k * q - 1) * q ^ (n - 1) :=
    hsum_ge.trans (hsz.trans (Nat.mul_le_mul_right _ (hQ_deg.trans hPdeg)))
  have hpow : q ^ n = q * q ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
  have hpow_pos : 0 < q ^ (n - 1) := pow_pos (by omega) (n - 1)
  have hbound' : (k * q) * q ^ (n - 1) ≤ (k * q - 1) * q ^ (n - 1) := by
    calc
      (k * q) * q ^ (n - 1) = q * q ^ (n - 1) * k := by ring
      _ = q ^ n * k := by rw [← hpow]
      _ ≤ (k * q - 1) * q ^ (n - 1) := hbound
  have hbad : k * q ≤ k * q - 1 := Nat.le_of_mul_le_mul_right hbound' hpow_pos
  have hk_pos : 1 ≤ k * q := Nat.mul_pos hk (by omega)
  omega

private lemma factorial_mul_choose_add_sub_one (A n : ℕ) :
    ((Nat.factorial n : ℕ) : ℝ) * ((A + n - 1).choose n : ℝ) =
      ∏ j ∈ Finset.range n, ((A : ℝ) + j) := by
  have hnat : Nat.factorial n * (A + n - 1).choose n = ∏ j ∈ Finset.range n, (A + j) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have h1 : ∏ i ∈ Finset.range n, (A + n - 1 - i) =
        ∏ i ∈ Finset.range n, (A + (n - 1 - i)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      omega
    rw [h1, Finset.prod_range_reflect (fun j ↦ A + j) n]
  exact_mod_cast hnat

private lemma tendsto_prod_range_add_div (c : ℝ) (n : ℕ) :
    Filter.Tendsto (fun t : ℕ ↦ ∏ j ∈ Finset.range n, (c + (j : ℝ) / t))
      Filter.atTop (𝓝 (c ^ n)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.prod_range_succ, pow_succ]
    refine ih.mul ?_
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- **Dvir–Kopparty–Saraf–Sudan finite-field Kakeya theorem**: for every Kakeya set
`S : Finset (Fin n → K)` in positive dimension `1 ≤ n` over a finite field `K`,
`(|K| : ℝ) ^ n / (2 - 1 / (|K| : ℝ)) ^ n ≤ (S.card : ℝ)`. -/
theorem card_ge_of_isKakeyaSet
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n → K)} (hS : IsKakeyaSet (S : Set (Fin n → K))) :
    (Fintype.card K : ℝ) ^ n / (2 - 1 / (Fintype.card K : ℝ)) ^ n ≤ (S.card : ℝ) := by
  set q : ℕ := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqR : (0 : ℝ) < q := by positivity
  have hbound :
      ∀ t : ℕ, 1 ≤ t →
        ∏ j ∈ Finset.range n, ((q : ℝ) ^ 2 + (j : ℝ) / t) ≤
          (S.card : ℝ) * ∏ j ∈ Finset.range n, (2 * (q : ℝ) - 1 + (j : ℝ) / t) := by
    intro t ht
    have htR : (0 : ℝ) < t := by positivity
    have hbase := card_mul_choose_ge_choose_of_isKakeyaSet hn hS (k := t * q)
      (Nat.mul_pos ht (by omega)) (dvd_mul_left q t)
    have h1 : t * q * q - 1 + n = t * q ^ 2 + n - 1 := by
      have htq2 : 1 ≤ t * q ^ 2 := Nat.mul_pos ht (pow_pos (by omega) 2)
      rw [mul_assoc, ← sq]
      omega
    have h2 : 2 * (t * q) - t * q / q + n - 1 = t * (2 * q - 1) + n - 1 := by
      rw [Nat.mul_div_left t (by omega)]
      have hle : t ≤ 2 * (t * q) := by nlinarith
      have hmul : t * (2 * q - 1) = 2 * (t * q) - t := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        ring_nf
      omega
    rw [h1, h2] at hbase
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
    have hmul_fac := mul_le_mul_of_nonneg_left hbase hfac.le
    rw [factorial_mul_choose_add_sub_one] at hmul_fac
    rw [mul_left_comm, factorial_mul_choose_add_sub_one] at hmul_fac
    have hdiv := div_le_div_of_nonneg_right hmul_fac (pow_nonneg htR.le n)
    have hprod_div (A : ℕ) :
        (∏ j ∈ Finset.range n, ((A : ℝ) + j)) / (t : ℝ) ^ n =
          ∏ j ∈ Finset.range n, ((A : ℝ) / t + (j : ℝ) / t) := by
      have hden : (t : ℝ) ^ n = ∏ _j ∈ Finset.range n, (t : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hden, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [add_div]
    rw [hprod_div, mul_div_assoc, hprod_div] at hdiv
    have hA1 : ((t * q ^ 2 : ℕ) : ℝ) / t = (q : ℝ) ^ 2 := by
      push_cast
      field_simp [htR.ne']
    have hA2 : ((t * (2 * q - 1) : ℕ) : ℝ) / t = 2 * (q : ℝ) - 1 := by
      have : 1 ≤ 2 * q := by omega
      push_cast [this]
      field_simp [htR.ne']
    simpa only [hA1, hA2] using hdiv
  have hlim_lhs :
      Filter.Tendsto
        (fun t : ℕ ↦ ∏ j ∈ Finset.range n, ((q : ℝ) ^ 2 + (j : ℝ) / t))
        Filter.atTop (𝓝 (((q : ℝ) ^ 2) ^ n)) :=
    tendsto_prod_range_add_div ((q : ℝ) ^ 2) n
  have hlim_rhs :
      Filter.Tendsto
        (fun t : ℕ ↦ (S.card : ℝ) * ∏ j ∈ Finset.range n, (2 * (q : ℝ) - 1 + (j : ℝ) / t))
        Filter.atTop (𝓝 ((S.card : ℝ) * (2 * (q : ℝ) - 1) ^ n)) :=
    tendsto_const_nhds.mul (tendsto_prod_range_add_div (2 * (q : ℝ) - 1) n)
  have hmain : ((q : ℝ) ^ 2) ^ n ≤ (S.card : ℝ) * (2 * (q : ℝ) - 1) ^ n :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
  have hden : 0 < (2 - 1 / (q : ℝ)) ^ n := by
    have hpos : 0 < 2 - 1 / (q : ℝ) := by
      have h1 : 1 / (q : ℝ) < 1 := by
        rw [div_lt_one hqR]
        exact_mod_cast hq
      linarith
    exact pow_pos hpos n
  rw [div_le_iff₀ hden]
  calc
    (q : ℝ) ^ n = ((q : ℝ) ^ 2) ^ n / (q : ℝ) ^ n := by
      rw [← pow_mul, mul_comm 2 n, pow_mul, sq, mul_div_cancel_right₀ _ (pow_ne_zero n hqR.ne')]
    _ ≤ ((S.card : ℝ) * (2 * (q : ℝ) - 1) ^ n) / (q : ℝ) ^ n :=
      div_le_div_of_nonneg_right hmain (pow_nonneg hqR.le n)
    _ = (S.card : ℝ) * (2 - 1 / (q : ℝ)) ^ n := by
      rw [mul_div_assoc, ← div_pow, sub_div, mul_div_cancel_right₀ _ hqR.ne']

end DvirKoppartySarafSudan

section SarafSudanConstruction

/-- The Saraf–Sudan / Mockenhaupt–Tao Kakeya subset of `Fin n → ZMod p`: for `p = 2` (or
`n = 0`) this is the full space `Finset.univ`, while for `p ≥ 3` and `n ≥ 1` it consists of all
vectors `x` with either `x_{n - 1} = 0` or `x_i + x_{n - 1}^2` a square in `ZMod p` for every
`i < n - 1`. (Returns `∅` when `p = 0`.) -/
def sarafSudanSet (p n : ℕ) : Finset (Fin n → ZMod p) :=
  if hp0 : p = 0 then ∅
  else
    let _ : NeZero p := ⟨hp0⟩
    let _ : DecidablePred (IsSquare : ZMod p → Prop) :=
      fun a ↦ decidable_of_iff (∃ r : ZMod p, a = r * r) Iff.rfl
    if h : p = 2 ∨ n = 0 then Finset.univ
    else
      Finset.univ.filter fun x ↦
        x ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun hn ↦ h (Or.inr hn)) zero_lt_one⟩ = 0 ∨
          ∀ i : Fin (n - 1),
            IsSquare (x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ +
              x ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun hn ↦ h (Or.inr hn)) zero_lt_one⟩ ^ 2)

/-- Definitional unfolding of `Kakeya.sarafSudanSet`. -/
theorem sarafSudanSet_def (p n : ℕ) :
    sarafSudanSet p n =
      if hp0 : p = 0 then ∅
      else
        let _ : NeZero p := ⟨hp0⟩
        let _ : DecidablePred (IsSquare : ZMod p → Prop) :=
          fun a ↦ decidable_of_iff (∃ r : ZMod p, a = r * r) Iff.rfl
        if h : p = 2 ∨ n = 0 then Finset.univ
        else
          Finset.univ.filter fun x ↦
            x ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun hn ↦ h (Or.inr hn)) zero_lt_one⟩ = 0 ∨
              ∀ i : Fin (n - 1),
                IsSquare (x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ +
                  x ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun hn ↦ h (Or.inr hn)) zero_lt_one⟩
                    ^ 2) := by
  rfl

private lemma isSquare_zmod_two (a : ZMod 2) : IsSquare a := by
  fin_cases a
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Membership characterization for `Kakeya.sarafSudanSet p n` when `p` is prime and `1 ≤ n`. -/
@[simp, grind =]
theorem mem_sarafSudanSet_iff {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (x : Fin n → ZMod p) :
    x ∈ sarafSudanSet p n ↔
      x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 ∨
        ∀ i : Fin (n - 1),
          IsSquare (x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ +
            x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ^ 2) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn0 : n ≠ 0 := by omega
  rw [sarafSudanSet_def, dite_eq_right hp0]
  by_cases hp2 : p = 2
  · subst hp2
    rw [dite_eq_left (Or.inl rfl)]
    simp [isSquare_zmod_two]
  · rw [dite_eq_right (by simp [hp2, hn0])]
    simp

/-- For every prime `p` and dimension `1 ≤ n`, `Kakeya.sarafSudanSet p n` is a Kakeya set in
`Fin n → ZMod p`. -/
theorem isKakeyaSet_sarafSudanSet {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    IsKakeyaSet (sarafSudanSet p n : Set (Fin n → ZMod p)) := by
  intro b _hb
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨0, fun x _ ↦ Finset.mem_coe.mpr ?_⟩
    rw [mem_sarafSudanSet_iff hn]
    exact Or.inr fun _ ↦ isSquare_zmod_two _
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h20
      have hp_prime : p.Prime := Fact.out
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have h2le : 2 ≤ p := hp_prime.two_le
      omega
    set last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    by_cases hlast : b last = 0
    · refine ⟨0, fun x hx ↦ Finset.mem_coe.mpr ?_⟩
      obtain ⟨t, rfl⟩ := (mem_affineLine_iff 0 b x).mp hx
      rw [mem_sarafSudanSet_iff hn]
      left
      simp [last, hlast]
    · set c : ZMod p := b last
      let a : Fin n → ZMod p := fun j ↦
        if hj : j.val < n - 1 then (b j * c⁻¹ * (2 : ZMod p)⁻¹) ^ 2 else 0
      have ha_last : a last = 0 := by
        have hnot : ¬ (last.val < n - 1) := by simp [last]
        simp [a, hnot]
      refine ⟨a, fun x hx ↦ Finset.mem_coe.mpr ?_⟩
      obtain ⟨t, rfl⟩ := (mem_affineLine_iff a b x).mp hx
      rw [mem_sarafSudanSet_iff hn]
      right
      intro i
      let idx : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
      have hidx : idx.val < n - 1 := i.isLt
      have ha_idx : a idx = (b idx * c⁻¹ * (2 : ZMod p)⁻¹) ^ 2 := by
        simp [a, hidx]
      let u : ZMod p := b idx * c⁻¹ * (2 : ZMod p)⁻¹
      have hbu : b idx = 2 * c * u := by
        dsimp [u]
        calc
          b idx = b idx * (c⁻¹ * c) * ((2 : ZMod p)⁻¹ * 2) := by
            rw [inv_mul_cancel₀ hlast, inv_mul_cancel₀ h2ne, mul_one, mul_one]
          _ = 2 * c * (b idx * c⁻¹ * (2 : ZMod p)⁻¹) := by ring
      refine ⟨u + t * c, ?_⟩
      change a idx + t * b idx + (a last + t * b last) ^ 2 = (u + t * c) * (u + t * c)
      rw [ha_idx, ha_last]
      change u ^ 2 + t * b idx + (0 + t * c) ^ 2 = (u + t * c) * (u + t * c)
      rw [hbu]
      ring

private lemma two_mul_card_isSquare_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * (Finset.univ.filter fun a : ZMod p ↦ IsSquare a).card = p + 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  let _ : NeZero p := ⟨hp0⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h20
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2le : 2 ≤ p := hp_prime.two_le
    omega
  let sqFin : Finset (ZMod p) := Finset.univ.image fun z : ZMod p ↦ z * z
  have hsq_eq : (Finset.univ.filter fun a : ZMod p ↦ IsSquare a) = sqFin := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, sqFin]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩
  rw [hsq_eq]
  have h0_mem : (0 : ZMod p) ∈ sqFin := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, zero_mul 0⟩
  have hmaps : ∀ z ∈ (Finset.univ : Finset (ZMod p)).erase 0, z * z ∈ sqFin.erase 0 := by
    intro z hz
    rw [Finset.mem_erase] at hz ⊢
    exact ⟨mul_ne_zero hz.1 hz.1, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩
  have hfib_card :
      ∀ y ∈ sqFin.erase 0,
        ({z ∈ (Finset.univ : Finset (ZMod p)).erase 0 | z * z = y}).card = 2 := by
    intro y hy
    rw [Finset.mem_erase, Finset.mem_image] at hy
    obtain ⟨hy0, a, _, rfl⟩ := hy
    have ha0 : a ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
    have hne_neg : a ≠ -a := by
      intro heq
      have h2a : (2 : ZMod p) * a = 0 := by
        calc
          (2 : ZMod p) * a = a + a := two_mul a
          _ = a + -a := by nth_rw 2 [heq]
          _ = 0 := add_neg_cancel a
      exact (mul_eq_zero.mp h2a).elim h2ne ha0
    have hset :
        {z ∈ (Finset.univ : Finset (ZMod p)).erase 0 | z * z = a * a} = {a, -a} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hzz⟩
        have hfac : (z - a) * (z + a) = 0 := by
          calc
            (z - a) * (z + a) = z * z - a * a := by ring
            _ = 0 := sub_eq_zero.mpr hzz
        rcases mul_eq_zero.mp hfac with hza | hza
        · exact Or.inl (sub_eq_zero.mp hza)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hza)
      · rintro (rfl | rfl)
        · exact ⟨ha0, rfl⟩
        · exact ⟨neg_ne_zero.mpr ha0, neg_mul_neg a a⟩
    rw [hset, Finset.card_pair hne_neg]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hsum2 : (Finset.univ.erase (0 : ZMod p)).card = 2 * (sqFin.erase 0).card := by
    rw [hsum]
    calc
      ∑ y ∈ sqFin.erase 0, ({z ∈ (Finset.univ : Finset (ZMod p)).erase 0 | z * z = y}).card
        = ∑ _y ∈ sqFin.erase 0, 2 := Finset.sum_congr rfl hfib_card
      _ = 2 * (sqFin.erase 0).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
    Finset.card_erase_of_mem h0_mem] at hsum2
  have h1_le_p : 1 ≤ p := hp_prime.one_le
  have h1_le_sq : 1 ≤ sqFin.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  omega

private lemma mul_succ_pow_le_saraf_aux {p : ℕ} (hp : 3 ≤ p) :
    ∀ k : ℕ, (p - 1) * (p + 1) ^ k ≤ p ^ (k + 1) + 2 ^ k * p ^ k
  | 0 => by simp; omega
  | 1 => by
    have hp1 : 1 ≤ p := by omega
    zify [hp1]
    ring_nf at *
    nlinarith
  | k + 2 => by
    have ih := mul_succ_pow_le_saraf_aux hp (k + 1)
    have hpow2 : 2 ≤ 2 ^ (k + 1) := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos k)
    have hstep : (p + 1) * (p + 2 ^ (k + 1)) ≤ p * (p + 2 ^ (k + 2)) := by
      have hdiff : 1 ≤ (p - 1) * (2 ^ (k + 1) - 1) :=
        Nat.mul_pos (by omega) (by omega)
      have hp1 : 1 ≤ p := by omega
      zify [hp1, show 1 ≤ 2 ^ (k + 1) by omega] at hdiff ⊢
      have hpow2' : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
      rw [hpow2']
      nlinarith
    calc
      (p - 1) * (p + 1) ^ (k + 2)
        = (p + 1) * ((p - 1) * (p + 1) ^ (k + 1)) := by rw [pow_succ]; ring
      _ ≤ (p + 1) * (p ^ (k + 2) + 2 ^ (k + 1) * p ^ (k + 1)) :=
          Nat.mul_le_mul_left (p + 1) ih
      _ = p ^ (k + 1) * ((p + 1) * (p + 2 ^ (k + 1))) := by
          rw [pow_succ]
          ring
      _ ≤ p ^ (k + 1) * (p * (p + 2 ^ (k + 2))) :=
          Nat.mul_le_mul_left _ hstep
      _ = p ^ (k + 3) + 2 ^ (k + 2) * p ^ (k + 2) := by
          rw [pow_succ p (k + 1), pow_succ p (k + 2)]
          ring

/-- Cardinality upper bound for `Kakeya.sarafSudanSet`: for every prime `p` and dimension `1 ≤ n`,
`((sarafSudanSet p n).card : ℝ) ≤ (p : ℝ) ^ n / 2 ^ (n - 1) + 2 * (p : ℝ) ^ (n - 1)`. -/
theorem card_sarafSudanSet_le (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    ((sarafSudanSet p n).card : ℝ) ≤
      (p : ℝ) ^ n / 2 ^ (n - 1) + 2 * (p : ℝ) ^ (n - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  let _ : NeZero p := ⟨hp0⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hcard : (sarafSudanSet 2 n).card = 2 ^ n := by
      rw [sarafSudanSet_def, dite_eq_right hp0, dite_eq_left (Or.inl rfl), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [hcard]
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n / 2 ^ (n - 1) := by positivity
    push_cast
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hp3 : 3 ≤ p := by
      have h2le : 2 ≤ p := hp_prime.two_le
      omega
    let _ : DecidablePred (IsSquare : ZMod p → Prop) :=
      fun a ↦ decidable_of_iff (∃ r : ZMod p, a = r * r) Iff.rfl
    let sqFin : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p ↦ IsSquare a
    let T₀ : Finset (Fin (k + 1) → ZMod p) :=
      Finset.univ.filter fun x ↦ x (Fin.last k) = 0
    let T₁ : Finset (Fin (k + 1) → ZMod p) :=
      Finset.univ.filter fun x ↦
        x (Fin.last k) ≠ 0 ∧ ∀ i : Fin k, x i.castSucc + x (Fin.last k) ^ 2 ∈ sqFin
    have hsub : sarafSudanSet p (k + 1) ⊆ T₀ ∪ T₁ := by
      intro x hx
      rw [mem_sarafSudanSet_iff hn] at hx
      rw [Finset.mem_union]
      by_cases h0 : x (Fin.last k) = 0
      · left
        simp [T₀, h0]
      · right
        have hx' : ∀ i : Fin k, IsSquare (x i.castSucc + x (Fin.last k) ^ 2) := by
          rcases hx with hlast | hsq
          · exact False.elim (h0 hlast)
          · intro i
            exact hsq i
        simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h0, fun i ↦ by simpa [sqFin] using hx' i⟩
    have hT₀_card : T₀.card = p ^ k := by
      have hbij : T₀.card = (Finset.univ : Finset (Fin k → ZMod p)).card := by
        refine Finset.card_nbij' Fin.init (fun y ↦ Fin.snoc y 0)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro y _
          simp [T₀]
        · intro x hx
          simp only [T₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          conv_rhs => rw [← Fin.snoc_init_self x, hx]
        · intro y _
          simp
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hT₁_card : T₁.card = sqFin.card ^ k * (p - 1) := by
      let U : Finset ((Fin k → ZMod p) × ZMod p) :=
        Fintype.piFinset (fun _ : Fin k ↦ sqFin) ×ˢ (Finset.univ.erase (0 : ZMod p))
      have hbij : T₁.card = U.card := by
        refine Finset.card_nbij'
          (fun x ↦ (fun i ↦ x i.castSucc + x (Fin.last k) ^ 2, x (Fin.last k)))
          (fun q ↦ Fin.snoc (fun i ↦ q.1 i - q.2 ^ 2) q.2)
          ?_ ?_ ?_ ?_
        · intro x hx
          simp only [T₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [U, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset,
            Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨hx.2, hx.1⟩
        · intro q hq
          simp only [U, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset,
            Finset.mem_erase, Finset.mem_univ, and_true] at hq
          simp only [T₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.snoc_last, Fin.snoc_castSucc, sub_add_cancel]
          exact ⟨hq.2, hq.1⟩
        · intro x _
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp
          · simp
        · intro q _
          exact Prod.ext (funext fun i ↦ by simp) (by simp)
      rw [hbij]
      simp [U, Finset.card_product, Fintype.card_piFinset,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), ZMod.card]
    have hcard_nat : (sarafSudanSet p (k + 1)).card ≤ p ^ k + (p - 1) * sqFin.card ^ k := by
      calc
        (sarafSudanSet p (k + 1)).card
          ≤ (T₀ ∪ T₁).card := Finset.card_le_card hsub
        _ ≤ T₀.card + T₁.card := Finset.card_union_le T₀ T₁
        _ = p ^ k + (p - 1) * sqFin.card ^ k := by rw [hT₀_card, hT₁_card, mul_comm]
    have hsq_count : 2 * sqFin.card = p + 1 := two_mul_card_isSquare_zmod hp2
    have hmul2 : 2 ^ k * ((p - 1) * sqFin.card ^ k) ≤ p ^ (k + 1) + 2 ^ k * p ^ k := by
      calc
        2 ^ k * ((p - 1) * sqFin.card ^ k)
          = (p - 1) * (2 * sqFin.card) ^ k := by rw [mul_pow]; ring
        _ = (p - 1) * (p + 1) ^ k := by rw [hsq_count]
        _ ≤ p ^ (k + 1) + 2 ^ k * p ^ k := mul_succ_pow_le_saraf_aux hp3 k
    have hmul2R :
        ((2 ^ k : ℕ) : ℝ) * (((p - 1) * sqFin.card ^ k : ℕ) : ℝ) ≤
          (p : ℝ) ^ (k + 1) + (2 : ℝ) ^ k * (p : ℝ) ^ k := by
      exact_mod_cast hmul2
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdivR :
        (((p - 1) * sqFin.card ^ k : ℕ) : ℝ) ≤
          (p : ℝ) ^ (k + 1) / 2 ^ k + (p : ℝ) ^ k := by
      refine le_of_mul_le_mul_left ?_ h2k_pos
      calc
        (2 : ℝ) ^ k * (((p - 1) * sqFin.card ^ k : ℕ) : ℝ)
          = ((2 ^ k : ℕ) : ℝ) * (((p - 1) * sqFin.card ^ k : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (p : ℝ) ^ (k + 1) + (2 : ℝ) ^ k * (p : ℝ) ^ k := hmul2R
        _ = (2 : ℝ) ^ k * ((p : ℝ) ^ (k + 1) / 2 ^ k + (p : ℝ) ^ k) := by
          rw [mul_add, mul_div_cancel₀ _ h2k_pos.ne']
    have hcardR : ((sarafSudanSet p (k + 1)).card : ℝ) ≤
        (p : ℝ) ^ k + (((p - 1) * sqFin.card ^ k : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    linarith

/-- **Saraf–Sudan / Mockenhaupt–Tao upper bound**: there exists an absolute constant `C > 1`
(specifically `C = 2`) such that for every prime `p` and dimension `1 ≤ n`, there exists a
Kakeya set `S : Finset (Fin n → ZMod p)` of cardinality at most
`p ^ n / 2 ^ (n - 1) + C * p ^ (n - 1)`. -/
theorem exists_isKakeyaSet_card_le :
    ∃ C : ℝ, 1 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n →
        ∃ S : Finset (Fin n → ZMod p),
          IsKakeyaSet (S : Set (Fin n → ZMod p)) ∧
            (S.card : ℝ) ≤ (p : ℝ) ^ n / 2 ^ (n - 1) + C * (p : ℝ) ^ (n - 1) := by
  refine ⟨2, one_lt_two, fun p _ n hn ↦ ⟨sarafSudanSet p n, isKakeyaSet_sarafSudanSet hn, ?_⟩⟩
  exact card_sarafSudanSet_le p n hn

end SarafSudanConstruction

section Witnesses

/-- **Concrete witness over `ZMod 2` in dimension `2`**: `sarafSudanSet 2 2` is a Kakeya set
of cardinality `4`, satisfying both the DKSS lower bound `4 / (3 / 2)^2 = 16 / 9 ≤ 4` and the
Saraf–Sudan upper bound `4 ≤ 2^2 / 2 + 2 * 2 = 6`. -/
theorem sarafSudanSet_two_two_witness :
    IsKakeyaSet (sarafSudanSet 2 2 : Set (Fin 2 → ZMod 2)) ∧
      (sarafSudanSet 2 2).card = 4 ∧
      (Fintype.card (ZMod 2) : ℝ) ^ 2 / (2 - 1 / (Fintype.card (ZMod 2) : ℝ)) ^ 2 ≤
        ((sarafSudanSet 2 2).card : ℝ) ∧
      ((sarafSudanSet 2 2).card : ℝ) ≤
        (2 : ℝ) ^ 2 / 2 ^ (2 - 1) + 2 * (2 : ℝ) ^ (2 - 1) := by
  have hk : IsKakeyaSet (sarafSudanSet 2 2 : Set (Fin 2 → ZMod 2)) :=
    isKakeyaSet_sarafSudanSet (p := 2) (n := 2) (by decide)
  have hcard : (sarafSudanSet 2 2).card = 4 := by
    rw [sarafSudanSet_def, dite_eq_right (by decide), dite_eq_left (Or.inl rfl),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have hlow := card_ge_of_isKakeyaSet (K := ZMod 2) (n := 2) (by decide) hk
  have hupp := card_sarafSudanSet_le 2 2 (by decide)
  exact ⟨hk, hcard, hlow, hupp⟩

private lemma isSquare_zmod_three_iff (a : ZMod 3) : IsSquare a ↔ a ≠ 2 := by
  change (∃ r : ZMod 3, a = r * r) ↔ a ≠ 2
  revert a
  decide

private lemma card_sarafSudanSet_three_two : (sarafSudanSet 3 2).card = 7 := by
  have heq : sarafSudanSet 3 2 =
      Finset.univ.filter fun x : Fin 2 → ZMod 3 ↦ x 1 = 0 ∨ x 0 + x 1 ^ 2 ≠ 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    ext x
    rw [mem_sarafSudanSet_iff (by decide)]
    simp [isSquare_zmod_three_iff]
  rw [heq]
  decide

/-- **Concrete witness over `ZMod 3` in dimension `2`**: `sarafSudanSet 3 2` is a Kakeya set
of exact cardinality `7 ≤ 8`, satisfying both the DKSS lower bound `9 / (5 / 3)^2 = 81 / 25 ≤ 7`
and the Saraf–Sudan upper bound `7 ≤ 3^2 / 2 + 2 * 3 = 21 / 2`. -/
theorem sarafSudanSet_three_two_witness :
    IsKakeyaSet (sarafSudanSet 3 2 : Set (Fin 2 → ZMod 3)) ∧
      (sarafSudanSet 3 2).card = 7 ∧
      (Fintype.card (ZMod 3) : ℝ) ^ 2 / (2 - 1 / (Fintype.card (ZMod 3) : ℝ)) ^ 2 ≤
        ((sarafSudanSet 3 2).card : ℝ) ∧
      ((sarafSudanSet 3 2).card : ℝ) ≤
        (3 : ℝ) ^ 2 / 2 ^ (2 - 1) + 2 * (3 : ℝ) ^ (2 - 1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hk : IsKakeyaSet (sarafSudanSet 3 2 : Set (Fin 2 → ZMod 3)) :=
    isKakeyaSet_sarafSudanSet (p := 3) (n := 2) (by decide)
  have hcard : (sarafSudanSet 3 2).card = 7 := card_sarafSudanSet_three_two
  have hlow := card_ge_of_isKakeyaSet (K := ZMod 3) (n := 2) (by decide) hk
  have hupp := card_sarafSudanSet_le 3 2 (by decide)
  exact ⟨hk, hcard, hlow, hupp⟩

end Witnesses

end Kakeya
