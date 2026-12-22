module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Composite Multivariate Polynomials, Inner Equivalence, and Coordinate Normalization

This module develops the theory of composite multivariate polynomials, inner polynomial
equivalence, and rational/coordinate normalization lemmas over polynomial rings, formalized under
standard Lean axioms:

1. **Composite polynomials (`MvPolynomial.IsComposite`) and canonical decomposition
   (`MvPolynomial.exists_aeval_not_isComposite`)**: a polynomial $F \in R[\sigma]$ is composite if
   $F = \varphi(\psi)$ for some $\varphi \in R[T]$ with $\deg \varphi \ge 2$ and
   $\psi \in R[\sigma]$. Over any integral domain $R$, every nonconstant $F \in R[\sigma]$
   admits a decomposition $F = \varphi(\psi)$ with $\psi$ non-composite and
   $1 \le \deg \varphi, \deg \psi \le \deg F$.
2. **Inner polynomial equivalence (`MvPolynomial.IsInnerEquivalent`)**: two polynomials
   $F_1, F_2 \in R[\sigma]$ are inner-equivalent if $F_1 = \varphi_1(\psi)$ and
   $F_2 = \varphi_2(\psi)$ for a common inner polynomial $\psi \in R[\sigma]$ and univariate
   polynomials $\varphi_1, \varphi_2 \in R[T]$.
3. **Coordinate normalization and rational function composition**: linear coordinate changes
   making a polynomial monic in $X_0$, irreducibility of $F - T$ over $K(T)$, lifting of
   algebra equivalences along scalar extensions, and extraction of polynomial compositions from
   rational-function specialization identities.

## Main declarations

* `MvPolynomial.IsComposite`, `MvPolynomial.isComposite_def`, `MvPolynomial.isComposite_iff`,
  `MvPolynomial.IsComposite.of_mem_range_C`, `MvPolynomial.totalDegree_pos_of_not_isComposite`,
  `MvPolynomial.IsComposite.map_algEquiv`, `MvPolynomial.isComposite_algEquiv_iff`,
  `MvPolynomial.isComposite_add_C_iff`, `MvPolynomial.isComposite_sub_C_iff`,
  `MvPolynomial.not_isComposite_of_totalDegree_eq_one`,
  `MvPolynomial.isComposite_fin_one_of_two_le_totalDegree`,
  `MvPolynomial.exists_aeval_not_isComposite`.
* `MvPolynomial.IsInnerEquivalent`, `MvPolynomial.isInnerEquivalent_def`,
  `MvPolynomial.isInnerEquivalent_iff`, `MvPolynomial.IsInnerEquivalent.refl`,
  `MvPolynomial.IsInnerEquivalent.symm`, `MvPolynomial.isInnerEquivalent_of_mem_range_C_left`,
  `MvPolynomial.isInnerEquivalent_of_mem_range_C_right`,
  `MvPolynomial.isInnerEquivalent_of_eq_C_mul_add_C`,
  `MvPolynomial.IsInnerEquivalent.aeval_left_right`.
* `MvPolynomial.totalDegree_aeval_eq`, `MvPolynomial.totalDegree_C_mul_of_ne_zero`,
  `MvPolynomial.liftMvAlgEquiv`, `MvPolynomial.liftMvAlgEquiv_map_sub_C`,
  `MvPolynomial.irreducible_of_totalDegree_eq_one_of_field`,
  `MvPolynomial.totalDegree_map_sub_C_eq`, `MvPolynomial.exists_algEquiv_coeff_single_zero_eq_one`,
  `MvPolynomial.irreducible_map_sub_C_X`, `MvPolynomial.exists_poly_comp_of_ratFunc_eval_eq_poly`.

## References

* Hossein Nassajian Mojarrad, Thang Pham, Claudiu Valculescu, Frank de Zeeuw, *Schwartz-Zippel
  bounds for two-dimensional products*, arXiv:1507.08181 (2015) (source licensed under CC BY
  4.0).
-/

public section

open scoped Polynomial

namespace MvPolynomial

/-! ### 1. Composite polynomials and inner equivalence -/

section CompositeBasic

/-- A multivariate polynomial `F ∈ R[σ]` is **composite** if `F = φ(ψ)` for some univariate
polynomial `φ ∈ R[T]` of degree at least `2` and some inner polynomial `ψ ∈ R[σ]`. -/
def IsComposite {σ R : Type*} [CommSemiring R] (F : MvPolynomial σ R) : Prop :=
  ∃ (φ : Polynomial R) (ψ : MvPolynomial σ R), 2 ≤ φ.natDegree ∧ F = Polynomial.aeval ψ φ

/-- Definitional characterization of `MvPolynomial.IsComposite`. -/
theorem isComposite_def {σ R : Type*} [CommSemiring R] (F : MvPolynomial σ R) :
    F.IsComposite ↔
      ∃ (φ : Polynomial R) (ψ : MvPolynomial σ R), 2 ≤ φ.natDegree ∧ F = Polynomial.aeval ψ φ :=
  Iff.rfl

@[simp, grind =]
theorem isComposite_iff {σ R : Type*} [CommSemiring R] {F : MvPolynomial σ R} :
    F.IsComposite ↔
      ∃ (φ : Polynomial R) (ψ : MvPolynomial σ R), 2 ≤ φ.natDegree ∧ F = Polynomial.aeval ψ φ :=
  Iff.rfl

/-- Over a nontrivial commutative semiring, every constant multivariate polynomial `C c` is
composite via `φ(T) = T^2 + c` and `ψ = 0`. -/
theorem IsComposite.of_mem_range_C {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {F : MvPolynomial σ R} (hF : F ∈ Set.range C) : F.IsComposite := by
  obtain ⟨c, rfl⟩ := hF
  refine ⟨Polynomial.X ^ 2 + Polynomial.C c, 0, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  · simp [algebraMap_eq]

/-- Over a nontrivial commutative semiring, every non-composite multivariate polynomial has
positive total degree. -/
theorem totalDegree_pos_of_not_isComposite {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {F : MvPolynomial σ R} (hF : ¬ F.IsComposite) : 0 < F.totalDegree := by
  by_contra hle
  have h0 : F.totalDegree = 0 := by omega
  have hC : F ∈ Set.range C := ⟨F.coeff 0, (totalDegree_eq_zero_iff_eq_C.mp h0).symm⟩
  exact hF (.of_mem_range_C hC)

/-- Applying an `R`-algebra equivalence between multivariate polynomial rings preserves
compositeness. -/
theorem IsComposite.map_algEquiv {σ τ R : Type*} [CommSemiring R]
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R) {F : MvPolynomial σ R}
    (hF : F.IsComposite) : (e F).IsComposite := by
  obtain ⟨φ, ψ, hφ, rfl⟩ := hF
  exact ⟨φ, e ψ, hφ, (Polynomial.aeval_algHom_apply e.toAlgHom ψ φ).symm⟩

/-- Compositeness is invariant under `R`-algebra automorphisms and equivalences of multivariate
polynomial rings. -/
theorem isComposite_algEquiv_iff {σ τ R : Type*} [CommSemiring R]
    (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R) {F : MvPolynomial σ R} :
    (e F).IsComposite ↔ F.IsComposite :=
  ⟨fun h ↦ by simpa using h.map_algEquiv e.symm, fun h ↦ h.map_algEquiv e⟩

/-- Adding a constant preserves compositeness. -/
theorem isComposite_add_C_iff {σ R : Type*} [CommRing R] {F : MvPolynomial σ R} (a : R) :
    (F + C a).IsComposite ↔ F.IsComposite := by
  constructor
  · rintro ⟨φ, ψ, hφ, hEq⟩
    refine ⟨φ - Polynomial.C a, ψ, ?_, ?_⟩
    · have hdeg : (φ - Polynomial.C a).natDegree = φ.natDegree := by
        rw [sub_eq_add_neg, ← map_neg Polynomial.C a, Polynomial.natDegree_add_C]
      omega
    · rw [map_sub, Polynomial.aeval_C, algebraMap_eq, ← hEq, add_sub_cancel_right]
  · rintro ⟨φ, ψ, hφ, rfl⟩
    refine ⟨φ + Polynomial.C a, ψ, ?_, ?_⟩
    · rw [Polynomial.natDegree_add_C]; exact hφ
    · rw [map_add, Polynomial.aeval_C, algebraMap_eq]

/-- Subtracting a constant preserves compositeness. -/
theorem isComposite_sub_C_iff {σ R : Type*} [CommRing R] {F : MvPolynomial σ R} (a : R) :
    (F - C a).IsComposite ↔ F.IsComposite := by
  rw [sub_eq_add_neg, ← map_neg C a, isComposite_add_C_iff]

private lemma totalDegree_pow_of_isDomain {σ R : Type*} [CommRing R] [IsDomain R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) (k : ℕ) :
    (p ^ k).totalDegree = k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hp) hp, ih]
    ring

/-- Over an integral domain `R`, multiplying a nonzero polynomial by a nonzero constant preserves
its total degree. -/
theorem totalDegree_C_mul_of_ne_zero {σ R : Type*} [CommRing R] [IsDomain R]
    {c : R} (hc : c ≠ 0) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    (C c * p).totalDegree = p.totalDegree := by
  have hCc : (C c : MvPolynomial σ R) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : MvPolynomial σ R ↦ q.coeff 0) h0
    simp [hc] at hcoeff
  rw [totalDegree_mul_of_isDomain hCc hp, totalDegree_C, zero_add]

/-- Over an integral domain `R`, the total degree of `φ(ψ)` equals `φ.natDegree * ψ.totalDegree`
whenever `φ ≠ 0` and `1 ≤ ψ.totalDegree`. -/
theorem totalDegree_aeval_eq {σ R : Type*} [CommRing R] [IsDomain R]
    {ψ : MvPolynomial σ R} (hψ : 1 ≤ ψ.totalDegree) {φ : Polynomial R} (hφ : φ ≠ 0) :
    (Polynomial.aeval ψ φ).totalDegree = φ.natDegree * ψ.totalDegree := by
  have hψ_ne : ψ ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hψ; omega
  rcases eq_or_ne φ.natDegree 0 with hdeg0 | hdeg_pos
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.aeval_C, algebraMap_eq,
      totalDegree_C, Polynomial.natDegree_C, zero_mul]
  · have hpos : 1 ≤ φ.natDegree := Nat.pos_of_ne_zero hdeg_pos
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow φ]
    rw [Finset.sum_range_succ, map_add, map_sum]
    set low : MvPolynomial σ R := ∑ i ∈ Finset.range φ.natDegree,
      Polynomial.aeval ψ (Polynomial.C (φ.coeff i) * Polynomial.X ^ i)
    set top : MvPolynomial σ R :=
      Polynomial.aeval ψ (Polynomial.C (φ.coeff φ.natDegree) * Polynomial.X ^ φ.natDegree)
    have htop_eq : top = C φ.leadingCoeff * ψ ^ φ.natDegree := by
      dsimp only [top]
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
        Polynomial.coeff_natDegree]
    have htop_deg : top.totalDegree = φ.natDegree * ψ.totalDegree := by
      rw [htop_eq, totalDegree_C_mul_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hφ)
        (pow_ne_zero _ hψ_ne), totalDegree_pow_of_isDomain hψ_ne]
    have hlow_lt : low.totalDegree < top.totalDegree := by
      rw [htop_deg]
      refine (totalDegree_finsetSum _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (by positivity)]
      intro i hi
      rw [Finset.mem_range] at hi
      have hterm : Polynomial.aeval ψ (Polynomial.C (φ.coeff i) * Polynomial.X ^ i) =
          C (φ.coeff i) * ψ ^ i := by
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
      rw [hterm]
      calc (C (φ.coeff i) * ψ ^ i).totalDegree
          ≤ (C (φ.coeff i)).totalDegree + (ψ ^ i).totalDegree := totalDegree_mul _ _
        _ = i * ψ.totalDegree := by
            rw [totalDegree_C, zero_add, totalDegree_pow_of_isDomain hψ_ne]
        _ < φ.natDegree * ψ.totalDegree := Nat.mul_lt_mul_of_pos_right hi hψ
    exact (totalDegree_add_eq_right_of_totalDegree_lt hlow_lt).trans htop_deg

/-- Over an integral domain, no multivariate polynomial of total degree `1` is composite. -/
theorem not_isComposite_of_totalDegree_eq_one {σ R : Type*} [CommRing R] [IsDomain R]
    {F : MvPolynomial σ R} (hF : F.totalDegree = 1) : ¬ F.IsComposite := by
  rintro ⟨φ, ψ, hφ, rfl⟩
  have hφ_ne : φ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hφ; omega
  rcases Nat.eq_zero_or_pos ψ.totalDegree with hψ0 | hψ_pos
  · have hC : ψ = C (ψ.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hψ0
    have haev : Polynomial.aeval ψ φ = C (φ.eval (ψ.coeff 0)) := by
      conv_lhs => rw [hC]
      rw [Polynomial.aeval_def, ← algebraMap_eq, Polynomial.eval₂_at_apply, algebraMap_eq]
    rw [haev, totalDegree_C] at hF
    omega
  · rw [totalDegree_aeval_eq hψ_pos hφ_ne] at hF
    nlinarith

/-- Every univariate polynomial of total degree at least `2` in `MvPolynomial (Fin 1) R` is
composite. -/
theorem isComposite_fin_one_of_two_le_totalDegree {R : Type*} [CommSemiring R]
    {F : MvPolynomial (Fin 1) R} (hF : 2 ≤ F.totalDegree) : F.IsComposite := by
  let φ : Polynomial R := eval₂ Polynomial.C (fun _ ↦ Polynomial.X) F
  have hF_eq : F = Polynomial.aeval (X 0) φ := by
    change F = (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R)).toRingHom φ
    dsimp only [φ]
    rw [hom_eval₂]
    conv_lhs => rw [← eval₂_eta F]
    congr 1
    · ext c; simp
    · ext i; fin_cases i; simp
  refine ⟨φ, X 0, ?_, hF_eq⟩
  have hle : F.totalDegree ≤ φ.natDegree := by
    rw [hF_eq, Polynomial.aeval_eq_sum_range]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    rw [Algebra.smul_def, algebraMap_eq]
    calc (C (φ.coeff k) * (X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ k).totalDegree
        ≤ (C (φ.coeff k) : MvPolynomial (Fin 1) R).totalDegree +
            ((X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ k).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 0 + k * (X (0 : Fin 1) : MvPolynomial (Fin 1) R).totalDegree := by
          rw [totalDegree_C]
          exact Nat.add_le_add_left (totalDegree_pow _ _) 0
      _ ≤ k * 1 := by
          rw [zero_add]
          exact Nat.mul_le_mul_left k (by
            classical
            rw [totalDegree]
            refine Finset.sup_le fun s hs ↦ ?_
            rw [X, support_monomial] at hs
            split_ifs at hs with h10
            · simp at hs
            · simp only [Finset.mem_singleton] at hs
              subst hs
              simp)
      _ ≤ φ.natDegree := by omega
  omega

/-- **Canonical non-composite decomposition**: over an integral domain `R`, every nonconstant
multivariate polynomial `F ∈ R[σ]` (`F ∉ Set.range C`) can be written as `F = φ(ψ)` for a
univariate polynomial `φ ∈ R[T]` and a non-composite inner polynomial `ψ ∈ R[σ]` satisfying
`1 ≤ φ.natDegree ≤ F.totalDegree` and `1 ≤ ψ.totalDegree ≤ F.totalDegree`. -/
theorem exists_aeval_not_isComposite {σ R : Type*} [CommRing R] [IsDomain R]
    {F : MvPolynomial σ R} (hF : F ∉ Set.range C) :
    ∃ (φ : Polynomial R) (ψ : MvPolynomial σ R),
      1 ≤ φ.natDegree ∧
      φ.natDegree ≤ F.totalDegree ∧
      ¬ ψ.IsComposite ∧
      1 ≤ ψ.totalDegree ∧
      ψ.totalDegree ≤ F.totalDegree ∧
      F = Polynomial.aeval ψ φ := by
  suffices ∀ d : ℕ, ∀ G : MvPolynomial σ R, G.totalDegree = d → G ∉ Set.range C →
      ∃ (φ : Polynomial R) (ψ : MvPolynomial σ R),
        1 ≤ φ.natDegree ∧ φ.natDegree ≤ G.totalDegree ∧
        ¬ ψ.IsComposite ∧ 1 ≤ ψ.totalDegree ∧ ψ.totalDegree ≤ G.totalDegree ∧
        G = Polynomial.aeval ψ φ from
    this F.totalDegree F rfl hF
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro G hG_deg hG_nc
    have hd_pos : 1 ≤ G.totalDegree := by
      by_contra h0
      have hz : G.totalDegree = 0 := by omega
      exact hG_nc ⟨G.coeff 0, (totalDegree_eq_zero_iff_eq_C.mp hz).symm⟩
    by_cases hG_comp : G.IsComposite
    · obtain ⟨φ₀, ψ₀, hφ₀_deg, hG_eq⟩ := hG_comp
      have hφ₀_ne : φ₀ ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hφ₀_deg; omega
      have hψ₀_nc : ψ₀ ∉ Set.range C := by
        rintro ⟨c, rfl⟩
        apply hG_nc
        refine ⟨φ₀.eval c, ?_⟩
        rw [hG_eq, Polynomial.aeval_def, ← algebraMap_eq, Polynomial.eval₂_at_apply, algebraMap_eq]
      have hψ₀_pos : 1 ≤ ψ₀.totalDegree := by
        by_contra h0
        have hz : ψ₀.totalDegree = 0 := by omega
        exact hψ₀_nc ⟨ψ₀.coeff 0, (totalDegree_eq_zero_iff_eq_C.mp hz).symm⟩
      have hprod_deg : G.totalDegree = φ₀.natDegree * ψ₀.totalDegree := by
        rw [hG_eq, totalDegree_aeval_eq hψ₀_pos hφ₀_ne]
      have hψ₀_lt : ψ₀.totalDegree < d := by
        rw [← hG_deg, hprod_deg]
        nlinarith
      obtain ⟨φ₁, ψ, _, _, hψ_ncomp, hψ_pos, _, hψ₀_eq⟩ :=
        ih ψ₀.totalDegree hψ₀_lt ψ₀ rfl hψ₀_nc
      let φ : Polynomial R := φ₀.comp φ₁
      have hφ_eq : G = Polynomial.aeval ψ φ := by
        rw [hG_eq, hψ₀_eq, Polynomial.aeval_comp]
      have hφ_ne : φ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hφ_eq
        exact hG_nc ⟨0, by simp [hφ_eq]⟩
      have hG_deg' : G.totalDegree = φ.natDegree * ψ.totalDegree := by
        rw [hφ_eq, totalDegree_aeval_eq hψ_pos hφ_ne]
      have hφ_pos : 1 ≤ φ.natDegree := by
        by_contra h0
        have hz : φ.natDegree = 0 := by omega
        rw [hz, zero_mul] at hG_deg'
        omega
      refine ⟨φ, ψ, hφ_pos, ?_, hψ_ncomp, hψ_pos, ?_, hφ_eq⟩
      · rw [hG_deg']; exact Nat.le_mul_of_pos_right _ hψ_pos
      · rw [hG_deg']; exact Nat.le_mul_of_pos_left _ hφ_pos
    · exact ⟨Polynomial.X, G, by simp, by simpa using hd_pos, hG_comp, hd_pos, le_rfl, by simp⟩

/-- Two multivariate polynomials `F₁, F₂ ∈ R[σ]` are **inner-equivalent** if there exist univariate
polynomials `φ₁, φ₂ ∈ R[T]` and a common inner polynomial `ψ ∈ R[σ]` such that
`F₁ = φ₁(ψ)` and `F₂ = φ₂(ψ)`. -/
def IsInnerEquivalent {σ R : Type*} [CommSemiring R] (F₁ F₂ : MvPolynomial σ R) : Prop :=
  ∃ (φ₁ φ₂ : Polynomial R) (ψ : MvPolynomial σ R),
    F₁ = Polynomial.aeval ψ φ₁ ∧ F₂ = Polynomial.aeval ψ φ₂

/-- Definitional characterization of `MvPolynomial.IsInnerEquivalent`. -/
theorem isInnerEquivalent_def {σ R : Type*} [CommSemiring R] (F₁ F₂ : MvPolynomial σ R) :
    F₁.IsInnerEquivalent F₂ ↔
      ∃ (φ₁ φ₂ : Polynomial R) (ψ : MvPolynomial σ R),
        F₁ = Polynomial.aeval ψ φ₁ ∧ F₂ = Polynomial.aeval ψ φ₂ :=
  Iff.rfl

@[simp, grind =]
theorem isInnerEquivalent_iff {σ R : Type*} [CommSemiring R] {F₁ F₂ : MvPolynomial σ R} :
    F₁.IsInnerEquivalent F₂ ↔
      ∃ (φ₁ φ₂ : Polynomial R) (ψ : MvPolynomial σ R),
        F₁ = Polynomial.aeval ψ φ₁ ∧ F₂ = Polynomial.aeval ψ φ₂ :=
  Iff.rfl

/-- Inner polynomial equivalence is reflexive. -/
theorem IsInnerEquivalent.refl {σ R : Type*} [CommSemiring R] (F : MvPolynomial σ R) :
    F.IsInnerEquivalent F :=
  ⟨Polynomial.X, Polynomial.X, F, by simp, by simp⟩

/-- Inner polynomial equivalence is symmetric. -/
theorem IsInnerEquivalent.symm {σ R : Type*} [CommSemiring R] {F₁ F₂ : MvPolynomial σ R}
    (h : F₁.IsInnerEquivalent F₂) : F₂.IsInnerEquivalent F₁ := by
  obtain ⟨φ₁, φ₂, ψ, h₁, h₂⟩ := h
  exact ⟨φ₂, φ₁, ψ, h₂, h₁⟩

/-- Any constant polynomial `F₁ ∈ Set.range C` is inner-equivalent to any polynomial `F₂`. -/
theorem isInnerEquivalent_of_mem_range_C_left {σ R : Type*} [CommSemiring R]
    {F₁ : MvPolynomial σ R} (hF₁ : F₁ ∈ Set.range C) (F₂ : MvPolynomial σ R) :
    F₁.IsInnerEquivalent F₂ := by
  obtain ⟨c, rfl⟩ := hF₁
  exact ⟨Polynomial.C c, Polynomial.X, F₂, by simp [algebraMap_eq], by simp⟩

/-- Any polynomial `F₁` is inner-equivalent to any constant polynomial `F₂ ∈ Set.range C`. -/
theorem isInnerEquivalent_of_mem_range_C_right {σ R : Type*} [CommSemiring R]
    (F₁ : MvPolynomial σ R) {F₂ : MvPolynomial σ R} (hF₂ : F₂ ∈ Set.range C) :
    F₁.IsInnerEquivalent F₂ :=
  (isInnerEquivalent_of_mem_range_C_left hF₂ F₁).symm

/-- Affine-linearly related polynomials `F₁ = C a * F₂ + C b` are inner-equivalent. -/
theorem isInnerEquivalent_of_eq_C_mul_add_C {σ R : Type*} [CommSemiring R]
    {F₁ F₂ : MvPolynomial σ R} {a b : R} (h : F₁ = C a * F₂ + C b) :
    F₁.IsInnerEquivalent F₂ :=
  ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, Polynomial.X, F₂,
    by simp [h, algebraMap_eq], by simp⟩

/-- Composing inner-equivalent polynomials `ψ₁, ψ₂` on the outside with univariate polynomials
`φ₁, φ₂` preserves inner equivalence. -/
theorem IsInnerEquivalent.aeval_left_right {σ R : Type*} [CommSemiring R]
    {ψ₁ ψ₂ : MvPolynomial σ R} (h : ψ₁.IsInnerEquivalent ψ₂) (φ₁ φ₂ : Polynomial R) :
    (Polynomial.aeval ψ₁ φ₁).IsInnerEquivalent (Polynomial.aeval ψ₂ φ₂) := by
  obtain ⟨α₁, α₂, η, rfl, rfl⟩ := h
  exact ⟨φ₁.comp α₁, φ₂.comp α₂, η,
    (Polynomial.aeval_comp (p := φ₁) (q := α₁) (x := η)).symm,
    (Polynomial.aeval_comp (p := φ₂) (q := α₂) (x := η)).symm⟩

end CompositeBasic

/-! ### 2. Coordinate normalization, lifting, and rational specialization -/

section NormalizationAndLuroth

/-- Over an algebraically closed field `K`, any polynomial `F ∈ K[X₀, …, X_m]` of total degree
`d ≥ 1` admits a `K`-algebra automorphism making it monic of total degree `d` in `X₀`. -/
theorem exists_algEquiv_coeff_single_zero_eq_one {K : Type*} [Field K] [IsAlgClosed K]
    {m d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin (m + 1)) K} (hdeg : F.totalDegree = d) :
    ∃ e : MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K,
      (e F).totalDegree = d ∧ (e F).coeff (Finsupp.single 0 d) = 1 := by
  classical
  obtain ⟨s₀, hs₀_mem, hs₀_sup⟩ := Finset.exists_mem_eq_sup F.support
    (support_nonempty.mpr (fun h0 ↦ by rw [h0, totalDegree_zero] at hdeg; omega))
    (fun s ↦ s.sum fun _ k ↦ k)
  have hs₀_deg : (s₀.sum fun _ k ↦ k) = d := hs₀_sup.symm.trans hdeg
  let Fd : MvPolynomial (Fin (m + 1)) K := homogeneousComponent d F
  have hFd_ne : Fd ≠ 0 := fun h0 ↦ by
    have hc : Fd.coeff s₀ = 0 := by simp [h0]
    rw [coeff_homogeneousComponent, show s₀.degree = d from hs₀_deg,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hc
    exact mem_support_iff.mp hs₀_mem hc
  have hv_ex : ∃ v : Fin (m + 1) → K, eval v Fd ≠ 0 := by
    by_contra hall; push Not at hall
    exact hFd_ne (MvPolynomial.funext fun v ↦ by simp [hall v])
  obtain ⟨v, hv⟩ := hv_ex
  obtain ⟨lam, hlam_root⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ d - Polynomial.C (eval v Fd)⁻¹)
    (by rw [Polynomial.degree_X_pow_sub_C hd]; exact ne_of_gt (WithBot.coe_pos.mpr hd))
  have hlam_pow : lam ^ d = (eval v Fd)⁻¹ := sub_eq_zero.mp (by
    simpa [Polynomial.IsRoot.def] using hlam_root)
  let w : Fin (m + 1) → K := lam • v
  have hw_eval : eval w Fd = 1 := by
    rw [(homogeneousComponent_isHomogeneous d F).eval_smul, hlam_pow,
      inv_mul_cancel₀ hv]
  have hw_ne : ∃ i₀ : Fin (m + 1), w i₀ ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hw0 : w = 0 := _root_.funext hall0
    have hev0 : eval 0 Fd = 0 := by
      have h0 := (homogeneousComponent_isHomogeneous d F).eval_smul (0 : K) 0
      rw [zero_smul, zero_pow (by omega), zero_mul] at h0
      exact h0
    rw [hw0, hev0] at hw_eval; exact zero_ne_one hw_eval
  obtain ⟨i₀, hi₀⟩ := hw_ne
  let e₁ : MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
    renameEquiv K (Equiv.swap (0 : Fin (m + 1)) i₀)
  let w₁ : Fin (m + 1) → K := w ∘ Equiv.swap (0 : Fin (m + 1)) i₀
  have hw₁0 : w₁ 0 ≠ 0 := by simpa [w₁] using hi₀
  let τFwd : MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
    aeval (Fin.cases (C (w₁ 0) * X 0) (fun j ↦ X j.succ + C (w₁ j.succ) * X 0))
  let τInv : MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
    aeval (Fin.cases (C (w₁ 0)⁻¹ * X 0) (fun j ↦ X j.succ - C (w₁ j.succ * (w₁ 0)⁻¹) * X 0))
  have hτ_left : τInv.comp τFwd = AlgHom.id K _ := by
    apply algHom_ext; intro i; cases i using Fin.cases with
    | zero =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, τFwd, τInv, aeval_X, Fin.cases_zero,
        map_mul, aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hw₁0, C_1, one_mul]
    | succ j =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, τFwd, τInv, aeval_X, Fin.cases_succ,
        Fin.cases_zero, map_add, map_mul, aeval_C, algebraMap_eq]; ring
  have hτ_right : τFwd.comp τInv = AlgHom.id K _ := by
    apply algHom_ext; intro i; cases i using Fin.cases with
    | zero =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, τFwd, τInv, aeval_X, Fin.cases_zero,
        map_mul, aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hw₁0, C_1, one_mul]
    | succ j =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, τFwd, τInv, aeval_X, Fin.cases_succ,
        Fin.cases_zero, map_sub, map_mul, aeval_C, algebraMap_eq]
      rw [mul_assoc (C (w₁ j.succ)), ← mul_assoc (C (w₁ 0)⁻¹), ← C_mul, inv_mul_cancel₀ hw₁0,
        C_1, one_mul]; ring
  let e := e₁.trans (AlgEquiv.ofAlgHom τFwd τInv hτ_right hτ_left)
  have hle_X (i : Fin (m + 1)) : (X i : MvPolynomial (Fin (m + 1)) K).totalDegree ≤ 1 := by
    rw [totalDegree]; refine Finset.sup_le fun s hs ↦ ?_
    rw [X, support_monomial] at hs; split_ifs at hs
    · simp at hs
    · simp only [Finset.mem_singleton] at hs; subst hs; simp
  have hle_CX (c : K) (i : Fin (m + 1)) :
      (C c * X i : MvPolynomial (Fin (m + 1)) K).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hle_X i)
  have hdeg_fwd (G : MvPolynomial (Fin (m + 1)) K) : (τFwd G).totalDegree ≤ G.totalDegree := by
    simpa using totalDegree_aeval_le (D := 1) G fun i _ ↦
      Fin.cases (hle_CX _ 0)
        (fun j ↦ (totalDegree_add _ _).trans (max_le (hle_X j.succ) (hle_CX _ 0))) i
  have hdeg_inv (G : MvPolynomial (Fin (m + 1)) K) : (τInv G).totalDegree ≤ G.totalDegree := by
    simpa using totalDegree_aeval_le (D := 1) G fun i _ ↦ by
      cases i using Fin.cases with
      | zero => exact hle_CX _ 0
      | succ j =>
        rw [Fin.cases_succ, sub_eq_add_neg]
        exact (totalDegree_add _ _).trans (max_le (hle_X j.succ)
          ((totalDegree_neg _).trans_le (hle_CX _ 0)))
  have he₁_deg : (e₁ F).totalDegree = d := by
    rw [← hdeg, totalDegree, totalDegree]
    change (rename (Equiv.swap 0 i₀) F).support.sup _ = _
    rw [support_rename_of_injective (Equiv.swap 0 i₀).injective, Finset.sup_image]
    exact Finset.sup_congr rfl fun s _ ↦ by
      dsimp only [Function.comp_apply]
      exact Finsupp.sum_mapDomain_index_inj (Equiv.swap 0 i₀).injective
  refine ⟨e, le_antisymm ((hdeg_fwd (e₁ F)).trans he₁_deg.le) ?_, ?_⟩
  · calc d = (e₁ F).totalDegree := he₁_deg.symm
      _ = (τInv (τFwd (e₁ F))).totalDegree := by
          simpa using congrArg totalDegree (AlgHom.congr_fun hτ_left (e₁ F)).symm
      _ ≤ (e F).totalDegree := hdeg_inv (τFwd (e₁ F))
  · let ev₀ : MvPolynomial (Fin (m + 1)) K →ₐ[K] Polynomial K :=
      aeval (Fin.cases Polynomial.X (fun _ ↦ 0))
    have hev₀_coeff (H : MvPolynomial (Fin (m + 1)) K) :
        (ev₀ H).coeff d = H.coeff (Finsupp.single 0 d) := by
      induction H using MvPolynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial s a =>
        dsimp only [ev₀]; rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
        by_cases hs_rest : ∀ j : Fin m, s j.succ = 0
        · have hs_eq : s = Finsupp.single 0 (s 0) := by
            ext k; cases k using Fin.cases with | zero => simp | succ j => simp [hs_rest j]
          have hprod : (∏ i ∈ s.support,
              (Fin.cases Polynomial.X (fun _ : Fin m ↦ (0 : Polynomial K)) i) ^ s i) =
              Polynomial.X ^ s 0 := by
            refine Finset.prod_eq_single 0 (fun b hb hb0 ↦ ?_) (fun h0 ↦ ?_)
            · cases b using Fin.cases with
              | zero => exact absurd rfl hb0
              | succ j => exact absurd (hs_rest j) (Finsupp.mem_support_iff.mp hb)
            · rw [Finsupp.notMem_support_iff.mp h0, pow_zero]
          rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, coeff_monomial]
          split_ifs with h1 h2 h2
          · exact mul_one _
          · exact absurd (h1 ▸ hs_eq.symm) h2
          · exact absurd (by simpa using congrArg (fun t ↦ t 0) h2) h1
          · exact mul_zero _
        · push Not at hs_rest; obtain ⟨j, hj⟩ := hs_rest
          have hzero : (∏ i ∈ s.support,
              (@Fin.cases m (fun _ ↦ Polynomial K) Polynomial.X (fun _ ↦ 0) i) ^ s i) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj)
              (by rw [Fin.cases_succ, zero_pow hj])
          have hs_ne : Finsupp.single 0 d ≠ s := fun h ↦ hj <| by
            simpa [Fin.succ_ne_zero j] using (congrArg (fun t ↦ t j.succ) h).symm
          rw [hzero, mul_zero, Polynomial.coeff_zero, coeff_monomial,
            ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne]
    rw [← hev₀_coeff (e F)]
    have hcomp : ev₀.comp (τFwd.comp e₁.toAlgHom) =
        aeval (fun i ↦ Polynomial.C (w i) * Polynomial.X) := by
      apply algHom_ext; intro i
      change ev₀ (τFwd (rename (Equiv.swap 0 i₀) (X i))) = _
      rw [rename_X, aeval_X]
      have hwk : w₁ (Equiv.swap (0 : Fin (m + 1)) i₀ i) = w i := by
        dsimp only [w₁, Function.comp_apply]; rw [Equiv.swap_apply_self]
      revert hwk; generalize Equiv.swap (0 : Fin (m + 1)) i₀ i = k; intro hwk
      cases k using Fin.cases <;>
        simp [ev₀, hwk, Polynomial.algebraMap_eq]
    rw [show ev₀ (e F) = aeval (fun i ↦ Polynomial.C (w i) * Polynomial.X) F from
      AlgHom.congr_fun hcomp F, F.as_sum, map_sum]
    change Polynomial.lcoeff K d _ = _; rw [map_sum]
    have hFd_sum : eval w Fd = ∑ s ∈ F.support,
        if (s.sum fun _ k ↦ k) = d then F.coeff s * (∏ i ∈ s.support, w i ^ s i) else 0 := by
      rw [eval_eq']; dsimp only [Fd]
      have hsub : (homogeneousComponent d F).support ⊆ F.support := by
        intro s hs; rw [mem_support_iff, coeff_homogeneousComponent] at hs
        split_ifs at hs
        · exact mem_support_iff.mpr hs
        · exact absurd rfl hs
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [coeff_homogeneousComponent, show s.degree = (s.sum fun _ k ↦ k) from rfl]
        split_ifs
        · exact congrArg (F.coeff s * ·) (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
        · simp
      · intro s _ hs_not; rw [mem_support_iff, not_not] at hs_not; simp [hs_not]
    rw [← hw_eval, hFd_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [Polynomial.lcoeff_apply]
    rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod,
      show (∏ i ∈ s.support, (Polynomial.C (w i) * Polynomial.X) ^ s i) =
        Polynomial.C (∏ i ∈ s.support, w i ^ s i) * Polynomial.X ^ (s.sum fun _ k ↦ k) by
        rw [Finsupp.sum]
        simp_rw [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
          ← Polynomial.C_pow, ← map_prod],
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact mul_zero _

/-- Over a field `K`, for any polynomial `F ∈ K[σ]` of positive total degree, `F - T` is
irreducible in `(RatFunc K)[σ]`. -/
theorem irreducible_map_sub_C_X {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF : 1 ≤ F.totalDegree) :
    Irreducible (F.map (algebraMap K (RatFunc K)) - C RatFunc.X) := by
  classical
  set KT := RatFunc K
  set F_KT : MvPolynomial σ KT := F.map (algebraMap K KT) - C RatFunc.X
  have hinj_K_KT : Function.Injective (algebraMap K KT) := (algebraMap K KT).injective
  have hF_KT_deg : F_KT.totalDegree = F.totalDegree := by
    have hmap_deg : (F.map (algebraMap K KT)).totalDegree = F.totalDegree := by
      rw [totalDegree, totalDegree, support_map_of_injective F hinj_K_KT]
    dsimp only [F_KT]
    rw [sub_eq_add_neg, ← map_neg C RatFunc.X]
    refine (totalDegree_add_eq_left_of_totalDegree_lt ?_).trans hmap_deg
    rw [totalDegree_C, hmap_deg]
    omega
  have hF_KT_ne : F_KT ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hF_KT_deg; omega
  have hnot_unit : ¬ IsUnit F_KT := by
    rintro ⟨u, hu⟩
    have h1 : (u : MvPolynomial σ KT).totalDegree +
        ((u⁻¹ : (MvPolynomial σ KT)ˣ) : MvPolynomial σ KT).totalDegree = 0 := by
      rw [← totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero, Units.mul_inv, totalDegree_one]
    rw [← hu] at hF_KT_deg
    omega
  refine ⟨hnot_unit, fun A_KT B_KT hAB ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hA_nu, hB_nu⟩ := hboth
  have hA_ne : A_KT ≠ 0 := fun h0 ↦ hF_KT_ne (by rw [hAB, h0, zero_mul])
  have hB_ne : B_KT ≠ 0 := fun h0 ↦ hF_KT_ne (by rw [hAB, h0, mul_zero])
  have hA_pos : 1 ≤ A_KT.totalDegree := by
    by_contra h0
    have hz : A_KT.totalDegree = 0 := by omega
    have hC : C (A_KT.coeff 0) = A_KT := (totalDegree_eq_zero_iff_eq_C.mp hz).symm
    have hc0 : A_KT.coeff 0 ≠ 0 := fun h ↦ hA_ne (by rw [← hC, h, map_zero])
    exact hA_nu (hC ▸ (Ne.isUnit hc0).map C)
  have hB_pos : 1 ≤ B_KT.totalDegree := by
    by_contra h0
    have hz : B_KT.totalDegree = 0 := by omega
    have hC : C (B_KT.coeff 0) = B_KT := (totalDegree_eq_zero_iff_eq_C.mp hz).symm
    have hc0 : B_KT.coeff 0 ≠ 0 := fun h ↦ hB_ne (by rw [← hC, h, map_zero])
    exact hB_nu (hC ▸ (Ne.isUnit hc0).map C)
  have hinj_poly : Function.Injective (algebraMap (Polynomial K) KT) :=
    IsFractionRing.injective (Polynomial K) KT
  have hclear (P : MvPolynomial σ KT) (hP_ne : P ≠ 0) (hP_pos : 1 ≤ P.totalDegree) :
      ∃ (q : Polynomial K) (P_poly : MvPolynomial σ (Polynomial K)),
        q.Monic ∧ 1 ≤ P_poly.totalDegree ∧
        P_poly.map (algebraMap (Polynomial K) KT) = C (algebraMap (Polynomial K) KT q) * P := by
    let q : Polynomial K := ∏ s ∈ P.support, (P.coeff s).denom
    have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ ↦ RatFunc.monic_denom _
    let P_poly : MvPolynomial σ (Polynomial K) := ∑ s ∈ P.support,
      monomial s ((P.coeff s).num * ∏ t ∈ P.support.erase s, (P.coeff t).denom)
    have hlift : P_poly.map (algebraMap (Polynomial K) KT) =
        C (algebraMap (Polynomial K) KT q) * P := by
      ext s
      rw [coeff_map, coeff_C_mul]
      dsimp only [P_poly, q]
      rw [coeff_sum]
      simp_rw [coeff_monomial]
      by_cases hs : s ∈ P.support
      · rw [Finset.sum_eq_single s
          (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb)
          (fun h ↦ absurd hs h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [← Finset.mul_prod_erase P.support (fun t ↦ (P.coeff t).denom) hs]
        simp only [map_mul, map_prod]
        have hd_ne : algebraMap (Polynomial K) KT (P.coeff s).denom ≠ 0 :=
          (map_ne_zero_iff (algebraMap (Polynomial K) KT) hinj_poly).mpr (RatFunc.denom_ne_zero _)
        have hnum : algebraMap (Polynomial K) KT (P.coeff s).num =
            algebraMap (Polynomial K) KT (P.coeff s).denom * P.coeff s := by
          have hnd := RatFunc.num_div_denom (P.coeff s)
          calc algebraMap (Polynomial K) KT (P.coeff s).num
              = algebraMap (Polynomial K) KT (P.coeff s).denom *
                (algebraMap (Polynomial K) KT (P.coeff s).num /
                  algebraMap (Polynomial K) KT (P.coeff s).denom) := (mul_div_cancel₀ _ hd_ne).symm
            _ = algebraMap (Polynomial K) KT (P.coeff s).denom * P.coeff s := by rw [hnd]
        rw [hnum]; ring
      · rw [Finset.sum_eq_zero fun b hb ↦
          ite_eq_right_iff.mpr fun (heq : s = b) ↦ absurd (heq.symm ▸ hb) hs]
        rw [notMem_support_iff.mp hs, mul_zero, map_zero]
    have hdeg_pos : 1 ≤ P_poly.totalDegree := by
      have hdeg_map :
          (P_poly.map (algebraMap (Polynomial K) KT)).totalDegree = P_poly.totalDegree := by
        rw [totalDegree, totalDegree, support_map_of_injective P_poly hinj_poly]
      rw [← hdeg_map, hlift]
      have hq_ne : algebraMap (Polynomial K) KT q ≠ 0 :=
        (map_ne_zero_iff (algebraMap (Polynomial K) KT) hinj_poly).mpr hq_monic.ne_zero
      rw [totalDegree_C_mul_of_ne_zero hq_ne hP_ne]
      exact hP_pos
    exact ⟨q, P_poly, hq_monic, hdeg_pos, hlift⟩
  obtain ⟨qA, A_poly, hqA_monic, hA_poly_pos, hA_lift⟩ := hclear A_KT hA_ne hA_pos
  obtain ⟨qB, B_poly, hqB_monic, hB_poly_pos, hB_lift⟩ := hclear B_KT hB_ne hB_pos
  have hpoly_eq : C (qA * qB) * (F.map Polynomial.C - C Polynomial.X) = A_poly * B_poly := by
    apply map_injective (algebraMap (Polynomial K) KT) hinj_poly
    let mapKT := MvPolynomial.map (σ := σ) (algebraMap (Polynomial K) KT)
    change mapKT (C (qA * qB) * (F.map Polynomial.C - C Polynomial.X)) = mapKT (A_poly * B_poly)
    rw [mapKT.map_mul, mapKT.map_mul, mapKT.map_sub]
    dsimp only [mapKT]
    rw [map_C, map_C, MvPolynomial.map_map, hA_lift, hB_lift]
    have hK : (algebraMap (Polynomial K) KT).comp Polynomial.C = algebraMap K KT := by
      ext c; exact (IsScalarTower.algebraMap_apply K (Polynomial K) KT c).symm
    rw [hK, RatFunc.algebraMap_X, (algebraMap (Polynomial K) KT).map_mul, C_mul]
    change C (algebraMap (Polynomial K) KT qA) * C (algebraMap (Polynomial K) KT qB) * F_KT = _
    rw [hAB]
    ring
  let toPolyRX : MvPolynomial σ (Polynomial K) →+* Polynomial (MvPolynomial σ K) :=
    eval₂Hom (Polynomial.mapRingHom C) (fun i ↦ Polynomial.C (X i))
  have hto_C (p : Polynomial K) : toPolyRX (C p) = p.map C := eval₂_C _ _ _
  have hto_F : toPolyRX (F.map Polynomial.C - C Polynomial.X) = Polynomial.C F - Polynomial.X := by
    rw [map_sub, hto_C, Polynomial.map_X]
    congr 1
    suffices ∀ G : MvPolynomial σ K, toPolyRX (G.map Polynomial.C) = Polynomial.C G from this F
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => rw [map_C, hto_C, Polynomial.map_C]
    | add p q hp hq => rw [RingHom.map_add, RingHom.map_add, hp, hq, Polynomial.C_add]
    | mul_X p i hp =>
      rw [RingHom.map_mul, map_X, RingHom.map_mul, hp]
      have hXi : toPolyRX (X i) = Polynomial.C (X i) := eval₂_X _ _ i
      rw [hXi, ← Polynomial.C_mul]
  have hT_eq : ((qA * qB).map C) * (Polynomial.C F - Polynomial.X) =
      toPolyRX A_poly * toPolyRX B_poly := by
    have h := congrArg toPolyRX hpoly_eq
    rw [toPolyRX.map_mul, toPolyRX.map_mul, hto_C, hto_F] at h; exact h
  let fromPolyRX : Polynomial (MvPolynomial σ K) →+* MvPolynomial σ (Polynomial K) :=
    Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (C Polynomial.X)
  have hfrom_to (H : MvPolynomial σ (Polynomial K)) : fromPolyRX (toPolyRX H) = H := by
    induction H using MvPolynomial.induction_on with
    | C p =>
      rw [hto_C]
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [Polynomial.map_add, map_add, map_add, hp₁, hp₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow]
        change Polynomial.eval₂ _ _ (Polynomial.C (C c)) *
          (Polynomial.eval₂ _ _ Polynomial.X) ^ n = _
        rw [Polynomial.eval₂_C, Polynomial.eval₂_X, map_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]; congr 1
      have hXi : toPolyRX (X i) = Polynomial.C (X i) := eval₂_X _ _ i
      rw [hXi]; change Polynomial.eval₂ _ _ (Polynomial.C (X i)) = _
      rw [Polynomial.eval₂_C, map_X]
  have heval0 : ((toPolyRX A_poly).eval F) * ((toPolyRX B_poly).eval F) = 0 := by
    rw [← Polynomial.eval_mul, ← hT_eq, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero]
  have hlin_ne : (Polynomial.C F - Polynomial.X : Polynomial (MvPolynomial σ K)) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun p : Polynomial (MvPolynomial σ K) ↦ p.coeff 1) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_succ, Polynomial.coeff_X_one,
      Polynomial.coeff_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  have hrefute {P₁ P₂ : MvPolynomial σ (Polynomial K)} (hP₂_pos : 1 ≤ P₂.totalDegree)
      (hEq : ((qA * qB).map C) * (Polynomial.C F - Polynomial.X) = toPolyRX P₁ * toPolyRX P₂)
      (hroot : (toPolyRX P₁).IsRoot F) : False := by
    obtain ⟨R₁, hR₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hq_eq : (qA * qB).map C = (-R₁) * toPolyRX P₂ := by
      apply mul_left_cancel₀ hlin_ne
      calc (Polynomial.C F - Polynomial.X) * ((qA * qB).map C)
          = ((qA * qB).map C) * (Polynomial.C F - Polynomial.X) := mul_comm _ _
        _ = toPolyRX P₁ * toPolyRX P₂ := hEq
        _ = (Polynomial.C F - Polynomial.X) * ((-R₁) * toPolyRX P₂) := by rw [hR₁]; ring
    have hback := congrArg fromPolyRX hq_eq
    rw [← hto_C, hfrom_to, fromPolyRX.map_mul, hfrom_to] at hback
    have hCq_ne : (C (qA * qB) : MvPolynomial σ (Polynomial K)) ≠ 0 := fun h0 ↦
      (hqA_monic.mul hqB_monic).ne_zero (by simpa using congrArg (fun r ↦ r.coeff 0) h0)
    have hR_ne : fromPolyRX (-R₁) ≠ 0 := fun h0 ↦ hCq_ne (by rw [hback, h0, zero_mul])
    have hP₂_ne : P₂ ≠ 0 := fun h0 ↦ hCq_ne (by rw [hback, h0, mul_zero])
    have htd := totalDegree_mul_of_isDomain hR_ne hP₂_ne
    rw [← hback, totalDegree_C] at htd; omega
  rcases mul_eq_zero.mp heval0 with h1 | h2
  · exact hrefute hB_poly_pos hT_eq h1
  · exact hrefute hA_poly_pos (hT_eq.trans (mul_comm _ _)) h2

private lemma monic_eq_X_sub_C_pow_of_forall_isRoot {K : Type*} [Field K] [IsAlgClosed K]
    (r : K) : ∀ (k : ℕ) (Q : Polynomial K), Q.Monic → Q.natDegree = k →
      (∀ x : K, Q.IsRoot x → x = r) → Q = (Polynomial.X - Polynomial.C r) ^ k
  | 0, Q, hQ_monic, hQ_deg, _ => by
      rw [pow_zero]
      exact Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
  | k + 1, Q, hQ_monic, hQ_deg, hroots => by
      have hdeg_ne : Q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]
        exact ne_of_gt (WithBot.coe_pos.mpr (Nat.succ_pos k))
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q hdeg_ne
      have hxr : x = r := hroots x hx
      rw [hxr] at hx
      obtain ⟨Q', hQ_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hx
      have hlin_monic : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      have hQ'_ne : Q' ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hQ_fac, h0, mul_zero])
      have hQ'_monic : Q'.Monic := by
        have h1 := hQ_monic.leadingCoeff
        rw [hQ_fac, Polynomial.leadingCoeff_mul, hlin_monic.leadingCoeff, one_mul] at h1
        exact h1
      have hQ'_deg : Q'.natDegree = k := by
        have h1 := Polynomial.natDegree_mul hlin_monic.ne_zero hQ'_ne
        rw [← hQ_fac, hQ_deg, Polynomial.natDegree_X_sub_C] at h1
        omega
      have hQ'_roots : ∀ y : K, Q'.IsRoot y → y = r := fun y hy ↦
        hroots y (by rw [Polynomial.IsRoot.def, hQ_fac, Polynomial.eval_mul, hy.eq_zero, mul_zero])
      rw [hQ_fac, pow_succ', monic_eq_X_sub_C_pow_of_forall_isRoot r k Q' hQ'_monic hQ'_deg
        hQ'_roots]

/-- Over an algebraically closed field `K`, if a rational function `R_rat : RatFunc K` of degree
at least `2` specializes at a nonconstant generator `z_gen` to a polynomial `f₀ ∈ K[T]`, then
`R_rat` is a polynomial composition `φ(Z')` of degree `φ.natDegree ≥ 2` for some
`Z' : RatFunc K`. -/
theorem exists_poly_comp_of_ratFunc_eval_eq_poly {K : Type*} [Field K] [IsAlgClosed K]
    {R_rat z_gen : RatFunc K} {f₀ : Polynomial K}
    (hz_nc : z_gen ∉ Set.range (algebraMap K (RatFunc K)))
    (hdeg_gt : ¬ (R_rat.num.natDegree ≤ 1 ∧ R_rat.denom.natDegree ≤ 1))
    (hQ_eval_ne : Polynomial.aeval z_gen R_rat.denom ≠ 0)
    (heval_eq : Polynomial.aeval z_gen R_rat.num / Polynomial.aeval z_gen R_rat.denom =
      algebraMap (Polynomial K) (RatFunc K) f₀) :
    ∃ (Z' : RatFunc K) (φ : Polynomial K), 2 ≤ φ.natDegree ∧ Polynomial.aeval Z' φ = R_rat := by
  set P := R_rat.num
  set Q := R_rat.denom
  set M := max P.natDegree Q.natDegree
  have hM : 2 ≤ M := by
    dsimp only [M]; by_contra hle; exact hdeg_gt ⟨by omega, by omega⟩
  have hcop_PQ : IsCoprime P Q := RatFunc.isCoprime_num_denom R_rat
  have hQ_monic : Q.Monic := RatFunc.monic_denom R_rat
  set u := z_gen.num
  set v := z_gen.denom
  have hcop_uv : IsCoprime u v := RatFunc.isCoprime_num_denom z_gen
  have hv_monic : v.Monic := RatFunc.monic_denom z_gen
  have hCr (c : K) : algebraMap K (RatFunc K) c =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have huv_nc : ¬ (u.natDegree = 0 ∧ v.natDegree = 0) := by
    rintro ⟨hu0, hv0⟩
    apply hz_nc
    have hv1 : v = 1 := Polynomial.eq_one_of_monic_natDegree_zero hv_monic hv0
    have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu0
    refine ⟨u.coeff 0, ?_⟩
    have hnd := RatFunc.num_div_denom z_gen
    change algebraMap (Polynomial K) (RatFunc K) u / algebraMap (Polynomial K) (RatFunc K) v =
      z_gen at hnd
    rw [hv1, huC, map_one, div_one] at hnd
    exact (hCr (u.coeff 0)).trans hnd
  let hom (H : Polynomial K) (k : ℕ) : Polynomial K :=
    ∑ i ∈ Finset.range (k + 1), Polynomial.C (H.coeff i) * u ^ i * v ^ (k - i)
  have hhom_rat (H : Polynomial K) (k : ℕ) (hk : H.natDegree ≤ k) :
      algebraMap (Polynomial K) (RatFunc K) (hom H k) =
        Polynomial.aeval z_gen H * (algebraMap (Polynomial K) (RatFunc K) v) ^ k := by
    have hv_ne : algebraMap (Polynomial K) (RatFunc K) v ≠ 0 :=
      (map_ne_zero_iff (algebraMap (Polynomial K) (RatFunc K))
        (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr hv_monic.ne_zero
    have hz_uv : z_gen =
        algebraMap (Polynomial K) (RatFunc K) u / algebraMap (Polynomial K) (RatFunc K) v :=
      (RatFunc.num_div_denom z_gen).symm
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' H (n := k + 1) (by omega)]
    dsimp only [hom]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hz_uv]
    rw [← hCr (H.coeff i), div_pow, mul_assoc, mul_assoc]
    congr 1
    have hpow : (algebraMap (Polynomial K) (RatFunc K) v) ^ k =
        (algebraMap (Polynomial K) (RatFunc K) v) ^ i *
          (algebraMap (Polynomial K) (RatFunc K) v) ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero i hv_ne)]
  have hv_rat_ne : algebraMap (Polynomial K) (RatFunc K) v ≠ 0 :=
    (map_ne_zero_iff (algebraMap (Polynomial K) (RatFunc K))
      (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr hv_monic.ne_zero
  have hhomQ_ne : hom Q M ≠ 0 := by
    intro h0
    have hr := hhom_rat Q M (le_max_right _ _)
    rw [h0, map_zero] at hr
    exact mul_ne_zero hQ_eval_ne (pow_ne_zero M hv_rat_ne) hr.symm
  have hhom_eq : hom P M = f₀ * hom Q M := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    rw [map_mul, hhom_rat P M (le_max_left _ _), hhom_rat Q M (le_max_right _ _)]
    rw [(div_eq_iff hQ_eval_ne).mp heval_eq, mul_assoc]
  have hhomQ_deg0 : (hom Q M).natDegree = 0 := by
    by_contra hpos
    have hdeg_ne : (hom Q M).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hhomQ_ne]
      exact ne_of_gt (WithBot.coe_pos.mpr (Nat.pos_of_ne_zero hpos))
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root (hom Q M) hdeg_ne
    have hQ0 : (hom Q M).eval x₀ = 0 := hx₀
    have hP0 : (hom P M).eval x₀ = 0 := by rw [hhom_eq, Polynomial.eval_mul, hQ0, mul_zero]
    set α := u.eval x₀
    set β := v.eval x₀
    obtain ⟨au, bv, huv1⟩ := hcop_uv
    have hαβ_ne : α ≠ 0 ∨ β ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hev := congrArg (Polynomial.eval x₀) huv1
      simp [α, β, hboth.1, hboth.2] at hev
    by_cases hβ : β = 0
    · have hα : α ≠ 0 := hαβ_ne.resolve_right (not_not.mpr hβ)
      have hev_top (H : Polynomial K) : (hom H M).eval x₀ = H.coeff M * α ^ M := by
        dsimp only [hom]
        rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single M]
        · simp [α]
        · intro i hi hiM
          rw [Finset.mem_range] at hi
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C]
          rw [show v.eval x₀ = 0 from hβ, zero_pow (by omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self M)) hnot
      rw [hev_top Q] at hQ0; rw [hev_top P] at hP0
      have hQM0 : Q.coeff M = 0 := (mul_eq_zero.mp hQ0).resolve_right (pow_ne_zero M hα)
      have hPM0 : P.coeff M = 0 := (mul_eq_zero.mp hP0).resolve_right (pow_ne_zero M hα)
      dsimp only [M] at hQM0 hPM0 hM
      rcases max_choice P.natDegree Q.natDegree with hMP | hMQ
      · rw [hMP] at hM hPM0
        have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hM; omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hPM0
      · rw [hMQ] at hQM0
        exact one_ne_zero (hQ_monic.leadingCoeff.symm.trans hQM0)
    · have hev_div (H : Polynomial K) (hH : H.natDegree ≤ M) :
          (hom H M).eval x₀ = β ^ M * H.eval (α * β⁻¹) := by
        dsimp only [hom]
        rw [← Polynomial.coe_evalRingHom, map_sum,
          Polynomial.eval_eq_sum_range' (n := M + 1) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, α, β]
        have hpow : β ^ M = β ^ i * β ^ (M - i) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, mul_pow]
        calc H.coeff i * α ^ i * β ^ (M - i)
            = H.coeff i * α ^ i * ((β * β⁻¹) ^ i * β ^ (M - i)) := by
              rw [mul_inv_cancel₀ hβ, one_pow, one_mul]
          _ = β ^ i * β ^ (M - i) * (H.coeff i * (α ^ i * (β⁻¹) ^ i)) := by ring
      rw [hev_div Q (le_max_right _ _)] at hQ0; rw [hev_div P (le_max_left _ _)] at hP0
      have hQe : Q.eval (α * β⁻¹) = 0 := (mul_eq_zero.mp hQ0).resolve_left (pow_ne_zero M hβ)
      have hPe : P.eval (α * β⁻¹) = 0 := (mul_eq_zero.mp hP0).resolve_left (pow_ne_zero M hβ)
      obtain ⟨aP, bQ, hPQ1⟩ := hcop_PQ
      have hev := congrArg (Polynomial.eval (α * β⁻¹)) hPQ1
      simp [hPe, hQe] at hev
  rcases Nat.eq_zero_or_pos Q.natDegree with hQ0 | hQ_pos
  · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ0
    have hP_deg : P.natDegree = M := by dsimp only [M]; rw [hQ0, max_eq_left (Nat.zero_le _)]
    refine ⟨RatFunc.X, P, by omega, ?_⟩
    have hnd := RatFunc.num_div_denom R_rat
    change algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) Q =
      R_rat at hnd
    rw [hQ1, map_one, div_one] at hnd
    rw [← hnd]
    have haev_alg : Polynomial.aeval (RatFunc.X : RatFunc K) =
        (Algebra.ofId (Polynomial K) (RatFunc K)).restrictScalars K :=
      Polynomial.algHom_ext (by simp [RatFunc.algebraMap_X])
    exact AlgHom.congr_fun haev_alg P
  · have hroot_lin_deg0 : ∀ r : K, Q.IsRoot r → (u - Polynomial.C r * v).natDegree = 0 := by
      intro r hr
      obtain ⟨Q', hQ_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hQ'_deg : Q'.natDegree ≤ M - 1 := by
        have hlin : (Polynomial.X - Polynomial.C r) ≠ 0 := (Polynomial.monic_X_sub_C r).ne_zero
        have hQ'_ne : Q' ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hQ_fac, h0, mul_zero])
        have h1 := Polynomial.natDegree_mul hlin hQ'_ne
        have hQM : Q.natDegree ≤ M := le_max_right _ _
        rw [← hQ_fac, Polynomial.natDegree_X_sub_C] at h1; omega
      have hhom_fac : hom Q M = (u - Polynomial.C r * v) * hom Q' (M - 1) := by
        apply IsFractionRing.injective (Polynomial K) (RatFunc K)
        rw [map_mul, hhom_rat Q M (le_max_right _ _), hhom_rat Q' (M - 1) hQ'_deg]
        have hpow : (algebraMap (Polynomial K) (RatFunc K) v) ^ M =
            algebraMap (Polynomial K) (RatFunc K) v *
              (algebraMap (Polynomial K) (RatFunc K) v) ^ (M - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hz_uv : z_gen =
            algebraMap (Polynomial K) (RatFunc K) u / algebraMap (Polynomial K) (RatFunc K) v :=
          (RatFunc.num_div_denom z_gen).symm
        rw [hQ_fac, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          map_sub, map_mul, hCr r, hpow]
        have hlin_rat : (z_gen - algebraMap (Polynomial K) (RatFunc K) (Polynomial.C r)) *
            algebraMap (Polynomial K) (RatFunc K) v =
            algebraMap (Polynomial K) (RatFunc K) u -
              algebraMap (Polynomial K) (RatFunc K) (Polynomial.C r) *
                algebraMap (Polynomial K) (RatFunc K) v := by
          rw [hz_uv, sub_mul, div_mul_cancel₀ _ hv_rat_ne]
        calc ((z_gen - algebraMap (Polynomial K) (RatFunc K) (Polynomial.C r)) *
              (Polynomial.aeval z_gen) Q') *
              (algebraMap (Polynomial K) (RatFunc K) v *
                algebraMap (Polynomial K) (RatFunc K) v ^ (M - 1))
            = ((z_gen - algebraMap (Polynomial K) (RatFunc K) (Polynomial.C r)) *
                algebraMap (Polynomial K) (RatFunc K) v) *
              ((Polynomial.aeval z_gen) Q' *
                algebraMap (Polynomial K) (RatFunc K) v ^ (M - 1)) := by ring
          _ = _ := by rw [hlin_rat]
      have hl_ne : u - Polynomial.C r * v ≠ 0 :=
        fun h0 ↦ hhomQ_ne (by rw [hhom_fac, h0, zero_mul])
      have hr_ne : hom Q' (M - 1) ≠ 0 :=
        fun h0 ↦ hhomQ_ne (by rw [hhom_fac, h0, mul_zero])
      have hsum := Polynomial.natDegree_mul hl_ne hr_ne
      rw [← hhom_fac, hhomQ_deg0] at hsum; omega
    have hQ_deg_ne : Q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero]
      exact ne_of_gt (WithBot.coe_pos.mpr hQ_pos)
    obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root Q hQ_deg_ne
    have hdeg_r₁ := hroot_lin_deg0 r₁ hr₁
    have hQM_eq : Q.natDegree = M := by
      apply le_antisymm (le_max_right _ _)
      by_contra hlt
      have hdvd : v ∣ hom Q M := by
        dsimp only [hom]
        refine Finset.dvd_sum fun i _ ↦ ?_
        by_cases hiQ : i ≤ Q.natDegree
        · exact dvd_mul_of_dvd_right (dvd_pow_self v (by omega)) _
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul, zero_mul]
          exact dvd_zero v
      obtain ⟨w_v, hw_v⟩ := hdvd
      have hw_ne : w_v ≠ 0 := fun h0 ↦ hhomQ_ne (by rw [hw_v, h0, mul_zero])
      have hv0 : v.natDegree = 0 := by
        have h1 := Polynomial.natDegree_mul hv_monic.ne_zero hw_ne
        rw [← hw_v, hhomQ_deg0] at h1; omega
      have hu0 : u.natDegree = 0 := by
        have heq_u : u = (u - Polynomial.C r₁ * v) + Polynomial.C r₁ * v := by ring
        rw [heq_u]
        refine Nat.eq_zero_of_le_zero
          ((Polynomial.natDegree_add_le _ _).trans (max_le hdeg_r₁.le ?_))
        exact (Polynomial.natDegree_C_mul_le r₁ v).trans hv0.le
      exact huv_nc ⟨hu0, hv0⟩
    have hroots_eq : ∀ r : K, Q.IsRoot r → r = r₁ := by
      intro r hr
      by_contra hne
      have hdeg_r := hroot_lin_deg0 r hr
      have hdiff : Polynomial.C (r - r₁) * v =
          (u - Polynomial.C r₁ * v) - (u - Polynomial.C r * v) := by
        rw [Polynomial.C_sub]; ring
      have hv0 : v.natDegree = 0 := by
        have hle : (Polynomial.C (r - r₁) * v).natDegree ≤ 0 := by
          rw [hdiff]
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_r₁.le hdeg_r.le)
        rw [Polynomial.natDegree_C_mul (sub_ne_zero.mpr hne)] at hle; omega
      have hu0 : u.natDegree = 0 := by
        have heq_u : u = (u - Polynomial.C r₁ * v) + Polynomial.C r₁ * v := by ring
        rw [heq_u]
        refine Nat.eq_zero_of_le_zero
          ((Polynomial.natDegree_add_le _ _).trans (max_le hdeg_r₁.le ?_))
        exact (Polynomial.natDegree_C_mul_le r₁ v).trans hv0.le
      exact huv_nc ⟨hu0, hv0⟩
    have hQ_pow : Q = (Polynomial.X - Polynomial.C r₁) ^ M :=
      monic_eq_X_sub_C_pow_of_forall_isRoot r₁ M Q hQ_monic hQM_eq hroots_eq
    have hPr₁_ne : P.eval r₁ ≠ 0 := by
      intro h0
      obtain ⟨aP, bQ, hPQ1⟩ := hcop_PQ
      have hev := congrArg (Polynomial.eval r₁) hPQ1
      have hQr₁ : Q.eval r₁ = 0 := hr₁
      simp [h0, hQr₁] at hev
    let P₁ : Polynomial K := P.comp (Polynomial.X + Polynomial.C r₁)
    have hP₁_comp : P₁.comp (Polynomial.X - Polynomial.C r₁) = P := by
      dsimp only [P₁]
      have hX : (Polynomial.X + Polynomial.C r₁ : Polynomial K).comp
          (Polynomial.X - Polynomial.C r₁) = Polynomial.X := by simp
      rw [Polynomial.comp_assoc, hX, Polynomial.comp_X]
    have hP₁_deg : P₁.natDegree ≤ M := by
      dsimp only [P₁]
      calc (P.comp (Polynomial.X + Polynomial.C r₁)).natDegree
          ≤ P.natDegree * (Polynomial.X + Polynomial.C r₁).natDegree :=
            Polynomial.natDegree_comp_le
        _ = P.natDegree * 1 := by rw [Polynomial.natDegree_X_add_C]
        _ ≤ M := by omega
    have hP₁_c0 : P₁.coeff 0 ≠ 0 := by
      dsimp only [P₁]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact hPr₁_ne
    let φ : Polynomial K :=
      ∑ i ∈ Finset.range (M + 1), Polynomial.C (P₁.coeff i) * Polynomial.X ^ (M - i)
    have hφ_deg : φ.natDegree = M := by
      apply le_antisymm
      · dsimp only [φ]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        dsimp only [φ]
        change Polynomial.lcoeff K M _ ≠ 0
        rw [map_sum, Finset.sum_eq_single 0]
        · dsimp only [Polynomial.lcoeff_apply]
          rw [Nat.sub_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
          exact hP₁_c0
        · intro i hi hi0
          rw [Finset.mem_range] at hi
          dsimp only [Polynomial.lcoeff_apply]
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) hnot
    let w_lin : RatFunc K := RatFunc.X - algebraMap K (RatFunc K) r₁
    have hw_ne : w_lin ≠ 0 := by
      dsimp only [w_lin]
      rw [← RatFunc.algebraMap_X, hCr r₁, ← map_sub]
      exact (map_ne_zero_iff (algebraMap (Polynomial K) (RatFunc K))
        (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
        (Polynomial.monic_X_sub_C r₁).ne_zero
    refine ⟨w_lin⁻¹, φ, by omega, ?_⟩
    have hnd := RatFunc.num_div_denom R_rat
    change algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) Q =
      R_rat at hnd
    rw [← hnd, hQ_pow, ← hP₁_comp]
    have hQ_rat : algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C r₁) ^ M) =
        w_lin ^ M := by
      rw [map_pow, map_sub, RatFunc.algebraMap_X, ← hCr r₁]
    have hP_rat : algebraMap (Polynomial K) (RatFunc K)
        (P₁.comp (Polynomial.X - Polynomial.C r₁)) =
        ∑ i ∈ Finset.range (M + 1), algebraMap K (RatFunc K) (P₁.coeff i) * w_lin ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P₁ (n := M + 1) (by omega)]
      rw [Polynomial.sum_comp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        map_mul, map_pow, map_sub, RatFunc.algebraMap_X, ← hCr]
      rfl
    rw [hQ_rat, hP_rat]
    dsimp only [φ]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, inv_pow]
    have hpow : w_lin ^ M = w_lin ^ (M - i) * w_lin ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, mul_div_mul_right _ _ (pow_ne_zero i hw_ne), div_eq_mul_inv]

private lemma aeval_map_algHom {σ K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    (g : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) (P : MvPolynomial σ K) :
    (aeval (fun i ↦ (g (X i)).map (algebraMap K A))) (P.map (algebraMap K A)) =
      (g P).map (algebraMap K A) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [map_C, aeval_C, ← algebraMap_eq, g.commutes, algebraMap_eq, algebraMap_eq, map_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, map_X, map_mul, aeval_X, hp, map_mul, map_mul]

/-- Lift a `K`-algebra equivalence `MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K` along an algebra
extension `K →+* A` to an `A`-algebra equivalence `MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A`. -/
noncomputable def liftMvAlgEquiv {σ K A : Type*} [CommSemiring K] [CommSemiring A]
    [Algebra K A] (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K) :
    MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A :=
  AlgEquiv.ofAlgHom
    (aeval (fun i ↦ (e (X i)).map (algebraMap K A)))
    (aeval (fun i ↦ (e.symm (X i)).map (algebraMap K A)))
    (algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
      exact (aeval_map_algHom e.toAlgHom (e.symm (X i))).trans
        (by rw [AlgEquiv.coe_toAlgHom, e.apply_symm_apply, map_X]))
    (algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
      exact (aeval_map_algHom e.symm.toAlgHom (e (X i))).trans
        (by rw [AlgEquiv.coe_toAlgHom, e.symm_apply_apply, map_X]))

/-- Applying `liftMvAlgEquiv` commutes with subtracting a constant in the extension ring `A`. -/
theorem liftMvAlgEquiv_map_sub_C {σ K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (e : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K) (F : MvPolynomial σ K) (a : A) :
    liftMvAlgEquiv (A := A) e (F.map (algebraMap K A) - C a) =
      (e F).map (algebraMap K A) - C a := by
  rw [map_sub, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
  exact congrArg (· - C a) (aeval_map_algHom e.toAlgHom F)

/-- Over a field `F`, every multivariate polynomial of total degree `1` is irreducible. -/
theorem irreducible_of_totalDegree_eq_one_of_field {σ F : Type*} [Field F]
    {P : MvPolynomial σ F} (hP : P.totalDegree = 1) : Irreducible P := by
  refine irreducible_of_totalDegree_eq_one hP fun x hx ↦ isUnit_iff_ne_zero.mpr fun hx0 ↦ ?_
  have hP0 : P = 0 := by ext s; simpa [hx0] using hx s
  simp [hP0] at hP

/-- Mapping a multivariate polynomial over a field `F` of positive total degree into a nontrivial
`F`-algebra `E` and subtracting any constant `a : E` preserves total degree. -/
theorem totalDegree_map_sub_C_eq {σ F E : Type*} [Field F] [CommRing E] [Nontrivial E]
    [Algebra F E] {P : MvPolynomial σ F} (hP : 1 ≤ P.totalDegree) (a : E) :
    (P.map (algebraMap F E) - C a).totalDegree = P.totalDegree := by
  have hmap : (P.map (algebraMap F E)).totalDegree = P.totalDegree := by
    rw [totalDegree, totalDegree, support_map_of_injective P (algebraMap F E).injective]
  rw [sub_eq_add_neg, ← map_neg C a]
  exact (totalDegree_add_eq_left_of_totalDegree_lt (by rw [totalDegree_C, hmap]; omega)).trans hmap

end NormalizationAndLuroth

end MvPolynomial
