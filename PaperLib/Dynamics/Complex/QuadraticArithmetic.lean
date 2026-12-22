module

public import PaperLib.Dynamics.Complex.ParabolicMandelbrot

import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Arithmetic of Postcritically Finite and Parabolic Quadratic Polynomials

Arithmetic rigidity of postcritically finite and parabolic parameters in the complex quadratic
family $Q_c(X) = X^2 + c$ and $q_c(z) = z^2 + c$:

1. **Integer Mandelbrot polynomials and the Milnor–Buff arithmetic characterization**:
   `Polynomial.mandelbrotPolyInt` ($M_0 = 0$, $M_{n+1} = M_n^2 + X \in \mathbb{Z}[X]$) satisfies
   $M_n(0) = 0$ (`eval_zero_mandelbrotPolyInt`, `coeff_zero_mandelbrotPolyInt`) and, for $n \ge 1$,
   is monic of degree $2^{n-1}$ with linear coefficient $1$ (`coeff_one_mandelbrotPolyInt`) and
   monic differences $M_m - M_k$ ($k < m$). Via `NumberField.Embeddings.finite_of_norm_le` on
   $\mathbb{Q}(c)$ and automorphism extension to $\mathbb{C}$, $c$ is postcritically finite
   (`Complex.IsPostcriticallyFiniteQuadratic c`) iff $c$ is integral over $\mathbb{Z}$ and all
   complex $\mathbb{Q}$-conjugates of $c$ lie in `Complex.mandelbrotSet`, equivalently iff $c$ is
   integral over $\mathbb{Z}$ and $\sigma(c) \in \mathcal{M}$ for every $\sigma \in
   \mathrm{Aut}_{\mathrm{ring}}(\mathbb{C})$.
2. **Bousch's dynatomic discriminant polynomials and mod-$2$ unit theorem**:
   Writing $B = 4 c$, Bousch's polynomials $\Delta_n \in \mathbb{Z}[X]$ are uniquely determined for
   $n \ge 1$ by $\Delta_n(4 c) = \mathrm{discr}(Q_c^{[n]}(X) - X)$ (`∀ c ∈ ℂ`). Using $B_0 = X$,
   $B_{m+1} = B_m^2 + 2^{2^{m+1} - 2} X$ over $\overline{\mathrm{Frac}(\mathbb{Z}[X])}$, we prove
   integrality of $\Delta_{n,\mathbb{Q}}$, degree $n \cdot 2^{n-1}$ and leading coefficient $\pm 1$
   via real asymptotics as $b = 4 c \to +\infty$, $\Delta_n(0) = \mathrm{discr}(X^{2^n} - X) \equiv
   1 \pmod{2}$ via mod-$2$ separability, $\Delta_1 = -X + 1$, $\Delta_2 = (X - 1)(X + 3)^3$, and
   that every parabolic parameter $c$ (`Complex.IsParabolicQuadratic c`) has $4 c$ integral over
   $\mathbb{Z}$, admits an algebraic integer $\gamma$ and $k \in \mathbb{Z}$ with
   $(4 c)\gamma = 1 + 2 k$, maps $4 c$ to a unit modulo $2$ in `(integralClosure ℤ ℂ) ⧸ Ideal.span
   {2}` and `(integralClosure ℤ (algebraicClosure ℚ ℂ)) ⧸ Ideal.span {2}`, and forces $4 c$ to be
   odd whenever $4 c \in \mathbb{Z}$ (excluding $c = -3 / 2$).

## Main declarations

- `Polynomial.mandelbrotPolyInt`, `Polynomial.eval_zero_mandelbrotPolyInt`,
  `Polynomial.coeff_zero_mandelbrotPolyInt`, `Polynomial.coeff_one_mandelbrotPolyInt`,
  `Polynomial.map_mandelbrotPolyInt_complex`, `Polynomial.aeval_mandelbrotPolyInt_complex`,
  `Polynomial.monic_mandelbrotPolyInt`, `Polynomial.natDegree_mandelbrotPolyInt`,
  `Polynomial.monic_mandelbrotPolyInt_sub`.
- `Complex.mem_mandelbrotSet_of_finite_range_iterate_quadraticMap_zero`,
  `Complex.finite_range_iterate_quadraticMap_zero_iff`,
  `Complex.isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet`,
  `Complex.isPostcriticallyFiniteQuadratic_iff_isIntegral_and_ringEquiv_mem_mandelbrotSet`,
  `Complex.IsPostcriticallyFiniteQuadratic.isIntegral_int`,
  `Complex.IsPostcriticallyFiniteQuadratic.isAlgebraic_rat`,
  `Complex.IsPostcriticallyFiniteQuadratic.mem_algebraicClosure`.
- `Polynomial.quadraticDynatomicDiscrRat`, `Polynomial.den_coeff_quadraticDynatomicDiscrRat`,
  `Polynomial.quadraticDynatomicDiscr`, `Polynomial.map_quadraticDynatomicDiscr_rat`,
  `Polynomial.discr_polyIterate_quadraticPoly_sub_X`,
  `Polynomial.eq_quadraticDynatomicDiscr_of_forall_aeval`,
  `Polynomial.existsUnique_discr_polyIterate_quadraticPoly_sub_X`,
  `Polynomial.natDegree_quadraticDynatomicDiscr`,
  `Polynomial.monic_or_neg_monic_quadraticDynatomicDiscr`,
  `Polynomial.eval_zero_quadraticDynatomicDiscr_eq_discr`,
  `Polynomial.odd_eval_zero_quadraticDynatomicDiscr`,
  `Polynomial.eval_zero_quadraticDynatomicDiscr_modEq_two`,
  `Polynomial.quadraticDynatomicDiscr_one`, `Polynomial.quadraticDynatomicDiscr_two`.
- `Complex.IsParabolicQuadratic.isIntegral_four_mul`,
  `Complex.IsParabolicQuadratic.isAlgebraic_rat`,
  `Complex.IsParabolicQuadratic.mem_algebraicClosure`,
  `Complex.IsParabolicQuadratic.exists_isIntegral_mul_eq_one_add_two_mul`,
  `Complex.IsParabolicQuadratic.isUnit_quotient_two`,
  `Complex.IsParabolicQuadratic.isUnit_quotient_two_algebraicClosure`,
  `Complex.IsParabolicQuadratic.odd_of_four_mul_eq_intCast`,
  `Complex.not_isParabolicQuadratic_neg_three_halves`.

## References

* Xavier Buff, Sarah Koch, *Totally real points in the Mandelbrot set*, arXiv:2211.15725 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Polynomial Set
open scoped Polynomial Topology

/-! ### Polynomial iterate base change, monicity, and integer Mandelbrot polynomials -/

namespace Polynomial

section PolyIterateAndMandelbrotInt

/-- Compatibility of `Polynomial.polyIterate` with `Polynomial.map` along a ring homomorphism
between commutative semirings. -/
theorem map_polyIterate {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (P : R[X])
    (n : ℕ) : (P.polyIterate n).map φ = (P.map φ).polyIterate n := by
  induction n with
  | zero => simp [polyIterate_zero]
  | succ n ih => rw [polyIterate_succ, polyIterate_succ, map_comp, ih]

/-- Over a nontrivial commutative ring without zero divisors, every composition iterate
`P.polyIterate n` of a monic polynomial $P$ of natural degree at least $1$ is monic. -/
theorem Monic.polyIterate {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R] {P : R[X]}
    (hP : P.Monic) (hd : 1 ≤ P.natDegree) (n : ℕ) : (P.polyIterate n).Monic := by
  induction n with
  | zero => rw [polyIterate_zero]; exact monic_X
  | succ n ih =>
    rw [polyIterate_succ]
    exact hP.comp ih (by rw [natDegree_polyIterate]; exact Nat.ne_of_gt (Nat.one_le_pow n _ hd))

/-- The sequence of integer Mandelbrot polynomials $M_n \in \mathbb{Z}[X]$ defined recursively by
$M_0 = 0$ and $M_{n+1} = M_n^2 + X$. -/
noncomputable def mandelbrotPolyInt : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => (mandelbrotPolyInt n) ^ 2 + X

/-- Base case $M_0 = 0$ of `Polynomial.mandelbrotPolyInt`. -/
@[simp, grind =] theorem mandelbrotPolyInt_zero : mandelbrotPolyInt 0 = 0 := rfl

/-- Recursive step $M_{n+1} = M_n^2 + X$ of `Polynomial.mandelbrotPolyInt`. -/
@[simp, grind =] theorem mandelbrotPolyInt_succ (n : ℕ) :
    mandelbrotPolyInt (n + 1) = (mandelbrotPolyInt n) ^ 2 + X := rfl

/-- First integer Mandelbrot polynomial $M_1(X) = X$. -/
theorem mandelbrotPolyInt_one : mandelbrotPolyInt 1 = X := by simp [mandelbrotPolyInt_succ]

/-- Second integer Mandelbrot polynomial $M_2(X) = X^2 + X$. -/
theorem mandelbrotPolyInt_two : mandelbrotPolyInt 2 = X ^ 2 + X := by
  rw [mandelbrotPolyInt_succ, mandelbrotPolyInt_one]

/-- Constant-term evaluation $M_n(0) = 0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem eval_zero_mandelbrotPolyInt (n : ℕ) :
    (mandelbrotPolyInt n).eval 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [mandelbrotPolyInt_succ, ih]

/-- Constant coefficient $[X^0] M_n = 0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem coeff_zero_mandelbrotPolyInt (n : ℕ) :
    (mandelbrotPolyInt n).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_mandelbrotPolyInt]

/-- For every $n \ge 1$, the integer Mandelbrot polynomial $M_n$ has linear coefficient $1$. -/
theorem coeff_one_mandelbrotPolyInt {n : ℕ} (hn : 1 ≤ n) :
    (mandelbrotPolyInt n).coeff 1 = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [mandelbrotPolyInt_one, coeff_X_one]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt
    obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr (coeff_zero_mandelbrotPolyInt (1 + k))
    have hsq : ((mandelbrotPolyInt (1 + k)) ^ 2).coeff 1 = 0 := by
      rw [hQ, mul_pow, coeff_X_pow_mul']
      simp
    rw [show 2 + k = (1 + k) + 1 by omega, mandelbrotPolyInt_succ, coeff_add, hsq, coeff_X_one,
      zero_add]

/-- Mapping `Polynomial.mandelbrotPolyInt n` to $\mathbb{C}[X]$ recovers
`Complex.mandelbrotPoly n`. -/
@[simp] theorem map_mandelbrotPolyInt_complex (n : ℕ) :
    (mandelbrotPolyInt n).map (Int.castRingHom ℂ) = Complex.mandelbrotPoly n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mandelbrotPolyInt_succ, Complex.mandelbrotPoly_succ, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, ih]

/-- Evaluating `Polynomial.mandelbrotPolyInt n` at $c \in \mathbb{C}$ yields the $n$-th critical
iterate $q_c^{[n]}(0)$. -/
@[simp, grind =] theorem aeval_mandelbrotPolyInt_complex (n : ℕ) (c : ℂ) :
    Polynomial.aeval c (mandelbrotPolyInt n) = (Complex.quadraticMap c)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mandelbrotPolyInt_succ, Function.iterate_succ_apply', map_add, map_pow, aeval_X, ih,
      Complex.quadraticMap_def]

private lemma monic_and_natDegree_mandelbrotPolyInt :
    ∀ {n : ℕ}, 1 ≤ n →
      (mandelbrotPolyInt n).Monic ∧ (mandelbrotPolyInt n).natDegree = 2 ^ (n - 1)
  | 1, _ => ⟨mandelbrotPolyInt_one ▸ monic_X, by rw [mandelbrotPolyInt_one, natDegree_X]; rfl⟩
  | k + 2, _ => by
    obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_mandelbrotPolyInt (Nat.le_add_left 1 k)
    have hsq_deg : ((mandelbrotPolyInt (k + 1)) ^ 2).natDegree = 2 ^ (k + 1) := by
      rw [natDegree_pow, hdeg, Nat.add_sub_cancel, ← pow_succ']
    have hlt : (X : ℤ[X]).natDegree < ((mandelbrotPolyInt (k + 1)) ^ 2).natDegree := by
      rw [natDegree_X, hsq_deg]
      exact (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [mandelbrotPolyInt_succ]
    exact ⟨(hmon.pow 2).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hsq_deg⟩

/-- For every $n \ge 1$, the integer Mandelbrot polynomial $M_n$ is monic. -/
theorem monic_mandelbrotPolyInt {n : ℕ} (hn : 1 ≤ n) : (mandelbrotPolyInt n).Monic :=
  (monic_and_natDegree_mandelbrotPolyInt hn).1

/-- For every $n \ge 1$, the integer Mandelbrot polynomial $M_n$ has natural degree $2^{n - 1}$. -/
theorem natDegree_mandelbrotPolyInt {n : ℕ} (hn : 1 ≤ n) :
    (mandelbrotPolyInt n).natDegree = 2 ^ (n - 1) :=
  (monic_and_natDegree_mandelbrotPolyInt hn).2

private lemma monic_and_natDegree_mandelbrotPolyInt_sub {m k : ℕ} (hkm : k < m) :
    (mandelbrotPolyInt m - mandelbrotPolyInt k).Monic ∧
      (mandelbrotPolyInt m - mandelbrotPolyInt k).natDegree = 2 ^ (m - 1) := by
  have hm : 1 ≤ m := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using monic_and_natDegree_mandelbrotPolyInt hm
  · have hlt : (mandelbrotPolyInt k).natDegree < (mandelbrotPolyInt m).natDegree := by
      rw [natDegree_mandelbrotPolyInt (by omega), natDegree_mandelbrotPolyInt hm]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact ⟨(monic_mandelbrotPolyInt hm).sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_mandelbrotPolyInt hm)⟩

/-- For $k < m$, the difference $M_m - M_k \in \mathbb{Z}[X]$ is monic. -/
theorem monic_mandelbrotPolyInt_sub {m k : ℕ} (hkm : k < m) :
    (mandelbrotPolyInt m - mandelbrotPolyInt k).Monic :=
  (monic_and_natDegree_mandelbrotPolyInt_sub hkm).1

/-- For $k < m$, the difference $M_m - M_k \in \mathbb{Z}[X]$ has natural degree $2^{m - 1}$. -/
theorem natDegree_mandelbrotPolyInt_sub {m k : ℕ} (hkm : k < m) :
    (mandelbrotPolyInt m - mandelbrotPolyInt k).natDegree = 2 ^ (m - 1) :=
  (monic_and_natDegree_mandelbrotPolyInt_sub hkm).2

end PolyIterateAndMandelbrotInt

end Polynomial

/-! ### Milnor–Buff arithmetic characterization of postcritically finite quadratics -/

namespace Complex

section MilnorBuff

private lemma finite_range_iterate_of_iterate_eq {α : Type*} (f : α → α) {k m : ℕ} (hkm : k < m)
    (x : α) (heq : f^[m] x = f^[k] x) : (Set.range fun n : ℕ ↦ f^[n] x).Finite := by
  have horb : ∀ n : ℕ, ∃ j < m, f^[n] x = f^[j] x := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < m
      · exact ⟨n, hn, rfl⟩
      · obtain ⟨j, hj, hj_eq⟩ := ih (n - (m - k)) (by omega)
        have h1 : n = (n - m) + m := by omega
        have h2 : n - (m - k) = (n - m) + k := by omega
        exact ⟨j, hj, by
          rw [h1, Function.iterate_add_apply, heq, ← Function.iterate_add_apply, ← h2, hj_eq]⟩
  refine ((Finset.range m).finite_toSet.image fun j : ℕ ↦ f^[j] x).subset ?_
  rintro _ ⟨n, rfl⟩; obtain ⟨j, hj, hnj⟩ := horb n
  exact ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj), hnj.symm⟩

/-- Every parameter $c \in \mathbb{C}$ whose critical orbit $\{q_c^{[n]}(0) \mid n \in \mathbb{N}\}$
is finite belongs to the Mandelbrot set $\mathcal{M}$. -/
theorem mem_mandelbrotSet_of_finite_range_iterate_quadraticMap_zero {c : ℂ}
    (hfin : (Set.range fun n : ℕ ↦ (quadraticMap c)^[n] 0).Finite) : c ∈ mandelbrotSet := by
  rw [mem_mandelbrotSet_iff, Polynomial.mem_filledJuliaSet_iff, eval_quadraticPoly_eq_quadraticMap]
  exact hfin.isBounded

/-- **Milnor–Buff arithmetic characterization of postcritically finite quadratic polynomials**:
a parameter $c \in \mathbb{C}$ has finite critical orbit $\{q_c^{[n]}(0) \mid n \in \mathbb{N}\}$
under $q_c(z) = z^2 + c$ if and only if $c$ is an algebraic integer over $\mathbb{Z}$ and every
$\mathbb{Q}$-conjugate $c' \in \mathbb{C}$ of $c$ belongs to `Complex.mandelbrotSet`. -/
theorem finite_range_iterate_quadraticMap_zero_iff {c : ℂ} :
    (Set.range fun n : ℕ ↦ (quadraticMap c)^[n] 0).Finite ↔
      IsIntegral ℤ c ∧ ∀ c' ∈ (minpoly ℚ c).rootSet ℂ, c' ∈ mandelbrotSet := by
  constructor
  · intro hfin
    obtain ⟨a, -, b, -, hab_ne, hab_eq⟩ :=
      Set.Infinite.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ ↦ (quadraticMap c)^[n] 0)
        Set.infinite_univ (fun n _ ↦ Set.mem_range_self n) hfin
    obtain ⟨k, m, hkm, hmk_eq⟩ :
        ∃ k m : ℕ, k < m ∧ (quadraticMap c)^[m] 0 = (quadraticMap c)^[k] 0 := by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact ⟨a, b, hab, hab_eq.symm⟩
      · exact absurd rfl hab_ne
      · exact ⟨b, a, hba, hab_eq⟩
    set P : ℤ[X] := Polynomial.mandelbrotPolyInt m - Polynomial.mandelbrotPolyInt k
    have hP_aeval : Polynomial.aeval c P = 0 := by simp [P, hmk_eq]
    refine ⟨⟨P, Polynomial.monic_mandelbrotPolyInt_sub hkm, hP_aeval⟩, fun c' hc' ↦ ?_⟩
    have hdvd : minpoly ℚ c ∣ P.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ c ((Polynomial.aeval_map_algebraMap ℚ c P).trans hP_aeval)
    have hc'_int : Polynomial.aeval c' P = 0 := (Polynomial.aeval_map_algebraMap ℚ c' P).symm.trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (Polynomial.mem_rootSet.mp hc').2)
    have hc'_eq : (quadraticMap c')^[m] 0 = (quadraticMap c')^[k] 0 := by
      rw [← Polynomial.aeval_mandelbrotPolyInt_complex m c',
        ← Polynomial.aeval_mandelbrotPolyInt_complex k c', ← sub_eq_zero]
      simpa [P] using hc'_int
    exact mem_mandelbrotSet_of_finite_range_iterate_quadraticMap_zero
      (finite_range_iterate_of_iterate_eq (quadraticMap c') hkm 0 hc'_eq)
  · rintro ⟨hc_int, hroots⟩
    have hc_rat : IsIntegral ℚ c := hc_int.tower_top
    let K := IntermediateField.adjoin ℚ ({c} : Set ℂ)
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hc_rat
    have : NumberField K := {}
    let cK : K := ⟨c, IntermediateField.mem_adjoin_simple_self ℚ c⟩
    have hcK_int : IsIntegral ℤ cK := isIntegral_algebraMap_iff.mp hc_int
    have hcK_min : Polynomial.aeval cK (minpoly ℚ c) = 0 := by
      apply (algebraMap K ℂ).injective; rw [map_zero]
      simpa [cK] using (Polynomial.aeval_algHom_apply K.val cK (minpoly ℚ c)).symm.trans
        (minpoly.aeval ℚ c)
    let fK : K → K := fun z ↦ z ^ 2 + cK
    have hval_iter : ∀ n : ℕ, ((fK^[n] 0 : K) : ℂ) = (quadraticMap c)^[n] 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, quadraticMap_def]; rfl
    have hint_iter : ∀ n : ℕ, IsIntegral ℤ (fK^[n] 0) := fun n ↦ by
      induction n with
      | zero => exact isIntegral_zero
      | succ n ih => rw [Function.iterate_succ_apply']; exact (ih.pow 2).add hcK_int
    have hhom_iter : ∀ (φ : K →+* ℂ) (n : ℕ),
        φ (fK^[n] 0) = (quadraticMap (φ cK))^[n] 0 := fun φ n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, quadraticMap_def]
        simp [fK]
    have hφ_mem : ∀ φ : K →+* ℂ, φ cK ∈ mandelbrotSet := fun φ ↦ by
      refine hroots (φ cK) (Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hc_rat, ?_⟩)
      have hcomm := Polynomial.aeval_algHom_apply φ.toRatAlgHom cK (minpoly ℚ c)
      rwa [hcK_min, map_zero] at hcomm
    have hfinK : (Set.range fun n : ℕ ↦ fK^[n] 0).Finite :=
      (NumberField.Embeddings.finite_of_norm_le K ℂ 2).subset <| by
        rintro _ ⟨n, rfl⟩
        exact ⟨hint_iter n, fun φ ↦ hhom_iter φ n ▸
          (mem_mandelbrotSet_iff_forall_norm_iterate_le_two.mp (hφ_mem φ)) n⟩
    refine (hfinK.image ((↑) : K → ℂ)).subset ?_
    rintro _ ⟨n, rfl⟩; exact ⟨fK^[n] 0, Set.mem_range_self n, hval_iter n⟩

/-- Any parameter $c \in \mathbb{C}$ with finite critical orbit under $q_c$ is integral over
$\mathbb{Z}$. -/
theorem isIntegral_int_of_finite_range_iterate_quadraticMap_zero {c : ℂ}
    (hfin : (Set.range fun n : ℕ ↦ (quadraticMap c)^[n] 0).Finite) : IsIntegral ℤ c :=
  (finite_range_iterate_quadraticMap_zero_iff.mp hfin).1

/-- Any parameter $c \in \mathbb{C}$ with finite critical orbit under $q_c$ is algebraic over
$\mathbb{Q}$. -/
theorem isAlgebraic_rat_of_finite_range_iterate_quadraticMap_zero {c : ℂ}
    (hfin : (Set.range fun n : ℕ ↦ (quadraticMap c)^[n] 0).Finite) : IsAlgebraic ℚ c :=
  (isIntegral_int_of_finite_range_iterate_quadraticMap_zero hfin).tower_top.isAlgebraic

private lemma exists_ringEquiv_of_isIntegral_rat_of_mem_rootSet {c c' : ℂ} (hc : IsIntegral ℚ c)
    (hc' : c' ∈ (minpoly ℚ c).rootSet ℂ) : ∃ σ : ℂ ≃+* ℂ, σ c = c' := by
  let A := algebraicClosure ℚ ℂ
  let cA : A := ⟨c, mem_algebraicClosure_iff'.mpr hc⟩
  have hcA_int : IsIntegral ℚ cA := Algebra.IsIntegral.isIntegral cA
  have hc'_aeval : (minpoly ℚ c).aeval c' = 0 := (Polynomial.mem_rootSet.mp hc').2
  have hc'_int : IsIntegral ℚ c' := ⟨minpoly ℚ c, minpoly.monic hc, hc'_aeval⟩
  let wA : A := ⟨c', mem_algebraicClosure_iff'.mpr hc'_int⟩
  have hwA_int : IsIntegral ℚ wA := Algebra.IsIntegral.isIntegral wA
  have hmin_cA : minpoly ℚ cA = minpoly ℚ c :=
    (minpoly.algHom_eq A.val A.val.injective cA).symm
  have hwA_aeval : (minpoly ℚ cA).aeval wA = 0 := by
    apply Subtype.ext
    change A.val ((minpoly ℚ cA).aeval wA) = 0
    rw [← Polynomial.aeval_algHom_apply A.val wA (minpoly ℚ cA), hmin_cA]
    exact hc'_aeval
  have hmin : minpoly ℚ cA = minpoly ℚ wA :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hcA_int) hwA_aeval
      (minpoly.monic hcA_int)
  let e₁ := IntermediateField.adjoinRootEquivAdjoin ℚ hcA_int
  obtain ⟨e₂, he₂⟩ : ∃ f : AdjoinRoot (minpoly ℚ cA) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({wA} : Set A),
      f (AdjoinRoot.root (minpoly ℚ cA)) = IntermediateField.AdjoinSimple.gen ℚ wA := by
    rw [hmin]
    exact ⟨IntermediateField.adjoinRootEquivAdjoin ℚ hwA_int,
      IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hwA_int⟩
  let χ : IntermediateField.adjoin ℚ ({cA} : Set A) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({wA} : Set A) := e₁.symm.trans e₂
  have hχ_gen : χ (IntermediateField.AdjoinSimple.gen ℚ cA) =
      IntermediateField.AdjoinSimple.gen ℚ wA := by
    change e₂ (e₁.symm (IntermediateField.AdjoinSimple.gen ℚ cA)) = _
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen ℚ hcA_int, he₂]
  let σ₀ : A ≃ₐ[ℚ] A := χ.liftNormal A
  have hσ₀ : σ₀ cA = wA := by
    simpa [σ₀] using (χ.liftNormal_commutes A (IntermediateField.AdjoinSimple.gen ℚ cA)).trans
      (congrArg (algebraMap _ A) hχ_gen)
  obtain ⟨τ, hτ⟩ := σ₀.exists_algEquiv_apply_algebraMap (R := A) (Ω := ℂ)
  refine ⟨τ.toRingEquiv, ?_⟩
  have hval := hτ cA
  rw [hσ₀] at hval
  exact hval

/-- **Milnor–Buff arithmetic characterization**: a complex parameter $c \in \mathbb{C}$ is a
postcritically finite quadratic parameter if and only if $c$ is integral over $\mathbb{Z}$ and all
complex roots of $\mathrm{minpoly}_{\mathbb{Q}}(c)$ belong to `Complex.mandelbrotSet`. -/
theorem isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet {c : ℂ} :
    c.IsPostcriticallyFiniteQuadratic ↔
      IsIntegral ℤ c ∧ ∀ c' ∈ (minpoly ℚ c).rootSet ℂ, c' ∈ mandelbrotSet :=
  isPostcriticallyFiniteQuadratic_iff.trans finite_range_iterate_quadraticMap_zero_iff

/-- **Milnor–Buff ring-automorphism characterization**: a complex parameter $c \in \mathbb{C}$ is a
postcritically finite quadratic parameter if and only if $c$ is integral over $\mathbb{Z}$ and
$\sigma(c) \in \mathcal{M}$ for every ring automorphism $\sigma \colon \mathbb{C} \simeq_{+\cdot}
\mathbb{C}$. -/
theorem isPostcriticallyFiniteQuadratic_iff_isIntegral_and_ringEquiv_mem_mandelbrotSet {c : ℂ} :
    c.IsPostcriticallyFiniteQuadratic ↔
      IsIntegral ℤ c ∧ ∀ σ : ℂ ≃+* ℂ, σ c ∈ mandelbrotSet := by
  constructor
  · intro hc
    exact ⟨(isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet.mp hc).1,
      fun σ ↦ (hc.map_ringEquiv σ).mem_mandelbrotSet⟩
  · rintro ⟨hint, hσ⟩
    refine isPostcriticallyFiniteQuadratic_iff_isIntegral_and_rootSet_mem_mandelbrotSet.mpr
      ⟨hint, fun c' hc' ↦ ?_⟩
    obtain ⟨σ, rfl⟩ := exists_ringEquiv_of_isIntegral_rat_of_mem_rootSet hint.tower_top hc'
    exact hσ σ

/-- Every postcritically finite quadratic parameter $c \in \mathbb{C}$ is an algebraic integer over
$\mathbb{Z}$. -/
theorem IsPostcriticallyFiniteQuadratic.isIntegral_int {c : ℂ}
    (hc : c.IsPostcriticallyFiniteQuadratic) : IsIntegral ℤ c :=
  isIntegral_int_of_finite_range_iterate_quadraticMap_zero
    (isPostcriticallyFiniteQuadratic_iff.mp hc)

/-- Every postcritically finite quadratic parameter $c \in \mathbb{C}$ is algebraic over
$\mathbb{Q}$. -/
theorem IsPostcriticallyFiniteQuadratic.isAlgebraic_rat {c : ℂ}
    (hc : c.IsPostcriticallyFiniteQuadratic) : IsAlgebraic ℚ c :=
  isAlgebraic_rat_of_finite_range_iterate_quadraticMap_zero
    (isPostcriticallyFiniteQuadratic_iff.mp hc)

/-- Every postcritically finite quadratic parameter $c \in \mathbb{C}$ belongs to
`algebraicClosure ℚ ℂ`. -/
theorem IsPostcriticallyFiniteQuadratic.mem_algebraicClosure {c : ℂ}
    (hc : c.IsPostcriticallyFiniteQuadratic) : c ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr hc.isAlgebraic_rat

end MilnorBuff

end Complex

/-! ### Bousch's dynatomic discriminant polynomials and integrality -/

namespace Polynomial

section BouschDiscriminant

/-- The rational quadratic dynatomic discriminant polynomial $\Delta_{n,\mathbb{Q}} \in
\mathbb{Q}[X]$, equal to $1$ at $n = 0$ and to the discriminant in $\mathbb{Q}[X]$ of
$(X^2 + \frac{1}{4} T)^{[n]} - X \in (\mathbb{Q}[T])[X]$ for $n \ge 1$. -/
noncomputable def quadraticDynatomicDiscrRat (n : ℕ) : ℚ[X] :=
  if n = 0 then 1
  else ((X ^ 2 + C (C (1 / 4 : ℚ) * X : ℚ[X]) : (ℚ[X])[X]).polyIterate n - X).discr

/-- Definitional unfolding of `Polynomial.quadraticDynatomicDiscrRat`. -/
theorem quadraticDynatomicDiscrRat_def (n : ℕ) :
    quadraticDynatomicDiscrRat n =
      if n = 0 then 1
      else ((X ^ 2 + C (C (1 / 4 : ℚ) * X : ℚ[X]) : (ℚ[X])[X]).polyIterate n - X).discr := rfl

/-- Base value $\Delta_{0,\mathbb{Q}} = 1$. -/
@[simp, grind =] theorem quadraticDynatomicDiscrRat_zero : quadraticDynatomicDiscrRat 0 = 1 := rfl

/-- For $n \ge 1$, `Polynomial.quadraticDynatomicDiscrRat n` equals the discriminant in
$\mathbb{Q}[X]$ of $(X^2 + \frac{1}{4} T)^{[n]} - X$. -/
theorem quadraticDynatomicDiscrRat_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    quadraticDynatomicDiscrRat n =
      ((X ^ 2 + C (C (1 / 4 : ℚ) * X : ℚ[X]) : (ℚ[X])[X]).polyIterate n - X).discr := by
  rw [quadraticDynatomicDiscrRat_def, ite_eq_right_iff]; omega

private noncomputable def bouschAuxPoly : ℕ → (ℤ[X])[X]
  | 0 => X
  | m + 1 => (bouschAuxPoly m) ^ 2 + C ((2 : ℤ[X]) ^ (2 ^ (m + 1) - 2) * X)

private lemma monic_and_natDegree_bouschAuxPoly (m : ℕ) :
    (bouschAuxPoly m).Monic ∧ (bouschAuxPoly m).natDegree = 2 ^ m := by
  induction m with
  | zero => exact ⟨monic_X, natDegree_X⟩
  | succ m ih =>
    rcases ih with ⟨hmon, hdeg⟩
    have hsq_deg : ((bouschAuxPoly m) ^ 2).natDegree = 2 ^ (m + 1) := by
      rw [natDegree_pow, hdeg, ← pow_succ']
    have hlt : (C ((2 : ℤ[X]) ^ (2 ^ (m + 1) - 2) * X) : (ℤ[X])[X]).natDegree <
        ((bouschAuxPoly m) ^ 2).natDegree := by
      rw [natDegree_C, hsq_deg]; exact pow_pos (by decide) (m + 1)
    change ((bouschAuxPoly m) ^ 2 + C ((2 : ℤ[X]) ^ (2 ^ (m + 1) - 2) * X)).Monic ∧
      ((bouschAuxPoly m) ^ 2 + C ((2 : ℤ[X]) ^ (2 ^ (m + 1) - 2) * X)).natDegree = 2 ^ (m + 1)
    exact ⟨(hmon.pow 2).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hsq_deg⟩

private lemma monic_bouschAuxPoly_sub {n : ℕ} (hn : 1 ≤ n) :
    (bouschAuxPoly n - C ((2 : ℤ[X]) ^ (2 ^ n - 1)) * X).Monic := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_bouschAuxPoly n
  have hlt : (C ((2 : ℤ[X]) ^ (2 ^ n - 1)) * X : (ℤ[X])[X]).natDegree <
      (bouschAuxPoly n).natDegree := by
    rw [hdeg]
    exact natDegree_mul_le.trans_lt
      (by simp only [natDegree_C, natDegree_X, zero_add]
          exact (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hn))
  exact hmon.sub_of_left (degree_lt_degree hlt)

private lemma aeval_bouschAuxPoly {L : Type*} [Field L] [CharZero L] [Algebra ℤ[X] L]
    (m : ℕ) (z : L) :
    aeval (2 * z) (bouschAuxPoly m) =
      (2 : L) ^ (2 ^ m) *
        ((X ^ 2 + C (algebraMap ℤ[X] L X / 4) : L[X]).polyIterate m).eval z := by
  set B : L := algebraMap ℤ[X] L X
  set P : L[X] := X ^ 2 + C (B / 4)
  induction m with
  | zero =>
    change aeval (2 * z) (X : (ℤ[X])[X]) = (2 : L) ^ (2 ^ 0) * (P.polyIterate 0).eval z
    simp [polyIterate_zero]
  | succ m ih =>
    change aeval (2 * z) ((bouschAuxPoly m) ^ 2 + C ((2 : ℤ[X]) ^ (2 ^ (m + 1) - 2) * X)) =
      (2 : L) ^ (2 ^ (m + 1)) * (P.polyIterate (m + 1)).eval z
    rw [map_add, map_pow, aeval_C, map_mul, map_pow, map_ofNat, ih, polyIterate_succ, eval_comp]
    have hge : 2 ≤ 2 ^ (m + 1) :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 m))
    have hexp2 : (2 : L) ^ (2 ^ (m + 1)) = (2 : L) ^ (2 ^ (m + 1) - 2) * 4 := by
      have hadd : 2 ^ (m + 1) = (2 ^ (m + 1) - 2) + 2 := by omega
      conv_lhs => rw [hadd, pow_add]
      norm_num
    have hP_eval : P.eval ((P.polyIterate m).eval z) =
        ((P.polyIterate m).eval z) ^ 2 + B / 4 := by simp [P]
    rw [hP_eval, mul_pow, ← pow_mul, mul_comm (2 ^ m) 2, ← pow_succ', hexp2]
    field_simp [(by norm_num : (4 : L) ≠ 0)]; ring

private lemma isIntegral_multiset_prod {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (s : Multiset A) (hs : ∀ x ∈ s, IsIntegral R x) : IsIntegral R s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using isIntegral_one
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private lemma monic_X_sq_add_C_polyIterate_sub_X {R : Type*} [CommRing R] [IsDomain R]
    (a : R) {n : ℕ} (hn : 1 ≤ n) :
    ((X ^ 2 + C a : R[X]).polyIterate n - X).Monic ∧
      ((X ^ 2 + C a : R[X]).polyIterate n - X).natDegree = 2 ^ n := by
  have hP_mon : (X ^ 2 + C a : R[X]).Monic := monic_X_pow_add_C a two_ne_zero
  have hP_deg : (X ^ 2 + C a : R[X]).natDegree = 2 := by rw [natDegree_add_C, natDegree_X_pow]
  have hiter_mon : ((X ^ 2 + C a : R[X]).polyIterate n).Monic := hP_mon.polyIterate (by omega) n
  have hiter_deg : ((X ^ 2 + C a : R[X]).polyIterate n).natDegree = 2 ^ n := by
    rw [natDegree_polyIterate, hP_deg]
  have hlt : (X : R[X]).natDegree < ((X ^ 2 + C a : R[X]).polyIterate n).natDegree := by
    rw [natDegree_X, hiter_deg]
    exact (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hn)
  exact ⟨hiter_mon.sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hiter_deg⟩

private lemma ratPolyToFractionRingIntPoly_injective :
    have : CharZero (FractionRing ℤ[X]) :=
      charZero_of_injective_algebraMap (IsFractionRing.injective ℤ[X] (FractionRing ℤ[X]))
    Function.Injective
      (eval₂RingHom (Rat.castHom (FractionRing ℤ[X])) (algebraMap ℤ[X] (FractionRing ℤ[X]) X)) := by
  intro _
  set ψ : ℚ[X] →+* FractionRing ℤ[X] :=
    eval₂RingHom (Rat.castHom (FractionRing ℤ[X])) (algebraMap ℤ[X] (FractionRing ℤ[X]) X)
  have hcomp : ψ.comp (mapRingHom (Int.castRingHom ℚ)) = algebraMap ℤ[X] (FractionRing ℤ[X]) := by
    ext k <;> simp [ψ]
  refine (injective_iff_map_eq_zero ψ).mpr fun q hq0 ↦ ?_
  let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q.coeff i).pos
  have hint_coeff : ∀ i : ℕ, ∃ m : ℤ, (D : ℚ) * q.coeff i = m := fun i ↦ by
    by_cases hi : i ∈ q.support
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (q.coeff j).den) hi
      refine ⟨(k : ℤ) * (q.coeff i).num, ?_⟩
      have hD_eq : (D : ℚ) = ((q.coeff i).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
      rw [hD_eq, mul_assoc, mul_comm (k : ℚ), ← mul_assoc, Rat.den_mul_eq_num]; push_cast; ring
    · rw [notMem_support_iff.mp hi, mul_zero]; exact ⟨0, by simp⟩
  choose m hm using hint_coeff
  let p₀ : ℤ[X] := ∑ i ∈ q.support, monomial i (m i)
  have hp₀_map : p₀.map (Int.castRingHom ℚ) = C (D : ℚ) * q := by
    ext i; rw [coeff_map, coeff_C_mul, finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq, Int.coe_castRingHom]
    split_ifs with hi
    · exact (hm i).symm
    · rw [notMem_support_iff.mp hi, mul_zero, Int.cast_zero]
  have hp₀_alg : algebraMap ℤ[X] (FractionRing ℤ[X]) p₀ = 0 := by
    have h1 := congr_arg ψ hp₀_map
    have h2 : ψ (p₀.map (Int.castRingHom ℚ)) = algebraMap ℤ[X] (FractionRing ℤ[X]) p₀ :=
      RingHom.congr_fun hcomp p₀
    rwa [h2, map_mul, hq0, mul_zero] at h1
  have hp₀_zero : p₀ = 0 :=
    IsFractionRing.injective ℤ[X] (FractionRing ℤ[X]) (hp₀_alg.trans (map_zero _).symm)
  have hDq_zero : C (D : ℚ) * q = 0 := by rw [← hp₀_map, hp₀_zero, Polynomial.map_zero]
  exact (mul_eq_zero.mp hDq_zero).resolve_left (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_pos.ne'))

/-- **Bousch's integrality theorem**: for every $n, k \in \mathbb{N}$, the $k$-th coefficient of
`Polynomial.quadraticDynatomicDiscrRat n` is an integer (`den = 1`). -/
theorem den_coeff_quadraticDynatomicDiscrRat (n k : ℕ) :
    ((quadraticDynatomicDiscrRat n).coeff k).den = 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [quadraticDynatomicDiscrRat_zero, coeff_one]; split_ifs <;> simp
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  let K := FractionRing ℤ[X]
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective ℤ[X] K)
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (RingHom.injective (algebraMap K L))
  set B : L := algebraMap ℤ[X] L X
  set P_L : L[X] := X ^ 2 + C (B / 4)
  set F : L[X] := P_L.polyIterate n - X
  obtain ⟨hF_mon, _⟩ := monic_X_sq_add_C_polyIterate_sub_X (B / 4) hn
  have h2z_int : ∀ z : L, F.eval z = 0 → IsIntegral ℤ[X] (2 * z) := fun z hz ↦ by
    have hz_eq : (P_L.polyIterate n).eval z = z := sub_eq_zero.mp (by simpa [F] using hz)
    refine ⟨bouschAuxPoly n - C ((2 : ℤ[X]) ^ (2 ^ n - 1)) * X, monic_bouschAuxPoly_sub hn, ?_⟩
    rw [← aeval_def, map_sub, map_mul, aeval_bouschAuxPoly n z, hz_eq, aeval_C, aeval_X, map_pow,
      map_ofNat]
    have hpow2 : (2 : L) ^ (2 ^ n) = (2 : L) ^ (2 ^ n - 1) * 2 := by
      have hexp : 2 ^ n = (2 ^ n - 1) + 1 := by have := Nat.one_le_pow n 2 (by decide); omega
      rw [← pow_succ, ← hexp]
    rw [hpow2]; ring
  have hderiv_int : ∀ z ∈ F.roots, IsIntegral ℤ[X] (F.derivative.eval z) := fun z hz ↦ by
    have hz_iter : (fun y ↦ P_L.eval y)^[n] z = z := by
      have hz_ev : F.eval z = 0 := (mem_roots hF_mon.ne_zero).mp hz
      rw [eval_sub, eval_polyIterate, eval_X, sub_eq_zero] at hz_ev; exact hz_ev
    have hwk_int : ∀ j : ℕ, IsIntegral ℤ[X] (2 * (fun y ↦ P_L.eval y)^[j] z) := fun j ↦
      h2z_int _ <| by
        rw [eval_sub, eval_polyIterate, eval_X, sub_eq_zero, ← Function.iterate_add_apply,
          add_comm n j, Function.iterate_add_apply, hz_iter]
    have hP_deriv : P_L.derivative = 2 * X := by
      simp only [P_L, pow_two, derivative_add, derivative_mul, derivative_X, derivative_C,
        one_mul, mul_one, add_zero]; ring
    have hF_deriv : F.derivative.eval z =
        (∏ j ∈ Finset.range n, (2 * (fun y ↦ P_L.eval y)^[j] z)) - 1 := by
      simp only [F, derivative_sub, derivative_X, eval_sub, eval_one, eval_derivative_polyIterate,
        hP_deriv, eval_mul, eval_ofNat, eval_X]
    rw [hF_deriv]
    exact (Finset.prod_induction _ (IsIntegral ℤ[X]) (fun _ _ ha hb ↦ ha.mul hb) isIntegral_one
      fun j _ ↦ hwk_int j).sub isIntegral_one
  have hdiscr_int_L : IsIntegral ℤ[X] F.discr := by
    have hprod := hF_mon.prod_roots_eval_derivative (IsAlgClosed.splits F)
    have hsign_sq : ((-1 : L) ^ (F.natDegree * (F.natDegree - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hdiscr_eq : F.discr =
        (-1 : L) ^ (F.natDegree * (F.natDegree - 1) / 2) *
          (F.roots.map fun a ↦ F.derivative.eval a).prod := by
      linear_combination (-1 : L) ^ (F.natDegree * (F.natDegree - 1) / 2) * hprod.symm +
        F.discr * hsign_sq.symm
    rw [hdiscr_eq]
    refine ((isIntegral_one.neg).pow _).mul (isIntegral_multiset_prod _ fun _ hy ↦ ?_)
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy; exact hderiv_int z hz
  set ψ : ℚ[X] →+* K := eval₂RingHom (Rat.castHom K) (algebraMap ℤ[X] K X)
  set θ : ℚ[X] →+* L := (algebraMap K L).comp ψ
  have hθ_quarter_X : θ (C (1 / 4 : ℚ) * X) = B / 4 := by
    have hθX : θ X = B := by simp [θ, ψ, B, ← IsScalarTower.algebraMap_apply ℤ[X] K L]
    have hθ4 : θ (C (1 / 4 : ℚ)) = (1 / 4 : L) := by
      change (algebraMap K L) (ψ (C (1 / 4 : ℚ))) = (1 / 4 : L)
      have hψ4 : ψ (C (1 / 4 : ℚ)) = (1 / 4 : K) := by simp [ψ]
      rw [hψ4, one_div, map_inv₀, map_ofNat, ← one_div]
    rw [map_mul, hθ4, hθX]; ring
  set Q_rat : (ℚ[X])[X] := X ^ 2 + C (C (1 / 4 : ℚ) * X : ℚ[X])
  have hQ_map : Q_rat.map θ = P_L := by
    dsimp [Q_rat, P_L]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hθ_quarter_X]
  have hF_map : (Q_rat.polyIterate n - X).map θ = F := by
    rw [Polynomial.map_sub, map_polyIterate, Polynomial.map_X, hQ_map]
  obtain ⟨hQ_iter_mon, _⟩ := monic_X_sq_add_C_polyIterate_sub_X (C (1 / 4 : ℚ) * X : ℚ[X]) hn
  have hdiscr_θ : F.discr = algebraMap K L (ψ (quadraticDynatomicDiscrRat n)) := by
    rw [← hF_map, hQ_iter_mon.discr_map θ, quadraticDynatomicDiscrRat_of_one_le hn]; rfl
  rw [hdiscr_θ] at hdiscr_int_L
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp hdiscr_int_L)
  have hcomp : ψ.comp (mapRingHom (Int.castRingHom ℚ)) = algebraMap ℤ[X] K := by ext m <;> simp [ψ]
  have hq_eq : quadraticDynatomicDiscrRat n = p.map (Int.castRingHom ℚ) :=
    ratPolyToFractionRingIntPoly_injective (hp.symm.trans (RingHom.congr_fun hcomp p).symm)
  rw [hq_eq, coeff_map, Int.coe_castRingHom, Rat.den_intCast]

/-- Bousch's integer quadratic dynatomic discriminant polynomial $\Delta_n \in \mathbb{Z}[X]$,
extracted from `Polynomial.quadraticDynatomicDiscrRat n` by taking coefficient numerators. -/
noncomputable def quadraticDynatomicDiscr (n : ℕ) : ℤ[X] :=
  ∑ i ∈ (quadraticDynatomicDiscrRat n).support,
    Polynomial.monomial i ((quadraticDynatomicDiscrRat n).coeff i).num

/-- Definitional unfolding of `Polynomial.quadraticDynatomicDiscr`. -/
theorem quadraticDynatomicDiscr_def (n : ℕ) :
    quadraticDynatomicDiscr n =
      ∑ i ∈ (quadraticDynatomicDiscrRat n).support,
        Polynomial.monomial i ((quadraticDynatomicDiscrRat n).coeff i).num := rfl

/-- Mapping `Polynomial.quadraticDynatomicDiscr n` to $\mathbb{Q}[X]$ recovers
`Polynomial.quadraticDynatomicDiscrRat n`. -/
theorem map_quadraticDynatomicDiscr_rat (n : ℕ) :
    (quadraticDynatomicDiscr n).map (Int.castRingHom ℚ) = quadraticDynatomicDiscrRat n := by
  ext k; rw [coeff_map, quadraticDynatomicDiscr_def, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Int.coe_castRingHom]
  split_ifs with hk
  · exact Rat.intCast_num_of_den_eq_one (den_coeff_quadraticDynatomicDiscrRat n k)
  · rw [notMem_support_iff.mp hk, Int.cast_zero]

/-- Base value $\Delta_0 = 1 \in \mathbb{Z}[X]$. -/
@[simp, grind =] theorem quadraticDynatomicDiscr_zero : quadraticDynatomicDiscr 0 = 1 := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_quadraticDynatomicDiscr_rat, quadraticDynatomicDiscrRat_zero, Polynomial.map_one]

/-- For every $n \ge 1$ and $c \in \mathbb{C}$, the discriminant of $Q_c^{[n]}(X) - X \in
\mathbb{C}[X]$ equals $\Delta_n(4 c)$. -/
theorem discr_polyIterate_quadraticPoly_sub_X {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    ((Complex.quadraticPoly c).polyIterate n - X).discr =
      Polynomial.aeval (4 * c) (quadraticDynatomicDiscr n) := by
  set ev : ℚ[X] →+* ℂ := (Polynomial.aeval (4 * c)).toRingHom
  set Q_rat : (ℚ[X])[X] := X ^ 2 + C (C (1 / 4 : ℚ) * X : ℚ[X])
  have hev_quarter : ev (C (1 / 4 : ℚ) * X) = c := by
    change Polynomial.aeval (4 * c) (C (1 / 4 : ℚ) * X : ℚ[X]) = c
    rw [map_mul, aeval_C, aeval_X, eq_ratCast]; push_cast; ring
  have hQ_map : Q_rat.map ev = Complex.quadraticPoly c := by
    dsimp [Q_rat]
    rw [Complex.quadraticPoly_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hev_quarter]
  have hiter_map : (Q_rat.polyIterate n - X).map ev =
      (Complex.quadraticPoly c).polyIterate n - X := by
    rw [Polynomial.map_sub, map_polyIterate, Polynomial.map_X, hQ_map]
  obtain ⟨hQ_mon, _⟩ := monic_X_sq_add_C_polyIterate_sub_X (C (1 / 4 : ℚ) * X : ℚ[X]) hn
  rw [← hiter_map, hQ_mon.discr_map ev, ← quadraticDynatomicDiscrRat_of_one_le hn]
  change Polynomial.aeval (4 * c) (quadraticDynatomicDiscrRat n) = _
  rw [← map_quadraticDynatomicDiscr_rat n]
  exact Polynomial.aeval_map_algebraMap ℚ (4 * c) (quadraticDynatomicDiscr n)

/-- Uniqueness of Bousch's dynatomic discriminant polynomial: for $n \ge 1$, any integer polynomial
$P \in \mathbb{Z}[X]$ satisfying $\mathrm{discr}(Q_c^{[n]}(X) - X) = P(4 c)$ for all
$c \in \mathbb{C}$ equals `Polynomial.quadraticDynatomicDiscr n`. -/
theorem eq_quadraticDynatomicDiscr_of_forall_aeval {n : ℕ} (hn : 1 ≤ n) {P : ℤ[X]}
    (hP : ∀ c : ℂ, ((Complex.quadraticPoly c).polyIterate n - X).discr =
      Polynomial.aeval (4 * c) P) :
    P = quadraticDynatomicDiscr n := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.funext; intro b
  have hb := (hP (b / 4)).symm.trans (discr_polyIterate_quadraticPoly_sub_X hn (b / 4))
  rw [show 4 * (b / 4) = b by ring] at hb
  rw [show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl, eval_map_algebraMap, eval_map_algebraMap]
  exact hb

/-- For every $n \ge 1$, there exists a unique integer polynomial $P \in \mathbb{Z}[X]$ such that
$\mathrm{discr}(Q_c^{[n]}(X) - X) = P(4 c)$ for all $c \in \mathbb{C}$. -/
theorem existsUnique_discr_polyIterate_quadraticPoly_sub_X {n : ℕ} (hn : 1 ≤ n) :
    ∃! P : ℤ[X], ∀ c : ℂ,
      ((Complex.quadraticPoly c).polyIterate n - X).discr = Polynomial.aeval (4 * c) P :=
  ⟨quadraticDynatomicDiscr n, discr_polyIterate_quadraticPoly_sub_X hn,
    fun _ hP ↦ eq_quadraticDynatomicDiscr_of_forall_aeval hn hP⟩

/-! ### Degree, sign-monicity, mod-2 constant term, and closed forms for $n = 1, 2$ -/

private lemma norm_lt_two_mul_sqrt_of_iterate_quadraticMap_eq {c : ℝ} (hc : 9 < c) {n : ℕ}
    (hn : 1 ≤ n) {z : ℂ} (hz : (Complex.quadraticMap (c : ℂ))^[n] z = z) :
    ‖z‖ < 2 * Real.sqrt c := by
  set s : ℝ := Real.sqrt c
  have hc_pos : 0 < c := by linarith
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc_pos.le
  have hs_gt_three : 3 < s := by
    have : Real.sqrt 9 < Real.sqrt c := Real.sqrt_lt_sqrt (by norm_num) hc
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  by_contra hge; push Not at hge
  have hgrow : ∀ m : ℕ, 2 ^ m * ‖z‖ ≤ ‖(Complex.quadraticMap (c : ℂ))^[m] z‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      set w : ℂ := (Complex.quadraticMap (c : ℂ))^[m] z
      have hw_ge : 2 * s ≤ ‖w‖ := by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
      have htri : ‖w‖ ^ 2 - c ≤ ‖Complex.quadraticMap (c : ℂ) w‖ := by
        have h := norm_add_le (w ^ 2 + (c : ℂ)) (-(c : ℂ))
        rw [add_neg_cancel_right, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hc_pos, ← Complex.quadraticMap_def] at h
        linarith
      rw [Function.iterate_succ_apply', pow_succ']; nlinarith
  have hn_bound := hz ▸ hgrow n
  have hpow : (2 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  nlinarith

private lemma two_mul_root_norm_bounds {t : ℝ} (ht : 6 < t) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (Complex.quadraticMap (((t / 2) ^ 2 : ℝ) : ℂ))^[n] z = z) (k : ℕ) :
    t - 4 < ‖2 * (Complex.quadraticMap (((t / 2) ^ 2 : ℝ) : ℂ))^[k] z‖ ∧
      ‖2 * (Complex.quadraticMap (((t / 2) ^ 2 : ℝ) : ℂ))^[k] z‖ < t + 4 := by
  set c : ℝ := (t / 2) ^ 2
  have hc9 : 9 < c := by dsimp [c]; nlinarith
  have hsqrt_c : Real.sqrt c = t / 2 := Real.sqrt_sq (by linarith)
  set w : ℂ := (Complex.quadraticMap (c : ℂ))^[k] z
  have hw_next_per :
      (Complex.quadraticMap (c : ℂ))^[n] (Complex.quadraticMap (c : ℂ) w) =
        Complex.quadraticMap (c : ℂ) w := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']; congr 1; dsimp [w]
    rw [← Function.iterate_add_apply, add_comm n k, Function.iterate_add_apply, hz]
  have hw1_lt : ‖Complex.quadraticMap (c : ℂ) w‖ < t := by
    linarith [norm_lt_two_mul_sqrt_of_iterate_quadraticMap_eq hc9 hn hw_next_per]
  have hdiff : |‖w‖ ^ 2 - c| < t := by
    have hc_pos : 0 < c := by linarith
    have hrev := abs_norm_sub_norm_le (w ^ 2) (-(c : ℂ))
    rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
      sub_neg_eq_add, ← Complex.quadraticMap_def] at hrev
    exact hrev.trans_lt hw1_lt
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hdiff
  rw [norm_mul, Complex.norm_ofNat]; dsimp [c] at hlo hhi
  exact ⟨by nlinarith [norm_nonneg w], by nlinarith [norm_nonneg w]⟩

private lemma multiset_prod_bounds {s : Multiset ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (h : ∀ x ∈ s, A ≤ x ∧ x ≤ B) :
    A ^ Multiset.card s ≤ s.prod ∧ s.prod ≤ B ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', pow_succ']
    have ha := h a (Multiset.mem_cons_self a s)
    have hrec := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    exact ⟨mul_le_mul ha.1 hrec.1 (pow_nonneg hA _) (hA.trans ha.1),
      mul_le_mul ha.2 hrec.2 ((pow_nonneg hA _).trans hrec.1) (hA.trans (ha.1.trans ha.2))⟩

private lemma abs_aeval_quadraticDynatomicDiscr_div_bounds {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 6 < t) :
    ((1 - 4 * t⁻¹) ^ n - (t ^ n)⁻¹) ^ (2 ^ n) ≤
        |aeval (t ^ 2) (quadraticDynatomicDiscr n)| / (t ^ 2) ^ (n * 2 ^ (n - 1)) ∧
      |aeval (t ^ 2) (quadraticDynatomicDiscr n)| / (t ^ 2) ^ (n * 2 ^ (n - 1)) ≤
        ((1 + 4 * t⁻¹) ^ n + (t ^ n)⁻¹) ^ (2 ^ n) := by
  set D : ℤ[X] := quadraticDynatomicDiscr n
  set M : ℕ := n * 2 ^ (n - 1)
  have ht_pos : 0 < t := by linarith
  set c : ℂ := (((t / 2) ^ 2 : ℝ) : ℂ)
  have h4c : 4 * c = ((t ^ 2 : ℝ) : ℂ) := by dsimp [c]; push_cast; ring
  set F : ℂ[X] := (Complex.quadraticPoly c).polyIterate n - X
  have hF_md : F.Monic ∧ F.natDegree = 2 ^ n := by
    dsimp [F]; rw [Complex.quadraticPoly_def]; exact monic_X_sq_add_C_polyIterate_sub_X c hn
  obtain ⟨hF_mon, hF_deg⟩ := hF_md
  have hF_card : Multiset.card F.roots = 2 ^ n := by
    rw [← (IsAlgClosed.splits F).natDegree_eq_card_roots, hF_deg]
  have hdiscr_norm : |aeval (t ^ 2) D| = (F.roots.map fun z ↦ ‖F.derivative.eval z‖).prod := by
    have h1 := h4c ▸ discr_polyIterate_quadraticPoly_sub_X hn c
    have hcast : Polynomial.aeval ((t ^ 2 : ℝ) : ℂ) D = ((aeval (t ^ 2) D : ℝ) : ℂ) := by
      rw [aeval_def, aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range]; push_cast; simp
    have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
    have hprod := congr_arg norm (hF_mon.prod_roots_eval_derivative (IsAlgClosed.splits F))
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, h1, hcast, Complex.norm_real,
      Real.norm_eq_abs, hnorm_prod, Multiset.map_map] at hprod
    exact hprod.symm
  have hroot_est : ∀ z ∈ F.roots,
      (t - 4) ^ n - 1 ≤ ‖F.derivative.eval z‖ ∧ ‖F.derivative.eval z‖ ≤ (t + 4) ^ n + 1 :=
    fun z hz ↦ by
      have hz_per : (Complex.quadraticMap c)^[n] z = z := by
        have h : F.eval z = 0 := (mem_roots hF_mon.ne_zero).mp hz
        rwa [eval_sub, eval_polyIterate, Complex.eval_quadraticPoly_eq_quadraticMap, eval_X,
          sub_eq_zero] at h
      have hderiv_eq : F.derivative.eval z =
          (∏ k ∈ Finset.range n, (2 * (Complex.quadraticMap c)^[k] z)) - 1 := by
        simp only [F, derivative_sub, derivative_X, eval_sub, eval_one,
          eval_derivative_polyIterate, Complex.eval_quadraticPoly_eq_quadraticMap,
          Complex.derivative_quadraticPoly, eval_mul, eval_ofNat, eval_X]
      set prodZ : ℂ := ∏ k ∈ Finset.range n, (2 * (Complex.quadraticMap c)^[k] z)
      have hprod_bounds : ∀ m : ℕ,
          (t - 4) ^ m ≤ ∏ k ∈ Finset.range m, ‖2 * (Complex.quadraticMap c)^[k] z‖ ∧
            ∏ k ∈ Finset.range m, ‖2 * (Complex.quadraticMap c)^[k] z‖ ≤ (t + 4) ^ m := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, pow_succ, pow_succ]
          have hbm := two_mul_root_norm_bounds ht hn hz_per m
          exact ⟨mul_le_mul ih.1 hbm.1.le (by linarith) ((pow_nonneg (by linarith) m).trans ih.1),
            mul_le_mul ih.2 hbm.2.le (norm_nonneg _) (by positivity)⟩
      have hnorm_p : ‖prodZ‖ = ∏ k ∈ Finset.range n, ‖2 * (Complex.quadraticMap c)^[k] z‖ :=
        norm_prod _ _
      rw [hderiv_eq]
      refine ⟨?_, (norm_sub_le prodZ 1).trans
        (by rw [norm_one, hnorm_p]; linarith [(hprod_bounds n).2])⟩
      have htri := norm_add_le (prodZ - 1) 1
      rw [sub_add_cancel, norm_one, hnorm_p] at htri; linarith [(hprod_bounds n).1]
  have ht4_nonneg : 0 ≤ (t - 4) ^ n - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (t - 4) ^ n :=
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn : (2 : ℝ) ^ 1 ≤ 2 ^ n).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith) n)
    linarith
  have hmb := multiset_prod_bounds (s := F.roots.map fun z ↦ ‖F.derivative.eval z‖) ht4_nonneg
    fun x hx ↦ by obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx; exact hroot_est z hz
  rw [Multiset.card_map, hF_card, ← hdiscr_norm] at hmb
  have hdenom : (t ^ 2) ^ M = (t ^ n) ^ (2 ^ n) := by
    have hexp_M : 2 * M = n * 2 ^ n := by
      dsimp [M]; rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
      rw [Nat.add_sub_cancel, pow_succ']; ring
    rw [← pow_mul, hexp_M, pow_mul]
  have hrew_lo : ((t - 4) ^ n - 1) / t ^ n = (1 - 4 * t⁻¹) ^ n - (t ^ n)⁻¹ := by
    rw [sub_div, ← div_pow, one_div]; congr 1; field_simp [ht_pos.ne']
  have hrew_hi : ((t + 4) ^ n + 1) / t ^ n = (1 + 4 * t⁻¹) ^ n + (t ^ n)⁻¹ := by
    rw [add_div, ← div_pow, one_div]; congr 1; field_simp [ht_pos.ne']
  rw [hdenom, ← hrew_lo, ← hrew_hi, div_pow, div_pow]
  exact ⟨div_le_div_of_nonneg_right hmb.1 (by positivity),
    div_le_div_of_nonneg_right hmb.2 (by positivity)⟩

private lemma tendsto_abs_aeval_quadraticDynatomicDiscr_div {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun t : ℝ ↦ |aeval (t ^ 2) (quadraticDynatomicDiscr n)| / (t ^ 2) ^ (n * 2 ^ (n - 1)))
      atTop (𝓝 1) := by
  have ht_inv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have htn_inv : Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
  have hlo : Tendsto (fun t : ℝ ↦ ((1 - 4 * t⁻¹) ^ n - (t ^ n)⁻¹) ^ (2 ^ n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - 4 * t⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (ht_inv.const_mul 4)
    simpa using ((h1.pow n).sub htn_inv).pow (2 ^ n)
  have hhi : Tendsto (fun t : ℝ ↦ ((1 + 4 * t⁻¹) ^ n + (t ^ n)⁻¹) ^ (2 ^ n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + 4 * t⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (ht_inv.const_mul 4)
    simpa using ((h1.pow n).add htn_inv).pow (2 ^ n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_atTop.mpr ⟨7, fun _ ht ↦
      (abs_aeval_quadraticDynatomicDiscr_div_bounds hn (by linarith)).1⟩)
    (eventually_atTop.mpr ⟨7, fun _ ht ↦
      (abs_aeval_quadraticDynatomicDiscr_div_bounds hn (by linarith)).2⟩)

private lemma tendsto_abs_aeval_int_poly_div_pow_natDegree (P : ℤ[X]) :
    Tendsto (fun x : ℝ ↦ |aeval x P| / x ^ P.natDegree) atTop (𝓝 |(P.leadingCoeff : ℝ)|) := by
  set d : ℕ := P.natDegree
  have hsum0 : ∀ m : ℕ, m ≤ d →
      Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range m, (P.coeff i : ℝ) * (x ^ (d - i))⁻¹)
        atTop (𝓝 0) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hp : Tendsto (fun x : ℝ ↦ x ^ (d - m)) atTop atTop := tendsto_pow_atTop (by omega)
      simpa [Finset.sum_range_succ] using
        (ih (by omega)).add (by simpa using (tendsto_inv_atTop_zero.comp hp).const_mul _)
  have hlim_signed : Tendsto
      (fun x : ℝ ↦ (P.leadingCoeff : ℝ) +
        ∑ i ∈ Finset.range d, (P.coeff i : ℝ) * (x ^ (d - i))⁻¹)
      atTop (𝓝 (P.leadingCoeff : ℝ)) := by
    simpa using tendsto_const_nhds.add (hsum0 d le_rfl)
  refine hlim_signed.abs.congr' (eventually_atTop.mpr ⟨(1 : ℝ), fun x hx ↦ ?_⟩)
  dsimp only
  have hx_pos : 0 < x := by linarith
  have heval : aeval x P = ∑ i ∈ Finset.range (d + 1), (P.coeff i : ℝ) * x ^ i := by
    rw [aeval_def, eval₂_eq_sum_range]; simp [d]
  have hdiv : aeval x P / x ^ d = (P.leadingCoeff : ℝ) +
      ∑ i ∈ Finset.range d, (P.coeff i : ℝ) * (x ^ (d - i))⁻¹ := by
    rw [heval, Finset.sum_range_succ, add_div, mul_div_cancel_right₀ _ (by positivity),
      add_comm, Finset.sum_div]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hpow : x ^ d = x ^ i * x ^ (d - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hxi : x ^ i ≠ 0 := pow_ne_zero i hx_pos.ne'
    have hxdi : x ^ (d - i) ≠ 0 := pow_ne_zero (d - i) hx_pos.ne'
    rw [hpow]; field_simp [hxi, hxdi]
  rw [← hdiv, abs_div, abs_of_pos (pow_pos hx_pos d)]

private lemma natDegree_and_abs_leadingCoeff_quadraticDynatomicDiscr {n : ℕ} (hn : 1 ≤ n) :
    (quadraticDynatomicDiscr n).natDegree = n * 2 ^ (n - 1) ∧
      |(quadraticDynatomicDiscr n).leadingCoeff| = 1 := by
  set D : ℤ[X] := quadraticDynatomicDiscr n
  set M : ℕ := n * 2 ^ (n - 1)
  set d : ℕ := D.natDegree
  have hlim_M : Tendsto (fun t : ℝ ↦ |aeval (t ^ 2) D| / (t ^ 2) ^ M) atTop (𝓝 1) :=
    tendsto_abs_aeval_quadraticDynatomicDiscr_div hn
  have hsq_atTop : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hlim_d : Tendsto (fun t : ℝ ↦ |aeval (t ^ 2) D| / (t ^ 2) ^ d) atTop
      (𝓝 |(D.leadingCoeff : ℝ)|) :=
    (tendsto_abs_aeval_int_poly_div_pow_natDegree D).comp hsq_atTop
  have hD_ne : D ≠ 0 := fun h0 ↦ one_ne_zero (tendsto_nhds_unique hlim_M (by simp [h0]))
  have hzero_of_lt : ∀ {a b : ℕ} {L₁ L₂ : ℝ}, a < b →
      Tendsto (fun t : ℝ ↦ |aeval (t ^ 2) D| / (t ^ 2) ^ a) atTop (𝓝 L₁) →
      Tendsto (fun t : ℝ ↦ |aeval (t ^ 2) D| / (t ^ 2) ^ b) atTop (𝓝 L₂) → L₂ = 0 :=
    fun {a b _ _} hab ha hb ↦ by
      have hpow0 : Tendsto (fun t : ℝ ↦ ((t ^ 2) ^ (b - a))⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))).comp hsq_atTop
      have hprod0 : Tendsto
          (fun t : ℝ ↦ (|aeval (t ^ 2) D| / (t ^ 2) ^ a) * ((t ^ 2) ^ (b - a))⁻¹)
          atTop (𝓝 0) := by simpa using ha.mul hpow0
      refine tendsto_nhds_unique hb (hprod0.congr' (eventually_atTop.mpr ⟨(1 : ℝ), fun t _ ↦ ?_⟩))
      dsimp only
      have hpow : (t ^ 2) ^ b = (t ^ 2) ^ a * (t ^ 2) ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hab.le]
      rw [hpow, div_mul_eq_div_div, ← div_eq_mul_inv]
  have hd_eq : d = M := by
    rcases lt_trichotomy d M with hlt | heq | hgt
    · exact absurd (hzero_of_lt hlt hlim_d hlim_M) one_ne_zero
    · exact heq
    · exact absurd (abs_eq_zero.mp (hzero_of_lt hgt hlim_M hlim_d))
        (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hD_ne))
  rw [hd_eq] at hlim_d
  exact ⟨hd_eq, by exact_mod_cast tendsto_nhds_unique hlim_d hlim_M⟩

/-- For every $n \ge 1$, Bousch's dynatomic discriminant polynomial $\Delta_n \in \mathbb{Z}[X]$
has natural degree $n \cdot 2^{n - 1}$. -/
theorem natDegree_quadraticDynatomicDiscr {n : ℕ} (hn : 1 ≤ n) :
    (quadraticDynatomicDiscr n).natDegree = n * 2 ^ (n - 1) :=
  (natDegree_and_abs_leadingCoeff_quadraticDynatomicDiscr hn).1

/-- For every $n \ge 1$, either $\Delta_n$ or $-\Delta_n$ is monic in $\mathbb{Z}[X]$ (equivalently,
the leading coefficient of $\Delta_n$ is $\pm 1$). -/
theorem monic_or_neg_monic_quadraticDynatomicDiscr {n : ℕ} (hn : 1 ≤ n) :
    (quadraticDynatomicDiscr n).Monic ∨ (-quadraticDynatomicDiscr n).Monic := by
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp
      (natDegree_and_abs_leadingCoeff_quadraticDynatomicDiscr hn).2 with hpos | hneg
  · exact Or.inl hpos
  · exact Or.inr (by rw [Monic.def, leadingCoeff_neg, hneg, neg_neg])

private lemma polyIterate_X_sq_commSemiring {R : Type*} [CommSemiring R] (m : ℕ) :
    (X ^ 2 : R[X]).polyIterate m = X ^ (2 ^ m) := by
  induction m with
  | zero => simp [polyIterate_zero]
  | succ m ih => rw [polyIterate_succ, ih, X_pow_comp, ← pow_mul, mul_comm, pow_succ']

private lemma monic_X_pow_two_pow_sub_X {n : ℕ} (hn : 1 ≤ n) :
    (X ^ (2 ^ n) - X : ℤ[X]).Monic := by
  have hlt : (X : ℤ[X]).natDegree < (X ^ (2 ^ n) : ℤ[X]).natDegree := by
    rw [natDegree_X, natDegree_X_pow]
    exact (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hn)
  exact (monic_X_pow (2 ^ n)).sub_of_left (degree_lt_degree hlt)

/-- For every $n \ge 1$, the constant term $\Delta_n(0)$ equals the discriminant of
$X^{2^n} - X \in \mathbb{Z}[X]$. -/
theorem eval_zero_quadraticDynatomicDiscr_eq_discr {n : ℕ} (hn : 1 ≤ n) :
    (quadraticDynatomicDiscr n).eval 0 = (X ^ (2 ^ n) - X : ℤ[X]).discr := by
  apply Int.cast_injective (α := ℂ)
  have h0 := discr_polyIterate_quadraticPoly_sub_X hn 0
  have haeval0 : Polynomial.aeval (4 * (0 : ℂ)) (quadraticDynatomicDiscr n) =
      (((quadraticDynatomicDiscr n).eval 0 : ℤ) : ℂ) := by
    rw [mul_zero, Polynomial.aeval_def, Polynomial.eval₂_at_zero, ← coeff_zero_eq_eval_zero]; simp
  have hQ0 : Complex.quadraticPoly 0 = (X ^ 2 : ℂ[X]) := by simp [Complex.quadraticPoly_def]
  have hmap : (X ^ (2 ^ n) - X : ℤ[X]).map (Int.castRingHom ℂ) = (X ^ (2 ^ n) - X : ℂ[X]) := by
    simp
  rw [← haeval0, ← h0, hQ0, polyIterate_X_sq_commSemiring, ← hmap,
    (monic_X_pow_two_pow_sub_X hn).discr_map (Int.castRingHom ℂ), Int.coe_castRingHom]

/-- For every $n \ge 1$, the constant term $\Delta_n(0)$ is an odd integer. -/
theorem odd_eval_zero_quadraticDynatomicDiscr {n : ℕ} (hn : 1 ≤ n) :
    Odd ((quadraticDynatomicDiscr n).eval 0) := by
  rw [eval_zero_quadraticDynatomicDiscr_eq_discr hn, ← Int.not_even_iff_odd, even_iff_two_dvd]
  set P : ℤ[X] := X ^ (2 ^ n) - X
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change ¬ ((2 : ℕ) : ℤ) ∣ P.discr
  rw [← (monic_X_pow_two_pow_sub_X hn).separable_map_zmod_iff_not_dvd_discr 2]
  have hmap : P.map (Int.castRingHom (ZMod 2)) = (X ^ (2 ^ n) - X : (ZMod 2)[X]) := by simp [P]
  have hderiv : (X ^ (2 ^ n) - X : (ZMod 2)[X]).derivative = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X]
    have hcast0 : ((2 ^ n : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero (ZMod 2) 2, zero_pow (by omega)]
    rw [hcast0, C_0, zero_mul, zero_sub]
  rw [hmap, Separable, hderiv]; exact ⟨0, -1, by ring⟩

/-- For every $n \ge 1$, $\Delta_n(0) \equiv 1 \pmod{2}$. -/
theorem eval_zero_quadraticDynatomicDiscr_modEq_two {n : ℕ} (hn : 1 ≤ n) :
    Int.ModEq 2 ((quadraticDynatomicDiscr n).eval 0) 1 := by
  obtain ⟨k, hk⟩ := odd_eval_zero_quadraticDynatomicDiscr hn
  change (quadraticDynatomicDiscr n).eval 0 % 2 = 1 % 2; omega

/-- Closed-form period-$1$ dynatomic discriminant polynomial: $\Delta_1(X) = -X + 1$. -/
theorem quadraticDynatomicDiscr_one : quadraticDynatomicDiscr 1 = -X + 1 := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_quadraticDynatomicDiscr_rat, quadraticDynatomicDiscrRat_of_one_le le_rfl, polyIterate_one]
  set f : (ℚ[X])[X] := X ^ 2 + C (C (1 / 4 : ℚ) * X : ℚ[X]) - X
  have hdeg : f.degree = 2 := by
    dsimp [f]
    have hrew : (X ^ 2 + C (C (1 / 4 : ℚ) * X : ℚ[X]) - X : (ℚ[X])[X]) =
        X ^ 2 + (-X + C (C (1 / 4 : ℚ) * X : ℚ[X])) := by ring
    rw [hrew, degree_add_eq_left_of_degree_lt]; · simp
    · compute_degree!
  change f.discr = (-X + 1 : ℤ[X]).map (Int.castRingHom ℚ)
  rw [discr_eq_discrim_of_degree_eq_two hdeg]
  have h4 : (4 : ℚ[X]) * (C (1 / 4 : ℚ) * X) = X := by ext k; simp [coeff_C_mul]
  simp only [f, discrim, coeff_sub, coeff_add, coeff_X_pow, coeff_C, coeff_X, Polynomial.map_add,
    Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one]
  norm_num; linear_combination -h4

/-- Closed-form period-$2$ dynatomic discriminant polynomial:
$\Delta_2(X) = (X - 1)(X + 3)^3$. -/
theorem quadraticDynatomicDiscr_two : quadraticDynatomicDiscr 2 = (X - 1) * (X + 3) ^ 3 := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_quadraticDynatomicDiscr_rat,
    quadraticDynatomicDiscrRat_of_one_le (by decide : 1 ≤ 2), polyIterate_two]
  set t : ℚ[X] := C (1 / 4 : ℚ) * X
  have hcomp : ((X ^ 2 + C t : (ℚ[X])[X]).comp (X ^ 2 + C t)) - X =
      X ^ 4 + C (2 * t) * X ^ 2 + C (-1 : ℚ[X]) * X + C (t ^ 2 + t) := by
    simp only [add_comp, pow_comp, X_comp, C_comp, C_add, C_mul, C_pow, C_neg, C_1, C_ofNat]; ring
  rw [hcomp, TauCeti.discr_depressedQuartic]
  have h4t : (4 : ℚ[X]) * t = X := by dsimp [t]; ext k; simp [coeff_C_mul]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  rw [← h4t]; ring

end BouschDiscriminant

end Polynomial

/-! ### Bousch's integrality and mod-2 unit theorem for parabolic quadratic parameters -/

namespace Complex

section BouschModTwo

private lemma isUnit_quotient_two_of_aeval_eq_zero_of_odd_eval_zero {A : Type*} [CommRing A]
    {α : A} {P : ℤ[X]} (haeval : Polynomial.aeval α P = 0) (hodd : Odd (P.eval 0)) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : A)}) α) := by
  set c₀ : ℤ := P.eval 0
  obtain ⟨Q, hQ⟩ : (Polynomial.X : ℤ[X]) ∣ P - Polynomial.C c₀ :=
    Polynomial.X_dvd_iff.mpr (by simp [c₀, Polynomial.coeff_zero_eq_eval_zero])
  have hrel : α * (-Polynomial.aeval α Q) = (c₀ : A) := by
    have h1 := congr_arg (Polynomial.aeval α) hQ
    rw [map_sub, haeval, Polynomial.aeval_C, eq_intCast (algebraMap ℤ A) c₀, zero_sub, map_mul,
      Polynomial.aeval_X] at h1
    linear_combination h1
  obtain ⟨k, hk⟩ := hodd
  have hc₀ : c₀ = 2 * k + 1 := hk
  set π : A →+* A ⧸ Ideal.span {(2 : A)} := Ideal.Quotient.mk (Ideal.span {(2 : A)})
  have hπ2 : π 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  refine IsUnit.of_mul_eq_one (π (-Polynomial.aeval α Q)) ?_
  rw [← map_mul, hrel, hc₀, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, map_add,
    map_mul, hπ2, zero_mul, map_one, zero_add]

/-- **Bousch's integrality theorem for parabolic quadratic parameters**: if $n \ge 1$ and
$\mathrm{discr}(Q_c^{[n]}(X) - X) = 0$ for $c \in \mathbb{C}$, then $4 c$ is an algebraic integer
over $\mathbb{Z}$. -/
theorem isIntegral_four_mul_of_discr_polyIterate_quadraticPoly_eq_zero {c : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hd : ((quadraticPoly c).polyIterate n - Polynomial.X).discr = 0) :
    IsIntegral ℤ (4 * c) := by
  have haeval : Polynomial.aeval (4 * c) (Polynomial.quadraticDynatomicDiscr n) = 0 := by
    rw [← Polynomial.discr_polyIterate_quadraticPoly_sub_X hn c, hd]
  rcases Polynomial.monic_or_neg_monic_quadraticDynatomicDiscr hn with hmon | hmon
  · exact ⟨Polynomial.quadraticDynatomicDiscr n, hmon, haeval⟩
  · exact ⟨-Polynomial.quadraticDynatomicDiscr n, hmon,
      by rw [← Polynomial.aeval_def, map_neg, haeval, neg_zero]⟩

/-- Any parameter $c \in \mathbb{C}$ satisfying $\mathrm{discr}(Q_c^{[n]}(X) - X) = 0$ for some
$n \ge 1$ is algebraic over $\mathbb{Q}$. -/
theorem isAlgebraic_rat_of_discr_polyIterate_quadraticPoly_eq_zero {c : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hd : ((quadraticPoly c).polyIterate n - Polynomial.X).discr = 0) :
    IsAlgebraic ℚ c := by
  have hc4 : IsIntegral ℚ (4 * c) :=
    (isIntegral_four_mul_of_discr_polyIterate_quadraticPoly_eq_zero hn hd).tower_top
  have hquarter : IsIntegral ℚ (1 / 4 : ℂ) := by
    rw [show (1 / 4 : ℂ) = algebraMap ℚ ℂ (1 / 4 : ℚ) by simp]; exact isIntegral_algebraMap
  have hmul := hquarter.mul hc4
  rw [show (1 / 4 : ℂ) * (4 * c) = c by ring] at hmul; exact hmul.isAlgebraic

private lemma isUnit_quotient_two_of_algHom_four_mul {A : Type*} [CommRing A]
    (ι : A →ₐ[ℤ] ℂ) (hι : Function.Injective ι) {α : A} {c : ℂ} (hα : ι α = 4 * c) {n : ℕ}
    (hn : 1 ≤ n) (hd : ((quadraticPoly c).polyIterate n - Polynomial.X).discr = 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : A)}) α) := by
  have haeval : Polynomial.aeval α (Polynomial.quadraticDynatomicDiscr n) = 0 := hι <| by
    rw [map_zero, ← Polynomial.aeval_algHom_apply, hα,
      ← Polynomial.discr_polyIterate_quadraticPoly_sub_X hn c, hd]
  exact isUnit_quotient_two_of_aeval_eq_zero_of_odd_eval_zero haeval
    (Polynomial.odd_eval_zero_quadraticDynatomicDiscr hn)

/-- **Bousch's mod-$2$ unit theorem** in `(integralClosure ℤ ℂ) ⧸ Ideal.span {2}`: whenever
$n \ge 1$ and $\mathrm{discr}(Q_c^{[n]}(X) - X) = 0$, the algebraic integer $4 c$ maps to a unit
modulo $2$ in the ring of all complex algebraic integers. -/
theorem isUnit_quotient_two_of_discr_polyIterate_quadraticPoly_eq_zero {c : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hd : ((quadraticPoly c).polyIterate n - Polynomial.X).discr = 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : integralClosure ℤ ℂ)})
      ⟨4 * c, isIntegral_four_mul_of_discr_polyIterate_quadraticPoly_eq_zero hn hd⟩) :=
  isUnit_quotient_two_of_algHom_four_mul (integralClosure ℤ ℂ).val Subtype.val_injective rfl hn hd

/-- **Bousch's mod-$2$ unit theorem** in
`(integralClosure ℤ (algebraicClosure ℚ ℂ)) ⧸ Ideal.span {2}`: whenever $n \ge 1$ and
$\mathrm{discr}(Q_c^{[n]}(X) - X) = 0$, the algebraic integer $4 c \in
\mathcal{O}_{\overline{\mathbb{Q}}}$ maps to a unit modulo $2$. -/
theorem isUnit_quotient_two_algebraicClosure_of_discr_polyIterate_eq_zero {c : ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hd : ((quadraticPoly c).polyIterate n - Polynomial.X).discr = 0) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {(2 : integralClosure ℤ (algebraicClosure ℚ ℂ))})
      ⟨⟨4 * c, mem_algebraicClosure_iff'.mpr
          (isIntegral_four_mul_of_discr_polyIterate_quadraticPoly_eq_zero hn hd).tower_top⟩,
        isIntegral_algebraMap_iff.mp
          (isIntegral_four_mul_of_discr_polyIterate_quadraticPoly_eq_zero hn hd)⟩) :=
  isUnit_quotient_two_of_algHom_four_mul
    (((algebraicClosure ℚ ℂ).val.restrictScalars ℤ).comp
      (integralClosure ℤ (algebraicClosure ℚ ℂ)).val)
    (Subtype.val_injective.comp Subtype.val_injective) rfl hn hd

private lemma not_isIntegral_int_half_complex : ¬ IsIntegral ℤ (1 / 2 : ℂ) := by
  intro h
  rw [show (1 / 2 : ℂ) = algebraMap ℚ ℂ (1 / 2 : ℚ) by simp] at h
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp h)
  have hm2 : (2 : ℚ) * (m : ℚ) = 1 := by
    change (2 : ℚ) * algebraMap ℤ ℚ m = 1; rw [hm]; norm_num
  have hm_int : 2 * m = 1 := by exact_mod_cast hm2
  omega

private lemma not_isUnit_quotient_two_neg_six_of_not_isUnit_two {A : Type*} [CommRing A]
    (hnot : ¬ IsUnit (2 : A)) :
    ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : A)}) (-6)) := by
  have : Nontrivial (A ⧸ Ideal.span {(2 : A)}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ hnot (Ideal.span_singleton_eq_top.mp htop)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨-3, by ring⟩)]
  exact not_isUnit_zero

/-- The integer $-6$ is not a unit modulo $2$ in `(integralClosure ℤ ℂ) ⧸ Ideal.span {2}`. -/
theorem not_isUnit_quotient_two_neg_six :
    ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : integralClosure ℤ ℂ)}) (-6)) := by
  refine not_isUnit_quotient_two_neg_six_of_not_isUnit_two fun hu ↦ ?_
  obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
  have h := congr_arg (integralClosure ℤ ℂ).val hu_eq
  rw [map_mul, map_ofNat, map_one, Subalgebra.coe_val] at h
  exact not_isIntegral_int_half_complex ((by linear_combination h / 2 : (u : ℂ) =
      1 / 2) ▸ u.property)

/-- The integer $-6$ is not a unit modulo $2$ in
`(integralClosure ℤ (algebraicClosure ℚ ℂ)) ⧸ Ideal.span {2}`. -/
theorem not_isUnit_quotient_two_algebraicClosure_neg_six :
    ¬ IsUnit
      (Ideal.Quotient.mk (Ideal.span {(2 : integralClosure ℤ (algebraicClosure ℚ ℂ))}) (-6)) := by
  refine not_isUnit_quotient_two_neg_six_of_not_isUnit_two fun hu ↦ ?_
  obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
  have h1 := congr_arg (integralClosure ℤ (algebraicClosure ℚ ℂ)).val hu_eq
  rw [map_mul, map_ofNat, map_one, Subalgebra.coe_val] at h1
  have h2 := congr_arg (algebraicClosure ℚ ℂ).val h1
  rw [map_mul, map_ofNat, map_one, IntermediateField.coe_val] at h2
  have hu_half : ((u : algebraicClosure ℚ ℂ) : ℂ) = 1 / 2 := by linear_combination h2 / 2
  exact not_isIntegral_int_half_complex (hu_half ▸ isIntegral_algebraMap_iff.mpr u.property)

/-- Concrete application of Bousch's mod-$2$ unit obstruction: for $c = -3 / 2 \in \mathbb{C}$
(where $4 c = -6 \in \mathbb{Z}$), $\mathrm{discr}(Q_{-3/2}^{[n]}(X) - X) \ne 0$ for every
$n \ge 1$. -/
theorem discr_polyIterate_quadraticPoly_neg_three_halves_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ((quadraticPoly (-3 / 2)).polyIterate n - Polynomial.X).discr ≠ 0 := by
  intro hd
  have hu := isUnit_quotient_two_of_discr_polyIterate_quadraticPoly_eq_zero hn hd
  have heq : (⟨4 * (-3 / 2 : ℂ),
      isIntegral_four_mul_of_discr_polyIterate_quadraticPoly_eq_zero hn hd⟩ :
      integralClosure ℤ ℂ) = -6 := by
    apply Subtype.ext; change (4 : ℂ) * (-3 / 2) = (integralClosure ℤ ℂ).val (-6)
    rw [map_neg, map_ofNat]; norm_num
  exact not_isUnit_quotient_two_neg_six (heq ▸ hu)

private lemma isIntegral_aeval_int {x : ℂ} (hx : IsIntegral ℤ x) (Q : ℤ[X]) :
    IsIntegral ℤ (Polynomial.aeval x Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial m a =>
    rw [Polynomial.aeval_monomial, eq_intCast]
    exact (isIntegral_intCast a).mul (hx.pow m)

/-- For every parabolic quadratic parameter $c \in \mathbb{C}$, the scaled parameter $4 c$ is an
algebraic integer over $\mathbb{Z}$ (Bousch). -/
theorem IsParabolicQuadratic.isIntegral_four_mul {c : ℂ} (hc : c.IsParabolicQuadratic) :
    IsIntegral ℤ (4 * c) := by
  obtain ⟨n, hn, hd⟩ := isParabolicQuadratic_iff_exists_discr_eq_zero.mp hc
  exact isIntegral_four_mul_of_discr_polyIterate_quadraticPoly_eq_zero hn hd

/-- Every parabolic quadratic parameter $c \in \mathbb{C}$ is algebraic over $\mathbb{Q}$. -/
theorem IsParabolicQuadratic.isAlgebraic_rat {c : ℂ} (hc : c.IsParabolicQuadratic) :
    IsAlgebraic ℚ c := by
  obtain ⟨n, hn, hd⟩ := isParabolicQuadratic_iff_exists_discr_eq_zero.mp hc
  exact isAlgebraic_rat_of_discr_polyIterate_quadraticPoly_eq_zero hn hd

/-- Every parabolic quadratic parameter $c \in \mathbb{C}$ belongs to `algebraicClosure ℚ ℂ`. -/
theorem IsParabolicQuadratic.mem_algebraicClosure {c : ℂ} (hc : c.IsParabolicQuadratic) :
    c ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr hc.isAlgebraic_rat

/-- For every parabolic quadratic parameter $c \in \mathbb{C}$, there exist an algebraic integer
$\gamma \in \mathbb{C}$ over $\mathbb{Z}$ and an integer $k \in \mathbb{Z}$ such that
$(4 c) \gamma = 1 + 2 k$. -/
theorem IsParabolicQuadratic.exists_isIntegral_mul_eq_one_add_two_mul {c : ℂ}
    (hc : c.IsParabolicQuadratic) :
    ∃ γ : ℂ, IsIntegral ℤ γ ∧ ∃ k : ℤ, (4 * c) * γ = 1 + 2 * (k : ℂ) := by
  obtain ⟨n, hn, hd⟩ := isParabolicQuadratic_iff_exists_discr_eq_zero.mp hc
  set P : ℤ[X] := Polynomial.quadraticDynatomicDiscr n
  have haeval : Polynomial.aeval (4 * c) P = 0 := by
    rw [← Polynomial.discr_polyIterate_quadraticPoly_sub_X hn c, hd]
  set c₀ : ℤ := P.eval 0
  obtain ⟨Q, hQ⟩ : (Polynomial.X : ℤ[X]) ∣ P - Polynomial.C c₀ :=
    Polynomial.X_dvd_iff.mpr (by simp [c₀, Polynomial.coeff_zero_eq_eval_zero])
  have hrel : (4 * c) * (-Polynomial.aeval (4 * c) Q) = (c₀ : ℂ) := by
    have h1 := congr_arg (Polynomial.aeval (4 * c)) hQ
    rw [map_sub, haeval, Polynomial.aeval_C, eq_intCast (algebraMap ℤ ℂ) c₀, zero_sub, map_mul,
      Polynomial.aeval_X] at h1
    linear_combination h1
  obtain ⟨k, hk⟩ := Polynomial.odd_eval_zero_quadraticDynatomicDiscr hn
  refine ⟨-Polynomial.aeval (4 * c) Q, (isIntegral_aeval_int hc.isIntegral_four_mul Q).neg, k, ?_⟩
  rw [hrel, show c₀ = 2 * k + 1 from hk]; push_cast; ring

/-- For every parabolic quadratic parameter $c \in \mathbb{C}$, the algebraic integer $4 c$ maps to
a unit in `(integralClosure ℤ ℂ) ⧸ Ideal.span {2}` (Milnor–Bousch). -/
theorem IsParabolicQuadratic.isUnit_quotient_two {c : ℂ} (hc : c.IsParabolicQuadratic) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : integralClosure ℤ ℂ)})
      ⟨4 * c, hc.isIntegral_four_mul⟩) := by
  obtain ⟨n, hn, hd⟩ := isParabolicQuadratic_iff_exists_discr_eq_zero.mp hc
  exact isUnit_quotient_two_of_discr_polyIterate_quadraticPoly_eq_zero hn hd

/-- For every parabolic quadratic parameter $c \in \mathbb{C}$, the algebraic integer
$4 c \in \mathcal{O}_{\overline{\mathbb{Q}}}$ maps to a unit in
`(integralClosure ℤ (algebraicClosure ℚ ℂ)) ⧸ Ideal.span {2}`. -/
theorem IsParabolicQuadratic.isUnit_quotient_two_algebraicClosure {c : ℂ}
    (hc : c.IsParabolicQuadratic) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {(2 : integralClosure ℤ (algebraicClosure ℚ ℂ))})
      ⟨⟨4 * c, mem_algebraicClosure_iff'.mpr hc.isIntegral_four_mul.tower_top⟩,
        isIntegral_algebraMap_iff.mp hc.isIntegral_four_mul⟩) := by
  obtain ⟨n, hn, hd⟩ := isParabolicQuadratic_iff_exists_discr_eq_zero.mp hc
  exact isUnit_quotient_two_algebraicClosure_of_discr_polyIterate_eq_zero hn hd

/-- For every parabolic quadratic parameter $c \in \mathbb{C}$, if $4 c = m$ for an integer
$m \in \mathbb{Z}$, then $m$ is odd. -/
theorem IsParabolicQuadratic.odd_of_four_mul_eq_intCast {c : ℂ} (hc : c.IsParabolicQuadratic)
    {m : ℤ} (hm : 4 * c = m) : Odd m := by
  rw [← Int.not_even_iff_odd]
  rintro ⟨r, rfl⟩
  obtain ⟨γ, hγ, k, hrel⟩ := hc.exists_isIntegral_mul_eq_one_add_two_mul
  have hhalf : (1 / 2 : ℂ) = (r : ℂ) * γ - (k : ℂ) := by
    rw [hm] at hrel; push_cast at hrel; linear_combination -hrel / 2
  exact not_isIntegral_int_half_complex
    (hhalf ▸ ((isIntegral_intCast r).mul hγ).sub (isIntegral_intCast k))

/-- The parameter $c = -3 / 2$ (where $4 c = -6 \in \mathbb{Z}$ is even) is not parabolic. -/
theorem not_isParabolicQuadratic_neg_three_halves : ¬ (-3 / 2 : ℂ).IsParabolicQuadratic := by
  rw [isParabolicQuadratic_iff_exists_discr_eq_zero]
  rintro ⟨n, hn, hd⟩
  exact discr_polyIterate_quadraticPoly_neg_three_halves_ne_zero hn hd

end BouschModTwo

end Complex
