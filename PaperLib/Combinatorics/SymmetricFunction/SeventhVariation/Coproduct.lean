module

public import PaperLib.Combinatorics.SymmetricFunction.SeventhVariation.JacobiTrudi
public import TauCeti.Combinatorics.Young.Interlacing

import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Internal-Quotient Coproduct and Rank-One Evaluation in Macdonald's 7th Variation

Over a finite field $F = \mathbb{F}_q$ with $q = |F|$ elements and a commutative $F$-algebra $A$,
this module establishes Macdonald's internal-quotient matrix factorizations and skew addition
formula for $U \subseteq V$ inside an integral domain $A$, together with the explicit evaluation
of $H_r(U)$ and $S_{\lambda/\mu}(U)$ on $1$-dimensional subspaces $U \subseteq A$ over an
arbitrary commutative $F$-algebra.

## Main declarations

- `SeventhVariation.seventhE_eq_sum_internalQuotient`: elementary coproduct expansion of $E_r(V)$
  across an internal quotient $V \sslash U$ over an integral domain, without assuming Frobenius
  surjectivity.
- `SeventhVariation.intTriMul_seventhEMatrix_internalQuotient`,
  `SeventhVariation.intTriMul_seventhHMatrix_internalQuotient`,
  `SeventhVariation.seventhHMatrix_internalQuotient`: upper-unitriangular matrix factorizations
  $E(V) = \varphi^d(E(U)) \star E(V \sslash U)$, $H(V) = H(V \sslash U) \star \varphi^d(H(U))$,
  and $H(V \sslash U) = H(V) \star \varphi^d(E(U))$ when Frobenius is bijective on $A$.
- `SeventhVariation.seventhSkewSchur_add_formula_sum_Iic`,
  `SeventhVariation.seventhSkewSchur_add_formula`: skew addition formula for $S_{\lambda/\mu}(V)$
  as a sum over $\mu \le \nu \le \lambda$ and as a finitely supported sum over all Young diagrams.
- `SeventhVariation.seventhH_of_finrank_eq_one_pow`,
  `SeventhVariation.seventhH_of_finrank_eq_one`: explicit product formula for $H_r(U)$ on a
  $1$-dimensional subspace $U \subseteq A$ in terms of $\pi(U)$ over any commutative $F$-algebra.
- `SeventhVariation.seventhSkewSchur_of_finrank_eq_one_of_interlacedBy`,
  `SeventhVariation.seventhSkewSchur_of_finrank_eq_one_of_not_interlacedBy`: horizontal-strip
  evaluation and vanishing of $S_{\lambda/\mu}(U)$ when $\dim_F U = 1$.

## References

* Darij Grinberg, *The V/L recursion for Macdonald's 7th Variation Schur polynomials*,
  arXiv:2605.26775 (2026) (source licensed under CC0 1.0).
-/

public section

namespace SeventhVariation

open Finset MvPolynomial

local instance instCoproductModuleFiniteSpanRange {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {ι : Type*} [Finite ι] (f : ι → M) :
    Module.Finite R (Submodule.span R (Set.range f)) :=
  Module.Finite.span_of_finite R (Set.finite_range f)

local instance instCoproductModuleFiniteSpanSingleton {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (x : M) :
    Module.Finite R (Submodule.span R ({x} : Set M)) :=
  Module.Finite.span_of_finite R (Set.finite_singleton x)

/-! ### 1. Internal-Quotient Elementary Expansion and Matrix Factorizations -/

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha]

private lemma one_lt_natCard_of_field (F : Type*) [Field F] [Finite F] : 1 < Nat.card F := by
  let _ := Fintype.ofFinite F; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma neg_one_pow_natCard_pow (F : Type*) [Field F] [Finite F] {R : Type*} [CommRing R]
    [Algebra F R] (s : ℕ) : (-1 : R) ^ (Nat.card F ^ s) = -1 := by
  let _ := Fintype.ofFinite F
  rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F R s (-1), map_neg, map_one]

private lemma subspacePoly_pow_natCard_pow (F : Type*) [Field F] [Fintype F] {A : Type*}
    [CommRing A] [Algebra F A] (U : Submodule F A) [Module.Finite F U] (b : ℕ) :
    subspacePoly F U ^ (Nat.card F ^ b) =
      ∑ k ∈ Finset.range (Module.finrank F U + 1),
        (-1 : Polynomial A) ^ k *
          Polynomial.C (((FiniteField.frobeniusAlgHom F A) ^ b) (seventhE F U k)) *
          Polynomial.X ^ (Nat.card F ^ (Module.finrank F U - k + b)) := by
  let Φ : Polynomial A →ₐ[F] Polynomial A := (FiniteField.frobeniusAlgHom F (Polynomial A)) ^ b
  rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F (Polynomial A) b]
  change Φ (subspacePoly F U) = _; rw [subspacePoly_eq_sum_seventhE F U, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one]; congr 2
  · rw [show Φ (Polynomial.C (seventhE F U k)) =
        (Polynomial.C (seventhE F U k)) ^ (Nat.card F ^ b) from
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply F (Polynomial A) b _, ← Polynomial.C_pow,
      ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A b]
  · rw [show Φ (Polynomial.X ^ (Nat.card F ^ (Module.finrank F U - k))) =
        (Polynomial.X ^ (Nat.card F ^ (Module.finrank F U - k))) ^ (Nat.card F ^ b) from
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply F (Polynomial A) b _, ← pow_mul, ← pow_add]

private lemma coeff_sum_signed_seventhE (F : Type*) [Field F] [Finite F] {A : Type*}
    [CommRing A] [Algebra F A] (V : Submodule F A) [Module.Finite F V] {r₀ : ℕ}
    (hr₀ : r₀ ≤ Module.finrank F V) :
    (subspacePoly F V).coeff (Nat.card F ^ (Module.finrank F V - r₀)) =
      (-1 : A) ^ r₀ * seventhE F V r₀ := by
  have hq : 1 < Nat.card F := one_lt_natCard_of_field F
  rw [subspacePoly_eq_sum_seventhE F V, coeff_finset_sum, Finset.sum_eq_single r₀]
  · rw [show (-1 : Polynomial A) ^ r₀ = Polynomial.C ((-1 : A) ^ r₀) by simp,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro s hs _
    have hs_le : s ≤ Module.finrank F V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow_ne : Nat.card F ^ (Module.finrank F V - s) ≠
        Nat.card F ^ (Module.finrank F V - r₀) := fun heq ↦ by
      have := Nat.pow_right_injective hq heq; omega
    rw [show (-1 : Polynomial A) ^ s = Polynomial.C ((-1 : A) ^ s) by simp,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hpow_ne h.symm)]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₀)))

/-- Elementary coproduct identity $E_r(V) = \sum_{k=0}^{\dim_F U} E_{r-k}(V \sslash U) \cdot
\varphi^{d - \max(r-k, 0)}(E_k(U))$ for finite-dimensional $F$-subspaces $U \subseteq V$ of an
integral domain $A$, where $d = \dim_F(V \sslash U)$, without assuming Frobenius surjectivity. -/
theorem seventhE_eq_sum_internalQuotient (F : Type*) [Field F] [Fintype F] {A : Type*}
    [CommRing A] [IsDomain A] [Algebra F A] {U V : Submodule F A} [Module.Finite F U]
    [Module.Finite F V] (hUV : U ≤ V) (r : ℤ) :
    seventhE F V r =
      ∑ k ∈ Finset.range (Module.finrank F U + 1),
        seventhE F (internalQuotient F V U) (r - (k : ℤ)) *
          ((FiniteField.frobeniusAlgHom F A) ^
            (Module.finrank F (internalQuotient F V U) - (r - (k : ℤ)).toNat))
            (seventhE F U k) := by
  set Q := internalQuotient F V U; set d := Module.finrank F Q; set m := Module.finrank F U
  have hdim : d + m = Module.finrank F V := finrank_internalQuotient_add F hUV
  rcases lt_or_ge r 0 with hr_neg | hr_nonneg
  · rw [seventhE_neg F V hr_neg]
    exact (Finset.sum_eq_zero fun k _ ↦ by rw [seventhE_neg F Q (by omega), zero_mul]).symm
  · rcases lt_or_ge ((d + m : ℕ) : ℤ) r with hr_gt | hr_le
    · rw [seventhE_of_finrank_lt F V (by omega)]
      refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [seventhE_of_finrank_lt F Q (by change (d : ℤ) < r - k; omega), zero_mul]
    · set r₀ : ℕ := r.toNat
      have hr_eq : r = (r₀ : ℤ) := (Int.toNat_of_nonneg hr_nonneg).symm
      have hr₀_le : r₀ ≤ d + m := by omega
      have hq : 1 < Nat.card F := one_lt_natCard_of_field F
      have hcomp : subspacePoly F V = (subspacePoly F Q).comp (subspacePoly F U) :=
        subspacePoly_comp_internalQuotient F hUV
      have hlhs : (subspacePoly F V).coeff (Nat.card F ^ (d + m - r₀)) =
          (-1 : A) ^ r₀ * seventhE F V r₀ := by
        simpa [hdim] using coeff_sum_signed_seventhE F V (r₀ := r₀) (by omega)
      have hrhs_poly : (subspacePoly F Q).comp (subspacePoly F U) =
          ∑ a ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (m + 1),
            Polynomial.C ((-1 : A) ^ (a + k) * (seventhE F Q a *
              ((FiniteField.frobeniusAlgHom F A) ^ (d - a)) (seventhE F U k))) *
              Polynomial.X ^ (Nat.card F ^ (d + m - (a + k))) := by
        rw [subspacePoly_eq_sum_seventhE F Q, Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Polynomial.mul_comp, Polynomial.mul_comp,
          show (-1 : Polynomial A) ^ a = Polynomial.C ((-1 : A) ^ a) by simp,
          Polynomial.C_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
          subspacePoly_pow_natCard_pow F U (d - a), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show m - k + (d - a) = d + m - (a + k) by omega,
          show (-1 : Polynomial A) ^ k = Polynomial.C ((-1 : A) ^ k) by simp,
          pow_add, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
      have hcoeff_eq :=
        congrArg (fun P : Polynomial A ↦ P.coeff (Nat.card F ^ (d + m - r₀))) hcomp
      rw [hlhs, hrhs_poly, Finset.sum_comm, coeff_finset_sum] at hcoeff_eq
      have hrhs : ∑ k ∈ Finset.range (m + 1),
            (∑ a ∈ Finset.range (d + 1),
              Polynomial.C ((-1 : A) ^ (a + k) * (seventhE F Q a *
                ((FiniteField.frobeniusAlgHom F A) ^ (d - a)) (seventhE F U k))) *
                Polynomial.X ^ (Nat.card F ^ (d + m - (a + k)))).coeff
              (Nat.card F ^ (d + m - r₀)) =
          (-1 : A) ^ r₀ * ∑ k ∈ Finset.range (m + 1),
            seventhE F Q ((r₀ : ℤ) - (k : ℤ)) *
              ((FiniteField.frobeniusAlgHom F A) ^ (d - ((r₀ : ℤ) - (k : ℤ)).toNat))
                (seventhE F U k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [coeff_finset_sum]
        by_cases hkr : k ≤ r₀ ∧ r₀ - k ≤ d
        · rw [Finset.sum_eq_single (r₀ - k)]
          · rw [Polynomial.coeff_C_mul_X_pow, show d + m - (r₀ - k + k) = d + m - r₀ by omega,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show r₀ - k + k = r₀ by omega,
              show (r₀ : ℤ) - (k : ℤ) = ((r₀ - k : ℕ) : ℤ) by omega, Int.toNat_natCast]
          · intro a ha hne
            have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hpow_ne : Nat.card F ^ (d + m - (a + k)) ≠
                Nat.card F ^ (d + m - r₀) := fun heq ↦ by
              have := Nat.pow_right_injective hq heq; omega
            rw [Polynomial.coeff_C_mul_X_pow,
              ite_eq_right_iff.mpr fun h ↦ False.elim (hpow_ne h.symm)]
          · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr.2)))
        · have hsum_zero : ∑ a ∈ Finset.range (d + 1),
              (Polynomial.C ((-1 : A) ^ (a + k) * (seventhE F Q a *
                ((FiniteField.frobeniusAlgHom F A) ^ (d - a)) (seventhE F U k))) *
                Polynomial.X ^ (Nat.card F ^ (d + m - (a + k)))).coeff
                (Nat.card F ^ (d + m - r₀)) = 0 := by
            refine Finset.sum_eq_zero fun a ha ↦ ?_
            have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hpow_ne : Nat.card F ^ (d + m - (a + k)) ≠
                Nat.card F ^ (d + m - r₀) := fun heq ↦ by
              have := Nat.pow_right_injective hq heq; omega
            rw [Polynomial.coeff_C_mul_X_pow,
              ite_eq_right_iff.mpr fun h ↦ False.elim (hpow_ne h.symm)]
          rw [hsum_zero]; rcases le_or_gt k r₀ with hkr_le | hkr_gt
          · rw [seventhE_of_finrank_lt F Q (by change (d : ℤ) < r₀ - k; omega),
              zero_mul, mul_zero]
          · rw [seventhE_neg F Q (by omega), zero_mul, mul_zero]
      rw [hrhs] at hcoeff_eq; rw [hr_eq]
      simpa only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] using
        congrArg (((-1 : A) ^ r₀) * ·) hcoeff_eq

private lemma isUpperTriangular_map_zero {m R S G : Type*} [LT m] [Zero R] [Zero S]
    [FunLike G R S] [ZeroHomClass G R S] (f : G) {M : Matrix m m R} (hM : M.IsUpperTriangular) :
    (M.map f).IsUpperTriangular := fun i j hij ↦ by simp [hM hij]

private lemma map_intTriMul {R S G : Type*} [Semiring R] [Semiring S] [FunLike G R S]
    [RingHomClass G R S] (f : G) (M N : Matrix ℤ ℤ R) :
    (intTriMul M N).map f = intTriMul (M.map f) (N.map f) := by
  ext i k; simp [intTriMul_apply, map_sum, map_mul]

private lemma map_one_intMatrix {R S G : Type*} [Semiring R] [Semiring S] [FunLike G R S]
    [RingHomClass G R S] (f : G) : (1 : Matrix ℤ ℤ R).map f = 1 := by
  ext i j; rcases eq_or_ne i j with rfl | hij; · simp
  · simp [Matrix.one_apply_ne hij]

/-- Internal-quotient matrix factorization $E(V) = \varphi^d(E(U)) \star E(V \sslash U)$ in the
upper-triangular $\mathbb{Z} \times \mathbb{Z}$ matrix algebra when Frobenius is bijective on the
integral domain $A$. -/
theorem intTriMul_seventhEMatrix_internalQuotient (F A : Type*) [Field F] [Fintype F]
    [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V] (hUV : U ≤ V) :
    seventhEMatrix F A hφ V =
      intTriMul
        ((seventhEMatrix F A hφ U).map
          (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ)))
        (seventhEMatrix F A hφ (internalQuotient F V U)) := by
  set Q := internalQuotient F V U; set d := Module.finrank F Q; set m := Module.finrank F U
  let φ := frobeniusAlgEquiv F A hφ
  ext i j; rcases lt_or_ge j i with hij | hij
  · rw [isUpperTriangular_seventhEMatrix F A hφ V hij, intTriMul_eq_zero_of_lt _ _ hij]
  · set r : ℕ := (j - i).toNat
    have hj_sub : j - i = (r : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [seventhEMatrix_apply, hj_sub, seventhE_eq_sum_internalQuotient F hUV (r : ℤ),
      map_sum, Finset.mul_sum, intTriMul_apply]
    have hbij : ∑ p ∈ Finset.Icc i j,
          ((seventhEMatrix F A hφ U).map (φ ^ (d : ℤ))) i p * seventhEMatrix F A hφ Q p j =
        ∑ k ∈ Finset.range (r + 1), (Int.negOnePow (r : ℤ) : A) *
          ((φ ^ j) (seventhE F Q ((r : ℤ) - (k : ℤ))) *
            (φ ^ ((d : ℤ) + i + (k : ℤ))) (seventhE F U k)) := by
      refine Finset.sum_nbij (fun p ↦ (p - i).toNat) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega
      · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_coe, Finset.mem_Icc] at hp₁ hp₂
        dsimp only at h; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨i + (k : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro p hp; simp only [Finset.mem_Icc] at hp; set k : ℕ := (p - i).toNat
        have hpi : p - i = (k : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have hjp : j - p = (r : ℤ) - (k : ℤ) := by omega
        simp only [Matrix.map_apply, seventhEMatrix_apply, hpi, hjp]
        rw [map_mul, map_intCast, ← frobeniusAlgEquiv_zpow_add F A hφ (d : ℤ) p,
          show p = i + (k : ℤ) by omega,
          show (d : ℤ) + (i + (k : ℤ)) = (d : ℤ) + i + (k : ℤ) by ring,
          show (Int.negOnePow (k : ℤ) : A) * (φ ^ ((d : ℤ) + i + k)) (seventhE F U k) *
              ((Int.negOnePow ((r : ℤ) - k) : A) * (φ ^ j) (seventhE F Q ((r : ℤ) - k))) =
            ((Int.negOnePow (k : ℤ) : A) * (Int.negOnePow ((r : ℤ) - k) : A)) *
              ((φ ^ j) (seventhE F Q ((r : ℤ) - k)) *
                (φ ^ ((d : ℤ) + i + k)) (seventhE F U k)) by ring,
          ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
          show (k : ℤ) + ((r : ℤ) - (k : ℤ)) = (r : ℤ) by ring]
    rw [hbij]
    let termL (k : ℕ) : A := (Int.negOnePow (r : ℤ) : A) *
      (φ ^ j) (seventhE F Q ((r : ℤ) - (k : ℤ)) *
        ((FiniteField.frobeniusAlgHom F A) ^ (d - ((r : ℤ) - (k : ℤ)).toNat)) (seventhE F U k))
    let termR (k : ℕ) : A := (Int.negOnePow (r : ℤ) : A) *
      ((φ ^ j) (seventhE F Q ((r : ℤ) - (k : ℤ))) *
        (φ ^ ((d : ℤ) + i + (k : ℤ))) (seventhE F U k))
    change ∑ k ∈ Finset.range (m + 1), termL k = ∑ k ∈ Finset.range (r + 1), termR k
    have hL_max : ∑ k ∈ Finset.range (m + 1), termL k =
        ∑ k ∈ Finset.range (max m r + 1), termL k :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; dsimp [termL]
        rw [seventhE_of_finrank_lt F U (by change (m : ℤ) < k; omega), map_zero, mul_zero,
          map_zero, mul_zero]
    have hR_max : ∑ k ∈ Finset.range (r + 1), termR k =
        ∑ k ∈ Finset.range (max m r + 1), termR k :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
        rw [Finset.mem_range, not_lt] at hk; dsimp [termR]
        rw [seventhE_neg F Q (by omega), map_zero, zero_mul, mul_zero]
    rw [hL_max, hR_max]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [termL, termR]
    rcases lt_or_ge (r : ℤ) (k : ℤ) with hlt | hle
    · rw [seventhE_neg F Q (by omega), zero_mul, map_zero, zero_mul, mul_zero]
    · rcases lt_or_ge (d : ℤ) ((r : ℤ) - (k : ℤ)) with hd_lt | hd_ge
      · rw [seventhE_of_finrank_lt F Q hd_lt, zero_mul, map_zero, zero_mul, mul_zero]
      · rw [map_mul, ← frobeniusAlgEquiv_zpow_natCast F A hφ,
          ← frobeniusAlgEquiv_zpow_add F A hφ,
          show j + ((d - ((r : ℤ) - (k : ℤ)).toNat : ℕ) : ℤ) = (d : ℤ) + i + (k : ℤ) by omega]

/-- Internal-quotient matrix factorization $H(V) = H(V \sslash U) \star \varphi^d(H(U))$ in the
upper-triangular $\mathbb{Z} \times \mathbb{Z}$ matrix algebra when Frobenius is bijective on the
integral domain $A$. -/
theorem intTriMul_seventhHMatrix_internalQuotient (F A : Type*) [Field F] [Fintype F]
    [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V] (hUV : U ≤ V) :
    seventhHMatrix F A hφ V =
      intTriMul
        (seventhHMatrix F A hφ (internalQuotient F V U))
        ((seventhHMatrix F A hφ U).map
          ⇑(frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))) := by
  set Q := internalQuotient F V U; let ψ := frobeniusAlgEquiv F A hφ ^ (Module.finrank F Q : ℤ)
  let HV := seventhHMatrix F A hφ V; let EV := seventhEMatrix F A hφ V
  let HQ := seventhHMatrix F A hφ Q; let EQ := seventhEMatrix F A hφ Q
  let HU' := (seventhHMatrix F A hφ U).map ⇑ψ; let EU' := (seventhEMatrix F A hφ U).map ⇑ψ
  have hHV := isUpperTriangular_seventhHMatrix F A hφ V
  have hEV := isUpperTriangular_seventhEMatrix F A hφ V
  have hHQ := isUpperTriangular_seventhHMatrix F A hφ Q
  have hEQ := isUpperTriangular_seventhEMatrix F A hφ Q
  have hHU' := isUpperTriangular_map_zero ψ (isUpperTriangular_seventhHMatrix F A hφ U)
  have hEU' := isUpperTriangular_map_zero ψ (isUpperTriangular_seventhEMatrix F A hφ U)
  have hHE_U' : intTriMul HU' EU' = 1 := by
    rw [← map_intTriMul ψ, intTriMul_seventhHMatrix_seventhEMatrix F A hφ U, map_one_intMatrix]
  have hEV_eq : EV = intTriMul EU' EQ := intTriMul_seventhEMatrix_internalQuotient F A hφ hUV
  have hprod_one : intTriMul (intTriMul HQ HU') EV = 1 := by
    rw [hEV_eq, intTriMul_assoc hHQ hHU' (isUpperTriangular_intTriMul EU' EQ),
      ← intTriMul_assoc hHU' hEU' hEQ, hHE_U', one_intTriMul hEQ,
      intTriMul_seventhHMatrix_seventhEMatrix F A hφ Q]
  calc
    HV = intTriMul 1 HV := (one_intTriMul hHV).symm
    _ = intTriMul (intTriMul (intTriMul HQ HU') EV) HV := by rw [hprod_one]
    _ = intTriMul (intTriMul HQ HU') (intTriMul EV HV) :=
      intTriMul_assoc (isUpperTriangular_intTriMul HQ HU') hEV hHV
    _ = intTriMul (intTriMul HQ HU') 1 := by rw [intTriMul_seventhEMatrix_seventhHMatrix F A hφ V]
    _ = intTriMul HQ HU' := intTriMul_one (isUpperTriangular_intTriMul HQ HU')

/-- Quotient-solving matrix identity $H(V \sslash U) = H(V) \star \varphi^d(E(U))$ in the
upper-triangular $\mathbb{Z} \times \mathbb{Z}$ matrix algebra when Frobenius is bijective on the
integral domain $A$. -/
theorem seventhHMatrix_internalQuotient (F A : Type*) [Field F] [Fintype F] [CommRing A]
    [IsDomain A] [Algebra F A] (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V] (hUV : U ≤ V) :
    seventhHMatrix F A hφ (internalQuotient F V U) =
      intTriMul
        (seventhHMatrix F A hφ V)
        ((seventhEMatrix F A hφ U).map
          ⇑(frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))) := by
  set Q := internalQuotient F V U; let ψ := frobeniusAlgEquiv F A hφ ^ (Module.finrank F Q : ℤ)
  have hHQ := isUpperTriangular_seventhHMatrix F A hφ Q
  have hHU' := isUpperTriangular_map_zero ψ (isUpperTriangular_seventhHMatrix F A hφ U)
  have hEU' := isUpperTriangular_map_zero ψ (isUpperTriangular_seventhEMatrix F A hφ U)
  have hHE_U' : intTriMul ((seventhHMatrix F A hφ U).map ⇑ψ)
      ((seventhEMatrix F A hφ U).map ⇑ψ) = 1 := by
    rw [← map_intTriMul ψ, intTriMul_seventhHMatrix_seventhEMatrix F A hφ U, map_one_intMatrix]
  rw [intTriMul_seventhHMatrix_internalQuotient F A hφ hUV,
    intTriMul_assoc hHQ hHU' hEU', hHE_U', intTriMul_one hHQ]

/-! ### 2. Skew Addition Formula via Cauchy–Binet on Upper-Triangular Intervals -/

private def revBetaIdx (k : ℕ) (nu : YoungDiagram) (r : Fin k) : ℤ :=
  (nu.rowLen (r.rev : ℕ) : ℤ) - 1 - ((r.rev : ℕ) : ℤ)

@[simp]
private lemma revBetaIdx_rev (k : ℕ) (nu : YoungDiagram) (i : Fin k) :
    revBetaIdx k nu i.rev = (nu.rowLen i : ℤ) - 1 - (i : ℤ) := by
  unfold revBetaIdx; rw [Fin.rev_rev]

private lemma strictMono_revBetaIdx (k : ℕ) (nu : YoungDiagram) :
    StrictMono (revBetaIdx k nu) := fun _ _ hr ↦ by
  have hrev := Fin.rev_lt_rev.mpr hr; have hrow := nu.rowLen_anti _ _ hrev.le
  unfold revBetaIdx; omega

private lemma det_submatrix_revBetaIdx_seventhHMatrix {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (W : Submodule F A) [Module.Finite F W] {lam mu : YoungDiagram} {k : ℕ}
    (hlam : lam.colLen 0 ≤ k) (hmu : mu.colLen 0 ≤ k) :
    ((seventhHMatrix F A hφ W).submatrix (revBetaIdx k mu) (revBetaIdx k lam)).det =
      seventhSkewSchur F A hφ W lam mu := by
  have hsub : (seventhHMatrix F A hφ W).submatrix (revBetaIdx k mu) (revBetaIdx k lam) =
      ((seventhHMatrix F A hφ W).submatrix (fun x : Fin k ↦ (mu.rowLen x : ℤ) - 1 - (x : ℤ))
        (fun y : Fin k ↦ (lam.rowLen y : ℤ) - 1 - (y : ℤ))).submatrix
        Fin.revPerm Fin.revPerm := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self Fin.revPerm,
    det_submatrix_seventhHMatrix_eq_seventhSkewSchur F A hφ W hlam hmu]

private lemma det_eq_zero_of_block_zero {R : Type*} [CommRing R] {k : ℕ}
    (N : Matrix (Fin k) (Fin k) R) (r₀ : Fin k)
    (hzero : ∀ i j : Fin k, r₀ ≤ i → j ≤ r₀ → N i j = 0) : N.det = 0 := by
  have hpig : ∀ σ : Equiv.Perm (Fin k), ∃ j : Fin k, j ≤ r₀ ∧ r₀ ≤ σ j := fun σ ↦ by
    by_contra hall; push Not at hall
    let g : Fin (r₀.val + 1) → Fin r₀.val := fun u ↦
      ⟨(σ ⟨u.val, Nat.lt_of_lt_of_le u.isLt r₀.isLt⟩).val, hall _ (Nat.le_of_lt_succ u.isLt)⟩
    have hg_inj : Function.Injective g := fun u₁ u₂ h12 ↦ by
      have hv : (g u₁).val = (g u₂).val := congrArg Fin.val h12; dsimp [g] at hv
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (σ.injective (Fin.ext hv)))
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard; omega
  rw [Matrix.det_apply']; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨j, hj, hσj⟩ := hpig σ
  have hprod : (∏ x : Fin k, N (σ x) x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hzero (σ j) j hσj hj)
  simp [hprod]

private lemma strictMono_sub_val_mono {k : ℕ} {g : Fin k → ℤ} (hg : StrictMono g) :
    Monotone fun r : Fin k ↦ g r - (r : ℤ) := by
  have hstep : ∀ (d : ℕ) (r₁ r₂ : Fin k), (r₂ : ℕ) - (r₁ : ℕ) = d → (r₁ : ℕ) ≤ (r₂ : ℕ) →
      g r₁ - (r₁ : ℤ) ≤ g r₂ - (r₂ : ℤ) := fun d ↦ by
    induction d with
    | zero => intro r₁ r₂ hd hr; obtain rfl : r₁ = r₂ := Fin.ext (by omega); exact le_rfl
    | succ d ih =>
      intro r₁ r₂ hd hr; let c : Fin k := ⟨r₁.val + 1, by omega⟩
      have hc_val : (c : ℕ) = (r₁ : ℕ) + 1 := rfl
      have hgc : g r₁ + 1 ≤ g c := hg (Nat.lt_succ_self r₁.val)
      have hih : g c - (c : ℤ) ≤ g r₂ - (r₂ : ℤ) := ih c r₂ (by omega) (by omega)
      omega
  exact fun r₁ r₂ hr ↦ hstep ((r₂ : ℕ) - (r₁ : ℕ)) r₁ r₂ rfl hr

/-- Finite-sum skew addition formula: for finite-dimensional $F$-subspaces $U \subseteq V$ of an
integral domain $A$ with bijective Frobenius endomorphism $\varphi$ and $d = \dim_F(V \sslash U)$,
$S_{\lambda/\mu}(V) = \sum_{\mu \le \nu \le \lambda} S_{\nu/\mu}(V \sslash U) \cdot
\varphi^d(S_{\lambda/\nu}(U))$. -/
theorem seventhSkewSchur_add_formula_sum_Iic (F A : Type*) [Field F] [Fintype F]
    [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V] (hUV : U ≤ V)
    (lam mu : YoungDiagram) :
    seventhSkewSchur F A hφ V lam mu =
      ∑ nu ∈ @Finset.filter _ (fun nu ↦ mu ≤ nu) (fun _ ↦ Classical.propDecidable _)
        lam.finite_Iic.toFinset,
        seventhSkewSchur F A hφ (internalQuotient F V U) nu mu *
          (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))
            (seventhSkewSchur F A hφ U lam nu) := by
  classical
  by_cases hml : mu ≤ lam
  · set Q := internalQuotient F V U; let ψ := frobeniusAlgEquiv F A hφ ^ (Module.finrank F Q : ℤ)
    let k := lam.colLen 0; have hlam_k : lam.colLen 0 ≤ k := le_rfl
    have hmu_k : mu.colLen 0 ≤ k := YoungDiagram.colLen_le_of_le hml 0
    let a : ℤ := -(k : ℤ) - 1; let b : ℤ := (lam.rowLen 0 : ℤ); let I : Finset ℤ := Finset.Icc a b
    have hmem_I : ∀ {nu : YoungDiagram}, mu ≤ nu → nu ≤ lam → ∀ r : Fin k,
        revBetaIdx k nu r ∈ I := fun hmn hnl r ↦ by
      have := r.rev.isLt; have := YoungDiagram.rowLen_le_of_le hmn (r.rev : ℕ)
      have := YoungDiagram.rowLen_le_of_le hnl (r.rev : ℕ)
      have := lam.rowLen_anti 0 (r.rev : ℕ) (Nat.zero_le _)
      rw [Finset.mem_Icc]; unfold revBetaIdx; omega
    let uI : Fin k → ↥I := fun r ↦ ⟨revBetaIdx k mu r, hmem_I le_rfl hml r⟩
    let vI : Fin k → ↥I := fun r ↦ ⟨revBetaIdx k lam r, hmem_I hml le_rfl r⟩
    let HQ := seventhHMatrix F A hφ Q; let HU' := (seventhHMatrix F A hφ U).map ⇑ψ
    have hHQ := isUpperTriangular_seventhHMatrix F A hφ Q
    have hHU' := isUpperTriangular_map_zero ψ (isUpperTriangular_seventhHMatrix F A hφ U)
    let P : Matrix (Fin k) ↥I A := HQ.submatrix (revBetaIdx k mu) Subtype.val
    let R : Matrix ↥I (Fin k) A := HU'.submatrix Subtype.val (revBetaIdx k lam)
    have hPR : (seventhHMatrix F A hφ V).submatrix (revBetaIdx k mu) (revBetaIdx k lam) =
        P * R := by
      rw [intTriMul_seventhHMatrix_internalQuotient F A hφ hUV]; ext r s
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, R, intTriMul_apply]
      have hu_mem : revBetaIdx k mu r ∈ I := (uI r).property
      have hv_mem : revBetaIdx k lam s ∈ I := (vI s).property
      rw [Finset.mem_Icc] at hu_mem hv_mem
      have hsub : Finset.Icc (revBetaIdx k mu r) (revBetaIdx k lam s) ⊆ I := fun z hz ↦ by
        rw [Finset.mem_Icc] at hz; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_subset hsub]
      · exact (Finset.sum_coe_sort I fun z ↦ HQ (revBetaIdx k mu r) z *
          HU' z (revBetaIdx k lam s)).symm
      · intro z _ hz; rcases not_and_or.mp (Finset.mem_Icc.not.mp hz) with hlt | hgt
        · exact mul_eq_zero_of_left (hHQ (not_le.mp hlt)) _
        · exact mul_eq_zero_of_right _ (hHU' (not_le.mp hgt))
    rw [← det_submatrix_revBetaIdx_seventhHMatrix hφ V hlam_k hmu_k, hPR,
      Matrix.det_mul_eq_sum_orderEmb P R]
    let valid (g : Fin k ↪o ↥I) : Prop := ∀ r : Fin k, uI r ≤ g r ∧ g r ≤ vI r
    have hfilter : ∑ g : Fin k ↪o ↥I, (P.submatrix id g).det * (R.submatrix g id).det =
        ∑ g ∈ Finset.univ.filter valid, (P.submatrix id g).det * (R.submatrix g id).det := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, valid, not_forall] at hg
      obtain ⟨r₀, hr₀⟩ := hg; rcases not_and_or.mp hr₀ with hlt_u | hgt_v
      · have hdet0 : (P.submatrix id g).det = 0 :=
          det_eq_zero_of_block_zero _ r₀ fun i j hi hj ↦
            hHQ (lt_of_le_of_lt (g.monotone hj)
              (lt_of_lt_of_le (not_le.mp hlt_u) ((strictMono_revBetaIdx k mu).monotone hi)))
        rw [hdet0, zero_mul]
      · have hdet0 : (R.submatrix g id).det = 0 :=
          det_eq_zero_of_block_zero _ r₀ fun i j hi hj ↦
            hHU' (lt_of_le_of_lt ((strictMono_revBetaIdx k lam).monotone hj)
              (lt_of_lt_of_le (not_le.mp hgt_v) (g.monotone hi)))
        rw [hdet0, mul_zero]
    rw [hfilter]
    let embOfNu (nu : YoungDiagram) (hmn : mu ≤ nu) (hnl : nu ≤ lam) : Fin k ↪o ↥I :=
      OrderEmbedding.ofStrictMono (fun r ↦ ⟨revBetaIdx k nu r, hmem_I hmn hnl r⟩)
        (fun r₁ r₂ hr ↦ strictMono_revBetaIdx k nu hr)
    symm
    refine Finset.sum_bij (fun nu hnu ↦ embOfNu nu (Finset.mem_filter.mp hnu).2
      ((lam.finite_Iic.mem_toFinset).mp (Finset.mem_filter.mp hnu).1)) ?_ ?_ ?_ ?_
    · intro nu hnu
      have hnl : nu ≤ lam := (lam.finite_Iic.mem_toFinset).mp (Finset.mem_filter.mp hnu).1
      have hmn : mu ≤ nu := (Finset.mem_filter.mp hnu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ⟨?_, ?_⟩⟩
      · change revBetaIdx k mu r ≤ revBetaIdx k nu r
        have := YoungDiagram.rowLen_le_of_le hmn (r.rev : ℕ); unfold revBetaIdx; omega
      · change revBetaIdx k nu r ≤ revBetaIdx k lam r
        have := YoungDiagram.rowLen_le_of_le hnl (r.rev : ℕ); unfold revBetaIdx; omega
    · intro nu₁ hnu₁ nu₂ hnu₂ heq
      have hcol₁ := YoungDiagram.colLen_le_of_le
        ((lam.finite_Iic.mem_toFinset).mp (Finset.mem_filter.mp hnu₁).1) 0
      have hcol₂ := YoungDiagram.colLen_le_of_le
        ((lam.finite_Iic.mem_toFinset).mp (Finset.mem_filter.mp hnu₂).1) 0
      apply YoungDiagram.rowLen_injective; ext i; rcases lt_or_ge i k with hik | hik
      · let r : Fin k := (⟨i, hik⟩ : Fin k).rev
        have hr_eq : revBetaIdx k nu₁ r = revBetaIdx k nu₂ r :=
          congrArg (fun e : Fin k ↪o ↥I ↦ (e r : ℤ)) heq
        rw [revBetaIdx_rev, revBetaIdx_rev] at hr_eq; dsimp only at hr_eq; omega
      · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hcol₁.trans hik),
          YoungDiagram.rowLen_eq_zero_iff.mpr (hcol₂.trans hik)]
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, valid] at hg
      let f : Fin k → ℕ := fun i ↦ ((g i.rev : ℤ) + 1 + (i : ℤ)).toNat
      have hf_cast : ∀ i : Fin k, (f i : ℤ) = (g i.rev : ℤ) + 1 + (i : ℤ) := fun i ↦ by
        have hge : revBetaIdx k mu i.rev ≤ (g i.rev : ℤ) := (hg i.rev).1
        rw [revBetaIdx_rev] at hge; exact Int.toNat_of_nonneg (by omega)
      have hf_anti : Antitone f := fun i₁ i₂ hi ↦ by
        have hmono := strictMono_sub_val_mono (fun r₁ r₂ hr ↦ (g.strictMono hr :
          (g r₁ : ℤ) < (g r₂ : ℤ))) (Fin.rev_le_rev.mpr hi)
        have h1 := hf_cast i₁; have h2 := hf_cast i₂
        have hr1 : (i₁.rev : ℕ) + (i₁ : ℕ) + 1 = k := by
          have := i₁.isLt; rw [Fin.val_rev]; omega
        have hr2 : (i₂.rev : ℕ) + (i₂ : ℕ) + 1 = k := by
          have := i₂.isLt; rw [Fin.val_rev]; omega
        dsimp at hmono; omega
      let nu := YoungDiagram.ofRowLensFin f hf_anti
      have hmn : mu ≤ nu := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
        rcases lt_or_ge i k with hik | hik
        · rw [show i = ((⟨i, hik⟩ : Fin k) : ℕ) from rfl,
            YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨i, hik⟩]
          have hge : revBetaIdx k mu (⟨i, hik⟩ : Fin k).rev ≤
              (g (⟨i, hik⟩ : Fin k).rev : ℤ) := (hg (⟨i, hik⟩ : Fin k).rev).1
          rw [revBetaIdx_rev] at hge; have hc := hf_cast ⟨i, hik⟩
          dsimp only at hge hc ⊢; omega
        · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hmu_k.trans hik)]; exact Nat.zero_le _
      have hnl : nu ≤ lam := YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
        rcases lt_or_ge i k with hik | hik
        · rw [show i = ((⟨i, hik⟩ : Fin k) : ℕ) from rfl,
            YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨i, hik⟩]
          have hle : (g (⟨i, hik⟩ : Fin k).rev : ℤ) ≤
              revBetaIdx k lam (⟨i, hik⟩ : Fin k).rev := (hg (⟨i, hik⟩ : Fin k).rev).2
          rw [revBetaIdx_rev] at hle; have hc := hf_cast ⟨i, hik⟩
          dsimp only at hle hc ⊢; omega
        · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf_anti hik]; exact Nat.zero_le _
      refine ⟨nu, Finset.mem_filter.mpr ⟨(lam.finite_Iic.mem_toFinset).mpr hnl, hmn⟩, ?_⟩
      ext r; change revBetaIdx k nu r = (g r : ℤ); unfold revBetaIdx
      rw [YoungDiagram.rowLen_ofRowLensFin f hf_anti r.rev]
      have hc := hf_cast r.rev; rw [Fin.rev_rev] at hc; omega
    · intro nu hnu
      have hnl : nu ≤ lam := (lam.finite_Iic.mem_toFinset).mp (Finset.mem_filter.mp hnu).1
      have hmn : mu ≤ nu := (Finset.mem_filter.mp hnu).2
      have hnu_k : nu.colLen 0 ≤ k := YoungDiagram.colLen_le_of_le hnl 0
      have hP_sub : P.submatrix id (embOfNu nu hmn hnl) =
          HQ.submatrix (revBetaIdx k mu) (revBetaIdx k nu) := rfl
      have hR_sub : R.submatrix (embOfNu nu hmn hnl) id =
          ((seventhHMatrix F A hφ U).submatrix (revBetaIdx k nu) (revBetaIdx k lam)).map
            ψ.toRingHom := rfl
      rw [hP_sub, det_submatrix_revBetaIdx_seventhHMatrix hφ Q hnu_k hmu_k,
        hR_sub, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        det_submatrix_revBetaIdx_seventhHMatrix hφ U hlam_k hnu_k]; rfl
  · rw [seventhSkewSchur_eq_zero_of_not_le F A hφ V hml]; symm
    refine Finset.sum_eq_zero fun nu hnu ↦ False.elim (hml
      (((Finset.mem_filter.mp hnu).2).trans
        ((lam.finite_Iic.mem_toFinset).mp (Finset.mem_filter.mp hnu).1)))

/-- Finitely supported skew addition formula over all Young diagrams $\nu$:
$S_{\lambda/\mu}(V) = \sum_{\nu} S_{\nu/\mu}(V \sslash U) \cdot \varphi^d(S_{\lambda/\nu}(U))$. -/
theorem seventhSkewSchur_add_formula (F A : Type*) [Field F] [Fintype F]
    [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V] (hUV : U ≤ V)
    (lam mu : YoungDiagram) :
    seventhSkewSchur F A hφ V lam mu =
      ∑ᶠ nu : YoungDiagram,
        seventhSkewSchur F A hφ (internalQuotient F V U) nu mu *
          (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))
            (seventhSkewSchur F A hφ U lam nu) := by
  classical
  let S := lam.finite_Iic.toFinset.filter (fun nu ↦ mu ≤ nu)
  let term (nu : YoungDiagram) : A :=
    seventhSkewSchur F A hφ (internalQuotient F V U) nu mu *
      (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))
        (seventhSkewSchur F A hφ U lam nu)
  have hsupp : Function.support term ⊆ (S : Set YoungDiagram) := fun nu hnu ↦ by
    by_contra hnot; apply hnu; dsimp [term]
    by_cases hnl : nu ≤ lam
    · have hmn : ¬ mu ≤ nu := fun hm ↦
        hnot (Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨(lam.finite_Iic.mem_toFinset).mpr hnl, hm⟩))
      rw [seventhSkewSchur_eq_zero_of_not_le F A hφ _ hmn, zero_mul]
    · rw [seventhSkewSchur_eq_zero_of_not_le F A hφ U hnl, map_zero, mul_zero]
  rw [finsum_eq_sum_of_support_subset term hsupp,
    seventhSkewSchur_add_formula_sum_Iic F A hφ hUV lam mu]

/-! ### 3. Rank-One Evaluation of $H_r(U)$ and $S_{\lambda/\mu}(U)$ -/

/-- Explicit power formula $H_r(U) = (-1)^r \prod_{s=0}^{r-1} \pi(U)^{|F|^s}$ for a
$1$-dimensional $F$-subspace $U \subseteq A$ over any commutative $F$-algebra $A$ (requiring
neither `IsDomain A` nor Frobenius surjectivity). -/
theorem seventhH_of_finrank_eq_one_pow (F : Type*) [Field F] [Finite F] {A : Type*}
    [CommRing A] [Algebra F A] {U : Submodule F A} [Module.Finite F U]
    (hU : Module.finrank F U = 1) (r : ℕ) :
    seventhH F U r = (-1 : A) ^ r * ∏ s ∈ Finset.range r, nonzeroProd F U ^ (Nat.card F ^ s) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · let b : Module.Basis (Fin 1) F U :=
      (Module.finBasis F U).reindex (Fintype.equivOfCardEq (by simp [hU]))
    let v : A := (b 0 : A)
    have hv : v ≠ 0 := fun hv0 ↦ b.ne_zero 0 (Subtype.ext hv0)
    have hU_span : U = Submodule.span F {v} := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hrepr := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        rw [Fin.sum_univ_one, Submodule.coe_smul] at hrepr
        exact Submodule.mem_span_singleton.mpr ⟨b.repr ⟨x, hx⟩ 0, hrepr⟩
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact U.smul_mem c (b 0).property
    have hpi : nonzeroProd F U = -v ^ (Nat.card F - 1) := by
      rw [hU_span, nonzeroProd_span_singleton F hv]
    have hHr : seventhH F U r = v ^ (Nat.card F ^ r - 1) := by
      rw [seventhH_def, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.cast_nonneg r) h,
        Int.toNat_natCast, seventhSchur_eq_aeval_basis F b (YoungDiagram.rect 1 r),
        mvSeventhSchur_one_rectangle F r]; simp [v]
    rw [hHr, hpi]; clear hHr
    have hq : 1 < Nat.card F := one_lt_natCard_of_field F
    symm; induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, show (-1 : A) ^ (r + 1) *
            ((∏ s ∈ Finset.range r, (-v ^ (Nat.card F - 1)) ^ (Nat.card F ^ s)) *
              (-v ^ (Nat.card F - 1)) ^ (Nat.card F ^ r)) =
          (-1 : A) * ((-1 : A) ^ r *
            ∏ s ∈ Finset.range r, (-v ^ (Nat.card F - 1)) ^ (Nat.card F ^ s)) *
            ((-v ^ (Nat.card F - 1)) ^ (Nat.card F ^ r)) by ring,
        ih, show -v ^ (Nat.card F - 1) = (-1 : A) * v ^ (Nat.card F - 1) by ring,
        mul_pow, neg_one_pow_natCard_pow F r, ← pow_mul,
        show (-1 : A) * v ^ (Nat.card F ^ r - 1) *
            ((-1 : A) * v ^ ((Nat.card F - 1) * Nat.card F ^ r)) =
          v ^ (Nat.card F ^ r - 1) * v ^ ((Nat.card F - 1) * Nat.card F ^ r) by ring, ← pow_add]
      congr 1
      have hpos : 1 ≤ Nat.card F ^ r := Nat.one_le_pow r (Nat.card F) (by omega)
      have hle : Nat.card F ^ r ≤ Nat.card F ^ (r + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ r)
      rw [Nat.sub_mul, one_mul, ← pow_succ']; omega

/-- Frobenius-iterate product formula $H_r(U) = (-1)^r \prod_{s=0}^{r-1} \varphi^s(\pi(U))$ for a
$1$-dimensional $F$-subspace $U \subseteq A$ over any commutative $F$-algebra $A$. -/
theorem seventhH_of_finrank_eq_one (F : Type*) [Field F] [Fintype F] {A : Type*}
    [CommRing A] [Algebra F A] {U : Submodule F A} [Module.Finite F U]
    (hU : Module.finrank F U = 1) (r : ℕ) :
    seventhH F U r =
      (-1 : A) ^ r *
        ∏ s ∈ Finset.range r, ((FiniteField.frobeniusAlgHom F A) ^ s) (nonzeroProd F U) := by
  rw [seventhH_of_finrank_eq_one_pow F hU r]; congr 1
  exact Finset.prod_congr rfl fun s _ ↦
    (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A s _).symm

/-- Horizontal-strip evaluation of $S_{\lambda/\mu}(U)$ on a $1$-dimensional subspace $U$: when
$\lambda$ is interlaced by $\mu$ ($\mu_i \ge \lambda_{i+1}$ and $\lambda_i \ge \mu_i$ for all
$i$), $S_{\lambda/\mu}(U) = \prod_{i=0}^{\ell(\lambda)-1} \varphi^{\mu_i - i}(H_{\lambda_i -
\mu_i}(U))$. -/
theorem seventhSkewSchur_of_finrank_eq_one_of_interlacedBy (F A : Type*) [Field F] [Fintype F]
    [CommRing A] [Algebra F A] (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {U : Submodule F A} [Module.Finite F U] (hU : Module.finrank F U = 1)
    {lam mu : YoungDiagram} (h : lam.InterlacedBy mu) :
    seventhSkewSchur F A hφ U lam mu =
      ∏ i ∈ Finset.range (lam.colLen 0),
        (frobeniusAlgEquiv F A hφ ^ ((mu.rowLen i : ℤ) - (i : ℤ)))
          (seventhH F U ((lam.rowLen i : ℤ) - (mu.rowLen i : ℤ))) := by
  let _ := hU; rw [seventhSkewSchur_eq_det F A hφ U le_rfl (YoungDiagram.colLen_le_of_le h.le 0)]
  have htri : (Matrix.of fun i j : Fin (lam.colLen 0) ↦
      (frobeniusAlgEquiv F A hφ ^ ((mu.rowLen j : ℤ) - (j : ℤ)))
        (seventhH F U
          ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))).IsUpperTriangular := by
    intro i j hij; have hj_lt : (j : ℕ) < (i : ℕ) := hij
    have hrow := (lam.rowLen_anti (j + 1) i hj_lt).trans (h.rowLen_succ_le j)
    simp only [Matrix.of_apply]; rw [seventhH_neg F U (by omega), map_zero]
  rw [Matrix.det_of_isUpperTriangular htri]; simp only [Matrix.of_apply]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦
    (frobeniusAlgEquiv F A hφ ^ ((mu.rowLen i : ℤ) - (i : ℤ)))
      (seventhH F U ((lam.rowLen i : ℤ) - (mu.rowLen i : ℤ) - (i : ℤ) + (i : ℤ))))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 2; ring

/-- Horizontal-strip vanishing of $S_{\lambda/\mu}(U)$ on a $1$-dimensional subspace $U$: when
$\lambda$ is not interlaced by $\mu$, $S_{\lambda/\mu}(U) = 0$. -/
theorem seventhSkewSchur_of_finrank_eq_one_of_not_interlacedBy (F A : Type*) [Field F]
    [Fintype F] [CommRing A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {U : Submodule F A} [Module.Finite F U] (hU : Module.finrank F U = 1)
    {lam mu : YoungDiagram} (h : ¬ lam.InterlacedBy mu) :
    seventhSkewSchur F A hφ U lam mu = 0 := by
  by_cases hml : mu ≤ lam
  · rw [YoungDiagram.interlacedBy_iff, not_forall] at h; obtain ⟨i, hi⟩ := h
    have hle_i := YoungDiagram.rowLen_le_of_le hml i
    have hlt_succ : mu.rowLen i < lam.rowLen (i + 1) := by omega
    let j := mu.rowLen i
    have hnot_mu : (i, j) ∉ mu := by rw [YoungDiagram.mem_iff_lt_rowLen]; exact lt_irrefl _
    have hmu_col : mu.colLen j ≤ i := not_lt.mp (YoungDiagram.mem_iff_lt_colLen.not.mp hnot_mu)
    have hlam_col : i + 1 < lam.colLen j :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt_succ)
    refine seventhSkewSchur_eq_zero_unless_colLen_sub_mem F A hφ U ⟨j, Or.inr ?_⟩
    rw [hU]; omega
  · exact seventhSkewSchur_eq_zero_of_not_le F A hφ U hml

/-! ### 4. Concrete Non-Vacuity Witness over $\mathbb{F}_2$ -/

/-- Concrete witness over $\mathbb{F}_2$ inside `MvQPoly 2 (ZMod 2)`: on the plane
$V = \mathrm{span}_{\mathbb{F}_2}(X_0, X_1)$ and line $U = \mathrm{span}_{\mathbb{F}_2}(X_0)$,
$U \le V$, $\dim_{\mathbb{F}_2} U = 1$, $\dim_{\mathbb{F}_2} V = 2$,
$H_2(U) = \pi(U) \varphi(\pi(U)) \ne 0$, and the skew addition formula for $S_{(2)/(1)}(V)$ holds
with nonzero value. -/
theorem seventhH_and_coproduct_mvQPoly_zmodTwo_witness :
    let hφ := bijective_frobeniusAlgHom_mvQPoly 2 (ZMod 2)
    let ι := mvPolynomialToMvQPoly 2 (ZMod 2)
    let U : Submodule (ZMod 2) (MvQPoly 2 (ZMod 2)) :=
      Submodule.span (ZMod 2) {ι (MvPolynomial.X 0)}
    let V : Submodule (ZMod 2) (MvQPoly 2 (ZMod 2)) :=
      (Submodule.span (ZMod 2)
        (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))).map ι.toLinearMap
    U ≤ V ∧
      Module.finrank (ZMod 2) U = 1 ∧
      Module.finrank (ZMod 2) V = 2 ∧
      seventhH (ZMod 2) U 2 =
        nonzeroProd (ZMod 2) U *
          FiniteField.frobeniusAlgHom (ZMod 2) (MvQPoly 2 (ZMod 2)) (nonzeroProd (ZMod 2) U) ∧
      seventhH (ZMod 2) U 2 ≠ 0 ∧
      seventhSkewSchur (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V
        (YoungDiagram.rect 1 2) (YoungDiagram.rect 1 1) ≠ 0 ∧
      seventhSkewSchur (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V
          (YoungDiagram.rect 1 2) (YoungDiagram.rect 1 1) =
        ∑ nu ∈ @Finset.filter _ (fun nu ↦ YoungDiagram.rect 1 1 ≤ nu)
          (fun _ ↦ Classical.propDecidable _) (YoungDiagram.rect 1 2).finite_Iic.toFinset,
          seventhSkewSchur (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ (internalQuotient (ZMod 2) V U)
              nu (YoungDiagram.rect 1 1) *
            (frobeniusAlgEquiv (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ ^
              (Module.finrank (ZMod 2) (internalQuotient (ZMod 2) V U) : ℤ))
              (seventhSkewSchur (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ U
                (YoungDiagram.rect 1 2) nu) := by
  let hφ := bijective_frobeniusAlgHom_mvQPoly 2 (ZMod 2)
  let ι := mvPolynomialToMvQPoly 2 (ZMod 2)
  have hι_inj : Function.Injective ι := mvPolynomialToMvQPoly_injective 2 (ZMod 2)
  let U : Submodule (ZMod 2) (MvQPoly 2 (ZMod 2)) := Submodule.span (ZMod 2) {ι (X 0)}
  let V : Submodule (ZMod 2) (MvQPoly 2 (ZMod 2)) :=
    (Submodule.span (ZMod 2)
      (Set.range (X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))).map ι.toLinearMap
  have hx0_ne : ι (X 0) ≠ 0 := fun h0 ↦
    MvPolynomial.X_ne_zero (0 : Fin 2) (hι_inj (h0.trans (map_zero ι).symm))
  have hUV : U ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨X 0, Submodule.subset_span (Set.mem_range_self 0), rfl⟩)
  have hdimU : Module.finrank (ZMod 2) U = 1 := finrank_span_singleton hx0_ne
  obtain ⟨hdimV, hskew_col_ne, _⟩ := seventhSkewSchur_mvQPoly_zmodTwo_witness
  have hH2_eq : seventhH (ZMod 2) U 2 =
      nonzeroProd (ZMod 2) U *
        FiniteField.frobeniusAlgHom (ZMod 2) (MvQPoly 2 (ZMod 2)) (nonzeroProd (ZMod 2) U) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, seventhH_of_finrank_eq_one (ZMod 2) hdimU 2,
      Finset.prod_range_succ, Finset.prod_range_one, pow_zero, AlgHom.one_apply, pow_one]; ring
  have hpi_ne : nonzeroProd (ZMod 2) U ≠ 0 := by
    have hcard : Nat.card (ZMod 2) - 1 = 1 := by rw [Nat.card_zmod]
    rw [nonzeroProd_span_singleton (ZMod 2) hx0_ne, hcard, pow_one, neg_ne_zero]; exact hx0_ne
  have hH2_ne : seventhH (ZMod 2) U 2 ≠ 0 := by
    rw [hH2_eq]
    exact mul_ne_zero hpi_ne (fun h0 ↦ hpi_ne (hφ.1 (h0.trans (map_zero _).symm)))
  have hE1V_ne : seventhE (ZMod 2) V 1 ≠ 0 := fun hE1 ↦ hskew_col_ne <| by
    have h1 : (YoungDiagram.rect 2 1).rowLen 0 ≤ 1 := by
      simp [YoungDiagram.rowLen_rect]
    have h2 : (YoungDiagram.rect 1 1).rowLen 0 ≤ 1 := by
      simp [YoungDiagram.rowLen_rect]
    rw [seventhSkewSchur_eq_det_seventhE (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V h1 h2,
      Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, YoungDiagram.colLen_rect,
      Nat.zero_lt_one, ↓reduceIte, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : ℤ) - 1 - 0 + 0 = 1 by norm_num, hE1, map_zero]
  have hH1V_eq : seventhH (ZMod 2) V 1 = seventhE (ZMod 2) V 1 := by
    have hrec := sum_frobenius_seventhE_mul_seventhH (ZMod 2) V (r := 1) le_rfl
    rw [hdimV, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec
    simp only [Nat.sub_self, pow_zero, AlgHom.one_apply, Nat.cast_zero, sub_zero,
      Nat.cast_one, sub_self, seventhE_zero, seventhH_zero, mul_one, pow_one,
      Nat.cast_ofNat, show (1 : ℤ) - 2 < 0 by omega, seventhH_neg (ZMod 2) V, mul_zero,
      add_zero] at hrec
    linear_combination hrec
  have hskew_ne : seventhSkewSchur (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V
      (YoungDiagram.rect 1 2) (YoungDiagram.rect 1 1) ≠ 0 := by
    have h1 : (YoungDiagram.rect 1 2).colLen 0 ≤ 1 :=
      (YoungDiagram.le_rect_iff.mp le_rfl).1
    have h2 : (YoungDiagram.rect 1 1).colLen 0 ≤ 1 :=
      (YoungDiagram.le_rect_iff.mp le_rfl).1
    rw [seventhSkewSchur_eq_det (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ V h1 h2, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, YoungDiagram.rowLen_rect, Nat.zero_lt_one,
      ↓reduceIte, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    rw [show (2 : ℤ) - 1 - 0 + 0 = 1 by norm_num, hH1V_eq]
    exact fun h0 ↦ hE1V_ne ((frobeniusAlgEquiv _ _ hφ ^ _).injective (h0.trans (map_zero _).symm))
  exact ⟨hUV, hdimU, hdimV, hH2_eq, hH2_ne, hskew_ne,
    seventhSkewSchur_add_formula_sum_Iic (ZMod 2) (MvQPoly 2 (ZMod 2)) hφ hUV
      (YoungDiagram.rect 1 2) (YoungDiagram.rect 1 1)⟩

end SeventhVariation
