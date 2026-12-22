module

public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.PowerSeries.Entire.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Content

/-!
# Borel–Dwork Rationality Criterion, Kronecker Hankel Criterion, and Fatou's Lemma

Formalizes the analytic-arithmetic rationality criteria used in Dwork's proof of the rationality of
Hasse–Weil zeta functions: integral rationality with normalized constant term (`IsIntRational`) and
its closure properties, Kronecker's Hankel-determinant criterion
(`exists_poly_mul_eq_of_hankelDet_eq_zero`), Fatou's lemma for integer power series
(`isIntRational_of_exists_rat_poly_mul_eq`), and the Borel–Dwork criterion
(`isIntRational_of_entire_quotient`) deducing integral rationality of an integer power series from
an Archimedean exponential coefficient bound together with a `p`-adic meromorphic (quotient of
entire functions) presentation over `ℂ_[p]`.

## Main declarations

* `AlgebraicGeometry.Dwork.IsIntRational`, `AlgebraicGeometry.Dwork.isIntRational_def`
* `AlgebraicGeometry.Dwork.isIntRational_one`, `AlgebraicGeometry.Dwork.IsIntRational.mul`,
  `AlgebraicGeometry.Dwork.IsIntRational.of_mul_eq`, `AlgebraicGeometry.Dwork.isIntRational_prod`,
  `AlgebraicGeometry.Dwork.isIntRational_seqZeta_geom`
* `AlgebraicGeometry.Dwork.isIntRational_seqZeta_two`,
  `AlgebraicGeometry.Dwork.not_isIntRational_zero`
* `AlgebraicGeometry.Dwork.coeff_seqZeta_nonneg_and_le_pow`
* `AlgebraicGeometry.Dwork.hankelMatrix`, `AlgebraicGeometry.Dwork.hankelMatrix_apply`,
  `AlgebraicGeometry.Dwork.exists_poly_mul_eq_of_hankelDet_eq_zero`
* `AlgebraicGeometry.Dwork.isIntRational_of_exists_rat_poly_mul_eq`,
  `AlgebraicGeometry.Dwork.isIntRational_of_entire_quotient`
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace AlgebraicGeometry.Dwork

open Filter Finset Matrix PowerSeries

/-- A formal power series `Z : ℚ⟦X⟧` is integrally rational with normalized constant term:
there exist `P, Q ∈ ℤ[X]` with `P(0) = Q(0) = 1` such that `Q * Z = P` in `ℚ⟦X⟧`. -/
def IsIntRational (Z : ℚ⟦X⟧) : Prop :=
  ∃ P Q : Polynomial ℤ,
    P.coeff 0 = 1 ∧
    Q.coeff 0 = 1 ∧
    (Q.map (Int.castRingHom ℚ)).toPowerSeries * Z =
      (P.map (Int.castRingHom ℚ)).toPowerSeries

/-- Definitional characterization of `IsIntRational`. -/
theorem isIntRational_def (Z : ℚ⟦X⟧) :
    IsIntRational Z ↔
      ∃ P Q : Polynomial ℤ,
        P.coeff 0 = 1 ∧
        Q.coeff 0 = 1 ∧
        (Q.map (Int.castRingHom ℚ)).toPowerSeries * Z =
          (P.map (Int.castRingHom ℚ)).toPowerSeries :=
  Iff.rfl

/-- The constant power series `1` is integrally rational. -/
theorem isIntRational_one : IsIntRational 1 :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- Integral rationality is closed under multiplication of formal power series. -/
theorem IsIntRational.mul {Z₁ Z₂ : ℚ⟦X⟧} (h₁ : IsIntRational Z₁) (h₂ : IsIntRational Z₂) :
    IsIntRational (Z₁ * Z₂) := by
  rcases h₁ with ⟨P₁, Q₁, hP₁, hQ₁, he₁⟩
  rcases h₂ with ⟨P₂, Q₂, hP₂, hQ₂, he₂⟩
  refine ⟨P₁ * P₂, Q₁ * Q₂, by simp [hP₁, hP₂], by simp [hQ₁, hQ₂], ?_⟩
  simp only [Polynomial.map_mul, Polynomial.coe_mul]
  rw [← he₁, ← he₂]; ring

/-- If `Z₁ * Z₂ = Z₃` with both `Z₃` and `Z₂` integrally rational, then `Z₁` is integrally
rational. -/
theorem IsIntRational.of_mul_eq {Z₁ Z₂ Z₃ : ℚ⟦X⟧} (hmul : Z₁ * Z₂ = Z₃)
    (h₃ : IsIntRational Z₃) (h₂ : IsIntRational Z₂) : IsIntRational Z₁ := by
  rcases h₃ with ⟨P₃, Q₃, hP₃, hQ₃, he₃⟩
  rcases h₂ with ⟨P₂, Q₂, hP₂, hQ₂, he₂⟩
  refine ⟨P₃ * Q₂, Q₃ * P₂, by simp [hP₃, hQ₂], by simp [hQ₃, hP₂], ?_⟩
  simp only [Polynomial.map_mul, Polynomial.coe_mul]
  rw [← he₂, ← he₃, ← hmul]; ring

/-- Finite products of integrally rational power series are integrally rational. -/
theorem isIntRational_prod {ι : Type*} (s : Finset ι) (Z : ι → ℚ⟦X⟧)
    (hZ : ∀ i ∈ s, IsIntRational (Z i)) : IsIntRational (∏ i ∈ s, Z i) :=
  prod_induction Z IsIntRational (fun _ _ ↦ IsIntRational.mul) isIntRational_one hZ

/-- For any integer `c`, the geometric zeta series `seqZeta (fun n ↦ (c : ℚ) ^ n)` equals
`(1 - c X)⁻¹` and is integrally rational. -/
theorem isIntRational_seqZeta_geom (c : ℤ) :
    IsIntRational (PowerSeries.seqZeta fun n ↦ (c : ℚ) ^ n) := by
  refine ⟨1, 1 - Polynomial.C c * Polynomial.X, by simp, by simp, ?_⟩
  rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, eq_intCast, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, mul_comm]
  exact seqZeta_geom_mul_one_sub (c : ℚ)

/-- Positive non-vacuity witness: the geometric zeta series for `c = 2` is integrally rational. -/
theorem isIntRational_seqZeta_two :
    IsIntRational (PowerSeries.seqZeta fun n ↦ (2 : ℚ) ^ n) := by
  simpa using isIntRational_seqZeta_geom 2

/-- Negative non-vacuity witness: the zero power series is not integrally rational with normalized
constant term. -/
theorem not_isIntRational_zero : ¬ IsIntRational 0 := by
  rintro ⟨P, Q, hP0, -, hPQ⟩
  have h0 := congrArg (PowerSeries.coeff 0) hPQ
  simp [hP0] at h0

/-- If `0 ≤ c m ≤ B ^ m` for all `m ≥ 1`, then the `k`-th coefficient of `PowerSeries.seqZeta c`
satisfies `0 ≤ coeff k (seqZeta c) ≤ B ^ k`. -/
theorem coeff_seqZeta_nonneg_and_le_pow {c : ℕ → ℚ} {B : ℚ}
    (hc0 : ∀ m, 1 ≤ m → 0 ≤ c m) (hcB : ∀ m, 1 ≤ m → c m ≤ B ^ m) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (PowerSeries.seqZeta c) ∧
    PowerSeries.coeff k (PowerSeries.seqZeta c) ≤ B ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp
    · have hde := congrArg (coeff k) (mk_succ_mul_seqZeta c)
      simp only [coeff_mul, coeff_derivative, coeff_mk] at hde
      have hkpos : (0 : ℚ) < k + 1 := by positivity
      refine ⟨nonneg_of_mul_nonneg_left ?_ hkpos, le_of_mul_le_mul_right ?_ hkpos⟩
      · rw [← hde]; exact sum_nonneg fun p hp ↦ by
          rw [mem_antidiagonal] at hp; exact mul_nonneg (hc0 _ (by omega)) (ih p.2 (by omega)).1
      · rw [← hde]
        calc _ ≤ ∑ _p ∈ antidiagonal k, B ^ (k + 1) := sum_le_sum fun p hp ↦ by
                rw [mem_antidiagonal] at hp
                have h2 := hcB (p.1 + 1) (by omega)
                have h3 := ih p.2 (by omega)
                have := mul_le_mul h2 h3.2 h3.1 ((hc0 _ (by omega)).trans h2)
                rwa [← pow_add, show p.1 + 1 + p.2 = k + 1 by omega] at this
          _ = B ^ (k + 1) * (k + 1 : ℚ) := by simp [Finset.Nat.card_antidiagonal, mul_comm]

/-- The `(s + 1) × (s + 1)` Hankel matrix of a power series `f` starting at index `m`. -/
noncomputable def hankelMatrix {R : Type*} [CommRing R] (f : R⟦X⟧) (m s : ℕ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
  Matrix.of fun i j ↦ PowerSeries.coeff (m + i.val + j.val) f

/-- Entry evaluation of the Hankel matrix `hankelMatrix f m s`. -/
@[simp, grind =]
theorem hankelMatrix_apply {R : Type*} [CommRing R] (f : R⟦X⟧) (m s : ℕ)
    (i j : Fin (s + 1)) :
    (hankelMatrix f m s) i j = PowerSeries.coeff (m + i.val + j.val) f :=
  rfl

/-- Kronecker's Hankel criterion: if all Hankel determinants `(hankelMatrix f 0 s).det` vanish for
`s ≥ S`, then `f` is a rational power series with normalized denominator `Q(0) = 1`. -/
theorem exists_poly_mul_eq_of_hankelDet_eq_zero {K : Type*} [Field K] (f : K⟦X⟧)
    {S : ℕ} (hdet : ∀ s, S ≤ s → (hankelMatrix f 0 s).det = 0) :
    ∃ P Q : Polynomial K, Q.coeff 0 = 1 ∧ Q.toPowerSeries * f = P.toPowerSeries := by
  classical
  let H (n : ℕ) : Matrix (Fin n) (Fin n) K := of fun i j ↦ coeff (i.val + j.val) f
  let T := (range (S + 1)).filter fun n ↦ (H n).det ≠ 0
  have hTne : T.Nonempty := ⟨0, by simp [T]⟩
  let r := T.max' hTne
  have hr_ne : (H r).det ≠ 0 := (mem_filter.mp (max'_mem T hTne)).2
  have hdet_gt : ∀ n, r < n → (H n).det = 0 := fun n hn ↦ by
    by_contra hne
    rcases n with _ | s; · omega
    by_cases hs : S ≤ s
    · exact hne (by simpa [H, hankelMatrix] using hdet s hs)
    · have := le_max' T (s + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), hne⟩); omega
  let c : Fin r → K := (H r)⁻¹.mulVec fun i ↦ coeff (i.val + r) f
  have hc_eq : ∀ i : Fin r, ∑ t : Fin r, coeff (i.val + t.val) f * c t = coeff (i.val + r) f :=
      fun i ↦ by
    have hm : (H r).mulVec c = fun i ↦ coeff (i.val + r) f := by
      simp only [c, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr_ne), one_mulVec]
    simpa [H, mulVec, dotProduct] using congrFun hm i
  let Q : Polynomial K := 1 - ∑ t : Fin r, Polynomial.C (c t) * Polynomial.X ^ (r - t.val)
  have hQ0 : Q.coeff 0 = 1 := by
    simp [Q, show ∀ t : Fin r, 0 ≠ r - t.val from fun t ↦ by omega]
  have hQ_gt : ∀ d, r < d → Q.coeff d = 0 := fun d hd ↦ by
    simp [Q, Polynomial.coeff_one, show d ≠ 0 by omega,
      show ∀ t : Fin r, d ≠ r - t.val from fun t ↦ by omega]
  have hg_lt : ∀ n, n < r → coeff (n + r) (Q.toPowerSeries * f) = 0 := fun n hn ↦ by
    have hQps : Q.toPowerSeries = 1 - ∑ t : Fin r, C (c t) * X ^ (r - t.val) := by
      change Polynomial.coeToPowerSeries.ringHom Q = _
      rw [map_sub, map_one, map_sum]; simp [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [hQps, sub_mul, one_mul, sum_mul, map_sub, map_sum, sub_eq_zero, ← hc_eq ⟨n, hn⟩]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    simp [show r - t.val ≤ n + r by omega, show n + r - (r - t.val) = n + t.val by omega, mul_comm]
  have hg_zero : ∀ k, coeff (k + r) (Q.toPowerSeries * f) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hkr : k < r
      · exact hg_lt k hkr
      · let m := k + 1 - r
        have hrm : r + m = k + 1 := by omega
        let U : Matrix (Fin (r + m)) (Fin (r + m)) K := of fun l j ↦
          if j.val < r then (if l = j then 1 else 0)
          else if l.val ≤ j.val then Q.coeff (j.val - l.val) else 0
        have hU_det : U.det = 1 := by
          rw [det_of_isUpperTriangular fun l j hlj ↦ by
            have : j.val < l.val := hlj; dsimp only [U, of_apply]
            split_ifs <;> first | rfl | omega]
          exact prod_eq_one fun j _ ↦ by
            dsimp only [U, of_apply]; by_cases h1 : j.val < r <;> simp [h1, hQ0]
        let M := H (r + m) * U
        have hM_ge : ∀ i j : Fin (r + m), r ≤ j.val →
            M i j = coeff (i.val + j.val) (Q.toPowerSeries * f) := by
          intro i j hj
          change ∑ l : Fin (r + m), H (r + m) i l * U l j = _
          simp only [H, U, of_apply, show ¬ j.val < r by omega, ↓reduceIte]
          rw [Fin.sum_univ_eq_sum_range (fun l ↦
            coeff (i.val + l) f * (if l ≤ j.val then Q.coeff (j.val - l) else 0)),
            ← sum_subset (range_mono (by omega : j.val + 1 ≤ r + m)) (fun l _ hl ↦ by
              simp [show ¬ l ≤ j.val by simp at hl; omega]),
            ← sum_range_reflect, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b ↦ coeff a Q.toPowerSeries * coeff b f),
            ← sum_subset (range_mono (by omega : j.val + 1 ≤ i.val + j.val + 1)) (fun d _ hd ↦ by
              simp [hQ_gt d (by simp at hd; omega)])]
          refine sum_congr rfl fun d hd ↦ ?_
          simp only [mem_range] at hd
          simp [show j.val - d ≤ j.val by omega, show j.val - (j.val - d) = d by omega,
            show i.val + (j.val - d) = i.val + j.val - d by omega, mul_comm]
        let B := M.submatrix finSumFinEquiv finSumFinEquiv
        have hB12 : B.toBlocks₁₂ = 0 := by
          ext i j
          simp only [B, toBlocks₁₂, submatrix_apply, of_apply,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
          rw [hM_ge _ _ (by simp)]
          simpa [show i.val + (r + j.val) =
              i.val + j.val + r by omega] using ih (i.val + j.val) (by omega)
        have hB11 : B.toBlocks₁₁ = H r := by
          ext i j
          change ∑ l : Fin (r + m), H (r + m) (Fin.castAdd m i) l * U l (Fin.castAdd m j) = _
          rw [sum_eq_single (Fin.castAdd m j)]
          · simp [H, U]
          · intro l _ hlj; simp [U, hlj]
          · intro h; exact absurd (mem_univ _) h
        let D := B.toBlocks₂₂
        have hB_det : (H r).det * D.det = 0 := by
          rw [← hB11, ← det_fromBlocks_zero₁₂, ← hB12, fromBlocks_toBlocks]
          simpa [B, M, det_mul, hU_det] using hdet_gt (r + m) (by omega)
        have hD_entry : ∀ i j : Fin m,
            D i j = coeff (r + i.val + j.val + r) (Q.toPowerSeries * f) := fun i j ↦ by
          simp only [D, B, toBlocks₂₂, submatrix_apply, of_apply, finSumFinEquiv_apply_right]
          rw [hM_ge _ _ (by simp), Fin.val_natAdd, Fin.val_natAdd,
            show r + i.val + (r + j.val) = r + i.val + j.val + r by omega]
        have hpow : coeff (k + r) (Q.toPowerSeries * f) ^ m = 0 := by
          have h1 : (D.submatrix id Fin.revPerm).det = 0 := by
            rw [det_permute', (mul_eq_zero.mp hB_det).resolve_left hr_ne, mul_zero]
          rw [det_of_isLowerTriangular _ fun i j hij ↦ by
            have : i.val < j.val := hij
            simp only [submatrix_apply, id_eq, Fin.revPerm_apply, hD_entry, Fin.val_rev]
            exact ih _ (by omega)] at h1
          simpa [hD_entry, Fin.val_rev,
            show ∀ i : Fin m, r + i.val + (m - (i.val + 1)) = k from fun i ↦ by omega] using h1
        exact eq_zero_of_pow_eq_zero hpow
  refine ⟨trunc r (Q.toPowerSeries * f), Q, hQ0, ?_⟩
  ext d; rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with hd; · rfl
  simpa [show d - r + r = d by omega] using hg_zero (d - r)

private lemma norm_sub_le_max' {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_int_cp (p : ℕ) [Fact p.Prime] (z : ℤ) : ‖(z : ℂ_[p])‖ = ‖(z : ℚ_[p])‖ := by
  rw [show (z : ℂ_[p]) = (((z : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) by
    rw [PadicComplex.coe_eq, map_intCast, map_intCast],
    PadicComplex.norm_extends, PadicAlgCl.norm_extends]

private lemma map_toPowerSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Polynomial R) : P.toPowerSeries.map φ = (P.map φ).toPowerSeries := by
  ext n; simp [coeff_map, Polynomial.coeff_coe]

private lemma norm_coeff_le_zero_of_roots {K : Type*} [NormedField K] [IsUltrametricDist K]
    (c : K) (s : Multiset K) (hs : ∀ ρ ∈ s, (1 : ℝ) ≤ ‖ρ‖) :
    let h := Polynomial.C c * (s.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod
    ∀ k, ‖h.coeff k‖ ≤ ‖h.coeff 0‖ := by
  induction s using Multiset.induction with
  | empty =>
    intro h k; simp only [h, Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.coeff_C]
    split_ifs <;> simp
  | cons ρ t ih =>
    intro h k
    set h₀ := Polynomial.C c * (t.map fun α ↦ Polynomial.X - Polynomial.C α).prod
    have hh : h = h₀ * (Polynomial.X - Polynomial.C ρ) := by
      simp only [h, h₀, Multiset.map_cons, Multiset.prod_cons]; ring
    have hρ := hs ρ (Multiset.mem_cons_self _ _)
    have hih := ih fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα)
    have h0 : ‖h.coeff 0‖ = ‖ρ‖ * ‖h₀.coeff 0‖ := by simp [hh, mul_comm]
    rcases k with _ | k
    · exact le_rfl
    · rw [h0, hh, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      refine (norm_sub_le_max' _ _).trans (max_le ?_ ?_)
      · exact (hih k).trans (le_mul_of_one_le_left (norm_nonneg _) hρ)
      · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hih _) (norm_nonneg _)

/-- Fatou's lemma for normalized integer power series: if `f : ℤ⟦X⟧` has constant term `1` and
satisfies `q₀ * f = p₀` for polynomials `p₀, q₀ ∈ ℚ[X]` with `q₀ ≠ 0`, then `f` is integrally
rational with normalized constant term. -/
theorem isIntRational_of_exists_rat_poly_mul_eq (f : ℤ⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 1)
    {p₀ q₀ : Polynomial ℚ} (hq₀ : q₀ ≠ 0)
    (hrat : q₀.toPowerSeries * f.map (Int.castRingHom ℚ) = p₀.toPowerSeries) :
    IsIntRational (f.map (Int.castRingHom ℚ)) := by
  classical
  let g := EuclideanDomain.gcd p₀ q₀
  have hg_ne : g ≠ 0 := fun h ↦ hq₀ (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p₀ q₀
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p₀ q₀
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ hq₀ (by rw [hq₁, h, mul_zero])
  have hrat₁ : q₁.toPowerSeries * f.map (Int.castRingHom ℚ) = p₁.toPowerSeries :=
    mul_left_cancel₀ (fun (h : g.toPowerSeries = 0) ↦ hg_ne (by
      ext n; simpa using congrArg (coeff n) h)) <| by
      rw [← mul_assoc, ← Polynomial.coe_mul, ← hq₁, hrat, hp₁, Polynomial.coe_mul]
  let d : ℕ := q₁.support.prod fun n ↦ (q₁.coeff n).den
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (prod_pos fun n _ ↦ (q₁.coeff n).pos).ne'
  let qZ : Polynomial ℤ :=
    ∑ n ∈ q₁.support, Polynomial.C ((q₁.coeff n).num * ((d / (q₁.coeff n).den : ℕ) : ℤ)) *
      Polynomial.X ^ n
  have hqZ_map : qZ.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * q₁ := by
    conv_rhs => rw [q₁.as_sum_support_C_mul_X_pow, mul_sum]
    simp only [qZ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, ← mul_assoc, ← Polynomial.C_mul]
    refine sum_congr rfl fun n hn ↦ ?_
    congr 2
    have hcast : ((d / (q₁.coeff n).den : ℕ) : ℚ) * (q₁.coeff n).den = d := by
      exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem _ hn)
    have hden : ((q₁.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁.coeff n).pos.ne'
    conv_rhs => rw [← Rat.num_div_den (q₁.coeff n)]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    field_simp; linear_combination (q₁.coeff n).num * hcast
  have hqZ_ne : qZ ≠ 0 := fun h ↦ hq₁_ne <|
    (mul_eq_zero.mp (by rw [← hqZ_map, h, Polynomial.map_zero])).resolve_left
      (Polynomial.C_ne_zero.mpr hd_ne)
  let Q := qZ.primPart
  have hcont_ne : (qZ.content : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.content_eq_zero_iff.not.mpr hqZ_ne)
  let α : ℚ := d / qZ.content
  have hα_ne : α ≠ 0 := div_ne_zero hd_ne hcont_ne
  have hQ_map : Q.map (Int.castRingHom ℚ) = Polynomial.C α * q₁ := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) qZ.eq_C_content_mul_primPart
    rw [hqZ_map, Polynomial.map_mul, Polynomial.map_C, eq_intCast] at h
    refine mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcont_ne) ?_
    rw [← h, ← mul_assoc, ← Polynomial.C_mul]; simp [α, mul_div_cancel₀ _ hcont_ne]
  let pQ := Polynomial.C α * p₁
  have hQf_eq : (Q.map (Int.castRingHom ℚ)).toPowerSeries * f.map (Int.castRingHom ℚ) =
      pQ.toPowerSeries := by
    rw [hQ_map, Polynomial.coe_mul, mul_assoc, hrat₁, ← Polynomial.coe_mul]
  let P := trunc (pQ.natDegree + 1) (Q.toPowerSeries * f)
  have hPQ_int : Q.toPowerSeries * f = P.toPowerSeries := by
    ext n; rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · have h := congrArg (coeff n) hQf_eq
      rw [← map_toPowerSeries, ← map_mul, coeff_map, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h
      simpa using h
  have hPQ_rat : (Q.map (Int.castRingHom ℚ)).toPowerSeries * f.map (Int.castRingHom ℚ) =
      (P.map (Int.castRingHom ℚ)).toPowerSeries := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hPQ_int
    rwa [map_mul, map_toPowerSeries, map_toPowerSeries] at h
  have hP_map : P.map (Int.castRingHom ℚ) = pQ := by
    ext n; simpa using congrArg (coeff n) (hPQ_rat.symm.trans hQf_eq)
  have hbez : EuclideanDomain.gcdA p₀ q₀ * P.map (Int.castRingHom ℚ) +
      EuclideanDomain.gcdB p₀ q₀ * Q.map (Int.castRingHom ℚ) = Polynomial.C α :=
    mul_left_cancel₀ hg_ne <| by
      rw [hP_map, hQ_map]
      linear_combination Polynomial.C α *
        (EuclideanDomain.gcdA p₀ q₀ * hp₁.symm + EuclideanDomain.gcdB p₀ q₀ * hq₁.symm -
          EuclideanDomain.gcd_eq_gcd_ab p₀ q₀)
  have hQ0_unit : IsUnit (Q.coeff 0) := by
    by_contra hnot
    obtain ⟨ℓ, hℓ_prime, hℓ_dvd_abs⟩ :=
      Nat.exists_prime_and_dvd (fun h1 ↦ hnot (Int.isUnit_iff_natAbs_eq.mpr h1))
    let : Fact ℓ.Prime := ⟨hℓ_prime⟩
    let Qℓ := Q.map (Int.castRingHom ℂ_[ℓ])
    let Pℓ := P.map (Int.castRingHom ℂ_[ℓ])
    obtain ⟨k₀, hk₀⟩ : ∃ k, ¬ (ℓ : ℤ) ∣ Q.coeff k := by
      by_contra hall; push Not at hall
      have hu := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp qZ.isPrimitive_primPart (ℓ : ℤ)
        (by rw [Polynomial.C_dvd_iff_dvd_coeff]; exact hall)
      exact hℓ_prime.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
    have hnorm_k₀ : ‖Qℓ.coeff k₀‖ = 1 := by
      simpa [Qℓ, norm_int_cp] using le_antisymm (Padic.norm_int_le_one _)
        (not_lt.mp (Padic.norm_intCast_lt_one_iff.not.mpr hk₀))
    have hnorm_0 : ‖Qℓ.coeff 0‖ < 1 := by
      simpa [Qℓ, norm_int_cp, Padic.norm_intCast_lt_one_iff] using Int.natCast_dvd.mpr hℓ_dvd_abs
    have hQℓ_ne : Qℓ ≠ 0 := fun h ↦ by simp [h] at hnorm_k₀
    obtain ⟨ρ, hρ_mem, hρ_lt⟩ : ∃ ρ ∈ Qℓ.roots, ‖ρ‖ < 1 := by
      by_contra hge; push Not at hge
      have hfac := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.splits Qℓ).natDegree_eq_card_roots.symm).symm
      have hle := norm_coeff_le_zero_of_roots Qℓ.leadingCoeff Qℓ.roots hge k₀
      rw [← hfac, hnorm_k₀] at hle; linarith
    have hρ_root : Qℓ.eval ρ = 0 := (Polynomial.mem_roots hQℓ_ne).mp hρ_mem
    let fℓ := f.map (Int.castRingHom ℂ_[ℓ])
    have hfℓ_disc : fℓ.OnOpenDisc 1 := onOpenDisc_iff.mpr fun r hr0 hr1 ↦ by
      rw [isRestricted_iff']
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
      have hcn : ‖coeff n fℓ‖ ≤ 1 := by
        simpa [fℓ, norm_int_cp] using Padic.norm_int_le_one (coeff n f)
      simpa using mul_le_mul_of_nonneg_right hcn (pow_nonneg hr0.le n)
    have hPℓ_eq : Qℓ.toPowerSeries * fℓ = Pℓ.toPowerSeries := by
      have h := congrArg (PowerSeries.map (Int.castRingHom ℂ_[ℓ])) hPQ_int
      rwa [map_mul, map_toPowerSeries, map_toPowerSeries] at h
    have heval := congrArg (fun s : ℂ_[ℓ]⟦X⟧ ↦ s.evalAt ρ) hPℓ_eq
    rw [OnOpenDisc.evalAt_mul ((isEntire_coe Qℓ).onOpenDisc 1) hfℓ_disc hρ_lt] at heval
    simp only [evalAt_coe, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      hρ_root, zero_mul] at heval
    have hev := congrArg (Polynomial.aeval ρ) hbez
    have hcomp (R : Polynomial ℤ) :
        Polynomial.aeval ρ (R.map (Int.castRingHom ℚ)) =
          (R.map (Int.castRingHom ℂ_[ℓ])).eval ρ := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Polynomial.eval_map]; congr 2; ext; simp
    dsimp only [Pℓ, Qℓ] at heval hρ_root
    simp only [map_add, map_mul, hcomp P, hcomp Q, ← heval, hρ_root, mul_zero, add_zero,
      Polynomial.aeval_C] at hev
    exact hα_ne ((algebraMap ℚ ℂ_[ℓ]).injective (by simpa using hev.symm))
  have hP0_eq : P.coeff 0 = Q.coeff 0 := by
    have h0 := congrArg constantCoeff hPQ_int
    simpa [hf0] using h0.symm
  rcases Int.isUnit_iff.mp hQ0_unit with hQ1 | hQm1
  · exact ⟨P, Q, hP0_eq.trans hQ1, hQ1, hPQ_rat⟩
  · refine ⟨-P, -Q, by simp [hP0_eq, hQm1], by simp [hQm1], ?_⟩
    simp only [Polynomial.map_neg, Polynomial.coe_neg, neg_mul, hPQ_rat]

private lemma isEntire_coeff_bound {K : Type*} [NormedField K]
    {g : K⟦X⟧} (hg : g.IsEntire) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ‖coeff n g‖ ≤ C * R⁻¹ ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((isRestricted_iff' R g).mp (hg.isRestricted R)).eventually (gt_mem_nhds zero_lt_one))
  have hnn : ∀ k, 0 ≤ ‖coeff k g‖ * R ^ k := fun _ ↦ by positivity
  refine ⟨1 + ∑ k ∈ range N, ‖coeff k g‖ * R ^ k,
    by linarith [sum_nonneg fun k (_ : k ∈ range N) ↦ hnn k], fun n ↦ ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR n)]
  by_cases hn : n < N
  · linarith [single_le_sum (fun k _ ↦ hnn k) (mem_range.mpr hn)]
  · linarith [hN n (not_lt.mp hn), sum_nonneg fun k (_ : k ∈ range N) ↦ hnn k]

/-- Borel–Dwork rationality criterion: if `f : ℤ⟦X⟧` has constant term `1`, satisfies an
Archimedean exponential coefficient bound `|coeff n f| ≤ B ^ n` (`1 ≤ B`), and admits a
presentation `g * f = h` over `ℂ_[p]` with entire power series `g, h : ℂ_[p]⟦X⟧` and `g(0) = 1`,
then `f` is integrally rational with normalized constant term. -/
theorem isIntRational_of_entire_quotient (p : ℕ) [hp : Fact p.Prime]
    (f : ℤ⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 1)
    {B : ℝ} (hB : 1 ≤ B) (harch : ∀ n, |(PowerSeries.coeff (R := ℤ) n f : ℝ)| ≤ B ^ n)
    {g h : ℂ_[p]⟦X⟧} (hg_ent : g.IsEntire) (hh_ent : h.IsEntire)
    (hg0 : PowerSeries.constantCoeff g = 1)
    (hgh : g * f.map (Int.castRingHom ℂ_[p]) = h) :
    IsIntRational (f.map (Int.castRingHom ℚ)) := by
  let R : ℝ := 4 * B ^ 2
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hR_gt1 : 1 < R := by dsimp only [R]; nlinarith
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  rcases isEntire_coeff_bound hg_ent hR_pos with ⟨C₁, hC₁1, hC₁⟩
  rcases isEntire_coeff_bound hh_ent hR_pos with ⟨C₂, _, hC₂⟩
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := zero_lt_one.trans_le (hC₁1.trans (le_max_left _ _))
  have htend : Tendsto (fun s : ℕ ↦ ((s + 1 : ℝ) * C * (1 / 2 : ℝ) ^ s)) atTop (nhds 0) := by
    have h1 : Tendsto (fun s : ℕ ↦ (s : ℝ) * (1 / 2 : ℝ) ^ s) atTop (nhds 0) := by
      simpa [one_div] using tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h3 : Tendsto (fun s : ℕ ↦ ((s + 1 : ℝ) * C * (1 / 2 : ℝ) ^ s)) atTop
        (nhds ((0 + 0) * C)) := ((h1.add h2).mul_const C).congr fun s ↦ by ring
    simpa only [add_zero, zero_mul] using h3
  obtain ⟨S, hS⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  have hdet_zero : ∀ s, S ≤ s → (hankelMatrix (f.map (Int.castRingHom ℚ)) 0 s).det = 0 := by
    intro s hs
    let D : ℤ := (hankelMatrix f 0 s).det
    rw [show (hankelMatrix (f.map (Int.castRingHom ℚ)) 0 s).det = D from
      (RingHom.map_det (Int.castRingHom ℚ) (hankelMatrix f 0 s)).symm, Int.cast_eq_zero]
    by_contra hD_ne
    let k := ∑ i : Fin (s + 1), i.val
    have hk2 : 2 * k = s * (s + 1) := by
      dsimp only [k]
      rw [two_mul, ← mul_two, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) (s + 1),
        sum_range_id_mul_two]; simp [mul_comm]
    have hD_arch : |(D : ℝ)| ≤ (s + 1 : ℝ) ^ (s + 1) * B ^ (2 * k) := by
      rw [show (D : ℝ) = ((hankelMatrix f 0 s).map (Int.castRingHom ℝ)).det from
        RingHom.map_det (Int.castRingHom ℝ) (hankelMatrix f 0 s), det_apply]
      calc _ ≤ ∑ σ : Equiv.Perm (Fin (s + 1)), B ^ (2 * k) :=
              (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun σ _ ↦ by
                rw [Units.smul_def, zsmul_eq_mul, abs_mul, abs_prod]
                have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
                  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
                rw [hsign, one_mul]
                refine (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
                  simpa [hankelMatrix] using harch ((σ i).val + i.val)).trans_eq ?_
                rw [prod_pow_eq_pow_sum, sum_add_distrib,
                  Equiv.sum_comp σ (fun i : Fin (s + 1) ↦ i.val), ← two_mul]
        _ ≤ (s + 1 : ℝ) ^ (s + 1) * B ^ (2 * k) := by
              rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (s + 1))
                (by positivity)
    have hD_padic : ‖(D : ℂ_[p])‖ ≤ C ^ (s + 1) * R⁻¹ ^ k := by
      let H := (hankelMatrix f 0 s).map (Int.castRingHom ℂ_[p])
      let L : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ_[p] := of fun i l ↦
        if l.val ≤ i.val then coeff (i.val - l.val) g else 0
      have hL_det : L.det = 1 := by
        rw [det_of_isLowerTriangular L fun i l hil ↦ by
          have : i.val < l.val := hil
          simp only [L, of_apply, show ¬ l.val ≤ i.val by omega, ↓reduceIte]]
        exact prod_eq_one fun i _ ↦ by simp [L, coeff_zero_eq_constantCoeff_apply, hg0]
      have hRpow : ∀ {a b}, a ≤ b → R⁻¹ ^ b ≤ R⁻¹ ^ a := fun h ↦
        pow_le_pow_of_le_one (inv_nonneg.mpr hR_pos.le) (inv_le_one_of_one_le₀ hR_gt1.le) h
      have hLH_entry : ∀ i j : Fin (s + 1), ‖(L * H) i j‖ ≤ C * R⁻¹ ^ i.val := fun i j ↦ by
        let F (t : ℕ) : ℂ_[p] := coeff t g * (coeff (R := ℤ) (i.val + j.val - t) f : ℂ_[p])
        have h1 : coeff (i.val + j.val) h = ∑ t ∈ range (i.val + j.val + 1), F t := by
          rw [← hgh, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun t u ↦ coeff t g * coeff u (f.map (Int.castRingHom ℂ_[p])))]
          simp [F, coeff_map]
        have h2 : (L * H) i j = ∑ t ∈ range (i.val + 1), F t := by
          change ∑ l : Fin (s + 1), L i l * H l j = _
          simp only [L, H, hankelMatrix, of_apply, map_apply, zero_add, eq_intCast]
          rw [Fin.sum_univ_eq_sum_range (fun l ↦
            (if l ≤ i.val then coeff (i.val - l) g else 0) *
              (coeff (R := ℤ) (l + j.val) f : ℂ_[p])),
            ← sum_subset (range_mono (by omega : i.val + 1 ≤ s + 1)) (fun l _ hl ↦ by
              simp [show ¬ l ≤ i.val by simp at hl; omega]),
            ← sum_range_reflect]
          refine sum_congr rfl fun t ht ↦ ?_
          simp only [mem_range] at ht
          simp [F, show i.val - t ≤ i.val by omega, show i.val - (i.val - t) = t by omega,
            show i.val - t + j.val = i.val + j.val - t by omega]
        rw [show (L * H) i j =
            coeff (i.val + j.val) h - ∑ t ∈ Ico (i.val + 1) (i.val + j.val + 1), F t by
          rw [h1, h2, range_eq_Ico, range_eq_Ico,
            ← sum_Ico_consecutive _ (Nat.zero_le (i.val + 1)) (by omega : i.val + 1 ≤
                i.val + j.val + 1),
            add_sub_cancel_right]]
        refine (norm_sub_le_max' _ _).trans (max_le ?_ ?_)
        · exact (hC₂ _).trans (mul_le_mul (le_max_right _ _) (hRpow (by omega))
            (by positivity) hC_pos.le)
        · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t ht ↦ ?_
          rw [mem_Ico] at ht; dsimp only [F]; rw [norm_mul]
          have hgt : ‖coeff t g‖ ≤ C * R⁻¹ ^ i.val :=
            (hC₁ t).trans (mul_le_mul (le_max_left _ _) (hRpow (by omega))
              (by positivity) hC_pos.le)
          have hf1 : ‖(coeff (R := ℤ) (i.val + j.val - t) f : ℂ_[p])‖ ≤ 1 := by
            rw [norm_int_cp]; exact Padic.norm_int_le_one _
          simpa using mul_le_mul hgt hf1 (norm_nonneg _) (by positivity)
      rw [show (D : ℂ_[p]) = (L * H).det by
        rw [det_mul, hL_det, one_mul]
        exact RingHom.map_det (Int.castRingHom ℂ_[p]) (hankelMatrix f 0 s), det_apply]
      calc _ ≤ ∏ i : Fin (s + 1), (C * R⁻¹ ^ i.val) :=
              IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ ↦ by
                rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod,
                  ← Equiv.prod_comp σ (fun i : Fin (s + 1) ↦ C * R⁻¹ ^ i.val)]
                have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ ≤ 1 := by
                  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
                simpa using mul_le_mul hsign
                  (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hLH_entry (σ i) i)
                  (prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
        _ = C ^ (s + 1) * R⁻¹ ^ k := by simp [prod_mul_distrib, prod_pow_eq_pow_sum, k]
    have hprod_ge : (1 : ℝ) ≤ |(D : ℝ)| * ‖(D : ℂ_[p])‖ := by
      rw [norm_int_cp, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hD_ne),
        Padic.valuation_intCast, zpow_neg, zpow_natCast]
      refine (le_mul_inv_iff₀ (pow_pos (Nat.cast_pos.mpr hp.out.pos) _)).mpr ?_
      rw [one_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hD_ne) (pow_multiplicity_dvd p D.natAbs)
    have hBR : B ^ 2 * R⁻¹ = (1 / 2 : ℝ) ^ 2 := by
      dsimp only [R]; field_simp [hB_pos.ne']; norm_num
    have hprod_lt : |(D : ℝ)| * ‖(D : ℂ_[p])‖ < 1 := by
      calc _ ≤ ((s + 1 : ℝ) ^ (s + 1) * B ^ (2 * k)) * (C ^ (s + 1) * R⁻¹ ^ k) :=
              mul_le_mul hD_arch hD_padic (norm_nonneg _) (by positivity)
        _ = ((s + 1 : ℝ) * C) ^ (s + 1) * (B ^ 2 * R⁻¹) ^ k := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
        _ = ((s + 1 : ℝ) * C * (1 / 2 : ℝ) ^ s) ^ (s + 1) := by
              rw [hBR, ← pow_mul, hk2, pow_mul, ← mul_pow]
        _ < 1 := pow_lt_one₀ (by positivity) (hS s hs) (Nat.succ_ne_zero s)
    linarith
  obtain ⟨P, Q, hQ0, hrat⟩ := exists_poly_mul_eq_of_hankelDet_eq_zero
    (f.map (Int.castRingHom ℚ)) hdet_zero
  exact isIntRational_of_exists_rat_poly_mul_eq f hf0 (fun h ↦ by simp [h] at hQ0) hrat

end AlgebraicGeometry.Dwork
