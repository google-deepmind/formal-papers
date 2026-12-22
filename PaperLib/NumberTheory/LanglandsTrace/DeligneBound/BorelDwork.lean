module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.OrderClosed

/-!
# Kronecker Hankel Rationality, Borel–Dwork Criterion, and Spectral Radius Bounds

Self-contained analytic and algebraic toolkit for Deligne's hyper-Kloosterman bound:

1. **Kronecker's Hankel Rationality Theorem** (`Dwork.hankelMatrix`,
   `Dwork.exists_poly_of_hankel_det_eq_zero`, `Dwork.exists_rat_poly_of_hankel_det_eq_zero`):
   a sequence whose Hankel determinants eventually vanish represents a rational power series.
2. **Borel–Dwork Rationality Criterion** (`Dwork.IsPadicEntire`, `Dwork.borel_dwork_rational`):
   an integer sequence with exponential archimedean growth whose power series over `ℂ_[p]` is a
   quotient of two `p`-adic entire power series is rational over `ℚ`.
3. **Euler-Factor Integrality and Positivity** (`Dwork.oneSubXPow`, `Dwork.invOneSubXPow`,
   `Dwork.coeff_exp_int_of_euler_factors`, `Dwork.coeff_nonneg_of_X_mul_derivative`,
   `Dwork.div_le_coeff_of_X_mul_derivative`): logarithmic derivative rules for Euler factors and
   integrality/positivity of exponential generating functions.
4. **Rational Coefficient Bounds and Spectral Radius**
   (`Dwork.coeff_bound_of_prod_one_sub_mul_eq_poly`, `Dwork.coeff_bound_of_poly_mul_eq_poly`,
   `Dwork.coeff_bound_of_pow_one_sub_mul_eq_poly`, `Dwork.norm_le_of_sum_pow_le`):
   polynomial-times-exponential bounds on coefficients of rational series and the radial-limit
   spectral-radius bound for power sums.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators Topology

/-! ### Section 1: Kronecker's Hankel Rationality Theorem -/

section KroneckerHankel

/-- The `(m + 1) × (m + 1)` Hankel matrix `(a (i + j))_{0 ≤ i, j ≤ m}`. -/
def hankelMatrix {K : Type*} (a : ℕ → K) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j => a (i.val + j.val)

@[simp]
lemma hankelMatrix_apply {K : Type*} (a : ℕ → K) (m : ℕ) (i j : Fin (m + 1)) :
    hankelMatrix a m i j = a (i.val + j.val) :=
  rfl

/-- An anti-lower-triangular square matrix with nonzero anti-diagonal entries has nonzero
determinant. -/
private lemma det_ne_zero_of_antiLowerTriangular {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K)
    (hzero : ∀ i j : Fin n, i.val + j.val < n - 1 → A i j = 0)
    (hdiag : ∀ i : Fin n, A i (Fin.rev i) ≠ 0) :
    A.det ≠ 0 := by
  have hlt : (A.submatrix id Fin.revPerm).IsLowerTriangular := by
    intro i j hij
    apply hzero
    simp only [Fin.revPerm_apply, Fin.val_rev, id_eq]
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    have hij' : i.val < j.val := hij
    omega
  have hdet : (A.submatrix id Fin.revPerm).det = ∏ i : Fin n, A i (Fin.rev i) := by
    rw [Matrix.det_of_isLowerTriangular _ hlt]
    rfl
  have hprod : (∏ i : Fin n, A i (Fin.rev i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hdiag i
  rw [Matrix.det_permute'] at hdet
  intro hA
  rw [hA, mul_zero] at hdet
  exact hprod hdet.symm

/-- Subspace of linear relations among the first `d + 1` Hankel rows truncated to `n` columns. -/
private def hankelKer {K : Type*} [Field K] (a : ℕ → K) (d n : ℕ) :
    Submodule K (Fin (d + 1) → K) where
  carrier := {c | ∀ j < n, ∑ i : Fin (d + 1), c i * a (i.val + j) = 0}
  add_mem' {c₁ c₂} h₁ h₂ j hj := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁ j hj, h₂ j hj, add_zero]
  zero_mem' j _ := by simp
  smul_mem' r {c} hc j hj := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc j hj, mul_zero]

private lemma hankelKer_antitone {K : Type*} [Field K] (a : ℕ → K) (d : ℕ) :
    Antitone (hankelKer a d) :=
  fun _ _ hmn _ hc j hj => hc j (lt_of_lt_of_le hj hmn)

/-- If `(hankelMatrix a (d - 1)).det ≠ 0`, any nonzero relation `c` killing the first `d` columns
must have `c (Fin.last d) ≠ 0`. -/
private lemma last_ne_zero_of_hankel_relation {K : Type*} [Field K] (a : ℕ → K) {d : ℕ}
    (hd : 1 ≤ d) (hdet_prev : (hankelMatrix a (d - 1)).det ≠ 0) {c : Fin (d + 1) → K}
    (hc0 : c ≠ 0) (hc_rel : ∀ j < d, ∑ i : Fin (d + 1), c i * a (i.val + j) = 0) :
    c (Fin.last d) ≠ 0 := by
  intro hcd0
  let c' : Fin ((d - 1) + 1) → K := fun i => c ⟨i.val, by omega⟩
  have hc'_ne : c' ≠ 0 := by
    intro hzero
    apply hc0
    ext i
    by_cases hi : i.val < d
    · have h := congr_fun hzero ⟨i.val, by omega⟩
      simpa [c'] using h
    · have hi_eq : i = Fin.last d := by
        ext; simp only [Fin.val_last]; omega
      rw [hi_eq, hcd0]; rfl
  have hvec : Matrix.vecMul c' (hankelMatrix a (d - 1)) = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, hankelMatrix_apply, Pi.zero_apply, c']
    have hsum := hc_rel j.val (by omega)
    rw [Fin.sum_univ_castSucc, hcd0, zero_mul, add_zero] at hsum
    have heq : (∑ i : Fin ((d - 1) + 1), c ⟨i.val, by omega⟩ * a (i.val + j.val)) =
        ∑ i : Fin d, c i.castSucc * a (i.val + j.val) := by
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => rfl
    simp only [Fin.val_castSucc] at hsum
    rw [heq, hsum]
  exact hdet_prev (Matrix.exists_vecMul_eq_zero_iff.mp ⟨c', hc'_ne, hvec⟩)

/-- If `(hankelMatrix a (d - 1)).det ≠ 0` and `(hankelMatrix a m).det = 0` for all `m ≥ d`,
then row `d` of the infinite Hankel matrix is a `K`-linear combination of rows `0, ..., d - 1`. -/
private lemma exists_hankel_recurrence {K : Type*} [Field K] (a : ℕ → K) {d : ℕ} (hd : 1 ≤ d)
    (hdet_prev : (hankelMatrix a (d - 1)).det ≠ 0)
    (hdet_vanish : ∀ m ≥ d, (hankelMatrix a m).det = 0) :
    ∃ c : Fin d → K, ∀ j : ℕ, a (d + j) = ∑ i : Fin d, c i * a (i.val + j) := by
  classical
  have hker_exists : ∃ c : Fin (d + 1) → K,
      c ≠ 0 ∧ ∀ j : ℕ, ∑ i : Fin (d + 1), c i * a (i.val + j) = 0 := by
    by_contra hno
    push Not at hno
    have hfin_nonempty : ∃ m : ℕ, ∃ n : ℕ, Module.finrank K (hankelKer a d n) = m :=
      ⟨Module.finrank K (hankelKer a d 0), 0, rfl⟩
    obtain ⟨n₀, hn₀⟩ := Nat.find_spec hfin_nonempty
    have hbot_n₀ : hankelKer a d n₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      by_contra hc0
      obtain ⟨j, hj⟩ := hno c hc0
      have hle : hankelKer a d (max n₀ (j + 1)) ≤ hankelKer a d n₀ :=
        hankelKer_antitone a d (le_max_left _ _)
      have hfr : Module.finrank K (hankelKer a d n₀) ≤
          Module.finrank K (hankelKer a d (max n₀ (j + 1))) := by
        rw [hn₀]
        exact Nat.find_min' hfin_nonempty ⟨max n₀ (j + 1), rfl⟩
      have heq : hankelKer a d (max n₀ (j + 1)) = hankelKer a d n₀ :=
        Submodule.eq_of_le_of_finrank_le hle hfr
      have hc' : c ∈ hankelKer a d (max n₀ (j + 1)) := by rwa [heq]
      exact hj (hc' j (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)))
    let M := Nat.find (⟨n₀, hbot_n₀⟩ : ∃ n, hankelKer a d n = ⊥)
    have hM_bot : hankelKer a d M = ⊥ := Nat.find_spec (⟨n₀, hbot_n₀⟩ : ∃ n, hankelKer a d n = ⊥)
    have hker_d1_ne : hankelKer a d (d + 1) ≠ ⊥ := by
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (hdet_vanish d le_rfl)
      intro hbot
      have hv_mem : v ∈ hankelKer a d (d + 1) := by
        intro j hj
        have h := congr_fun hv ⟨j, hj⟩
        simpa [Matrix.vecMul, dotProduct, hankelMatrix] using h
      rw [hbot, Submodule.mem_bot] at hv_mem
      exact hv0 hv_mem
    have hM_gt : d + 1 < M := by
      by_contra hle
      push Not at hle
      exact hker_d1_ne (le_antisymm ((hankelKer_antitone a d hle).trans hM_bot.le) bot_le)
    let N := M - 1
    have hMN : M = N + 1 := by omega
    have hNd : d < N := by omega
    have hN_ne : hankelKer a d N ≠ ⊥ :=
      Nat.find_min (⟨n₀, hbot_n₀⟩ : ∃ n, hankelKer a d n = ⊥) (by omega : N < M)
    obtain ⟨c, hc_mem, hc0⟩ : ∃ c ∈ hankelKer a d N, c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hN_ne ((Submodule.eq_bot_iff _).mpr hall)
    have hlam : ∑ i : Fin (d + 1), c i * a (i.val + N) ≠ 0 := by
      intro hzero
      have hc_mem' : c ∈ hankelKer a d M := by
        intro j hj
        rw [hMN] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hc_mem j hlt
        · exact hzero
      rw [hM_bot, Submodule.mem_bot] at hc_mem'
      exact hc0 hc_mem'
    have hcd : c (Fin.last d) ≠ 0 :=
      last_ne_zero_of_hankel_relation a hd hdet_prev hc0 fun j hj => hc_mem j (lt_trans hj hNd)
    let P : Matrix (Fin (N + 1)) (Fin (N + 1)) K := Matrix.of fun r k =>
      if r.val < d then
        if r = k then 1 else 0
      else if hk : r.val - d ≤ k.val ∧ k.val ≤ r.val then
        c ⟨k.val - (r.val - d), by omega⟩
      else 0
    have hP_lt : P.IsLowerTriangular := by
      intro r k hrk
      have hrk' : r.val < k.val := hrk
      simp only [P, Matrix.of_apply]
      by_cases hr : r.val < d
      · have hne : r ≠ k := fun h => by subst h; exact lt_irrefl _ hrk'
        simp [hr, hne]
      · have hnot : ¬ k ≤ r := fun h => not_lt_of_ge h hrk'
        simp [hr, hnot]
    have hP_det : P.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular P hP_lt]
      refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
      simp only [P, Matrix.of_apply]
      by_cases hr : r.val < d
      · simp [hr]
      · have hcond : r.val - d ≤ r.val ∧ r.val ≤ r.val := ⟨Nat.sub_le _ _, le_rfl⟩
        simp only [hr, hcond, and_self, ↓reduceIte, ↓reduceDIte]
        have hidx : (⟨r.val - (r.val - d), by omega⟩ : Fin (d + 1)) = Fin.last d := by
          ext; simp only [Fin.val_last]; omega
        rw [hidx]
        exact hcd
    let H := hankelMatrix a N
    have hPH_top : ∀ r j : Fin (N + 1), r.val < d → (P * H) r j = a (r.val + j.val) := by
      intro r j hr
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin (N + 1),
          P r k * H k j = if k = r then a (r.val + j.val) else 0 := by
        intro k
        simp only [P, H, Matrix.of_apply, hankelMatrix_apply, hr, ↓reduceIte]
        by_cases hkr : k = r
        · subst hkr; simp
        · simp [hkr, Ne.symm hkr]
      simp_rw [hterm]
      simp
    have hPH_bot : ∀ r j : Fin (N + 1), ¬ r.val < d →
        (P * H) r j = ∑ i : Fin (d + 1), c i * a (i.val + ((r.val - d) + j.val)) := by
      intro r j hr
      rw [Matrix.mul_apply]
      let f : Fin (d + 1) → Fin (N + 1) := fun i => ⟨(r.val - d) + i.val, by omega⟩
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ h
        ext
        have hval : (r.val - d) + i₁.val = (r.val - d) + i₂.val := congr_arg Fin.val h
        omega
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun x _ y _ hxy => hf_inj hxy)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcond : r.val - d ≤ (f i).val ∧ (f i).val ≤ r.val := by
          simp only [f]; omega
        simp only [P, H, Matrix.of_apply, hankelMatrix_apply]
        split_ifs
        congr 1
        · congr 1; ext; simp only [f]; omega
        · congr 1; simp only [f]; omega
      · intro k _ hk
        have hnot : ¬ (r.val - d ≤ k.val ∧ k.val ≤ r.val) := by
          intro hcond
          apply hk
          rw [Finset.mem_image]
          refine ⟨⟨k.val - (r.val - d), by omega⟩, Finset.mem_univ _, ?_⟩
          ext; simp only [f]; omega
        simp only [P, Matrix.of_apply, hr, hnot, ↓reduceIte, ↓reduceDIte, zero_mul]
    have hPH_det : (P * H).det ≠ 0 := by
      rw [Matrix.twoBlockTriangular_det (P * H) (fun i : Fin (N + 1) => i.val < d)]
      · apply mul_ne_zero
        · let e₁ : Fin ((d - 1) + 1) ≃ {i : Fin (N + 1) // i.val < d} :=
            { toFun := fun i => ⟨⟨i.val, by omega⟩, show i.val < d by omega⟩
              invFun := fun i => ⟨i.val.val, by omega⟩
              left_inv := fun i => by ext; rfl
              right_inv := fun i => by ext; rfl }
          rw [← Matrix.det_submatrix_equiv_self e₁]
          have hsub :
              (Matrix.toBlock (P * H) (fun i : Fin (N + 1) => i.val < d)
                (fun i : Fin (N + 1) => i.val < d)).submatrix e₁ e₁ = hankelMatrix a (d - 1) := by
            ext i j
            simp only [Matrix.submatrix_apply, e₁, Equiv.coe_fn_mk, hankelMatrix_apply]
            exact hPH_top ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (show i.val < d by omega)
          rw [hsub]
          exact hdet_prev
        · let q := N + 1 - d
          let e₂ : Fin q ≃ {i : Fin (N + 1) // ¬ i.val < d} :=
            { toFun := fun u => ⟨⟨d + u.val, by omega⟩, show ¬ (d + u.val < d) by omega⟩
              invFun := fun i => ⟨i.val.val - d, by omega⟩
              left_inv := fun u => by ext; dsimp; omega
              right_inv := fun i => by ext; dsimp; omega }
          rw [← Matrix.det_submatrix_equiv_self e₂]
          refine det_ne_zero_of_antiLowerTriangular _ ?_ ?_
          · intro u v huv
            simp only [Matrix.submatrix_apply, e₂, Equiv.coe_fn_mk]
            rw [hPH_bot ⟨d + u.val, by omega⟩ ⟨d + v.val, by omega⟩ (show ¬ (d +
              u.val < d) by omega)]
            exact hc_mem _ (show (d + u.val - d) + (d + v.val) < N by omega)
          · intro u
            simp only [Matrix.submatrix_apply, e₂, Equiv.coe_fn_mk]
            rw [hPH_bot ⟨d + u.val, by omega⟩ ⟨d + (Fin.rev u).val, by omega⟩
              (show ¬ (d + u.val < d) by omega)]
            have hidx : (d + u.val - d) + (d + (Fin.rev u).val) = N := by
              rw [Fin.val_rev]; have hu : u.val < q := u.isLt; omega
            rw [hidx]
            exact hlam
      · intro r hr j hj
        rw [hPH_bot r j hr]
        exact hc_mem _ (by omega)
    rw [Matrix.det_mul, hdet_vanish N hNd.le, mul_zero] at hPH_det
    exact hPH_det rfl
  obtain ⟨c, hc0, hc_sum⟩ := hker_exists
  have hcd : c (Fin.last d) ≠ 0 :=
    last_ne_zero_of_hankel_relation a hd hdet_prev hc0 fun j _ => hc_sum j
  refine ⟨fun i => -(c i.castSucc / c (Fin.last d)), fun j => ?_⟩
  have hsum := hc_sum j
  rw [Fin.sum_univ_castSucc, Fin.val_last] at hsum
  have h1 : c (Fin.last d) * a (d + j) = -(∑ i : Fin d, c i.castSucc * a (i.val + j)) :=
    eq_neg_of_add_eq_zero_right hsum
  calc
    a (d + j) = (c (Fin.last d))⁻¹ * (c (Fin.last d) * a (d + j)) := by
      rw [inv_mul_cancel_left₀ hcd]
    _ = (c (Fin.last d))⁻¹ * -(∑ i : Fin d, c i.castSucc * a (i.val + j)) := by rw [h1]
    _ = ∑ i : Fin d, -(c i.castSucc / c (Fin.last d)) * a (i.val + j) := by
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

/-- **Kronecker's Hankel Rationality Theorem** over any field `K`: if `(hankelMatrix a m).det = 0`
for all sufficiently large `m`, then `PowerSeries.mk a` is a rational function `P / Q` with
`Q.coeff 0 = 1`. -/
theorem exists_poly_of_hankel_det_eq_zero {K : Type*} [Field K] (a : ℕ → K)
    (hM : ∃ M : ℕ, ∀ m ≥ M, (hankelMatrix a m).det = 0) :
    ∃ P Q : Polynomial K, Q.coeff 0 = 1 ∧
      (Q : PowerSeries K) * PowerSeries.mk a = (P : PowerSeries K) := by
  classical
  by_cases ha : ∀ k : ℕ, a k = 0
  · refine ⟨0, 1, by simp, ?_⟩
    ext n
    simp [ha n]
  · push Not at ha
    obtain ⟨M, hM⟩ := hM
    let r₀ := Nat.find ha
    have hr₀_ne : a r₀ ≠ 0 := Nat.find_spec ha
    have hr₀_det : (hankelMatrix a r₀).det ≠ 0 := by
      refine det_ne_zero_of_antiLowerTriangular (hankelMatrix a r₀) ?_ ?_
      · intro i j hij
        simp only [hankelMatrix_apply]
        exact not_not.mp (Nat.find_min ha (by omega : i.val + j.val < r₀))
      · intro i
        simp only [hankelMatrix_apply, Fin.val_rev]
        have hi : i.val < r₀ + 1 := i.isLt
        have hsum : i.val + (r₀ + 1 - (i.val + 1)) = r₀ := by omega
        rw [hsum]
        exact hr₀_ne
    have hS_ne : (Finset.filter (fun k => (hankelMatrix a k).det ≠ 0)
        (Finset.range M)).Nonempty := by
      refine ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hr₀_det⟩⟩
      by_contra hge
      exact hr₀_det (hM r₀ (Nat.le_of_not_lt hge))
    let k_max := (Finset.filter (fun k => (hankelMatrix a k).det ≠ 0)
      (Finset.range M)).max' hS_ne
    have hk_max_mem := Finset.max'_mem _ hS_ne
    have hk_max_det : (hankelMatrix a k_max).det ≠ 0 := (Finset.mem_filter.mp hk_max_mem).2
    have hvanish : ∀ m ≥ k_max + 1, (hankelMatrix a m).det = 0 := by
      intro m hm
      by_cases hmM : m < M
      · by_contra hne
        have hle : m ≤ k_max := Finset.le_max' _ m (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hmM, hne⟩)
        omega
      · exact hM m (Nat.le_of_not_lt hmM)
    let d := k_max + 1
    obtain ⟨c, hc⟩ := exists_hankel_recurrence a (by omega : 1 ≤ d)
      (by simpa [d] using hk_max_det) hvanish
    let Q : Polynomial K := 1 - ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (d - i.val)
    have hQ0 : Q.coeff 0 = 1 := by
      simp only [Q, Polynomial.coeff_sub, (AddMonoidAlgebra.coeff_one_zero (M := ℕ)),
        Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hzero : (∑ i : Fin d, c i * if 0 = d - i.val then (1 : K) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : 0 ≠ d - i.val := by omega
        simp [hne]
      rw [hzero, sub_zero]
    let F : PowerSeries K := (Q : PowerSeries K) * PowerSeries.mk a
    have hF_zero : ∀ n ≥ d, PowerSeries.coeff n F = 0 := by
      intro n hn
      have hQ_coe : (Q : PowerSeries K) =
          1 - ∑ i : Fin d, PowerSeries.C (c i) * PowerSeries.X ^ (d - i.val) := by
        rw [← Polynomial.coeToPowerSeries.ringHom_apply]
        simp only [Q, map_sub, map_one, map_sum, map_mul, map_pow,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
      simp only [F, hQ_coe, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum,
        PowerSeries.coeff_mk]
      have hterm : ∀ i : Fin d,
          PowerSeries.coeff n (PowerSeries.C (c i) * PowerSeries.X ^ (d - i.val) *
            PowerSeries.mk a) = c i * a (i.val + (n - d)) := by
        intro i
        have hi : i.val < d := i.isLt
        have hle : d - i.val ≤ n := by omega
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        simp only [hle, ↓reduceIte, PowerSeries.coeff_mk]
        have hidx : n - (d - i.val) = i.val + (n - d) := by omega
        rw [hidx]
      simp_rw [hterm]
      have hrec := hc (n - d)
      have hnd : d + (n - d) = n := by omega
      rw [hnd] at hrec
      rw [hrec, sub_self]
    refine ⟨PowerSeries.trunc d F, Q, hQ0, ?_⟩
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hlt
    · rfl
    · exact hF_zero n (Nat.le_of_not_lt hlt)

/-- **Kronecker's Hankel Rationality Theorem over `ℚ`**. -/
theorem exists_rat_poly_of_hankel_det_eq_zero (a : ℕ → ℚ)
    (hM : ∃ M : ℕ, ∀ m ≥ M, (hankelMatrix a m).det = 0) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 = 1 ∧
      (Q : PowerSeries ℚ) * PowerSeries.mk a = (P : PowerSeries ℚ) :=
  exists_poly_of_hankel_det_eq_zero a hM

end KroneckerHankel

/-! ### Section 2: Borel–Dwork Rationality Criterion -/

section BorelDwork

/-- A power series `∑ g n * X^n` over `ℂ_[p]` is `p`-adic entire if `‖g n‖ * R^n` is bounded
for every radius `R > 0`. -/
def IsPadicEntire (p : ℕ) [Fact p.Prime] (g : ℕ → ℂ_[p]) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖g n‖ * R ^ n ≤ B

private lemma map_hankelMatrix_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ℕ → R) (m : ℕ) :
    (hankelMatrix (fun n => f (a n)) m).det = f (hankelMatrix a m).det := by
  have h : f.mapMatrix (hankelMatrix a m) = hankelMatrix (fun n => f (a n)) m := rfl
  rw [← h, ← RingHom.map_det]

private lemma norm_intCast_padicComplex_eq (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ‖(z : ℂ_[p])‖ = ‖(z : ℚ_[p])‖ := by
  have hcast : (z : ℂ_[p]) = ((z : ℚ_[p]) : ℂ_[p]) := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) z]
    rfl
  rw [hcast, PadicComplex.norm_extends']

private lemma norm_intCast_padicComplex_le_one (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ‖(z : ℂ_[p])‖ ≤ 1 := by
  rw [norm_intCast_padicComplex_eq]
  exact Padic.norm_int_le_one z

/-- Product-formula lower bound for nonzero integers: `1 ≤ |z| * ‖z‖_p`. -/
private lemma one_le_abs_mul_norm_padicComplex {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * ‖(z : ℂ_[p])‖ := by
  have hp : p.Prime := Fact.out
  rw [norm_intCast_padicComplex_eq]
  have hz_padic : (z : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hz
  rw [Padic.norm_eq_zpow_neg_valuation hz_padic, Padic.valuation_intCast, zpow_neg, zpow_natCast]
  have hdvd : p ^ padicValInt p z ∣ z.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr (padicValInt_dvd (p := p) z)
    simpa [Int.natAbs_pow] using h
  have hle_nat : p ^ padicValInt p z ≤ z.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd
  have hle_real : (p : ℝ) ^ padicValInt p z ≤ |(z : ℝ)| := by
    have h1 : ((p ^ padicValInt p z : ℕ) : ℤ) ≤ |z| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hle_nat
    have h2 : (((p ^ padicValInt p z : ℕ) : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hpos : (0 : ℝ) < (p : ℝ) ^ padicValInt p z :=
    pow_pos (Nat.cast_pos.mpr hp.pos) _
  calc
    (1 : ℝ) = (p : ℝ) ^ padicValInt p z * ((p : ℝ) ^ padicValInt p z)⁻¹ :=
      (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ |(z : ℝ)| * ((p : ℝ) ^ padicValInt p z)⁻¹ :=
      mul_le_mul_of_nonneg_right hle_real (inv_nonneg.mpr hpos.le)

private lemma two_mul_sum_fin_val (m : ℕ) :
    2 * ∑ ℓ : Fin (m + 1), ℓ.val = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, mul_add]
    simp only [Fin.val_castSucc]
    rw [ih]
    ring

private lemma sq_succ_le_two_pow {m : ℕ} (hm : 6 ≤ m) : (m + 1) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
    calc
      (k + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

/-- **Borel–Dwork Rationality Criterion**: if `a : ℕ → ℤ` satisfies `|a n| ≤ C^n` and
`PowerSeries.mk a * PowerSeries.mk h = PowerSeries.mk g` over `ℂ_[p]` with `g, h` `p`-adic entire
and `h 0 = 1`, then `∑ a_n X^n` is a rational power series over `ℚ`. -/
theorem borel_dwork_rational {p : ℕ} [Fact p.Prime] (a : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (harch : ∀ n, |(a n : ℝ)| ≤ C ^ n) (g h : ℕ → ℂ_[p])
    (hg : IsPadicEntire p g) (hh : IsPadicEntire p h) (hh0 : h 0 = 1)
    (hprod : PowerSeries.mk (fun n => (a n : ℂ_[p])) * PowerSeries.mk h = PowerSeries.mk g) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 = 1 ∧
      (Q : PowerSeries ℚ) * PowerSeries.mk (fun n => (a n : ℚ)) = (P : PowerSeries ℚ) := by
  let R : ℝ := 4 * C ^ 2
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hR_ge_one : 1 ≤ R := by nlinarith
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  obtain ⟨B₁, _, hB₁⟩ := hg R hR_pos
  obtain ⟨B₂, _, hB₂⟩ := hh R hR_pos
  let B : ℝ := max 1 (max B₁ B₂)
  have hB_ge_one : 1 ≤ B := le_max_left _ _
  have hB_nonneg : 0 ≤ B := le_trans zero_le_one hB_ge_one
  have hg_le : ∀ n : ℕ, ‖g n‖ ≤ B / R ^ n := fun n => by
    rw [le_div_iff₀ (pow_pos hR_pos n)]
    exact (hB₁ n).trans ((le_max_left B₁ B₂).trans (le_max_right 1 _))
  have hh_le : ∀ n : ℕ, ‖h n‖ ≤ B / R ^ n := fun n => by
    rw [le_div_iff₀ (pow_pos hR_pos n)]
    exact (hB₂ n).trans ((le_max_right B₁ B₂).trans (le_max_right 1 _))
  have hcoeff_prod : ∀ k : ℕ,
      g k = ∑ s ∈ Finset.range (k + 1), (a (k - s) : ℂ_[p]) * h s := by
    intro k
    have hk := congr_arg (PowerSeries.coeff k) hprod
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hk
    rw [← hk, ← Finset.sum_range_reflect (fun s => (a (k - s) : ℂ_[p]) * h s) (k + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [PowerSeries.coeff_mk]
    have h1 : k + 1 - 1 - j = k - j := by omega
    have h2 : k - (k - j) = j := by omega
    rw [h1, h2]
  let M₀ : ℕ := max 6 (Nat.ceil B + 1)
  have hdet_zero : ∀ m ≥ M₀, (hankelMatrix (fun n => (a n : ℚ)) m).det = 0 := by
    intro m hm
    let D : ℤ := (hankelMatrix a m).det
    have hD_rat : (hankelMatrix (fun n => (a n : ℚ)) m).det = (D : ℚ) :=
      map_hankelMatrix_det (Int.castRingHom ℚ) a m
    rw [hD_rat]
    suffices hDz : D = 0 by simp [hDz]
    by_contra hDz
    let S : ℕ := ∑ ℓ : Fin (m + 1), ℓ.val
    -- Step 1: p-adic upper bound via upper-triangular unipotent right factor U.
    let Mp : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ_[p] :=
      hankelMatrix (fun n => (a n : ℂ_[p])) m
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ_[p] :=
      Matrix.of fun j ℓ => if j.val ≤ ℓ.val then h (ℓ.val - j.val) else 0
    have hU_ut : U.IsUpperTriangular := by
      intro j ℓ hlj
      have hnot : ¬ j ≤ ℓ := not_le.mpr hlj
      simp [U, hnot]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_ut]
      refine Finset.prod_eq_one fun j _ => ?_
      simp [U, hh0]
    have hMU_entry : ∀ i ℓ : Fin (m + 1),
        (Mp * U) i ℓ = g (i.val + ℓ.val) -
          ∑ s ∈ Finset.Ico (ℓ.val + 1) (i.val + ℓ.val + 1),
            (a (i.val + ℓ.val - s) : ℂ_[p]) * h s := by
      intro i ℓ
      have hsplit := hcoeff_prod (i.val + ℓ.val)
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : ℓ.val + 1 ≤ i.val + ℓ.val + 1)] at hsplit
      have hfirst : (Mp * U) i ℓ =
          ∑ s ∈ Finset.range (ℓ.val + 1), (a (i.val + ℓ.val - s) : ℂ_[p]) * h s := by
        rw [Matrix.mul_apply, ← Finset.sum_range_reflect]
        have hfin : (∑ j : Fin (m + 1), Mp i j * U j ℓ) =
            ∑ j ∈ Finset.range (ℓ.val + 1), (a (i.val + j) : ℂ_[p]) * h (ℓ.val - j) := by
          simp only [Mp, U, hankelMatrix_apply, Matrix.of_apply]
          rw [Fin.sum_univ_eq_sum_range (fun j =>
            (a (i.val + j) : ℂ_[p]) * (if j ≤ ℓ.val then h (ℓ.val - j) else 0)) (m + 1)]
          rw [← Finset.sum_subset (Finset.range_mono (by omega : ℓ.val + 1 ≤ m + 1))]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j ≤ ℓ.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp [hj']
          · intro j _ hj
            have hj' : ¬ j ≤ ℓ.val := by
              rw [Finset.mem_range] at hj; omega
            simp [hj']
        rw [hfin]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ ℓ.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : ℓ.val + 1 - 1 - j = ℓ.val - j := by omega
        have h2 : i.val + ℓ.val - (ℓ.val - j) = i.val + j := by omega
        rw [h1, h2]
      rw [hsplit, hfirst, add_sub_cancel_right]
    have hMU_norm : ∀ i ℓ : Fin (m + 1), ‖(Mp * U) i ℓ‖ ≤ B / R ^ ℓ.val := by
      intro i ℓ
      rw [hMU_entry i ℓ, sub_eq_add_neg]
      have hbd_nonneg : 0 ≤ B / R ^ ℓ.val := div_nonneg hB_nonneg (pow_nonneg hR_pos.le _)
      have hg_bd : ‖g (i.val + ℓ.val)‖ ≤ B / R ^ ℓ.val :=
        (hg_le (i.val + ℓ.val)).trans
          (div_le_div_of_nonneg_left hB_nonneg (pow_pos hR_pos _)
            (pow_le_pow_right₀ hR_ge_one (Nat.le_add_left _ _)))
      have htail_bd : ‖∑ s ∈ Finset.Ico (ℓ.val + 1) (i.val + ℓ.val + 1),
          (a (i.val + ℓ.val - s) : ℂ_[p]) * h s‖ ≤ B / R ^ ℓ.val := by
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbd_nonneg fun s hs => ?_
        have hs_ge : ℓ.val ≤ s := by
          have := (Finset.mem_Ico.mp hs).1; omega
        rw [norm_mul]
        calc
          ‖(a (i.val + ℓ.val - s) : ℂ_[p])‖ * ‖h s‖
            ≤ 1 * (B / R ^ s) :=
              mul_le_mul (norm_intCast_padicComplex_le_one p _) (hh_le s)
                (norm_nonneg _) zero_le_one
          _ = B / R ^ s := one_mul _
          _ ≤ B / R ^ ℓ.val :=
              div_le_div_of_nonneg_left hB_nonneg (pow_pos hR_pos _)
                (pow_le_pow_right₀ hR_ge_one hs_ge)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (by rw [norm_neg]; exact max_le hg_bd htail_bd)
    have hD_padic : ‖(D : ℂ_[p])‖ ≤ B ^ (m + 1) / R ^ S := by
      have hDp : (D : ℂ_[p]) = (Mp * U).det := by
        have hMp : Mp.det = (D : ℂ_[p]) := map_hankelMatrix_det (Int.castRingHom ℂ_[p]) a m
        rw [Matrix.det_mul, hU_det, mul_one, hMp]
      rw [hDp, Matrix.det_apply]
      have hprod_eq : (∏ ℓ : Fin (m + 1), (B / R ^ ℓ.val)) = B ^ (m + 1) / R ^ S := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]
      rw [← hprod_eq]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (Finset.prod_nonneg fun ℓ _ => div_nonneg hB_nonneg (pow_nonneg hR_pos.le _)) fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul, norm_mul]
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hsign, one_mul, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ℓ _ => hMU_norm (σ ℓ) ℓ
    -- Step 2: Archimedean upper bound via Leibniz expansion.
    have hD_arch : |(D : ℝ)| ≤ ((m + 1).factorial : ℝ) * (C ^ 2) ^ S := by
      have hDr : (D : ℝ) = (hankelMatrix (fun n => (a n : ℝ)) m).det :=
        (map_hankelMatrix_det (Int.castRingHom ℝ) a m).symm
      rw [hDr, Matrix.det_apply]
      calc
        |∑ σ : Equiv.Perm (Fin (m + 1)),
            Equiv.Perm.sign σ • ∏ ℓ : Fin (m + 1), (a ((σ ℓ).val + ℓ.val) : ℝ)|
          ≤ ∑ σ : Equiv.Perm (Fin (m + 1)),
              |Equiv.Perm.sign σ • ∏ ℓ : Fin (m + 1), (a ((σ ℓ).val + ℓ.val) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin (m + 1)), (C ^ 2) ^ S := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [Units.smul_def, zsmul_eq_mul, abs_mul]
            have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
            rw [hsign, one_mul, Finset.abs_prod]
            calc
              ∏ ℓ : Fin (m + 1), |(a ((σ ℓ).val + ℓ.val) : ℝ)|
                ≤ ∏ ℓ : Fin (m + 1), C ^ ((σ ℓ).val + ℓ.val) :=
                  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun ℓ _ => harch _
              _ = (∏ ℓ : Fin (m + 1), C ^ (σ ℓ).val) * ∏ ℓ : Fin (m + 1), C ^ ℓ.val := by
                  simp_rw [pow_add, Finset.prod_mul_distrib]
              _ = (∏ ℓ : Fin (m + 1), C ^ ℓ.val) * ∏ ℓ : Fin (m + 1), C ^ ℓ.val := by
                  rw [Equiv.prod_comp σ (fun ℓ : Fin (m + 1) => C ^ ℓ.val)]
              _ = (C ^ 2) ^ S := by
                  rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← two_mul, pow_mul]
        _ = ((m + 1).factorial : ℝ) * (C ^ 2) ^ S := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
    -- Step 3: Multiply archimedean and p-adic bounds and contradict `1 ≤ |D| * ‖D‖_p`.
    have hprod_lt : |(D : ℝ)| * ‖(D : ℂ_[p])‖ < 1 := by
      have hfac : ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℝ)) ^ (m + 1) := by
        exact_mod_cast Nat.factorial_le_pow (m + 1)
      have h2S : 2 * S = m * (m + 1) := two_mul_sum_fin_val m
      have h4S : (4 : ℝ) ^ S = ((2 : ℝ) ^ m) ^ (m + 1) := by
        calc
          (4 : ℝ) ^ S = ((2 : ℝ) ^ 2) ^ S := by norm_num
          _ = (2 : ℝ) ^ (2 * S) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ (m * (m + 1)) := by rw [h2S]
          _ = ((2 : ℝ) ^ m) ^ (m + 1) := by rw [pow_mul]
      have hratio : (C ^ 2) ^ S / R ^ S = ((4 : ℝ) ^ S)⁻¹ := by
        rw [← div_pow]
        have hCR : C ^ 2 / R = (4 : ℝ)⁻¹ := by
          dsimp [R]
          field_simp [hC_pos.ne']
        rw [hCR, inv_pow]
      have hm6 : 6 ≤ m := le_trans (le_max_left _ _) hm
      have hB_lt : B < (m + 1 : ℝ) := by
        have hceil : Nat.ceil B + 1 ≤ m := le_trans (le_max_right _ _) hm
        have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
        have h2 : (Nat.ceil B : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hceil
        linarith
      have hsq : ((m + 1 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ m := by
        exact_mod_cast sq_succ_le_two_pow hm6
      have hbase_lt : (m + 1 : ℝ) * B / (2 : ℝ) ^ m < 1 := by
        rw [div_lt_one (pow_pos (by norm_num : (0 : ℝ) < 2) m)]
        calc
          (m + 1 : ℝ) * B < (m + 1 : ℝ) * (m + 1 : ℝ) :=
            mul_lt_mul_of_pos_left hB_lt (by positivity)
          _ = ((m + 1 : ℝ)) ^ 2 := (sq _).symm
          _ ≤ (2 : ℝ) ^ m := hsq
      have hbase_nonneg : 0 ≤ (m + 1 : ℝ) * B / (2 : ℝ) ^ m := by positivity
      calc
        |(D : ℝ)| * ‖(D : ℂ_[p])‖
          ≤ (((m + 1).factorial : ℝ) * (C ^ 2) ^ S) * (B ^ (m + 1) / R ^ S) :=
            mul_le_mul hD_arch hD_padic (norm_nonneg _) (by positivity)
        _ = ((m + 1).factorial : ℝ) * B ^ (m + 1) * ((C ^ 2) ^ S / R ^ S) := by ring
        _ = ((m + 1).factorial : ℝ) * B ^ (m + 1) / (4 : ℝ) ^ S := by
            rw [hratio, div_eq_mul_inv]
        _ ≤ ((m + 1 : ℝ)) ^ (m + 1) * B ^ (m + 1) / (4 : ℝ) ^ S :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfac (pow_nonneg hB_nonneg _)) (by positivity)
        _ = ((m + 1 : ℝ) * B / (2 : ℝ) ^ m) ^ (m + 1) := by
            rw [h4S, ← mul_pow, ← div_pow]
        _ < 1 ^ (m + 1) := pow_lt_pow_left₀ hbase_lt hbase_nonneg (Nat.succ_ne_zero m)
        _ = 1 := one_pow _
    exact not_lt_of_ge (one_le_abs_mul_norm_padicComplex hDz) hprod_lt
  exact exists_rat_poly_of_hankel_det_eq_zero (fun n => (a n : ℚ)) ⟨M₀, hdet_zero⟩

end BorelDwork

/-! ### Section 3: Euler-Factor Integrality and Positivity for Exponential Generating Functions -/

section EulerFactors

private lemma coeff_X_mul_derivative {R : Type*} [CommSemiring R] (G : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative G) =
      (k : R) * PowerSeries.coeff k G := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm, Nat.cast_succ]

private lemma coeff_rec_of_X_mul_derivative {R : Type*} [CommSemiring R] (M : ℕ → R)
    (G : PowerSeries R) (k : ℕ)
    (hEq : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative G) =
      PowerSeries.coeff k (PowerSeries.mk (fun j => if j = 0 then 0 else M j) * G)) :
    (k : R) * PowerSeries.coeff k G =
      ∑ p ∈ Finset.antidiagonal k,
        (if p.1 = 0 then 0 else M p.1) * PowerSeries.coeff p.2 G := by
  rw [← coeff_X_mul_derivative, hEq, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => by rw [PowerSeries.coeff_mk]

/-- The Euler factor `1 - X^d` in `PowerSeries ℤ`. -/
def oneSubXPow (d : ℕ) : PowerSeries ℤ :=
  1 - PowerSeries.X ^ d

@[simp]
lemma constantCoeff_oneSubXPow {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.constantCoeff (oneSubXPow d) = 1 := by
  simp [oneSubXPow, zero_pow (by omega : d ≠ 0)]

/-- The inverse Euler factor `(1 - X^d)⁻¹ = ∑_{r ≥ 0} X^{rd}` in `PowerSeries ℤ`. -/
def invOneSubXPow (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => if d ∣ k then 1 else 0

@[simp]
lemma coeff_invOneSubXPow (d k : ℕ) :
    PowerSeries.coeff k (invOneSubXPow d) = if d ∣ k then 1 else 0 := by
  simp [invOneSubXPow]

@[simp]
lemma constantCoeff_invOneSubXPow (d : ℕ) :
    PowerSeries.constantCoeff (invOneSubXPow d) = 1 := by
  simp [invOneSubXPow]

theorem oneSubXPow_mul_invOneSubXPow {d : ℕ} (hd : 1 ≤ d) :
    oneSubXPow d * invOneSubXPow d = 1 := by
  ext k
  simp only [oneSubXPow, sub_mul, one_mul, map_sub, coeff_invOneSubXPow,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  cases k with
  | zero =>
    have hnot : ¬ d ≤ 0 := by omega
    simp [hnot]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hle : d ≤ n + 1
    · have hdvd : d ∣ n + 1 - d ↔ d ∣ n + 1 := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        exact (Nat.dvd_add_left (dvd_refl d)).symm
      simp [hle, hdvd]
    · have hndvd : ¬ d ∣ n + 1 := fun h => hle (Nat.le_of_dvd (Nat.succ_pos n) h)
      simp [hle, hndvd]

private lemma mk_div_indicator_eq {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then (d : ℤ) else 0) =
      PowerSeries.C (d : ℤ) * PowerSeries.X ^ d * invOneSubXPow d := by
  ext j
  rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hle : d ≤ j
  · have hdvd : d ∣ j - d ↔ d ∣ j := by
      conv_rhs => rw [← Nat.sub_add_cancel hle]
      exact (Nat.dvd_add_left (dvd_refl d)).symm
    have hj0 : j ≠ 0 := by omega
    simp [hle, hdvd, hj0]
  · have hnot : ¬ (j ≠ 0 ∧ d ∣ j) := fun ⟨hj0, hdvd⟩ =>
      hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd)
    simp [hle, hnot]

theorem X_mul_derivative_oneSubXPow {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative (oneSubXPow d) =
      PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then -(d : ℤ) else 0) * oneSubXPow d := by
  have hneg : PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then -(d : ℤ) else 0) =
      -(PowerSeries.C (d : ℤ) * PowerSeries.X ^ d * invOneSubXPow d) := by
    rw [← mk_div_indicator_eq hd]
    ext j
    simp only [PowerSeries.coeff_mk, map_neg]
    split_ifs <;> simp
  rw [hneg, neg_mul, mul_assoc, mul_assoc, mul_comm (invOneSubXPow d),
    oneSubXPow_mul_invOneSubXPow hd, mul_one]
  ext k
  rw [coeff_X_mul_derivative]
  simp only [oneSubXPow, map_sub, map_neg, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul]
  by_cases hkd : k = d
  · subst hkd
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  · by_cases hk0 : k = 0
    · subst hk0; simp [hkd]
    · simp [hk0, hkd]

theorem X_mul_derivative_invOneSubXPow {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative (invOneSubXPow d) =
      PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then (d : ℤ) else 0) * invOneSubXPow d := by
  have hleib : PowerSeries.X * PowerSeries.derivative (oneSubXPow d * invOneSubXPow d) = 0 := by
    rw [oneSubXPow_mul_invOneSubXPow hd, PowerSeries.derivative_one, mul_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hleib
  have hmul : oneSubXPow d * (PowerSeries.X * PowerSeries.derivative (invOneSubXPow d)) =
      -(invOneSubXPow d * (PowerSeries.X * PowerSeries.derivative (oneSubXPow d))) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      oneSubXPow d * (PowerSeries.X * PowerSeries.derivative (invOneSubXPow d)) +
          invOneSubXPow d * (PowerSeries.X * PowerSeries.derivative (oneSubXPow d))
        = PowerSeries.X * (oneSubXPow d * PowerSeries.derivative (invOneSubXPow d) +
            invOneSubXPow d * PowerSeries.derivative (oneSubXPow d)) := by ring
      _ = 0 := hleib
  have h1 := congr_arg (invOneSubXPow d * ·) hmul
  rw [← mul_assoc, mul_comm (invOneSubXPow d) (oneSubXPow d),
    oneSubXPow_mul_invOneSubXPow hd, one_mul, X_mul_derivative_oneSubXPow hd] at h1
  have hneg : -(PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then -(d : ℤ) else 0)) =
      PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then (d : ℤ) else 0) := by
    ext j
    simp only [map_neg, PowerSeries.coeff_mk]
    split_ifs <;> simp
  calc
    PowerSeries.X * PowerSeries.derivative (invOneSubXPow d)
      = -(invOneSubXPow d * (invOneSubXPow d *
          (PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then -(d : ℤ) else 0) *
            oneSubXPow d))) := by
          simpa [mul_neg] using h1
    _ = -(PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then -(d : ℤ) else 0)) *
          (invOneSubXPow d * (oneSubXPow d * invOneSubXPow d)) := by ring
    _ = PowerSeries.mk (fun j => if j ≠ 0 ∧ d ∣ j then (d : ℤ) else 0) * invOneSubXPow d := by
          rw [hneg, oneSubXPow_mul_invOneSubXPow hd, mul_one]

/-- Product rule for the logarithmic-derivative operator `X * d/dX`. -/
theorem X_mul_derivative_mul_eq {R : Type*} [CommRing R] {G₁ G₂ L₁ L₂ : PowerSeries R}
    (h₁ : PowerSeries.X * PowerSeries.derivative G₁ = L₁ * G₁)
    (h₂ : PowerSeries.X * PowerSeries.derivative G₂ = L₂ * G₂) :
    PowerSeries.X * PowerSeries.derivative (G₁ * G₂) = (L₁ + L₂) * (G₁ * G₂) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  calc
    PowerSeries.X * (G₁ * PowerSeries.derivative G₂ + G₂ * PowerSeries.derivative G₁)
      = G₁ * (PowerSeries.X * PowerSeries.derivative G₂) +
          G₂ * (PowerSeries.X * PowerSeries.derivative G₁) := by ring
    _ = G₁ * (L₂ * G₂) + G₂ * (L₁ * G₁) := by rw [h₁, h₂]
    _ = (L₁ + L₂) * (G₁ * G₂) := by ring

/-- Power rule for the logarithmic-derivative operator `X * d/dX`. -/
theorem X_mul_derivative_pow_eq {R : Type*} [CommRing R] {G L : PowerSeries R}
    (hG : PowerSeries.X * PowerSeries.derivative G = L * G) (n : ℕ) :
    PowerSeries.X * PowerSeries.derivative (G ^ n) =
      (PowerSeries.C (n : R) * L) * G ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, X_mul_derivative_mul_eq ih hG]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- Finite-product rule for the logarithmic-derivative operator `X * d/dX`. -/
theorem X_mul_derivative_prod_eq {R ι : Type*} [CommRing R] (s : Finset ι)
    (G L : ι → PowerSeries R)
    (hG : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative (G i) = L i * G i) :
    PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, G i) =
      (∑ i ∈ s, L i) * (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact X_mul_derivative_mul_eq (hG a (Finset.mem_insert_self a t))
      (ih fun i hi => hG i (Finset.mem_insert_of_mem hi))

/-- **Euler-Factor Integrality Lemma**: if `F ∈ ℚ[[X]]` has `constantCoeff F = 1`, satisfies
`X * F' = (∑_{k ≥ 1} M_k X^k) * F`, and can be matched to any finite order `N` by an integer power
series `G ∈ ℤ[[X]]` with `constantCoeff G = 1`, then all coefficients of `F` are integers. -/
theorem coeff_exp_int_of_euler_factors (M : ℕ → ℤ) (F : PowerSeries ℚ)
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hFderiv : PowerSeries.X * PowerSeries.derivative F =
      PowerSeries.mk (fun k => if k = 0 then 0 else (M k : ℚ)) * F)
    (happrox : ∀ N : ℕ, ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      ∀ k ∈ Finset.Icc 1 N,
        PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative G) =
          PowerSeries.coeff k (PowerSeries.mk (fun j => if j = 0 then 0 else M j) * G)) :
    ∀ k : ℕ, ∃ z : ℤ, PowerSeries.coeff k F = (z : ℚ) := by
  intro N
  obtain ⟨G, hG0, hG⟩ := happrox N
  suffices hmatch : ∀ k ≤ N, PowerSeries.coeff k F = ((PowerSeries.coeff k G : ℤ) : ℚ) from
    ⟨PowerSeries.coeff N G, hmatch N le_rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, Int.cast_one]
    | succ n =>
      have hkne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      apply mul_left_cancel₀ hkne
      have hF_rec := coeff_rec_of_X_mul_derivative (fun j => (M j : ℚ)) F (n + 1)
        (congr_arg (PowerSeries.coeff (n + 1)) hFderiv)
      have hG_rec := coeff_rec_of_X_mul_derivative M G (n + 1)
        (hG (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, hkN⟩))
      have hG_cast : ((n + 1 : ℕ) : ℚ) * ((PowerSeries.coeff (n + 1) G : ℤ) : ℚ) =
          ∑ p ∈ Finset.antidiagonal (n + 1),
            (if p.1 = 0 then 0 else (M p.1 : ℚ)) * ((PowerSeries.coeff p.2 G : ℤ) : ℚ) := by
        have h := congr_arg (Int.cast (R := ℚ)) hG_rec
        push_cast at h
        simpa [Nat.cast_succ] using h
      rw [hF_rec, hG_cast]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp1 : p.1 = 0
      · simp [hp1]
      · have hp2 : p.2 < n + 1 := by
          have hsum := Finset.mem_antidiagonal.mp hp; omega
        rw [ih p.2 hp2 (le_trans hp2.le hkN)]

/-- Nonnegativity of coefficients of `F = exp(∑_{k ≥ 1} M_k X^k / k)` when `M_k ≥ 0`. -/
theorem coeff_nonneg_of_X_mul_derivative (M : ℕ → ℤ) (F : PowerSeries ℚ)
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hFderiv : PowerSeries.X * PowerSeries.derivative F =
      PowerSeries.mk (fun k => if k = 0 then 0 else (M k : ℚ)) * F)
    (hM : ∀ k : ℕ, 1 ≤ k → 0 ≤ M k) :
    ∀ k : ℕ, 0 ≤ PowerSeries.coeff k F := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0]
      exact zero_le_one
    | succ n =>
      have hrec := coeff_rec_of_X_mul_derivative (fun j => (M j : ℚ)) F (n + 1)
        (congr_arg (PowerSeries.coeff (n + 1)) hFderiv)
      have hsum_nonneg : 0 ≤ ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) F := by
        rw [hrec]
        refine Finset.sum_nonneg fun p hp => ?_
        by_cases hp1 : p.1 = 0
        · simp [hp1]
        · simp only [hp1, ↓reduceIte]
          have hp2 : p.2 < n + 1 := by
            have hsum := Finset.mem_antidiagonal.mp hp; omega
          have hMp : (0 : ℚ) ≤ (M p.1 : ℚ) := by
            exact_mod_cast hM p.1 (Nat.pos_of_ne_zero hp1)
          exact mul_nonneg hMp (ih p.2 hp2)
      exact nonneg_of_mul_nonneg_right hsum_nonneg (Nat.cast_pos.mpr (Nat.succ_pos n))

/-- Lower bound `(M m : ℚ) / m ≤ coeff m F` for `F = exp(∑_{k ≥ 1} M_k X^k / k)` when `M_k ≥ 0`. -/
theorem div_le_coeff_of_X_mul_derivative (M : ℕ → ℤ) (F : PowerSeries ℚ)
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hFderiv : PowerSeries.X * PowerSeries.derivative F =
      PowerSeries.mk (fun k => if k = 0 then 0 else (M k : ℚ)) * F)
    (hM : ∀ k : ℕ, 1 ≤ k → 0 ≤ M k) :
    ∀ m : ℕ, 1 ≤ m → (M m : ℚ) / (m : ℚ) ≤ PowerSeries.coeff m F := by
  have hnonneg := coeff_nonneg_of_X_mul_derivative M F hF0 hFderiv hM
  intro m hm
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm_pos, mul_comm,
    coeff_rec_of_X_mul_derivative (fun j => (M j : ℚ)) F m
      (congr_arg (PowerSeries.coeff m) hFderiv)]
  have hmem : (m, 0) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (add_zero m)
  have hsingle := Finset.single_le_sum (f := fun p : ℕ × ℕ =>
      (if p.1 = 0 then 0 else (M p.1 : ℚ)) * PowerSeries.coeff p.2 F)
    (fun p _ => by
      by_cases hp1 : p.1 = 0
      · simp [hp1]
      · simp only [hp1, ↓reduceIte]
        have hMp : (0 : ℚ) ≤ (M p.1 : ℚ) := by exact_mod_cast hM p.1 (Nat.pos_of_ne_zero hp1)
        exact mul_nonneg hMp (hnonneg p.2))
    hmem
  simpa [Nat.ne_of_gt hm, PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0] using hsingle

end EulerFactors

/-! ### Section 4: Rational Coefficient Growth Bound and Power-Sum Spectral Radius Lemma -/

section RationalBoundsAndSpectralRadius

/-- Single linear factor step: if `(1 - α X) * H = G` with `‖α‖ ≤ B` and `‖G_m‖ ≤ C (m + 1)^k B^m`,
then `‖H_m‖ ≤ C (m + 1)^(k + 1) B^m`. -/
private lemma coeff_bound_one_sub_mul {α : ℂ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ‖α‖ ≤ B) {k : ℕ} {G H : PowerSeries ℂ}
    (hEq : (1 - PowerSeries.C α * PowerSeries.X) * H = G)
    (hG : ∀ m : ℕ, ‖PowerSeries.coeff m G‖ ≤ C * ((m + 1 : ℝ) ^ k) * B ^ m) :
    ∀ m : ℕ, ‖PowerSeries.coeff m H‖ ≤ C * ((m + 1 : ℝ) ^ (k + 1)) * B ^ m := by
  have hrec : ∀ m : ℕ, PowerSeries.coeff m H =
      ∑ j ∈ Finset.range (m + 1), α ^ (m - j) * PowerSeries.coeff j G := by
    intro m
    induction m with
    | zero =>
      have h0 := congr_arg (PowerSeries.coeff 0) hEq
      simp only [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, mul_zero, sub_zero] at h0
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
    | succ n ih =>
      have h1 := congr_arg (PowerSeries.coeff (n + 1)) hEq
      simp only [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul] at h1
      have hstep : PowerSeries.coeff (n + 1) H =
          PowerSeries.coeff (n + 1) G + α * PowerSeries.coeff n H :=
        eq_add_of_sub_eq h1
      rw [hstep, ih, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
  intro m
  rw [hrec m]
  calc
    ‖∑ j ∈ Finset.range (m + 1), α ^ (m - j) * PowerSeries.coeff j G‖
      ≤ ∑ j ∈ Finset.range (m + 1), ‖α ^ (m - j) * PowerSeries.coeff j G‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (m + 1), C * ((m + 1 : ℝ) ^ k) * B ^ m := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow]
        calc
          ‖α‖ ^ (m - j) * ‖PowerSeries.coeff j G‖
            ≤ B ^ (m - j) * (C * ((j + 1 : ℝ) ^ k) * B ^ j) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα _) (hG j)
                (norm_nonneg _) (pow_nonneg hB _)
          _ = C * ((j + 1 : ℝ) ^ k) * (B ^ (m - j) * B ^ j) := by ring
          _ = C * ((j + 1 : ℝ) ^ k) * B ^ m := by
              rw [← pow_add, Nat.sub_add_cancel hj']
          _ ≤ C * ((m + 1 : ℝ) ^ k) * B ^ m := by
              have hjm : (j + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hj'
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hjm k) hC) (pow_nonneg hB _)
    _ = C * ((m + 1 : ℝ) ^ (k + 1)) * B ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Multiset version of the factored-denominator coefficient growth bound over `ℂ`. -/
private lemma coeff_bound_of_multiset_prod_one_sub {B : ℝ} (hB : 0 < B) (s : Multiset ℂ)
    (hs : ∀ α ∈ s, ‖α‖ ≤ B) (F : PowerSeries ℂ) (P : Polynomial ℂ)
    (hEq : (s.map fun α => 1 - PowerSeries.C α * PowerSeries.X).prod * F =
      (P : PowerSeries ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖PowerSeries.coeff m F‖ ≤ C * ((m + 1 : ℝ) ^ s.card) * B ^ m := by
  induction s using Multiset.induction_on generalizing F with
  | empty =>
    let C : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖ / B ^ j
    have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hB.le _)
    refine ⟨C, hC, fun m => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul] at hEq
    rw [hEq, Polynomial.coeff_coe, Multiset.card_zero, pow_zero, mul_one]
    by_cases hm : m ≤ P.natDegree
    · have hmem : m ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
      have hsingle : ‖P.coeff m‖ / B ^ m ≤ C :=
        Finset.single_le_sum (f := fun j => ‖P.coeff j‖ / B ^ j)
          (fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hB.le _)) hmem
      exact (div_le_iff₀ (pow_pos hB m)).mp hsingle
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hm), norm_zero]
      exact mul_nonneg hC (pow_nonneg hB.le _)
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_assoc] at hEq
    rw [mul_left_comm] at hEq
    obtain ⟨C, hC, hG⟩ := ih (fun α hα => hs α (Multiset.mem_cons_of_mem hα))
      ((1 - PowerSeries.C a * PowerSeries.X) * F) hEq
    rw [Multiset.card_cons]
    exact ⟨C, hC, coeff_bound_one_sub_mul hB.le hC (hs a (Multiset.mem_cons_self a t)) rfl hG⟩

/-- Coefficient growth bound for a rational series over `ℂ` whose denominator is a product of
factors `1 - α_i X` with `‖α_i‖ ≤ B`. -/
theorem coeff_bound_of_prod_one_sub_mul_eq_poly {e : ℕ} (α : Fin e → ℂ) {B : ℝ} (hB : 0 < B)
    (hα : ∀ i : Fin e, ‖α i‖ ≤ B) (F : PowerSeries ℂ) (P : Polynomial ℂ)
    (hEq : (∏ i : Fin e, (1 - PowerSeries.C (α i) * PowerSeries.X)) * F =
      (P : PowerSeries ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖PowerSeries.coeff m F‖ ≤ C * ((m + 1 : ℝ) ^ e) * B ^ m := by
  let s : Multiset ℂ := (Finset.univ : Finset (Fin e)).val.map α
  have hs_card : s.card = e := by simp [s]
  have hs_le : ∀ x ∈ s, ‖x‖ ≤ B := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hα i
  have hprod : (s.map fun x => 1 - PowerSeries.C x * PowerSeries.X).prod =
      ∏ i : Fin e, (1 - PowerSeries.C (α i) * PowerSeries.X) := by
    simp only [s, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [← hprod] at hEq
  simpa [hs_card] using coeff_bound_of_multiset_prod_one_sub hB s hs_le F P hEq

/-- Coefficient growth bound for any rational power series `P / Q` over `ℂ` with `Q.coeff 0 = 1`
and all roots of `Q` outside the open disk of radius `B⁻¹`. -/
theorem coeff_bound_of_poly_mul_eq_poly (F : PowerSeries ℂ) (P Q : Polynomial ℂ)
    (hQ0 : Q.coeff 0 = 1) {B : ℝ} (hB : 0 < B)
    (hroots : ∀ r : ℂ, Q.eval r = 0 → B⁻¹ ≤ ‖r‖)
    (hEq : (Q : PowerSeries ℂ) * F = (P : PowerSeries ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ‖PowerSeries.coeff m F‖ ≤ C * ((m + 1 : ℝ) ^ Q.natDegree) * B ^ m := by
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hQ0; exact zero_ne_one hQ0
  have hsplit := IsAlgClosed.splits Q
  have hprod_roots := hsplit.eq_prod_roots
  have hcard : Q.roots.card = Q.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hroot_ne : ∀ r ∈ Q.roots, r ≠ 0 := by
    intro r hr hr0
    subst hr0
    have hev : Q.eval 0 = 0 := (Polynomial.mem_roots hQne).mp hr
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ0] at hev
    exact one_ne_zero hev
  have hQ_factor : Q = (Q.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
    have hfactor : ∀ r ∈ Q.roots,
        Polynomial.X - Polynomial.C r =
          Polynomial.C (-r) * (1 - Polynomial.C r⁻¹ * Polynomial.X) := by
      intro r hr
      have hr0 := hroot_ne r hr
      simp only [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hr0,
        map_neg, map_one]
      ring
    have hprod_eq : (Q.roots.map fun r => Polynomial.X - Polynomial.C r).prod =
        (Q.roots.map fun r => Polynomial.C (-r)).prod *
          (Q.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      rw [← Multiset.prod_map_mul]
      exact congr_arg Multiset.prod (Multiset.map_congr rfl fun r hr => hfactor r hr)
    have hC_prod : Polynomial.C (Q.roots.map fun r => -r).prod =
        (Q.roots.map fun r => Polynomial.C (-r)).prod := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    have hQ_eq : Q = Polynomial.C (Q.leadingCoeff * (Q.roots.map fun r => -r).prod) *
        (Q.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      rw [map_mul, hC_prod, mul_assoc, ← hprod_eq, ← hprod_roots]
    have hev0 := congr_arg (Polynomial.eval 0) hQ_eq
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod] at hev0
    have hprod_one : ((Q.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).map
        (Polynomial.eval 0)).prod = 1 := by
      rw [Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
      simp
    rw [hprod_one, mul_one] at hev0
    conv_lhs => rw [hQ_eq, ← hev0, map_one, one_mul]
  let s : Multiset ℂ := Q.roots.map Inv.inv
  have hs_card : s.card = Q.natDegree := by simp [s, hcard]
  have hs_le : ∀ α ∈ s, ‖α‖ ≤ B := by
    intro α hα
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hα
    have hev : Q.eval r = 0 := (Polynomial.mem_roots hQne).mp hr
    rw [norm_inv]
    exact (inv_le_comm₀ (norm_pos_iff.mpr (hroot_ne r hr)) hB).mpr (hroots r hev)
  have hQ_ps : (Q : PowerSeries ℂ) =
      (s.map fun α => 1 - PowerSeries.C α * PowerSeries.X).prod := by
    conv_lhs => rw [hQ_factor]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    simp only [s, Multiset.map_map, Function.comp_def]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hQ_ps] at hEq
  simpa [hs_card] using coeff_bound_of_multiset_prod_one_sub hB s hs_le F P hEq

/-- Coefficient growth bound for a rational power series over `ℚ` satisfying
`((1 - C Λ * X) ^ e) * F = P` with `0 < Λ`. -/
theorem coeff_bound_of_pow_one_sub_mul_eq_poly (F : PowerSeries ℚ) (P : Polynomial ℚ)
    (Λ : ℚ) (hΛ : 0 < Λ) (e : ℕ)
    (hEq : (((1 - Polynomial.C Λ * Polynomial.X) ^ e : Polynomial ℚ) : PowerSeries ℚ) * F =
      (P : PowerSeries ℚ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      |((PowerSeries.coeff m F : ℚ) : ℝ)| ≤ C * ((m + 1 : ℝ) ^ e) * (Λ : ℝ) ^ m := by
  let φ : ℚ →+* ℂ := Rat.castHom ℂ
  have hEqC : (∏ _i : Fin e, (1 - PowerSeries.C (Λ : ℂ) * PowerSeries.X)) *
      PowerSeries.map φ F = ((P.map φ : Polynomial ℂ) : PowerSeries ℂ) := by
    have hmap := congr_arg (PowerSeries.map φ) hEq
    rw [map_mul] at hmap
    have hL : PowerSeries.map φ
        (((1 - Polynomial.C Λ * Polynomial.X) ^ e : Polynomial ℚ) : PowerSeries ℚ) =
        ∏ _i : Fin e, (1 - PowerSeries.C (Λ : ℂ) * PowerSeries.X) := by
      simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, map_pow, map_sub, map_one, map_mul,
        PowerSeries.map_C, PowerSeries.map_X, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    have hR : PowerSeries.map φ (P : PowerSeries ℚ) =
        ((P.map φ : Polynomial ℂ) : PowerSeries ℂ) := by
      ext n
      simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    rw [hL, hR] at hmap
    exact hmap
  have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛ
  have hα : ∀ _i : Fin e, ‖(Λ : ℂ)‖ ≤ (Λ : ℝ) := fun _ => by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ_pos]
  obtain ⟨C, hC, hbound⟩ := coeff_bound_of_prod_one_sub_mul_eq_poly (fun _ : Fin e => (Λ : ℂ))
    hΛ_pos hα (PowerSeries.map φ F) (P.map φ) hEqC
  refine ⟨C, hC, fun m => ?_⟩
  have hm := hbound m
  rw [PowerSeries.coeff_map] at hm
  have hnorm : ‖φ (PowerSeries.coeff m F)‖ = |((PowerSeries.coeff m F : ℚ) : ℝ)| := by
    change ‖((PowerSeries.coeff m F : ℚ) : ℂ)‖ = _
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm] at hm

/-- **Power-Sum Spectral Radius Lemma**: if `‖∑ i, z_i^m‖ ≤ C (m + 1)^e B^m` for all `m ≥ 1`
with `B > 0`, then `‖z_i‖ ≤ B` for every `i`. -/
theorem norm_le_of_sum_pow_le {ι : Type*} [Fintype ι] (z : ι → ℂ) {B C : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (e : ℕ)
    (hbound : ∀ m : ℕ, 1 ≤ m → ‖∑ i : ι, z i ^ m‖ ≤ C * ((m + 1 : ℝ) ^ e) * B ^ m) :
    ∀ i : ι, ‖z i‖ ≤ B := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖)
    ⟨i₁, Finset.mem_univ i₁⟩
  let M : ℝ := ‖z i₀‖
  have hBM : B < M := lt_of_lt_of_le hi₁ (hi₀_max i₁ (Finset.mem_univ i₁))
  have hM_pos : 0 < M := lt_trans hB hBM
  have hzi₀_ne : z i₀ ≠ 0 := norm_pos_iff.mp hM_pos
  have hratio_pos : 0 < B / M := div_pos hB hM_pos
  have hratio_lt : B / M < 1 := (div_lt_one hM_pos).mpr hBM
  let t : ℝ → ℂ := fun r => (r : ℂ) * (z i₀)⁻¹
  let S : ℝ → ℂ := fun r => ∑' m : ℕ, (∑ i : ι, z i ^ (m + 1)) * (t r) ^ (m + 1)
  have hS_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      S r = ∑ i : ι, (z i * t r) * (1 - z i * t r)⁻¹ := by
    intro r hr
    have hterm_hasSum : ∀ i : ι, HasSum (fun m : ℕ => z i ^ (m + 1) * (t r) ^ (m + 1))
        ((z i * t r) * (1 - z i * t r)⁻¹) := by
      intro i
      have hnorm_lt : ‖z i * t r‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, norm_inv]
        have hle : ‖z i‖ ≤ M := hi₀_max i (Finset.mem_univ i)
        calc
          ‖z i‖ * (r * M⁻¹) = (‖z i‖ / M) * r := by ring
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr hle) hr.1.le
          _ = r := one_mul r
          _ < 1 := hr.2
      have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left (z i * t r)
      refine hgeom.congr_fun fun m => ?_
      rw [← mul_pow, pow_succ']
    have hsum_hasSum : HasSum (fun m : ℕ => (∑ i : ι, z i ^ (m + 1)) * (t r) ^ (m + 1))
        (∑ i : ι, (z i * t r) * (1 - z i * t r)⁻¹) := by
      refine (hasSum_sum fun i _ => hterm_hasSum i).congr_fun fun m => ?_
      rw [Finset.sum_mul]
    exact hsum_hasSum.tsum_eq
  -- Limit of `((1 - r : ℝ) : ℂ) * S r` as `r → 1⁻` equals the multiplicity of `z i₀`.
  let mult : ℕ := (Finset.univ.filter fun i : ι => z i = z i₀).card
  have hmult_pos : 1 ≤ mult :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have htendsto_mult : Filter.Tendsto (fun r : ℝ => ((1 - r : ℝ) : ℂ) * S r)
      (𝓝[<] (1 : ℝ)) (𝓝 (mult : ℂ)) := by
    have hfun_ev : (fun r : ℝ => ((1 - r : ℝ) : ℂ) * S r) =ᶠ[𝓝[<] (1 : ℝ)]
        (fun r : ℝ => ∑ i : ι, ((1 - r : ℝ) : ℂ) * ((z i * t r) * (1 - z i * t r)⁻¹)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [hS_eq r hr, Finset.mul_sum]
    rw [Filter.tendsto_congr' hfun_ev]
    have hcard_sum : (mult : ℂ) = ∑ i : ι, if z i = z i₀ then (1 : ℂ) else 0 := by
      simp [mult]
    rw [hcard_sum]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    by_cases hzi : z i = z i₀
    · have hite : (if z i = z i₀ then (1 : ℂ) else 0) = 1 := by simp [hzi]
      rw [hite]
      have hterm_ev : (fun r : ℝ => ((1 - r : ℝ) : ℂ) * ((z i * t r) * (1 - z i * t r)⁻¹)) =ᶠ[
          𝓝[<] (1 : ℝ)] (fun r : ℝ => (r : ℂ)) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hzt : z i * t r = (r : ℂ) := by
          simp only [t, hzi]
          rw [mul_comm (r : ℂ), ← mul_assoc, mul_inv_cancel₀ hzi₀_ne, one_mul]
        have h1mr : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; rfl
        have hne : ((1 - r : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hr.2.ne')
        rw [hzt, h1mr, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
      rw [Filter.tendsto_congr' hterm_ev]
      have hlim : Filter.Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using hlim
    · simp only [hzi, ↓reduceIte]
      have hratio_ne : 1 - z i * (z i₀)⁻¹ ≠ 0 := by
        intro h1
        have h2 : z i * (z i₀)⁻¹ = 1 := (sub_eq_zero.mp h1).symm
        apply hzi
        calc
          z i = (z i * (z i₀)⁻¹) * z i₀ := by rw [mul_assoc, inv_mul_cancel₀ hzi₀_ne, mul_one]
          _ = z i₀ := by rw [h2, one_mul]
      have hcoe : Filter.Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      have h1mr : Filter.Tendsto (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
        have h : Filter.Tendsto (fun r : ℝ => (1 : ℂ) - (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub hcoe
        simpa using h
      have hzt : Filter.Tendsto (fun r : ℝ => z i * t r)
          (𝓝[<] (1 : ℝ)) (𝓝 (z i * (z i₀)⁻¹)) := by
        have h : Filter.Tendsto (fun r : ℝ => (r : ℂ) * (z i * (z i₀)⁻¹))
            (𝓝[<] (1 : ℝ)) (𝓝 (1 * (z i * (z i₀)⁻¹))) :=
          hcoe.mul tendsto_const_nhds
        simpa [t, mul_left_comm, mul_comm] using h
      have hinv : Filter.Tendsto (fun r : ℝ => (1 - z i * t r)⁻¹)
          (𝓝[<] (1 : ℝ)) (𝓝 ((1 - z i * (z i₀)⁻¹)⁻¹)) :=
        (tendsto_const_nhds.sub hzt).inv₀ hratio_ne
      simpa using h1mr.mul (hzt.mul hinv)
  -- Uniform bound `‖S r‖ ≤ K` for `r ∈ (0, 1)` forces `‖((1 - r : ℝ) : ℂ) * S r‖ → 0`.
  let maj : ℕ → ℝ := fun m => C * ((m + 2 : ℝ) ^ e) * (B / M) ^ (m + 1)
  have hmaj_summable : Summable maj := by
    have hnorm_lt : ‖B / M‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hratio_pos]; exact hratio_lt
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ e * (B / M) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one e hnorm_lt
    have hshift : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ e * (B / M) ^ (m + 2)) :=
      (summable_nat_add_iff 2).mpr hbase
    have hscaled := hshift.mul_left (C * (B / M)⁻¹)
    refine hscaled.congr fun m => ?_
    simp only [maj, Nat.cast_add, Nat.cast_ofNat]
    rw [pow_succ]
    field_simp [hratio_pos.ne']
  let K : ℝ := ∑' m : ℕ, maj m
  have hS_norm_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖S r‖ ≤ K := by
    intro r hr
    have hterm_le : ∀ m : ℕ,
        ‖(∑ i : ι, z i ^ (m + 1)) * (t r) ^ (m + 1)‖ ≤ maj m := by
      intro m
      rw [norm_mul, norm_pow]
      have ht_norm : ‖t r‖ = r / M := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, norm_inv,
          div_eq_mul_inv]
      rw [ht_norm]
      have hbd := hbound (m + 1) (Nat.succ_pos m)
      have hcast : ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) := by push_cast; ring
      rw [hcast] at hbd
      calc
        ‖∑ i : ι, z i ^ (m + 1)‖ * (r / M) ^ (m + 1)
          ≤ (C * ((m + 2 : ℝ) ^ e) * B ^ (m + 1)) * (r / M) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hbd (pow_nonneg (div_nonneg hr.1.le hM_pos.le) _)
        _ = maj m * r ^ (m + 1) := by
            simp only [maj, div_pow]; ring
        _ ≤ maj m * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hr.1.le hr.2.le) (by positivity)
        _ = maj m := mul_one _
    have hnorm_summable : Summable (fun m : ℕ => ‖(∑ i : ι, z i ^ (m + 1)) * (t r) ^ (m + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_summable
    exact (norm_tsum_le_tsum_norm hnorm_summable).trans
      (hnorm_summable.tsum_le_tsum hterm_le hmaj_summable)
  have htendsto_zero : Filter.Tendsto (fun r : ℝ => ‖((1 - r : ℝ) : ℂ) * S r‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hupper : Filter.Tendsto (fun r : ℝ => (1 - r) * K) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h : Filter.Tendsto (fun r : ℝ => (1 - r) * K) (𝓝[<] (1 : ℝ)) (𝓝 ((1 - 1) * K)) :=
        ((tendsto_const_nhds.sub Filter.tendsto_id).mono_left nhdsWithin_le_nhds).mul
          tendsto_const_nhds
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr.2)]
    exact mul_le_mul_of_nonneg_left (hS_norm_le r hr) (sub_nonneg.mpr hr.2.le)
  have htendsto_norm : Filter.Tendsto (fun r : ℝ => ‖((1 - r : ℝ) : ℂ) * S r‖)
      (𝓝[<] (1 : ℝ)) (𝓝 (mult : ℝ)) := by
    simpa [Complex.norm_natCast] using htendsto_mult.norm
  have hzero_eq : (0 : ℝ) = (mult : ℝ) := tendsto_nhds_unique htendsto_zero htendsto_norm
  have hmult_pos_real : (1 : ℝ) ≤ (mult : ℝ) := by exact_mod_cast hmult_pos
  linarith

end RationalBoundsAndSpectralRadius

end Dwork

end
