module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Elementary Vinogradov Mean Value Theorem

Proves an elementary Linnik–Karatsuba–Vinogradov mean value theorem via discrete Fourier
orthogonality and `p`-adic Vandermonde lifting (`vinogradovCount`, `vinogradovCount_shift_le`,
`vinogradovCount_le`).
-/

@[expose] public section

open Complex Real Finset
open scoped ComplexConjugate

namespace RiemannZeta

private def powSum {s : ℕ} (k : ℕ) (x : Fin s → ℤ) : Fin k → ℤ :=
  fun j ↦ ∑ i : Fin s, (x i) ^ ((j : ℕ) + 1)

private def momentCount {s : ℕ} (k : ℕ) (T : Finset (Fin s → ℤ)) : ℕ :=
  ((T ×ˢ T).filter fun p ↦ powSum k p.1 = powSum k p.2).card

private def intRange (X : ℕ) : Finset ℤ := (Finset.range X).image (Nat.cast : ℕ → ℤ)

private def boxFinset (s X : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ : Fin s ↦ intRange X

/-- Vinogradov mean value `J_{s, k}(X)`: the number of solutions `x, y ∈ {0, ..., X - 1}^s`
to `∑ i, x_i^j = ∑ i, y_i^j` for all `1 ≤ j ≤ k`. -/
def vinogradovCount (s k X : ℕ) : ℕ :=
  let B := Fintype.piFinset fun _ : Fin s ↦ (Finset.range X).image (Nat.cast : ℕ → ℤ)
  ((B ×ˢ B).filter fun p ↦
    ∀ j : Fin k, ∑ i : Fin s, (p.1 i) ^ ((j : ℕ) + 1) =
      ∑ i : Fin s, (p.2 i) ^ ((j : ℕ) + 1)).card

private lemma vinogradovCount_eq (s k X : ℕ) :
    vinogradovCount s k X = momentCount k (boxFinset s X) := by
  simp only [vinogradovCount, momentCount, boxFinset, intRange, powSum, funext_iff]

private lemma card_boxFinset (s X : ℕ) : (boxFinset s X).card = X ^ s := by
  simp [boxFinset, intRange, Fintype.card_piFinset,
    Finset.card_image_of_injective _ Nat.cast_injective]

private lemma vinogradovCount_le_pow (s k X : ℕ) : vinogradovCount s k X ≤ X ^ (2 * s) := by
  rw [vinogradovCount_eq, momentCount]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq <| by
    rw [Finset.card_product, card_boxFinset, ← pow_add, two_mul]

private lemma nat_choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n r)

private lemma nat_descFactorial_le_left {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h k) ih

/-! ### Discrete Fourier Orthogonality and Hölder Bounds -/

private noncomputable def eM (M : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * π * I * (n : ℂ) / (M : ℂ))

private lemma eM_add (M : ℕ) (a b : ℤ) : eM M (a + b) = eM M a * eM M b := by
  simp only [eM, Int.cast_add, mul_add, add_div, Complex.exp_add]

private lemma eM_neg (M : ℕ) (a : ℤ) : eM M (-a) = conj (eM M a) := by
  simp only [eM, Int.cast_neg, mul_neg, neg_div, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    Complex.conj_natCast, map_intCast]; ring

private lemma eM_nat_mul (M a : ℕ) (m : ℤ) : eM M ((a : ℤ) * m) = (eM M m) ^ a := by
  simp only [eM, ← Complex.exp_natCast_mul, Int.cast_mul, Int.cast_natCast]; congr 1; ring

private lemma eM_sum {ι : Type*} (M : ℕ) (S : Finset ι) (f : ι → ℤ) :
    eM M (∑ i ∈ S, f i) = ∏ i ∈ S, eM M (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [eM]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eM_add, ih]

private lemma sum_eM_orthog {M : ℕ} (hM : 0 < M) {m : ℤ} (hm : m.natAbs < M) :
    ∑ a : Fin M, eM M ((a : ℤ) * m) = if m = 0 then (M : ℂ) else 0 := by
  split_ifs with h0
  · simp [h0, eM]
  · have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hz_ne : eM M m ≠ 1 := by
      intro h1; rw [eM, Complex.exp_eq_one_iff] at h1; obtain ⟨n, hn⟩ := h1
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (2 * π * I : ℂ) * (m : ℂ) = (2 * π * I : ℂ) * ((n * M : ℤ) : ℂ) := by
        have h1' := congrArg (· * (M : ℂ)) hn; rw [div_mul_cancel₀ _ hM0] at h1'
        push_cast; linear_combination h1'
      have hm_eq : m = n * (M : ℤ) := by exact_mod_cast mul_left_cancel₀ h2pi hmul
      have hdiv : M ∣ m.natAbs := by
        rw [hm_eq, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_left M n.natAbs
      exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) hdiv).not_gt hm
    have hzM : (eM M m) ^ M = 1 := by
      have hmul' : (2 : ℂ) * π * I * ((M : ℂ) * m) / M = (m : ℂ) * (2 * π * I) := by
        field_simp [hM0]
      rw [← eM_nat_mul, eM, Int.cast_mul, Int.cast_natCast, hmul']
      exact Complex.exp_int_mul_two_pi_mul_I m
    calc ∑ a : Fin M, eM M ((a : ℤ) * m) = ∑ a ∈ Finset.range M, (eM M m) ^ a := by
          rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ eM M ((a : ℤ) * m))]
          exact Finset.sum_congr rfl fun a _ ↦ eM_nat_mul M a m
      _ = ((eM M m) ^ M - 1) / (eM M m - 1) := geom_sum_eq hz_ne M
      _ = 0 := by rw [hzM, sub_self, zero_div]

private lemma sum_prod_eM_orthog {k M : ℕ} (hM : 0 < M) {v : Fin k → ℤ}
    (hv : ∀ j : Fin k, (v j).natAbs < M) :
    ∑ α : Fin k → Fin M, ∏ j : Fin k, eM M ((α j : ℤ) * v j) =
      if v = 0 then (M : ℂ) ^ k else 0 := by
  rw [(Fintype.prod_sum fun (j : Fin k) (a : Fin M) ↦ eM M ((a : ℤ) * v j)).symm]
  simp_rw [fun j ↦ sum_eM_orthog hM (hv j)]
  split_ifs with h0
  · simp [h0]
  · obtain ⟨j, hj⟩ : ∃ j : Fin k, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private noncomputable def expSum {s : ℕ} (k M : ℕ) (T : Finset (Fin s → ℤ))
    (α : Fin k → Fin M) : ℂ :=
  ∑ x ∈ T, ∏ j : Fin k, eM M ((α j : ℤ) * powSum k x j)

private lemma exists_fourier_modulus {s : ℕ} (k : ℕ) (T : Finset (Fin s → ℤ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ S ⊆ T, (M : ℝ) ^ k * (momentCount k S : ℝ) =
      ∑ α : Fin k → Fin M, ‖expSum k M S α‖ ^ 2 := by
  let f : (Fin s → ℤ) → ℕ := fun x ↦ Finset.univ.sup fun j : Fin k ↦
    (powSum k x j).natAbs
  let B : ℕ := T.sup f
  refine ⟨2 * B + 1, by omega, fun S hS ↦ ?_⟩
  have hbound : ∀ x ∈ S, ∀ y ∈ S, ∀ j : Fin k,
      (powSum k x j - powSum k y j).natAbs < 2 * B + 1 := by
    intro x hx y hy j
    have hxB : (powSum k x j).natAbs ≤ B :=
      (Finset.le_sup (f := fun j : Fin k ↦ (powSum k x j).natAbs) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := f) (hS hx))
    have hyB : (powSum k y j).natAbs ≤ B :=
      (Finset.le_sup (f := fun j : Fin k ↦ (powSum k y j).natAbs) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := f) (hS hy))
    have htri := Int.natAbs_add_le (powSum k x j) (-powSum k y j)
    rw [Int.natAbs_neg, ← sub_eq_add_neg] at htri; omega
  have hC : ((2 * B + 1 : ℕ) : ℂ) ^ k * (momentCount k S : ℂ) =
      ∑ α : Fin k → Fin (2 * B + 1), (‖expSum k (2 * B + 1) S α‖ ^ 2 : ℂ) := by
    have hnorm : ∀ α : Fin k → Fin (2 * B + 1),
        (‖expSum k (2 * B + 1) S α‖ ^ 2 : ℂ) =
          expSum k (2 * B + 1) S α * conj (expSum k (2 * B + 1) S α) := fun α ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnorm, expSum, map_sum, map_prod, ← eM_neg]
    calc ((2 * B + 1 : ℕ) : ℂ) ^ k * (momentCount k S : ℂ)
        = ∑ p ∈ S ×ˢ S, if powSum k p.1 - powSum k p.2 = 0 then
            ((2 * B + 1 : ℕ) : ℂ) ^ k else 0 := by
          simp only [momentCount, sub_eq_zero, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
            zero_mul, add_zero, mul_comm]
      _ = ∑ x ∈ S, ∑ y ∈ S, ∑ α : Fin k → Fin (2 * B + 1),
            ∏ j : Fin k, eM (2 * B + 1) ((α j : ℤ) * (powSum k x j - powSum k y j)) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
            (sum_prod_eM_orthog (by omega) (hbound x hx y hy)).symm
      _ = ∑ α : Fin k → Fin (2 * B + 1), ∑ x ∈ S, ∑ y ∈ S,
            ∏ j : Fin k, (eM (2 * B + 1) ((α j : ℤ) * powSum k x j) *
              eM (2 * B + 1) (-((α j : ℤ) * powSum k y j))) := by
          trans (∑ x ∈ S, ∑ α : Fin k → Fin (2 * B + 1), ∑ y ∈ S,
            ∏ j : Fin k, eM (2 * B + 1) ((α j : ℤ) * (powSum k x j - powSum k y j)))
          · exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun x _ ↦
              Finset.sum_congr rfl fun y _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← eM_add]; congr 1; ring
      _ = ∑ α : Fin k → Fin (2 * B + 1),
            (∑ x ∈ S, ∏ j : Fin k, eM (2 * B + 1) ((α j : ℤ) * powSum k x j)) *
            (∑ y ∈ S, ∏ j : Fin k, eM (2 * B + 1) (-((α j : ℤ) * powSum k y j))) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.prod_mul_distrib]
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re hC

private lemma momentCount_mono {s k : ℕ} {S T : Finset (Fin s → ℤ)} (h : S ⊆ T) :
    momentCount k S ≤ momentCount k T :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h h))

private lemma pow_norm_sum_le {ι : Type*} (U : Finset ι) (f : ι → ℂ) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖∑ u ∈ U, f u‖ ^ n ≤ (U.card : ℝ) ^ (n - 1) * ∑ u ∈ U, ‖f u‖ ^ n := by
  have h1 : ‖∑ u ∈ U, f u‖ ^ n ≤ (∑ u ∈ U, ‖f u‖) ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) n
  have h2 := pow_sum_le_card_mul_sum_pow (s := U) (f := fun u ↦ ‖f u‖)
    (fun _ _ ↦ norm_nonneg _) (n - 1)
  rw [Nat.sub_add_cancel hn] at h2; exact h1.trans h2

private lemma momentCount_union_le {s k : ℕ} {ι : Type*}
    (U : Finset ι) (F : ι → Finset (Fin s → ℤ)) (T : Finset (Fin s → ℤ))
    (hT : T ⊆ U.biUnion F) :
    momentCount k T ≤ U.card * ∑ u ∈ U, momentCount k (F u) := by
  classical
  have hex : ∀ x ∈ T, ∃ u ∈ U, x ∈ F u := fun x hx ↦ Finset.mem_biUnion.mp (hT hx)
  let pick : (Fin s → ℤ) → Option ι := fun x ↦
    if hx : x ∈ T then some (hex x hx).choose else none
  let P : ι → Finset (Fin s → ℤ) := fun u ↦ T.filter fun x ↦ pick x = some u
  have hPsub : ∀ u ∈ U, P u ⊆ F u := fun u _ x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxT, hpick⟩
    simp only [pick, dite_eq_left hxT, Option.some.injEq] at hpick
    exact hpick ▸ (hex x hxT).choose_spec.2
  have hPdisj : (U : Set ι).PairwiseDisjoint P := fun u _ v _ huv ↦
    Finset.disjoint_left.mpr fun x hxu hxv ↦ huv <|
      Option.some.inj (((Finset.mem_filter.mp hxu).2).symm.trans (Finset.mem_filter.mp hxv).2)
  have hPunion : U.biUnion P = T := by
    ext x; simp only [Finset.mem_biUnion, P, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hxT, _⟩ ↦ hxT, fun hxT ↦
      ⟨(hex x hxT).choose, (hex x hxT).choose_spec.1, hxT, by simp [pick, hxT]⟩⟩
  obtain ⟨M, hM, hF⟩ := exists_fourier_modulus k (T ∪ U.biUnion F)
  suffices (momentCount k T : ℝ) ≤ (U.card : ℝ) * ∑ u ∈ U, (momentCount k (F u) : ℝ) by
    exact_mod_cast this
  rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (M : ℝ) ^ k),
    hF T Finset.subset_union_left]
  calc ∑ α : Fin k → Fin M, ‖expSum k M T α‖ ^ 2
      ≤ ∑ α : Fin k → Fin M, (U.card : ℝ) *
          ∑ u ∈ U, ‖expSum k M (P u) α‖ ^ 2 := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [show expSum k M T α = ∑ u ∈ U, expSum k M (P u) α by
          simp only [expSum, ← hPunion, Finset.sum_biUnion hPdisj]]
        simpa using pow_norm_sum_le U (fun u ↦ expSum k M (P u) α) (by omega : 1 ≤ 2)
    _ = (U.card : ℝ) * ∑ u ∈ U, ∑ α : Fin k → Fin M, ‖expSum k M (P u) α‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (M : ℝ) ^ k * ((U.card : ℝ) * ∑ u ∈ U, (momentCount k (P u) : ℝ)) := by
        rw [Finset.sum_congr rfl fun u hu ↦ (hF (P u) ((hPsub u hu).trans
          ((Finset.subset_biUnion_of_mem F hu).trans Finset.subset_union_right))).symm,
          ← Finset.mul_sum]; ring
    _ ≤ (M : ℝ) ^ k * ((U.card : ℝ) * ∑ u ∈ U, (momentCount k (F u) : ℝ)) := by
        gcongr with u hu; exact Nat.cast_le.mpr (momentCount_mono (hPsub u hu))

private def appendFinset {m : ℕ} (t : ℕ) (D : Finset (Fin m → ℤ)) (B : Finset ℤ) :
    Finset (Fin (m + t) → ℤ) :=
  (D ×ˢ (Fintype.piFinset fun _ : Fin t ↦ B)).image fun p ↦ Fin.append p.1 p.2

private lemma append_injective {m t : ℕ} :
    Function.Injective (fun p : (Fin m → ℤ) × (Fin t → ℤ) ↦ Fin.append p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  ext i
  · simpa [Fin.append_left] using congrFun h (Fin.castAdd t i)
  · simpa [Fin.append_right] using congrFun h (Fin.natAdd m i)

private lemma powSum_append {m t k : ℕ} (x : Fin m → ℤ) (y : Fin t → ℤ) (j : Fin k) :
    powSum k (Fin.append x y) j = powSum k x j + powSum k y j := by
  simp only [powSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma expSum_piFinset {s k M : ℕ} (B : Finset ℤ) (α : Fin k → Fin M) :
    expSum k M (Fintype.piFinset fun _ : Fin s ↦ B) α =
      (∑ n ∈ B, ∏ j : Fin k, eM M ((α j : ℤ) * n ^ ((j : ℕ) + 1))) ^ s := by
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦ by simp only [powSum, Finset.mul_sum, eM_sum]

private lemma momentCount_append_biUnion_le {m k : ℕ} {t : ℕ} (ht : 1 ≤ t) {ι : Type*}
    (D : Finset (Fin m → ℤ)) (A : Finset ι) (F : ι → Finset ℤ)
    (hdisj : (A : Set ι).PairwiseDisjoint F) :
    momentCount k (appendFinset t D (A.biUnion F)) ≤
      A.card ^ (2 * t - 1) * ∑ a ∈ A, momentCount k (appendFinset t D (F a)) := by
  classical
  let S := appendFinset t D (A.biUnion F)
  obtain ⟨M, hM, hF⟩ := exists_fourier_modulus k S
  have hexp : ∀ (B : Finset ℤ) (α : Fin k → Fin M),
      expSum k M (appendFinset t D B) α = expSum k M D α *
        (∑ n ∈ B, ∏ j : Fin k, eM M ((α j : ℤ) * n ^ ((j : ℕ) + 1))) ^ t := by
    intro B α
    rw [← expSum_piFinset]
    simp only [expSum, appendFinset, Finset.sum_image (fun _ _ _ _ h ↦ append_injective h),
      Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← eM_add, powSum_append, mul_add]
  suffices (momentCount k S : ℝ) ≤
      (A.card : ℝ) ^ (2 * t - 1) * ∑ a ∈ A, (momentCount k (appendFinset t D (F a)) : ℝ) by
    exact_mod_cast this
  rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (M : ℝ) ^ k),
    hF S Finset.Subset.rfl]
  have hsub : ∀ a ∈ A, appendFinset t D (F a) ⊆ S := fun a ha ↦
    Finset.image_subset_image (Finset.product_subset_product Finset.Subset.rfl fun x hx ↦
      Fintype.mem_piFinset.mpr fun i ↦ Finset.subset_biUnion_of_mem F ha
        (Fintype.mem_piFinset.mp hx i))
  calc ∑ α : Fin k → Fin M, ‖expSum k M S α‖ ^ 2
      ≤ ∑ α : Fin k → Fin M, (A.card : ℝ) ^ (2 * t - 1) *
          ∑ a ∈ A, ‖expSum k M (appendFinset t D (F a)) α‖ ^ 2 := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        simp only [S, hexp, norm_mul, mul_pow, norm_pow, ← pow_mul, show t * 2 = 2 * t by ring]
        rw [Finset.sum_biUnion hdisj, ← Finset.mul_sum,
          mul_left_comm ((A.card : ℝ) ^ (2 * t - 1))]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact pow_norm_sum_le A (fun a ↦
          ∑ n ∈ F a, ∏ j : Fin k, eM M ((α j : ℤ) * n ^ ((j : ℕ) + 1))) (by omega)
    _ = (A.card : ℝ) ^ (2 * t - 1) * ∑ a ∈ A,
          ∑ α : Fin k → Fin M, ‖expSum k M (appendFinset t D (F a)) α‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (M : ℝ) ^ k * ((A.card : ℝ) ^ (2 * t - 1) *
          ∑ a ∈ A, (momentCount k (appendFinset t D (F a)) : ℝ)) := by
        rw [Finset.sum_congr rfl fun a ha ↦ (hF _ (hsub a ha)).symm, ← Finset.mul_sum]; ring

private lemma momentCount_comp_equiv {s t k : ℕ} (e : Fin t ≃ Fin s)
    (T : Finset (Fin s → ℤ)) :
    momentCount k (T.image fun x ↦ x ∘ e) = momentCount k T := by
  have hpow : ∀ x : Fin s → ℤ, powSum k (x ∘ e) = powSum k x := fun x ↦ by
    ext j; exact Equiv.sum_comp e (fun i ↦ (x i) ^ ((j : ℕ) + 1))
  rw [momentCount, momentCount]
  refine Finset.card_bij (fun p _ ↦ (p.1 ∘ e.symm, p.2 ∘ e.symm)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hxy, heq⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    have hx' : (x₀ ∘ e) ∘ e.symm = x₀ := by ext i; simp
    have hy' : (y₀ ∘ e) ∘ e.symm = y₀ := by ext i; simp
    rw [hx', hy']
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₀, hy₀⟩,
      by rw [← hpow x₀, ← hpow y₀]; exact heq⟩
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (funext fun i ↦ by simpa using congrFun h.1 (e i))
      (funext fun i ↦ by simpa using congrFun h.2 (e i))
  · rintro ⟨x₀, y₀⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hxy, heq⟩
    rcases Finset.mem_product.mp hxy with ⟨hx₀, hy₀⟩
    refine ⟨(x₀ ∘ e, y₀ ∘ e), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hx₀, Finset.mem_image_of_mem _ hy₀⟩,
      by rw [hpow x₀, hpow y₀]; exact heq⟩, Prod.ext (by ext i; simp) (by ext i; simp)⟩

private lemma momentCount_piFinset_biUnion_le {s k : ℕ} (hs : 1 ≤ s) {ι : Type*}
    (A : Finset ι) (F : ι → Finset ℤ)
    (hdisj : (A : Set ι).PairwiseDisjoint F) :
    momentCount k (Fintype.piFinset fun _ : Fin s ↦ A.biUnion F) ≤
      A.card ^ (2 * s - 1) *
        ∑ a ∈ A, momentCount k (Fintype.piFinset fun _ : Fin s ↦ F a) := by
  classical
  let e : Fin (0 + s) ≃ Fin s := finCongr (Nat.zero_add s)
  have hEq : ∀ B : Finset ℤ,
      momentCount k (appendFinset s ({Fin.elim0} : Finset (Fin 0 → ℤ)) B) =
        momentCount k (Fintype.piFinset fun _ : Fin s ↦ B) := by
    intro B; rw [← momentCount_comp_equiv e]; congr 1; ext z
    simp only [appendFinset, Finset.mem_image, Finset.mem_product, Finset.mem_singleton,
      Fintype.mem_piFinset]
    exact ⟨fun ⟨⟨_, y⟩, ⟨rfl, hy⟩, h⟩ ↦ ⟨y, hy, h ▸ funext fun i ↦ by
        simp [e, Fin.append, Fin.addCases]⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨(Fin.elim0, y), ⟨rfl, hy⟩, h ▸ funext fun i ↦ by
        simp [e, Fin.append, Fin.addCases]⟩⟩
  simpa only [hEq] using
    momentCount_append_biUnion_le (m := 0) (k := k) hs {Fin.elim0} A F hdisj

private lemma momentCount_shift_le {s k : ℕ} (T : Finset (Fin s → ℤ)) (d : Fin k → ℤ) :
    ((T ×ˢ T).filter fun p ↦ powSum k p.1 - powSum k p.2 = d).card ≤ momentCount k T := by
  let V : Finset (Fin k → ℤ) := T.image (powSum k)
  let c : (Fin k → ℤ) → ℕ := fun v ↦ (T.filter fun x ↦ powSum k x = v).card
  have hfiber : ∀ f : (Fin k → ℤ) → (Fin k → ℤ),
      ((T ×ˢ T).filter fun p ↦ powSum k p.1 = f (powSum k p.2)).card =
        ∑ v ∈ V, c (f v) * c v := by
    intro f
    have hmap : ∀ p ∈ (T ×ˢ T).filter (fun p ↦ powSum k p.1 = f (powSum k p.2)),
        powSum k p.2 ∈ V := fun p hp ↦
      Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.card_product]; congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.1.1, h1.2.trans (congrArg f h2)⟩, h1.1.2, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1.1, h2.1⟩, h1.2.trans (congrArg f h2.2).symm⟩, h2.2⟩⟩
  have hdiag : momentCount k T = ∑ v ∈ V, c v ^ 2 := by
    simpa only [momentCount, sq, id_eq] using hfiber id
  have hshift : ((T ×ˢ T).filter fun p ↦ powSum k p.1 - powSum k p.2 = d).card =
      ∑ v ∈ V, c (v + d) * c v := by
    have hsub : ((T ×ˢ T).filter fun p ↦ powSum k p.1 - powSum k p.2 = d) =
        ((T ×ˢ T).filter fun p ↦ powSum k p.1 = powSum k p.2 + d) := by
      ext p; simp only [Finset.mem_filter, sub_eq_iff_eq_add, add_comm]
    rw [hsub]; exact hfiber (fun v ↦ v + d)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq V (fun v ↦ c (v + d)) c
  have hsum_le : ∑ v ∈ V, c (v + d) ^ 2 ≤ ∑ v ∈ V, c v ^ 2 := by
    let W := V.image (fun v ↦ v + d)
    rw [(Finset.sum_image (f := fun w ↦ c w ^ 2) fun _ _ _ _ h ↦ add_right_cancel h).symm]
    have h2 : ∑ w ∈ W, c w ^ 2 = ∑ w ∈ W ∩ V, c w ^ 2 := by
      refine (Finset.sum_subset Finset.inter_subset_left fun w hwW hw ↦ ?_).symm
      have hwV : w ∉ V := fun h ↦ hw (Finset.mem_inter.mpr ⟨hwW, h⟩)
      have hc0 : c w = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun x hx h ↦ hwV (h ▸ Finset.mem_image_of_mem _ hx))
      simp [hc0]
    rw [h2]; exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hsq : ((T ×ˢ T).filter fun p ↦ powSum k p.1 - powSum k p.2 = d).card ^ 2 ≤
      momentCount k T ^ 2 := by
    rw [hshift, hdiag, sq (∑ v ∈ V, c v ^ 2)]
    exact hcs.trans (Nat.mul_le_mul_right _ hsum_le)
  nlinarith

/-- Shifted power-sum count for any target vector `d` is bounded by `vinogradovCount s k X`. -/
theorem vinogradovCount_shift_le (s k X : ℕ) (d : Fin k → ℤ) :
    let B := Fintype.piFinset fun _ : Fin s ↦ (Finset.range X).image (Nat.cast : ℕ → ℤ)
    ((B ×ˢ B).filter fun p ↦ ∀ j : Fin k,
      ∑ i : Fin s, (p.1 i) ^ ((j : ℕ) + 1) -
        ∑ i : Fin s, (p.2 i) ^ ((j : ℕ) + 1) = d j).card ≤
      vinogradovCount s k X := by
  rw [vinogradovCount_eq]
  simpa only [boxFinset, intRange, powSum, funext_iff, Pi.sub_apply] using
    momentCount_shift_le (boxFinset s X) d

/-! ### Shift/Scale Invariance and `p`-adic Vandermonde Lifting -/

private lemma powSum_shift_iff {s k : ℕ} (x y : Fin s → ℤ) (a : ℤ) :
    powSum k (fun i ↦ x i + a) = powSum k (fun i ↦ y i + a) ↔ powSum k x = powSum k y := by
  suffices h : ∀ (u v : Fin s → ℤ) (b : ℤ),
      powSum k u = powSum k v → powSum k (fun i ↦ u i + b) = powSum k (fun i ↦ v i + b) by
    exact ⟨fun hxy ↦ by simpa only [add_neg_cancel_right] using h _ _ (-a) hxy, h x y a⟩
  intro u v b huv
  ext j
  simp only [powSum, add_pow, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ (j : ℕ) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [← Finset.sum_mul]; congr 2
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · simpa only [powSum, show m - 1 + 1 = m by omega] using congrFun huv ⟨m - 1, by omega⟩

private lemma powSum_mul_iff {s k : ℕ} (x y : Fin s → ℤ) {p : ℤ} (hp : p ≠ 0) :
    powSum k (fun i ↦ p * x i) = powSum k (fun i ↦ p * y i) ↔ powSum k x = powSum k y := by
  constructor <;> intro h <;> ext j
  · have hj := congrFun h j
    simp only [powSum, mul_pow, ← Finset.mul_sum] at hj
    exact mul_left_cancel₀ (pow_ne_zero _ hp) hj
  · have hj : ∑ i : Fin s, (x i) ^ ((j : ℕ) + 1) = ∑ i : Fin s, (y i) ^ ((j : ℕ) + 1) :=
      congrFun h j
    simp only [powSum, mul_pow, ← Finset.mul_sum, hj]

private lemma momentCount_fiber_le {s k p X : ℕ} (hp : 0 < p) (a : ZMod p) :
    momentCount k (Fintype.piFinset fun _ : Fin s ↦
      (intRange X).filter fun n : ℤ ↦ (n : ZMod p) = a) ≤
      vinogradovCount s k (X / p + 1) := by
  let T : Finset (Fin s → ℤ) := Fintype.piFinset fun _ : Fin s ↦
    (intRange X).filter fun n : ℤ ↦ (n : ZMod p) = a
  let scale : (Fin s → ℤ) → (Fin s → ℤ) := fun x i ↦ (x i - (a.val : ℤ)) / (p : ℤ)
  have hsc : ∀ x ∈ T, ∀ i : Fin s,
      x i = (a.val : ℤ) + (p : ℤ) * scale x i ∧ scale x i ∈ intRange (X / p + 1) := by
    intro x hx i
    rcases Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i) with ⟨hmem, hmod⟩
    rcases Finset.mem_image.mp hmem with ⟨n, hn, hxn⟩
    have hna : n % p = a.val := by
      have : NeZero p := ⟨hp.ne'⟩; rw [← hxn, Int.cast_natCast] at hmod
      simpa [ZMod.val_natCast] using congrArg ZMod.val hmod
    have hdiv := Nat.mod_add_div n p; rw [hna] at hdiv
    have hsub : (n : ℤ) - (a.val : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ) := by
      have : (a.val : ℤ) + (p : ℤ) * ((n / p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
      linarith
    have hs : scale x i = (n / p : ℕ) := by
      simp only [scale, ← hxn, hsub, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne')]
    refine ⟨by rw [← hxn, hs]; exact_mod_cast hdiv.symm, hs ▸ Finset.mem_image_of_mem _
      (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hn).le)))⟩
  rw [vinogradovCount_eq, momentCount, momentCount]
  refine Finset.card_le_card_of_injOn (fun q ↦ (scale q.1, scale q.2)) ?_ ?_
  · rintro ⟨x, y⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hxy, hpow⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ (hsc x hx i).2,
       Fintype.mem_piFinset.mpr fun i ↦ (hsc y hy i).2⟩, ?_⟩
    have h1 : powSum k (fun i ↦ (p : ℤ) * scale x i + (a.val : ℤ)) =
        powSum k (fun i ↦ (p : ℤ) * scale y i + (a.val : ℤ)) := by
      convert hpow using 2 <;> (ext i; dsimp only)
      · rw [(hsc x hx i).1, add_comm]
      · rw [(hsc y hy i).1, add_comm]
    exact (powSum_mul_iff _ _ (Nat.cast_ne_zero.mpr hp.ne')).mp
      ((powSum_shift_iff _ _ (a.val : ℤ)).mp h1)
  · rintro ⟨x₁, y₁⟩ hq₁ ⟨x₂, y₂⟩ hq₂ h; simp only [Prod.mk.injEq] at h
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1 with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1 with ⟨hx₂, hy₂⟩
    exact Prod.ext
      (funext fun i ↦ by dsimp only; rw [(hsc x₁ hx₁ i).1, (hsc x₂ hx₂ i).1, h.1])
      (funext fun i ↦ by dsimp only; rw [(hsc y₁ hy₁ i).1, (hsc y₂ hy₂ i).1, h.2])

private lemma int_modEq_sum {ι : Type*} {m : ℤ} {S : Finset ι} {f g : ι → ℤ}
    (h : ∀ i ∈ S, f i ≡ g i [ZMOD m]) : ∑ i ∈ S, f i ≡ ∑ i ∈ S, g i [ZMOD m] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma prod_X_sub_C_eq_of_powSum_eq {k p : ℕ} [Fact p.Prime] (hkp : k < p)
    (x y : Fin k → ZMod p)
    (hpow : ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) =
      ∑ i : Fin k, (y i) ^ ((j : ℕ) + 1)) :
    ∏ i : Fin k, (Polynomial.X - Polynomial.C (x i)) =
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (y i)) := by
  have hesymm : ∀ m : ℕ, m ≤ k →
      MvPolynomial.aeval x (MvPolynomial.esymm (Fin k) (ZMod p) m) =
        MvPolynomial.aeval y (MvPolynomial.esymm (Fin k) (ZMod p) m) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmk; rcases eq_or_ne m 0 with rfl | hm0
      · simp [MvPolynomial.esymm_zero]
      · have hnewt := MvPolynomial.mul_esymm_eq_sum (Fin k) (ZMod p) m
        have hx := congrArg (MvPolynomial.aeval x) hnewt
        have hy := congrArg (MvPolynomial.aeval y) hnewt
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hx hy
        have hsum_eq :
            ∑ a ∈ (Finset.antidiagonal m).filter (fun a ↦ a.1 < m), (-1 : ZMod p) ^ a.1 *
                MvPolynomial.aeval x (MvPolynomial.esymm (Fin k) (ZMod p) a.1) *
                MvPolynomial.aeval x (MvPolynomial.psum (Fin k) (ZMod p) a.2) =
            ∑ a ∈ (Finset.antidiagonal m).filter (fun a ↦ a.1 < m), (-1 : ZMod p) ^ a.1 *
                MvPolynomial.aeval y (MvPolynomial.esymm (Fin k) (ZMod p) a.1) *
                MvPolynomial.aeval y (MvPolynomial.psum (Fin k) (ZMod p) a.2) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rcases Finset.mem_filter.mp ha with ⟨hanti, hlt⟩
          have hadd : a.1 + a.2 = m := Finset.mem_antidiagonal.mp hanti
          have hps : MvPolynomial.aeval x (MvPolynomial.psum (Fin k) (ZMod p) a.2) =
              MvPolynomial.aeval y (MvPolynomial.psum (Fin k) (ZMod p) a.2) := by
            simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
            simpa [show a.2 - 1 + 1 = a.2 by omega] using hpow ⟨a.2 - 1, by omega⟩
          rw [ih a.1 hlt (by omega), hps]
        have hm_ne : (m : ZMod p) ≠ 0 := fun h0 ↦ by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) ((ZMod.natCast_eq_zero_iff m p).mp h0)
          omega
        exact mul_left_cancel₀ hm_ne (by rw [hx, hy, hsum_eq])
  have hprod : ∀ z : Fin k → ZMod p,
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (z i)) = ∑ m ∈ Finset.range (k + 1),
        (-1 : Polynomial (ZMod p)) ^ m *
          (Polynomial.C (MvPolynomial.aeval z (MvPolynomial.esymm (Fin k) (ZMod p) m)) *
            Polynomial.X ^ (k - m)) := fun z ↦ by
    have h1 := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map z)
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Multiset.map_map, Function.comp_def] at h1
    rw [Finset.prod_eq_multiset_prod, h1]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  rw [hprod x, hprod y]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [hesymm m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

private lemma padic_lifting_base {k p : ℕ} [Fact p.Prime] (hkp : k < p) (c : Fin k → ZMod p) :
    ((Finset.univ : Finset (Fin k → ZMod p)).filter fun x ↦
      Function.Injective x ∧ ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) = c j).card ≤
      Nat.factorial k := by
  classical
  set S : Finset (Fin k → ZMod p) := (Finset.univ : Finset (Fin k → ZMod p)).filter fun x ↦
    Function.Injective x ∧ ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) = c j
  rcases S.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
  · simp [hE]
  · let P : Polynomial (ZMod p) := ∏ i : Fin k, (Polynomial.X - Polynomial.C (x₀ i))
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (x₀ i)
    let R : Finset (ZMod p) := P.roots.toFinset
    have hR_card : R.card ≤ k :=
      (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans (by simp [P]))
    have hx_mem : ∀ x ∈ S, ∀ i : Fin k, x i ∈ R := fun x hx i ↦ by
      have hPx := prod_X_sub_C_eq_of_powSum_eq hkp x x₀ fun j ↦
        ((Finset.mem_filter.mp hx).2.2 j).trans ((Finset.mem_filter.mp hx₀).2.2 j).symm
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_monic.ne_zero, Polynomial.IsRoot]
      dsimp only [P]; rw [← hPx, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    let toEmb : S → (Fin k ↪ R) := fun ⟨x, hx⟩ ↦
      ⟨fun i ↦ ⟨x i, hx_mem x hx i⟩,
        fun _ _ h ↦ (Finset.mem_filter.mp hx).2.1 (congrArg Subtype.val h)⟩
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (Fin k ↪ R) := Fintype.card_le_of_injective toEmb
          (fun ⟨_, _⟩ ⟨_, _⟩ h ↦
            Subtype.ext (funext fun i ↦ congrArg (fun e : Fin k ↪ R ↦ (e i).val) h))
      _ = R.card.descFactorial k := by simp [Fintype.card_embedding_eq]
      _ ≤ k.descFactorial k := nat_descFactorial_le_left hR_card k
      _ = Nat.factorial k := Nat.descFactorial_self k

private lemma add_mul_pow_modEq {p r : ℕ} (hr : 1 ≤ r) (a t : ℤ) (m : ℕ) :
    (a + (p : ℤ) ^ r * t) ^ m ≡ a ^ m + (m : ℤ) * a ^ (m - 1) * (p : ℤ) ^ r * t
      [ZMOD (p : ℤ) ^ (r + 1)] := by
  rw [add_comm a ((p : ℤ) ^ r * t), add_pow]; rcases m with _ | m
  · simp [Int.ModEq]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one,
      Nat.add_sub_cancel, Nat.sub_zero]
    have hrest : ∑ x ∈ Finset.range m, ((p : ℤ) ^ r * t) ^ (x + 1 + 1) *
        a ^ (m + 1 - (x + 1 + 1)) * ((m + 1).choose (x + 1 + 1) : ℤ) ≡
        0 [ZMOD (p : ℤ) ^ (r + 1)] := by
      rw [Int.modEq_zero_iff_dvd]; refine Finset.dvd_sum fun x _ ↦ ?_; rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow (p : ℤ) (by nlinarith)) _) _) _
    have hmod := (hrest.add_right
      (((p : ℤ) ^ r * t) ^ 1 * a ^ m * ((m + 1).choose 1 : ℤ))).add_right (a ^ (m + 1))
    rw [zero_add, pow_one, Nat.choose_one_right] at hmod
    have h1 : (p : ℤ) ^ r * t * a ^ m * ((m + 1 : ℕ) : ℤ) + a ^ (m + 1) =
        a ^ (m + 1) + ((m + 1 : ℕ) : ℤ) * a ^ m * (p : ℤ) ^ r * t := by ring
    simpa only [zero_add, pow_one, Nat.choose_one_right, h1] using hmod

private lemma padic_lifting_card_le {k p : ℕ} [Fact p.Prime] (hkp : k < p) (hk : 1 ≤ k)
    (c : Fin k → ℤ) :
    ((Finset.univ : Finset (Fin k → Fin (p ^ k))).filter fun x ↦
      Function.Injective (fun i : Fin k ↦ ((x i : ℕ) : ZMod p)) ∧
        ∀ j : Fin k, (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) ≡ c j
          [ZMOD (p : ℤ) ^ ((j : ℕ) + 1)]).card ≤
      Nat.factorial k * p ^ (k * (k - 1) / 2) := by
  classical
  have hp : Nat.Prime p := Fact.out
  let S : (r : ℕ) → Finset (Fin k → Fin (p ^ r)) := fun r ↦
    (Finset.univ : Finset (Fin k → Fin (p ^ r))).filter fun x ↦
      Function.Injective (fun i : Fin k ↦ ((x i : ℕ) : ZMod p)) ∧
        ∀ j : Fin k, (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) ≡ c j
          [ZMOD (p : ℤ) ^ min ((j : ℕ) + 1) r]
  have hS_step : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      (S r).card ≤ Nat.factorial k * p ^ (r * (r - 1) / 2) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      intro hrk
      rcases eq_or_ne r 0 with rfl | hr0
      · simp only [Nat.zero_add, Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, mul_one]
        let toZMod : (Fin k → Fin (p ^ 1)) → (Fin k → ZMod p) := fun x i ↦
          ((x i : ℕ) : ZMod p)
        have hinj : Function.Injective toZMod := fun x₁ x₂ h ↦ funext fun i ↦ Fin.ext <| by
          have h1 : (x₁ i : ℕ) < p := by simpa [pow_one] using (x₁ i).isLt
          have h2 : (x₂ i : ℕ) < p := by simpa [pow_one] using (x₂ i).isLt
          simpa [toZMod, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using
            congrArg ZMod.val (congrFun h i)
        have hmap : Finset.image toZMod (S 1) ⊆
            (Finset.univ : Finset (Fin k → ZMod p)).filter fun x ↦
              Function.Injective x ∧
                ∀ j : Fin k, ∑ i : Fin k, (x i) ^ ((j : ℕ) + 1) = (c j : ZMod p) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨hx_inj, hx_mod⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_inj, fun j ↦ ?_⟩
          have hj := hx_mod j; rw [show min ((j : ℕ) + 1) 1 = 1 by omega, pow_one] at hj
          simpa only [toZMod, Int.cast_sum, Int.cast_pow, Int.cast_natCast] using
            (ZMod.intCast_eq_intCast_iff _ _ p).mpr hj
        exact (Finset.card_image_of_injective _ hinj).symm.le.trans
          ((Finset.card_le_card hmap).trans (padic_lifting_base hkp fun j ↦ (c j : ZMod p)))
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        let proj : (Fin k → Fin (p ^ (r + 1))) → (Fin k → Fin (p ^ r)) :=
          fun x i ↦ ⟨(x i : ℕ) % p ^ r, Nat.mod_lt _ (pow_pos hp.pos r)⟩
        have hproj_mem : ∀ x ∈ S (r + 1), proj x ∈ S r := fun x hx ↦ by
          rcases (Finset.mem_filter.mp hx).2 with ⟨hx_inj, hx_mod⟩
          have hmod_p : ∀ i : Fin k,
              ((proj x i : ℕ) : ZMod p) = ((x i : ℕ) : ZMod p) := fun i ↦
            (ZMod.natCast_eq_natCast_iff _ _ p).mpr
              (Nat.ModEq.of_dvd (dvd_pow_self p hr0) (Nat.mod_modEq (x i : ℕ) (p ^ r)))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i₁ i₂ h ↦
            hx_inj (by dsimp only at h ⊢; rw [← hmod_p, ← hmod_p]; exact h),
            fun j ↦ (int_modEq_sum fun i _ ↦ Int.ModEq.pow _ <| Int.ModEq.of_dvd
              (pow_dvd_pow (p : ℤ) (min_le_right _ _))
              (by exact_mod_cast Nat.mod_modEq (x i : ℕ) (p ^ r))).trans
              (Int.ModEq.of_dvd (pow_dvd_pow (p : ℤ) (min_le_min_left _ (Nat.le_succ r)))
                (hx_mod j))⟩
        have hfiber_le : ∀ y ∈ S r,
            ((S (r + 1)).filter fun x ↦ proj x = y).card ≤ p ^ r := by
          intro y hy
          have hy_inj : Function.Injective (fun i : Fin k ↦ ((y i : ℕ) : ZMod p)) :=
            (Finset.mem_filter.mp hy).2.1
          let nz : Finset (Fin k) :=
            Finset.univ.filter fun i : Fin k ↦ ((y i : ℕ) : ZMod p) ≠ 0
          have hnz_card : k - r ≤ nz.card := by
            have hz1 : (Finset.univ.filter fun i : Fin k ↦
                ((y i : ℕ) : ZMod p) = 0).card ≤ 1 :=
              Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ hy_inj <| by
                dsimp only; rw [(Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2]
            have hpart := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin k))) (p := fun i ↦ ((y i : ℕ) : ZMod p) = 0)
            simp only [Finset.card_univ, Fintype.card_fin] at hpart
            have : nz.card =
                (Finset.univ.filter fun i : Fin k ↦ ¬((y i : ℕ) : ZMod p) = 0).card := rfl
            omega
          obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hnz_card
          let e : Fin (k - r) ≃ I := Fintype.equivOfCardEq (by simp [hI_card])
          let rest : Finset (Fin k) := Finset.univ \ I
          have hrest_card : rest.card = r := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
              Fintype.card_fin, hI_card]; omega
          let lift : (Fin k → Fin (p ^ (r + 1))) → (Fin k → Fin p) := fun x i ↦
            ⟨(x i : ℕ) / p ^ r, Nat.div_lt_of_lt_mul ((x i).isLt.trans_eq (pow_succ p r))⟩
          let restrictLift : (Fin k → Fin (p ^ (r + 1))) → (rest → Fin p) :=
            fun x i ↦ lift x i.val
          have hfiber_inj : Set.InjOn restrictLift
              (((S (r + 1)).filter fun x ↦ proj x = y) :
                Set (Fin k → Fin (p ^ (r + 1)))) := by
            intro x₁ hx₁ x₂ hx₂ heq
            rcases Finset.mem_filter.mp hx₁ with ⟨hx₁S, hpx₁⟩
            rcases Finset.mem_filter.mp hx₂ with ⟨hx₂S, hpx₂⟩
            have hdecomp : ∀ x : Fin k → Fin (p ^ (r + 1)), proj x = y → ∀ i : Fin k,
                ((x i : ℕ) : ℤ) =
                  ((y i : ℕ) : ℤ) + (p : ℤ) ^ r * ((lift x i : ℕ) : ℤ) := by
              intro x hpx i
              have hpy : (x i : ℕ) % p ^ r = (y i : ℕ) := congrArg Fin.val (congrFun hpx i)
              have hdiv := Nat.mod_add_div (x i : ℕ) (p ^ r)
              rw [hpy] at hdiv; exact_mod_cast hdiv.symm
            let u : Fin k → ZMod p := fun i ↦
              ((lift x₁ i : ℕ) : ZMod p) - ((lift x₂ i : ℕ) : ZMod p)
            have hu_rest : ∀ i ∈ rest, u i = 0 := fun i hi ↦ by
              simp [u, restrictLift, congrFun heq ⟨i, hi⟩]
            have hlin_x : ∀ (x : Fin k → Fin (p ^ (r + 1))), proj x = y → ∀ j : Fin k,
                (∑ i : Fin k, ((x i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) ≡
                (∑ i : Fin k, (((y i : ℕ) : ℤ) ^ ((j : ℕ) + 1) +
                  (((j : ℕ) + 1 : ℕ) : ℤ) * ((y i : ℕ) : ℤ) ^ (j : ℕ) *
                    (p : ℤ) ^ r * ((lift x i : ℕ) : ℤ))) [ZMOD (p : ℤ) ^ (r + 1)] :=
              fun x hpx j ↦ int_modEq_sum fun i _ ↦ by
                rw [hdecomp x hpx i]
                simpa only [Nat.add_sub_cancel] using
                  add_mul_pow_modEq hr1 ((y i : ℕ) : ℤ) ((lift x i : ℕ) : ℤ) ((j : ℕ) + 1)
            have hlin : ∀ j : Fin k, r ≤ (j : ℕ) →
                ∑ i : Fin k, ((y i : ℕ) : ZMod p) ^ (j : ℕ) * u i = 0 := by
              intro j hjr
              have h1 := (Finset.mem_filter.mp hx₁S).2.2 j
              have h2 := (Finset.mem_filter.mp hx₂S).2.2 j
              rw [show min ((j : ℕ) + 1) (r + 1) = r + 1 by omega] at h1 h2
              have hdvd1 : (p : ℤ) ^ (r + 1) ∣
                  (p : ℤ) ^ r * ((((j : ℕ) + 1 : ℕ) : ℤ) *
                    ∑ i : Fin k, ((y i : ℕ) : ℤ) ^ (j : ℕ) *
                      (((lift x₁ i : ℕ) : ℤ) - ((lift x₂ i : ℕ) : ℤ))) := by
                have hd := Int.modEq_iff_dvd.mp
                  (((hlin_x x₁ hpx₁ j).symm.trans (h1.trans h2.symm)).trans
                    (hlin_x x₂ hpx₂ j)).symm
                convert hd using 1
                rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
              have hdvd2 : (p : ℤ) ∣ (((j : ℕ) + 1 : ℕ) : ℤ) *
                  ∑ i : Fin k, ((y i : ℕ) : ℤ) ^ (j : ℕ) *
                    (((lift x₁ i : ℕ) : ℤ) - ((lift x₂ i : ℕ) : ℤ)) := by
                rw [pow_succ] at hdvd1
                exact (mul_dvd_mul_iff_left
                  (pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hdvd1
              have hZ0 : ((((j : ℕ) + 1 : ℕ) : ZMod p) *
                  ∑ i : Fin k, ((y i : ℕ) : ZMod p) ^ (j : ℕ) * u i) = 0 := by
                simpa only [u, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_sub,
                  Int.cast_natCast] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
              have hj_ne : (((j : ℕ) + 1 : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ by
                have := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
                omega
              exact (mul_eq_zero.mp hZ0).resolve_left hj_ne
            let v : Fin (k - r) → ZMod p := fun m ↦ ((y (e m).val : ℕ) : ZMod p)
            let w : Fin (k - r) → ZMod p := fun m ↦ (v m) ^ r * u (e m).val
            have hmulVec : (Matrix.vandermonde v).transpose.mulVec w = 0 := by
              ext l
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                Matrix.vandermonde_apply, Pi.zero_apply]
              have hlj := hlin ⟨r + (l : ℕ), by omega⟩ (show r ≤ r + (l : ℕ) by omega)
              rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi ↦ by
                simp [hu_rest i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)]),
                ← Finset.sum_coe_sort I, ← Equiv.sum_comp e] at hlj
              rw [← hlj]
              exact Finset.sum_congr rfl fun m _ ↦ by simp only [v, w, pow_add]; ring
            have hunit : IsUnit (Matrix.vandermonde v).transpose.det := by
              rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
              exact fun m₁ m₂ h ↦ e.injective (Subtype.ext (hy_inj h))
            have hw0 : w = 0 := by
              have h1 := congrArg ((Matrix.vandermonde v).transpose⁻¹.mulVec) hmulVec
              rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
                Matrix.mulVec_zero] at h1
            have hu_all : ∀ i : Fin k, u i = 0 := fun i ↦ by
              by_cases hi : i ∈ I
              · let m := e.symm ⟨i, hi⟩
                have hwm : (v m) ^ r * u i = 0 := by simpa [w, m] using congrFun hw0 m
                have hv_ne : v m ≠ 0 := (Finset.mem_filter.mp (hI_sub (e m).property)).2
                exact (mul_eq_zero.mp hwm).resolve_left (pow_ne_zero r hv_ne)
              · exact hu_rest i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
            ext i
            have hui : lift x₁ i = lift x₂ i := Fin.ext <| by
              simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (lift x₁ i).isLt,
                Nat.mod_eq_of_lt (lift x₂ i).isLt] using
                congrArg ZMod.val (sub_eq_zero.mp (hu_all i))
            have h1 := hdecomp x₁ hpx₁ i; rw [hui] at h1
            exact_mod_cast h1.trans (hdecomp x₂ hpx₂ i).symm
          calc ((S (r + 1)).filter fun x ↦ proj x = y).card
              = (((S (r + 1)).filter fun x ↦ proj x = y).image restrictLift).card :=
                (Finset.card_image_of_injOn hfiber_inj).symm
            _ ≤ (Finset.univ : Finset (rest → Fin p)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = p ^ r := by simp [hrest_card]
        have hexp : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
          have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self r))
          have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
          have h3 : r * (r - 1) + 2 * r = r * (r + 1) := by
            rcases r with _ | r <;> [omega; (simp only [Nat.add_sub_cancel]; ring)]
          rw [mul_comm (r + 1) r]; omega
        calc (S (r + 1)).card = ∑ y ∈ S r, ((S (r + 1)).filter fun x ↦ proj x = y).card :=
              Finset.card_eq_sum_card_fiberwise hproj_mem
          _ ≤ ∑ _y ∈ S r, p ^ r := Finset.sum_le_sum hfiber_le
          _ = (S r).card * p ^ r := by simp
          _ ≤ (Nat.factorial k * p ^ (r * (r - 1) / 2)) * p ^ r :=
              Nat.mul_le_mul_right _ (ih hr1 (by omega))
          _ = Nat.factorial k * p ^ ((r + 1) * r / 2) := by rw [mul_assoc, ← pow_add, hexp]
  refine (congrArg Finset.card ?_).le.trans (hS_step k hk le_rfl)
  ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by
    rw [show min ((j : ℕ) + 1) k = (j : ℕ) + 1 by omega]

/-! ### Karatsuba Recursion for Vinogradov's Mean Value Theorem -/

private noncomputable def vinogradovExp (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => vinogradovExp k r * (1 - 1 / (k : ℝ)) + ((k : ℝ) + 1) / 2

private lemma vinogradovExp_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    vinogradovExp k r = (k : ℝ) * ((k : ℝ) + 1) / 2 * (1 - (1 - 1 / (k : ℝ)) ^ r) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction r with
  | zero => simp [vinogradovExp]
  | succ r ih => simp only [vinogradovExp, ih, pow_succ]; field_simp [hk0]; ring

private lemma vinogradovExp_bounds {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    0 ≤ vinogradovExp k r ∧ vinogradovExp k r ≤ (k : ℝ) ^ 2 := by
  rw [vinogradovExp_eq (by omega)]
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have h1 : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have h2 : (1 - 1 / (k : ℝ)) ^ r ≤ 1 :=
    pow_le_one₀ h1 (by linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < k)])
  have h3 : 0 ≤ (1 - 1 / (k : ℝ)) ^ r := pow_nonneg h1 r
  have h4 : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by positivity
  exact ⟨mul_nonneg h4 (by linarith), by nlinarith⟩

private noncomputable def vinogradovConst (k : ℕ) : ℕ → ℝ
  | 0 => ((16 * (k : ℝ) ^ 2) ^ k) ^ (k ^ 2)
  | r + 1 =>
    (4 * ((2 * k ^ 2 + (r + 1) * k : ℝ) ^ (2 * k)) * (k : ℝ) ^ k *
      (2 : ℝ) ^ (2 * (2 * k ^ 2 + r * k) + k ^ 2)) * vinogradovConst k r

private lemma vinogradovConst_ge_base {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ((16 * (k : ℝ) ^ 2) ^ k) ^ (k ^ 2) ≤ vinogradovConst k r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    simp only [vinogradovConst]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have h1 : (1 : ℝ) ≤ (2 * k ^ 2 + (r + 1) * k : ℝ) ^ (2 * k) :=
      one_le_pow₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hk1
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (2 * k ^ 2 + r * k) + k ^ 2) :=
      one_le_pow₀ one_le_two
    have hfac : (1 : ℝ) ≤ 4 * ((2 * k ^ 2 + (r + 1) * k : ℝ) ^ (2 * k)) * (k : ℝ) ^ k *
        (2 : ℝ) ^ (2 * (2 * k ^ 2 + r * k) + k ^ 2) := by
      nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
    exact (one_mul _).symm.trans_le (mul_le_mul hfac ih (by positivity) (by positivity))

private lemma vinogradovConst_le {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    vinogradovConst k r ≤
      (4 * (2 * k ^ 2 + r * k : ℝ)) ^ (2 * k ^ 3 + 4 * r * (2 * k ^ 2 + r * k)) := by
  set s := 2 * k ^ 2 + r * k; have hk_r : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hs_ge : 2 * (k : ℝ) ^ 2 ≤ s := by
    simp only [s, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have h4s_ge1 : (1 : ℝ) ≤ 4 * (s : ℝ) := by nlinarith
  have hrec : ∀ m ≤ r, vinogradovConst k m ≤ (4 * (s : ℝ)) ^ (2 * k ^ 3 + 4 * m * s) := by
    intro m; induction m with
    | zero =>
      intro _; simp only [vinogradovConst, mul_zero, zero_mul, add_zero]
      have h16 : 16 * (k : ℝ) ^ 2 ≤ (4 * (s : ℝ)) ^ 2 := by
        have : (k : ℝ) ≤ s := by nlinarith
        nlinarith
      calc _ ≤ (((4 * (s : ℝ)) ^ 2) ^ k) ^ (k ^ 2) := by gcongr
        _ = (4 * (s : ℝ)) ^ (2 * k ^ 3) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    | succ m ih =>
      intro hm; simp only [vinogradovConst]
      have hsm1 : (2 * k ^ 2 + (m + 1) * k : ℝ) ≤ 4 * (s : ℝ) := by
        have : (2 * k ^ 2 + (m + 1) * k : ℝ) ≤ s := by
          exact_mod_cast (by dsimp only [s]; nlinarith : 2 * k ^ 2 + (m + 1) * k ≤ s)
        linarith
      have hstep : 4 * ((2 * k ^ 2 + (m + 1) * k : ℝ) ^ (2 * k)) * (k : ℝ) ^ k *
          (2 : ℝ) ^ (2 * (2 * k ^ 2 + m * k) + k ^ 2) ≤ (4 * (s : ℝ)) ^ (4 * s) := by
        have h4 : (4 : ℝ) ≤ 4 * (s : ℝ) := by nlinarith
        have hkl : (k : ℝ) ≤ 4 * (s : ℝ) := by nlinarith
        have h2l : (2 : ℝ) ≤ 4 * (s : ℝ) := by nlinarith
        calc _ ≤ (4 * (s : ℝ)) ^ 1 * (4 * (s : ℝ)) ^ (2 * k) * (4 * (s : ℝ)) ^ k *
              (4 * (s : ℝ)) ^ (2 * (2 * k ^ 2 + m * k) + k ^ 2) := by rw [pow_one]; gcongr
          _ = (4 * (s : ℝ)) ^ (1 + 2 * k + k + (2 * (2 * k ^ 2 + m * k) + k ^ 2)) := by
              simp only [pow_add]
          _ ≤ (4 * (s : ℝ)) ^ (4 * s) :=
              pow_le_pow_right₀ h4s_ge1 (by dsimp only [s]; nlinarith)
      calc _ ≤ (4 * (s : ℝ)) ^ (4 * s) * (4 * (s : ℝ)) ^ (2 * k ^ 3 + 4 * m * s) :=
            mul_le_mul hstep (ih (Nat.le_of_succ_le hm))
              ((vinogradovConst_ge_base hk m).trans' (by positivity)) (by positivity)
        _ = (4 * (s : ℝ)) ^ (2 * k ^ 3 + 4 * (m + 1) * s) := by rw [← pow_add]; congr 1; ring
  simpa only [s, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hrec r le_rfl

private lemma momentCount_good_fiber_le {k s_r p X : ℕ} [Fact p.Prime]
    (hkp : k < p) (hk : 1 ≤ k) (hX_le_pk : X ≤ p ^ k) (a : ZMod p) :
    momentCount k (appendFinset s_r
      ((boxFinset k X).filter fun x ↦ Function.Injective fun i : Fin k ↦ (x i : ZMod p))
      ((intRange X).filter fun n : ℤ ↦ (n : ZMod p) = a)) ≤
      X ^ k * (Nat.factorial k * p ^ (k * (k - 1) / 2)) * vinogradovCount s_r k (X / p + 1) := by
  have hp : Nat.Prime p := Fact.out
  let D := (boxFinset k X).filter fun x ↦ Function.Injective fun i : Fin k ↦ (x i : ZMod p)
  let T_a : Finset (Fin s_r → ℤ) := Fintype.piFinset fun _ : Fin s_r ↦
    (intRange X).filter fun n : ℤ ↦ (n : ZMod p) = a
  let pairs := ((D ×ˢ T_a) ×ˢ (D ×ˢ T_a)).filter fun q ↦
    powSum k (Fin.append q.1.1 q.1.2) = powSum k (Fin.append q.2.1 q.2.2)
  have hcard_eq : momentCount k (appendFinset s_r D
      ((intRange X).filter fun n : ℤ ↦ (n : ZMod p) = a)) = pairs.card := by
    rw [momentCount]
    refine (Finset.card_bij (fun q _ ↦ (Fin.append q.1.1 q.1.2, Fin.append q.2.1 q.2.2))
      ?_ ?_ ?_).symm
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq
      rcases Finset.mem_filter.mp hq with ⟨hmem, hpow⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩, hpow⟩
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (append_injective h.1) (append_injective h.2)
    · rintro ⟨z₁, z₂⟩ hz
      rcases Finset.mem_filter.mp hz with ⟨hmem, hpow⟩
      rcases Finset.mem_product.mp hmem with ⟨hz₁, hz₂⟩
      rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, rfl⟩
      exact ⟨(p₁, p₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hpow⟩, rfl⟩
  rw [hcard_eq]
  let goodD : Finset ((Fin k → ℤ) × (Fin k → ℤ)) :=
    (D ×ˢ D).filter fun q ↦ ∀ j : Fin k,
      (∑ i : Fin k, (q.2 i - (a.val : ℤ)) ^ ((j : ℕ) + 1)) ≡
        (∑ i : Fin k, (q.1 i - (a.val : ℤ)) ^ ((j : ℕ) + 1))
          [ZMOD (p : ℤ) ^ ((j : ℕ) + 1)]
  have hmap_goodD : ∀ q ∈ pairs, (q.1.1, q.2.1) ∈ goodD := by
    rintro ⟨⟨x₁, u₁⟩, ⟨x₂, u₂⟩⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, hpow⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    rcases Finset.mem_product.mp h1 with ⟨hx₁, hu₁⟩
    rcases Finset.mem_product.mp h2 with ⟨hx₂, hu₂⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hx₂⟩, fun j ↦ ?_⟩
    have hj := congrFun ((powSum_shift_iff _ _ (-(a.val : ℤ))).mpr hpow) j
    simp only [powSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      ← sub_eq_add_neg] at hj
    have hdvd_u : ∀ u ∈ T_a,
        (p : ℤ) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin s_r, (u i - (a.val : ℤ)) ^ ((j : ℕ) + 1) :=
      fun u hu ↦ Finset.dvd_sum fun i _ ↦ pow_dvd_pow_of_dvd
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (u i - (a.val : ℤ)) p).mp <| by
          have hi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2
          rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hi, sub_self])
        ((j : ℕ) + 1)
    rw [Int.modEq_iff_dvd, show ∑ i : Fin k, (x₁ i - (a.val : ℤ)) ^ ((j : ℕ) + 1) -
        ∑ i : Fin k, (x₂ i - (a.val : ℤ)) ^ ((j : ℕ) + 1) =
        ∑ i : Fin s_r, (u₂ i - (a.val : ℤ)) ^ ((j : ℕ) + 1) -
        ∑ i : Fin s_r, (u₁ i - (a.val : ℤ)) ^ ((j : ℕ) + 1) by linarith]
    exact dvd_sub (hdvd_u u₂ hu₂) (hdvd_u u₁ hu₁)
  have hu_le : ∀ q ∈ goodD,
      (pairs.filter fun r ↦ (r.1.1, r.2.1) = q).card ≤ vinogradovCount s_r k (X / p + 1) := by
    rintro ⟨x₁, x₂⟩ _
    let d : Fin k → ℤ := fun j ↦ powSum k x₂ j - powSum k x₁ j
    have hle1 : (pairs.filter fun r ↦ (r.1.1, r.2.1) = (x₁, x₂)).card ≤
        ((T_a ×ˢ T_a).filter fun u ↦ powSum k u.1 - powSum k u.2 = d).card := by
      refine Finset.card_le_card_of_injOn (fun r ↦ (r.1.2, r.2.2)) ?_ ?_
      · rintro ⟨⟨_, u₁⟩, ⟨_, u₂⟩⟩ hr
        rcases Finset.mem_filter.mp hr with ⟨hrp, hxy⟩
        simp only [Prod.mk.injEq] at hxy; rcases hxy with ⟨rfl, rfl⟩
        rcases Finset.mem_filter.mp hrp with ⟨hmem, hpow⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp h1).2, (Finset.mem_product.mp h2).2⟩, funext fun j ↦ ?_⟩
        have hj := congrFun hpow j; simp only [powSum_append] at hj
        simp only [Pi.sub_apply, d]; linarith
      · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hr₁ ⟨⟨_, _⟩, ⟨_, _⟩⟩ hr₂ h
        have h1 := (Finset.mem_filter.mp hr₁).2; have h2 := (Finset.mem_filter.mp hr₂).2
        simp only [Prod.mk.injEq] at h h1 h2
        ext <;> simp [h1.1, h1.2, h2.1, h2.2, h.1, h.2]
    exact hle1.trans ((momentCount_shift_le T_a d).trans (momentCount_fiber_le hp.pos a))
  have hgoodD_card : goodD.card ≤ X ^ k * (Nat.factorial k * p ^ (k * (k - 1) / 2)) := by
    have hmap1 : ∀ q ∈ goodD, q.1 ∈ D := fun q hq ↦
      (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmap1]
    have hD_card : D.card ≤ X ^ k :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_boxFinset k X)
    have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (Nat.cast_pos.mpr hp.pos) k
    have hlift : ∀ x₁ ∈ D,
        (goodD.filter fun q ↦ q.1 = x₁).card ≤ Nat.factorial k * p ^ (k * (k - 1) / 2) := by
      intro x₁ _
      let c : Fin k → ℤ := fun j ↦ ∑ i : Fin k, (x₁ i - (a.val : ℤ)) ^ ((j : ℕ) + 1)
      let toFin : ((Fin k → ℤ) × (Fin k → ℤ)) → (Fin k → Fin (p ^ k)) := fun q i ↦
        ⟨((q.2 i - (a.val : ℤ)) % ((p : ℤ) ^ k)).toNat, by
          have := Int.emod_lt_of_pos (q.2 i - (a.val : ℤ)) hpk_pos
          have := Int.emod_nonneg (q.2 i - (a.val : ℤ)) hpk_pos.ne'
          have : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := Nat.cast_pow p k
          omega⟩
      have hmem : ∀ q ∈ goodD.filter (fun q ↦ q.1 = x₁),
          toFin q ∈ (Finset.univ : Finset (Fin k → Fin (p ^ k))).filter fun z ↦
            Function.Injective (fun i : Fin k ↦ ((z i : ℕ) : ZMod p)) ∧
              ∀ j : Fin k, (∑ i : Fin k, ((z i : ℕ) : ℤ) ^ ((j : ℕ) + 1)) ≡ c j
                [ZMOD (p : ℤ) ^ ((j : ℕ) + 1)] := by
        rintro ⟨y₁, x₂⟩ hq
        rcases Finset.mem_filter.mp hq with ⟨hqG, rfl⟩
        rcases Finset.mem_filter.mp hqG with ⟨hmem, hcong⟩
        have hx₂_inj := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
        have hmod_eq : ∀ i : Fin k,
            ((toFin (y₁, x₂) i : ℕ) : ℤ) ≡
              x₂ i - (a.val : ℤ) [ZMOD (p : ℤ) ^ k] := fun i ↦ by
          have hval : ((toFin (y₁, x₂) i : ℕ) : ℤ) =
              (x₂ i - (a.val : ℤ)) % ((p : ℤ) ^ k) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')
          rw [hval]; exact Int.mod_modEq _ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i₁ i₂ h ↦ ?_, fun j ↦
          (int_modEq_sum fun i _ ↦ Int.ModEq.pow _ <|
            Int.ModEq.of_dvd (pow_dvd_pow (p : ℤ) (by omega)) (hmod_eq i)).trans (hcong j)⟩
        have hZ : ∀ i : Fin k, ((toFin (y₁, x₂) i : ℕ) : ZMod p) =
            ((x₂ i - (a.val : ℤ) : ℤ) : ZMod p) := fun i ↦ by
          simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr
            (Int.ModEq.of_dvd (dvd_pow_self _ (by omega)) (hmod_eq i))
        dsimp only at h; rw [hZ i₁, hZ i₂, Int.cast_sub, Int.cast_sub] at h
        exact hx₂_inj (sub_left_inj.mp h)
      have hinj : Set.InjOn toFin
          ((goodD.filter fun q ↦ q.1 = x₁) : Set ((Fin k → ℤ) × (Fin k → ℤ))) := by
        rintro ⟨y₁, x₂⟩ hq₁ ⟨y₁', x₂'⟩ hq₂ heq
        have hy1 := (Finset.mem_filter.mp hq₁).2; have hy1' := (Finset.mem_filter.mp hq₂).2
        subst hy1; subst hy1'
        have hx₂_box := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1).2).1
        have hx₂'_box := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1).2).1
        refine Prod.ext rfl (funext fun i ↦ ?_)
        rcases Finset.mem_image.mp (Fintype.mem_piFinset.mp hx₂_box i) with
          ⟨n₁, hn₁, hxn₁⟩
        rcases Finset.mem_image.mp (Fintype.mem_piFinset.mp hx₂'_box i) with
          ⟨n₂, hn₂, hxn₂⟩
        rw [← hxn₁, ← hxn₂]
        have hmod_eq :
            (x₂ i - (a.val : ℤ)) ≡ (x₂' i - (a.val : ℤ)) [ZMOD (p : ℤ) ^ k] := by
          have hi := congrArg (fun z : Fin (p ^ k) ↦ (z.val : ℤ)) (congrFun heq i)
          dsimp only [toFin] at hi
          rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne'),
            Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')] at hi
        have hnat : n₁ ≡ n₂ [MOD p ^ k] := by
          exact_mod_cast (by simpa only [sub_add_cancel, hxn₁, hxn₂] using
            hmod_eq.add_right (a.val : ℤ) : (n₁ : ℤ) ≡ (n₂ : ℤ) [ZMOD (p : ℤ) ^ k])
        rw [Nat.ModEq, Nat.mod_eq_of_lt ((Finset.mem_range.mp hn₁).trans_le hX_le_pk),
          Nat.mod_eq_of_lt ((Finset.mem_range.mp hn₂).trans_le hX_le_pk)] at hnat
        rw [hnat]
      exact (Finset.card_image_of_injOn hinj).symm.le.trans
        ((Finset.card_le_card (Finset.image_subset_iff.mpr hmem)).trans
          (padic_lifting_card_le hkp hk c))
    exact (Finset.sum_le_sum hlift).trans <| by simpa using Nat.mul_le_mul_right _ hD_card
  rw [Finset.card_eq_sum_card_fiberwise hmap_goodD]
  exact (Finset.sum_le_sum hu_le).trans <| by simpa using Nat.mul_le_mul_right _ hgoodD_card

private lemma momentCount_bad_nat_le {k s p X : ℕ} [Fact p.Prime] (hkp : k < p) (hs : 1 ≤ s) :
    momentCount k ((boxFinset s X).filter fun x ↦
        (Finset.univ.image fun i : Fin s ↦ (x i : ZMod p)).card < k) ≤
      p ^ (2 * (k - 1)) * (k - 1) ^ (2 * s) * vinogradovCount s k (X / p + 1) := by
  have hp : Nat.Prime p := Fact.out
  let fiber : ZMod p → Finset ℤ := fun a ↦
    (intRange X).filter fun n : ℤ ↦ (n : ZMod p) = a
  have hdisj : ∀ U : Finset (ZMod p), (U : Set (ZMod p)).PairwiseDisjoint fiber :=
    fun _ _ _ _ _ hab ↦ Finset.disjoint_left.mpr fun _ ha hb ↦
      hab (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
  let U : Finset (Finset (ZMod p)) := Finset.univ.powersetCard (k - 1)
  have hsub : ((boxFinset s X).filter fun x ↦
      (Finset.univ.image fun i : Fin s ↦ (x i : ZMod p)).card < k) ⊆
      U.biUnion (fun A ↦ Fintype.piFinset fun _ : Fin s ↦ A.biUnion fiber) := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxbox, hlt⟩
    let im : Finset (ZMod p) := Finset.univ.image fun i : Fin s ↦ (x i : ZMod p)
    have him : im.card < k := hlt
    have hrem : k - 1 - im.card ≤ (Finset.univ \ im).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ im), Finset.card_univ, ZMod.card]; omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj_im : Disjoint im T :=
      Finset.disjoint_left.mpr fun a ha hT ↦ (Finset.mem_sdiff.mp (hT_sub hT)).2 ha
    refine Finset.mem_biUnion.mpr ⟨im ∪ T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_union_of_disjoint hdisj_im, hT_card]; omega⟩,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_biUnion.mpr ⟨(x i : ZMod p),
        Finset.mem_union_left T (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hxbox i, rfl⟩⟩⟩
  have hU_card : U.card ≤ p ^ (k - 1) := by
    simp only [U, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
    exact nat_choose_le_pow p (k - 1)
  have hA_bd : ∀ A ∈ U,
      momentCount k (Fintype.piFinset fun _ : Fin s ↦ A.biUnion fiber) ≤
        (k - 1) ^ (2 * s) * vinogradovCount s k (X / p + 1) := fun A hA ↦ by
    have hAc : A.card = k - 1 := (Finset.mem_powersetCard.mp hA).2
    calc _ ≤ A.card ^ (2 * s - 1) * ∑ a ∈ A,
          momentCount k (Fintype.piFinset fun _ : Fin s ↦ fiber a) :=
        momentCount_piFinset_biUnion_le hs A fiber (hdisj A)
      _ ≤ A.card ^ (2 * s - 1) * ∑ _a ∈ A, vinogradovCount s k (X / p + 1) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun a _ ↦ momentCount_fiber_le hp.pos a)
      _ = (k - 1) ^ (2 * s) * vinogradovCount s k (X / p + 1) := by
          simp only [Finset.sum_const, smul_eq_mul, ← mul_assoc, ← pow_succ,
            show 2 * s - 1 + 1 = 2 * s by omega, hAc]
  calc _ ≤ U.card * (U.card * ((k - 1) ^ (2 * s) * vinogradovCount s k (X / p + 1))) :=
        (momentCount_union_le U _ _ hsub).trans
          (Nat.mul_le_mul_left _ <| (Finset.sum_le_sum hA_bd).trans_eq (by simp))
    _ ≤ p ^ (k - 1) * (p ^ (k - 1) * ((k - 1) ^ (2 * s) * vinogradovCount s k (X / p + 1))) :=
        Nat.mul_le_mul hU_card (Nat.mul_le_mul_right _ hU_card)
    _ = p ^ (2 * (k - 1)) * (k - 1) ^ (2 * s) * vinogradovCount s k (X / p + 1) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, mul_assoc]

private lemma momentCount_good_nat_le {k s_r s p X : ℕ} [Fact p.Prime] (hs : s = k + s_r)
    (hkp : k < p) (hk : 1 ≤ k) (hs_r : 1 ≤ s_r) (hX_le_pk : X ≤ p ^ k) :
    momentCount k ((boxFinset s X).filter fun x ↦
        k ≤ (Finset.univ.image fun i : Fin s ↦ (x i : ZMod p)).card) ≤
      (s ^ k) ^ 2 * p ^ (2 * s_r) *
        (X ^ k * (Nat.factorial k * p ^ (k * (k - 1) / 2))) *
        vinogradovCount s_r k (X / p + 1) := by
  subst hs; let s := k + s_r; let box := boxFinset s X
  let D := (boxFinset k X).filter fun x ↦ Function.Injective fun i : Fin k ↦ (x i : ZMod p)
  let W : Finset (Finset (Fin s)) := Finset.univ.powersetCard k
  let GI : Finset (Fin s) → Finset (Fin s → ℤ) := fun I ↦
    box.filter fun x ↦ Set.InjOn (fun i : Fin s ↦ (x i : ZMod p)) (I : Set (Fin s))
  let fiber : ZMod p → Finset ℤ := fun a ↦
    (intRange X).filter fun n : ℤ ↦ (n : ZMod p) = a
  have hGood_sub : (box.filter fun x ↦
      k ≤ (Finset.univ.image fun i : Fin s ↦ (x i : ZMod p)).card) ⊆
      W.biUnion GI := fun x hx ↦ by
    rcases Finset.mem_filter.mp hx with ⟨hxbox, hge⟩
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hge
    have hex : ∀ a ∈ B, ∃ i : Fin s, (x i : ZMod p) = a := fun a ha ↦ by
      rcases Finset.mem_image.mp (hB_sub ha) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    let pick : B → Fin s := fun a ↦ (hex a.val a.property).choose
    have hpv : ∀ a : B, (x (pick a) : ZMod p) = a.val := fun a ↦ (hex a.val a.property).choose_spec
    have hpinj : Function.Injective pick := fun a₁ a₂ h ↦
      Subtype.ext (by rw [← hpv a₁, ← hpv a₂, h])
    refine Finset.mem_biUnion.mpr ⟨Finset.univ.image pick, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hpinj, Finset.card_univ,
        Fintype.card_coe, hB_card]⟩,
      Finset.mem_filter.mpr ⟨hxbox, fun i₁ hi₁ i₂ hi₂ heq ↦ ?_⟩⟩
    rcases Finset.mem_image.mp hi₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨a₂, _, rfl⟩
    dsimp only at heq
    exact congrArg pick (Subtype.ext (by rw [← hpv a₁, ← hpv a₂, heq]))
  have hGI_eq : ∀ I ∈ W,
      momentCount k (GI I) = momentCount k (appendFinset s_r D (intRange X)) := by
    intro I hI
    have hIc : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hIcc : (Finset.univ \ I).card = s_r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
        Fintype.card_fin, hIc]; omega
    let e₁ : Fin k ≃ I :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hIc])
    let e₂ : Fin s_r ≃ (Finset.univ \ I : Finset (Fin s)) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hIcc])
    let eSum : I ⊕ (Finset.univ \ I : Finset (Fin s)) ≃ Fin s :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦ if hi : i ∈ I then Sum.inl ⟨i, hi⟩ else
          Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
        left_inv := fun z ↦ by
          rcases z with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · simp [(Finset.mem_sdiff.mp hi).2]
        right_inv := fun i ↦ by by_cases hi : i ∈ I <;> simp [hi] }
    let e : Fin (k + s_r) ≃ Fin s :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans eSum)
    have hleft : ∀ i : Fin k, e (Fin.castAdd s_r i) = (e₁ i).val := fun i ↦ by simp [e, eSum]
    rw [← momentCount_comp_equiv e (GI I)]; congr 1; ext z
    simp only [Finset.mem_image, appendFinset, Finset.mem_product, GI, D, Finset.mem_filter,
      box, boxFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨x, ⟨hxbox, hxinj⟩, rfl⟩
      refine ⟨(fun i ↦ x (e (Fin.castAdd s_r i)), fun i ↦ x (e (Fin.natAdd k i))),
        ⟨⟨fun _ ↦ hxbox _, fun i₁ i₂ h ↦ ?_⟩, fun _ ↦ hxbox _⟩,
        funext fun i ↦ Fin.addCases (by simp) (by simp) i⟩
      have h1 : e (Fin.castAdd s_r i₁) ∈ I := by rw [hleft]; exact (e₁ i₁).property
      have h2 : e (Fin.castAdd s_r i₂) ∈ I := by rw [hleft]; exact (e₁ i₂).property
      exact Fin.ext (by simpa using congrArg Fin.val (e.injective (hxinj h1 h2 h)))
    · rintro ⟨⟨u, v⟩, ⟨⟨hubox, huinj⟩, hvbox⟩, rfl⟩
      refine ⟨fun j ↦ Fin.append u v (e.symm j),
        ⟨fun j ↦ ?_, fun j₁ hj₁ j₂ hj₂ heq ↦ ?_⟩, funext fun i ↦ by simp⟩
      · refine Fin.addCases (motive := fun t ↦ Fin.append u v t ∈ intRange X)
          (fun a ↦ by simpa only [Fin.append_left] using hubox a)
          (fun b ↦ by simpa only [Fin.append_right] using hvbox b) (e.symm j)
      · have he1 : e.symm j₁ = Fin.castAdd s_r (e₁.symm ⟨j₁, hj₁⟩) :=
          e.injective (by simp [hleft])
        have he2 : e.symm j₂ = Fin.castAdd s_r (e₁.symm ⟨j₂, hj₂⟩) :=
          e.injective (by simp [hleft])
        have h := congrArg (fun a ↦ (e₁ a).val)
          (huinj (by simpa [he1, he2, Fin.append_left] using heq))
        simpa using h
  have hbase_union : intRange X = (Finset.univ : Finset (ZMod p)).biUnion fiber := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨(n : ZMod p), h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj : ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint fiber :=
    fun _ _ _ _ hab ↦ Finset.disjoint_left.mpr fun _ ha hb ↦
      hab (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
  have hW_card : W.card ≤ s ^ k := by
    simp only [W, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact nat_choose_le_pow s k
  have h2 := momentCount_append_biUnion_le (k := k) hs_r D Finset.univ fiber hdisj
  rw [← hbase_union, Finset.card_univ, ZMod.card] at h2
  have h3 : momentCount k (appendFinset s_r D (intRange X)) ≤
      p ^ (2 * s_r) * (X ^ k * (Nat.factorial k * p ^ (k * (k - 1) / 2))) *
        vinogradovCount s_r k (X / p + 1) := by
    calc _ ≤ p ^ (2 * s_r - 1) *
          ∑ a : ZMod p, momentCount k (appendFinset s_r D (fiber a)) := h2
      _ ≤ p ^ (2 * s_r - 1) * ∑ _a : ZMod p,
            (X ^ k * (Nat.factorial k * p ^ (k * (k - 1) / 2)) *
              vinogradovCount s_r k (X / p + 1)) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun a _ ↦
            momentCount_good_fiber_le hkp hk hX_le_pk a)
      _ = p ^ (2 * s_r) * (X ^ k * (Nat.factorial k * p ^ (k * (k - 1) / 2))) *
            vinogradovCount s_r k (X / p + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
            ← mul_assoc, ← pow_succ, show 2 * s_r - 1 + 1 = 2 * s_r by omega]
  calc _ ≤ W.card * ∑ I ∈ W, momentCount k (GI I) := momentCount_union_le W GI _ hGood_sub
    _ = W.card ^ 2 * momentCount k (appendFinset s_r D (intRange X)) := by
        rw [Finset.sum_congr rfl hGI_eq, Finset.sum_const, smul_eq_mul, sq, mul_assoc]
    _ ≤ (s ^ k) ^ 2 * (p ^ (2 * s_r) * (X ^ k * (Nat.factorial k * p ^ (k * (k - 1) / 2))) *
          vinogradovCount s_r k (X / p + 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hW_card 2) h3
    _ = _ := by ring

private lemma rpow_two_mul_div_le {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 ≤ e) (habc : a ≤ 2 * b / c) :
    a ^ e ≤ (2 : ℝ) ^ e * b ^ e * c ^ (-e) := by
  calc a ^ e ≤ (2 * b / c) ^ e := Real.rpow_le_rpow ha habc he
    _ = (2 : ℝ) ^ e * b ^ e * c ^ (-e) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow zero_le_two hb.le, Real.inv_rpow hc.le, Real.rpow_neg hc.le]

private lemma vinogradovCount_good_real_le {k r p X : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime p)
    (hX : 1 ≤ X) (hp_le_2root : (p : ℝ) ≤ 2 * (X : ℝ) ^ (1 / (k : ℝ)))
    (hX'_le : ((X / p + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (p : ℝ))
    (hihr : (vinogradovCount (2 * k ^ 2 + r * k) k (X / p + 1) : ℝ) ≤
      vinogradovConst k r * ((X / p + 1 : ℕ) : ℝ) ^
        ((2 * ((2 * k ^ 2 + r * k : ℕ) : ℝ)) - vinogradovExp k r)) :
    let s_r : ℕ := 2 * k ^ 2 + r * k
    let s : ℕ := 2 * k ^ 2 + (r + 1) * k
    2 * (((s : ℝ) ^ k) ^ 2 * (p : ℝ) ^ (2 * s_r) *
      ((X : ℝ) ^ k * ((Nat.factorial k : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2))) *
      (vinogradovCount s_r k (X / p + 1) : ℝ)) ≤
      (1 / 2 : ℝ) * vinogradovConst k (r + 1) *
        (X : ℝ) ^ ((2 * (s : ℝ)) - vinogradovExp k (r + 1)) := by
  intro s_r s; let Δ := vinogradovExp k r; let e := (2 * (s_r : ℝ)) - Δ
  have hk1 : 1 ≤ k := by omega
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ⟨hΔr_nn, hΔr_le⟩ := vinogradovExp_bounds hk r
  have hexp_nn : 0 ≤ e := by
    have : 2 * (k : ℝ) ^ 2 ≤ s_r := by
      dsimp only [s_r]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    linarith
  have hpow_X'r := rpow_two_mul_div_le (Nat.cast_nonneg _) hXpos hp_pos hexp_nn hX'_le
  have hhalf : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have h1 : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
    rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at h1; linarith
  have hp_pow : (p : ℝ) ^ (2 * s_r) * (p : ℝ) ^ (k * (k - 1) / 2) * (p : ℝ) ^ (-e) ≤
      (2 : ℝ) ^ (Δ + (k : ℝ) * ((k : ℝ) - 1) / 2) *
        (X : ℝ) ^ (Δ / (k : ℝ) + ((k : ℝ) - 1) / 2) := by
    have hcomb : (p : ℝ) ^ (2 * s_r) * (p : ℝ) ^ (k * (k - 1) / 2) * (p : ℝ) ^ (-e) =
        (p : ℝ) ^ (Δ + (k : ℝ) * ((k : ℝ) - 1) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hp_pos,
        ← Real.rpow_add hp_pos, hhalf]; congr 1; simp only [e]; push_cast; ring
    rw [hcomb]; have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    calc _ ≤ (2 * (X : ℝ) ^ (1 / (k : ℝ))) ^ (Δ + (k : ℝ) * ((k : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow hp_pos.le hp_le_2root (by nlinarith)
      _ = _ := by
          rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hXpos.le]
          congr 2; field_simp [hk0]
  have h2_pow : (2 : ℝ) ^ e * (2 : ℝ) ^ (Δ + (k : ℝ) * ((k : ℝ) - 1) / 2) ≤
      (2 : ℝ) ^ (2 * s_r + k ^ 2) := by
    rw [← Real.rpow_add zero_lt_two, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (by have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1; simp only [e]; push_cast; nlinarith)
  have hX_pow : (X : ℝ) ^ k * (X : ℝ) ^ e * (X : ℝ) ^ (Δ / (k : ℝ) + ((k : ℝ) - 1) / 2) =
      (X : ℝ) ^ ((2 * (s : ℝ)) - vinogradovExp k (r + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
    congr 1; simp only [e, Δ, vinogradovExp, s, s_r, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]; field_simp [hk0]; ring
  have hCr_nn : 0 ≤ vinogradovConst k r := (vinogradovConst_ge_base hk r).trans' (by positivity)
  have h2C : 2 * (((s : ℝ) ^ k) ^ 2 * (k : ℝ) ^ k * (2 : ℝ) ^ (2 * s_r + k ^ 2) *
      vinogradovConst k r) = (1 / 2 : ℝ) * vinogradovConst k (r + 1) := by
    simp only [vinogradovConst, s, s_r, ← pow_mul, show k * 2 = 2 * k by ring,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
  have hfact_le : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  have hihr' : (vinogradovCount s_r k (X / p + 1) : ℝ) ≤
      vinogradovConst k r * ((2 : ℝ) ^ e * (X : ℝ) ^ e * (p : ℝ) ^ (-e)) :=
    hihr.trans (mul_le_mul_of_nonneg_left hpow_X'r hCr_nn)
  let δ := Δ + (k : ℝ) * ((k : ℝ) - 1) / 2
  let ξ := Δ / (k : ℝ) + ((k : ℝ) - 1) / 2
  calc _ ≤ 2 * (((s : ℝ) ^ k) ^ 2 * (p : ℝ) ^ (2 * s_r) *
        ((X : ℝ) ^ k * ((k : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2))) *
        (vinogradovConst k r * ((2 : ℝ) ^ e * (X : ℝ) ^ e * (p : ℝ) ^ (-e)))) := by gcongr
    _ = 2 * (((s : ℝ) ^ k) ^ 2 * (k : ℝ) ^ k * vinogradovConst k r * (2 : ℝ) ^ e *
          ((p : ℝ) ^ (2 * s_r) * (p : ℝ) ^ (k * (k - 1) / 2) * (p : ℝ) ^ (-e)) *
          ((X : ℝ) ^ k * (X : ℝ) ^ e)) := by ring
    _ ≤ 2 * (((s : ℝ) ^ k) ^ 2 * (k : ℝ) ^ k * vinogradovConst k r * (2 : ℝ) ^ e *
          ((2 : ℝ) ^ δ * (X : ℝ) ^ ξ) * ((X : ℝ) ^ k * (X : ℝ) ^ e)) := by gcongr
    _ = 2 * (((s : ℝ) ^ k) ^ 2 * (k : ℝ) ^ k * ((2 : ℝ) ^ e * (2 : ℝ) ^ δ) *
          vinogradovConst k r) * ((X : ℝ) ^ k * (X : ℝ) ^ e * (X : ℝ) ^ ξ) := by ring
    _ ≤ 2 * (((s : ℝ) ^ k) ^ 2 * (k : ℝ) ^ k * (2 : ℝ) ^ (2 * s_r + k ^ 2) *
          vinogradovConst k r) * (X : ℝ) ^ ((2 * (s : ℝ)) - vinogradovExp k (r + 1)) := by
          rw [hX_pow]; gcongr
    _ = (1 / 2 : ℝ) * vinogradovConst k (r + 1) *
          (X : ℝ) ^ ((2 * (s : ℝ)) - vinogradovExp k (r + 1)) := by rw [h2C]

private lemma vinogradovCount_bad_real_le {k r p X : ℕ} (hk : 2 ≤ k) (hp : Nat.Prime p)
    (hX : 1 ≤ X) (hp_ge : 16 * k ^ 2 ≤ p)
    (hX'_le : ((X / p + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (p : ℝ))
    (hih : (vinogradovCount (2 * k ^ 2 + (r + 1) * k) k (X / p + 1) : ℝ) ≤
      vinogradovConst k (r + 1) * ((X / p + 1 : ℕ) : ℝ) ^
        ((2 * ((2 * k ^ 2 + (r + 1) * k : ℕ) : ℝ)) - vinogradovExp k (r + 1))) :
    let s : ℕ := 2 * k ^ 2 + (r + 1) * k
    2 * ((p : ℝ) ^ (2 * (k - 1)) * ((k - 1 : ℕ) : ℝ) ^ (2 * s) *
      (vinogradovCount s k (X / p + 1) : ℝ)) ≤
      (1 / 2 : ℝ) * vinogradovConst k (r + 1) *
        (X : ℝ) ^ ((2 * (s : ℝ)) - vinogradovExp k (r + 1)) := by
  intro s; let Δ := vinogradovExp k (r + 1); let e := (2 * (s : ℝ)) - Δ
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ⟨hΔ_nn, hΔ_le⟩ := vinogradovExp_bounds hk (r + 1)
  have hs_ge : 2 * (k : ℝ) ^ 2 ≤ s := by
    dsimp only [s]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hexp_nn : 0 ≤ e := by linarith
  have h2le : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (2 * s) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by simp only [e]; push_cast; linarith)
  have hpow_X' : ((X / p + 1 : ℕ) : ℝ) ^ e ≤
      (2 : ℝ) ^ (2 * s) * (X : ℝ) ^ e * (p : ℝ) ^ (-e) :=
    (rpow_two_mul_div_le (Nat.cast_nonneg _) hXpos hp_pos hexp_nn hX'_le).trans (by gcongr)
  have hcoeff : 2 * (p : ℝ) ^ (2 * (k - 1)) * ((k - 1 : ℕ) : ℝ) ^ (2 * s) *
      (2 : ℝ) ^ (2 * s) * (p : ℝ) ^ (-e) ≤ 1 / 2 := by
    have hkm : ((2 * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : 2 * (k - 1) ≤ k ^ 2 := by have := Nat.sub_le k 1; nlinarith
      exact_mod_cast this
    have hp_comb : (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-e) ≤ ((p : ℝ) ^ s)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp_pos, ← Real.rpow_natCast,
        ← Real.rpow_neg hp_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp.one_le)
        (by simp only [e]; linarith)
    have hratio : (4 * (k : ℝ) ^ 2) / (p : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      have : (16 * k ^ 2 : ℝ) ≤ p := by exact_mod_cast hp_ge
      linarith
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have hpow14 : (1 / 4 : ℝ) ^ s ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num)
        (by dsimp only [s]; nlinarith : 1 ≤ s)).trans_eq (pow_one _)
    calc _ = 2 * ((2 * ((k - 1 : ℕ) : ℝ)) ^ (2 * s)) *
            ((p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ (-e)) := by rw [mul_pow]; ring
      _ ≤ 2 * ((2 * (k : ℝ)) ^ (2 * s)) * ((p : ℝ) ^ s)⁻¹ := by gcongr
      _ = 2 * ((4 * (k : ℝ) ^ 2) / (p : ℝ)) ^ s := by
          rw [pow_mul, div_pow, div_eq_mul_inv,
            show (2 * (k : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 by ring]; ring
      _ ≤ 2 * (1 / 4 : ℝ) ^ s := by gcongr
      _ ≤ 1 / 2 := by linarith
  have hC_nn : 0 ≤ vinogradovConst k (r + 1) :=
    (vinogradovConst_ge_base hk (r + 1)).trans' (by positivity)
  calc _ ≤ 2 * ((p : ℝ) ^ (2 * (k - 1)) * ((k - 1 : ℕ) : ℝ) ^ (2 * s) *
        (vinogradovConst k (r + 1) *
          ((2 : ℝ) ^ (2 * s) * (X : ℝ) ^ e * (p : ℝ) ^ (-e)))) := by
        gcongr; exact hih.trans (mul_le_mul_of_nonneg_left hpow_X' hC_nn)
    _ = (2 * (p : ℝ) ^ (2 * (k - 1)) * ((k - 1 : ℕ) : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) *
          (p : ℝ) ^ (-e)) * (vinogradovConst k (r + 1) * (X : ℝ) ^ e) := by ring
    _ ≤ (1 / 2 : ℝ) * (vinogradovConst k (r + 1) * (X : ℝ) ^ e) := by gcongr
    _ = (1 / 2 : ℝ) * vinogradovConst k (r + 1) * (X : ℝ) ^ e := by ring

private lemma vinogradovCount_le_aux {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    ∀ {X : ℕ}, 1 ≤ X →
      (vinogradovCount (2 * k ^ 2 + r * k) k X : ℝ) ≤
        vinogradovConst k r *
          (X : ℝ) ^ ((2 * ((2 * k ^ 2 + r * k : ℕ) : ℝ)) - vinogradovExp k r) := by
  have hk1 : 1 ≤ k := by omega
  induction r with
  | zero =>
    intro X hX
    simp only [zero_mul, add_zero, vinogradovExp, sub_zero,
      show (2 * ((2 * k ^ 2 : ℕ) : ℝ)) = ((2 * (2 * k ^ 2) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    have hbase : (1 : ℝ) ≤ vinogradovConst k 0 := one_le_pow₀ (one_le_pow₀
      (by have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1; nlinarith))
    calc (vinogradovCount (2 * k ^ 2) k X : ℝ)
        ≤ 1 * (X : ℝ) ^ (2 * (2 * k ^ 2)) := by
          rw [one_mul]; exact_mod_cast vinogradovCount_le_pow (2 * k ^ 2) k X
      _ ≤ vinogradovConst k 0 * (X : ℝ) ^ (2 * (2 * k ^ 2)) := by gcongr
  | succ r ih_r =>
    intro X; induction X using Nat.strong_induction_on with
    | ind X ih_X =>
      intro hX
      set s_r : ℕ := 2 * k ^ 2 + r * k; set s : ℕ := 2 * k ^ 2 + (r + 1) * k
      have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
      have hk_r : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
      have ⟨hΔ_nn, hΔ_le_k2⟩ := vinogradovExp_bounds hk (r + 1)
      by_cases hXsmall : (X : ℝ) < (16 * (k : ℝ) ^ 2) ^ k
      · have hXΔ : (X : ℝ) ^ vinogradovExp k (r + 1) ≤ vinogradovConst k (r + 1) := by
          calc _ ≤ ((16 * (k : ℝ) ^ 2) ^ k) ^ vinogradovExp k (r + 1) :=
                Real.rpow_le_rpow hXpos.le hXsmall.le hΔ_nn
            _ ≤ ((16 * (k : ℝ) ^ 2) ^ k) ^ ((k : ℝ) ^ 2) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by nlinarith)) hΔ_le_k2
            _ = ((16 * (k : ℝ) ^ 2) ^ k) ^ (k ^ 2) := by
                rw [show ((k : ℝ) ^ 2) = ((k ^ 2 : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_natCast]
            _ ≤ vinogradovConst k (r + 1) := vinogradovConst_ge_base hk (r + 1)
        calc (vinogradovCount s k X : ℝ)
            ≤ (X : ℝ) ^ ((2 * s : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]; exact_mod_cast vinogradovCount_le_pow s k X
          _ = (X : ℝ) ^ vinogradovExp k (r + 1) *
                (X : ℝ) ^ ((2 * (s : ℝ)) - vinogradovExp k (r + 1)) := by
              rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
          _ ≤ vinogradovConst k (r + 1) *
                (X : ℝ) ^ ((2 * (s : ℝ)) - vinogradovExp k (r + 1)) := by gcongr
      · push Not at hXsmall
        set m : ℕ := ⌊(X : ℝ) ^ (1 / (k : ℝ))⌋₊
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hXroot_ge : 16 * (k : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / (k : ℝ)) := by
          calc 16 * (k : ℝ) ^ 2 = ((16 * (k : ℝ) ^ 2) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk0, Real.rpow_one]
            _ = ((16 * (k : ℝ) ^ 2) ^ k) ^ (1 / (k : ℝ)) := by rw [Real.rpow_natCast]
            _ ≤ (X : ℝ) ^ (1 / (k : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hXsmall (by positivity)
        have hm_ge : 16 * k ^ 2 ≤ m := Nat.le_floor (by exact_mod_cast hXroot_ge)
        obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by nlinarith)
        have hp_fact : Fact p.Prime := ⟨hp⟩; have hp_gt_k : k < p := by nlinarith
        have hp_gt_root : (X : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) := by
          have h1 := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / (k : ℝ)))
          have h2 : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmp
          linarith
        have hp_le_2root : (p : ℝ) ≤ 2 * (X : ℝ) ^ (1 / (k : ℝ)) :=
          (by exact_mod_cast hp2m : (p : ℝ) ≤ 2 * m).trans
            (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two)
        have hX_le_pk : X ≤ p ^ k := by
          have : (X : ℝ) ≤ (p : ℝ) ^ k := by
            calc (X : ℝ) = ((X : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
                  rw [← Real.rpow_mul hXpos.le, one_div_mul_cancel hk0, Real.rpow_one]
              _ = ((X : ℝ) ^ (1 / (k : ℝ))) ^ k := Real.rpow_natCast _ k
              _ ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hp_gt_root.le k
          exact_mod_cast this
        have hp_le_X : p ≤ X := by
          have hXge4 : (4 : ℝ) ≤ X := by
            have := pow_le_pow_right₀ (a := 16 * (k : ℝ) ^ 2) (by nlinarith) hk1; nlinarith
          have hdiv : (2 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
                  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                    ← Real.rpow_mul zero_le_two]; norm_num
              _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hXge4 (by norm_num)
              _ ≤ (X : ℝ) ^ (1 - 1 / (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le
                  (by linarith) (by have := one_div_le_one_div_of_le zero_lt_two hk_r; linarith)
          have h1 : (p : ℝ) ≤ X := hp_le_2root.trans <|
            (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq <| by
              rw [← Real.rpow_add hXpos]; ring_nf; exact Real.rpow_one _
          exact_mod_cast h1
        set X' : ℕ := X / p + 1
        have hX'_lt : X' < X := by
          have hX3 : 3 ≤ X := by nlinarith
          have := Nat.div_le_div_left (a := X) hp.two_le (by omega : 0 < 2); omega
        have hX'_le : ((X / p + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (p : ℝ) := by
          have h1 : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := Nat.cast_div_le
          have h2 : (1 : ℝ) ≤ (X : ℝ) / (p : ℝ) :=
            (one_le_div (Nat.cast_pos.mpr hp.pos)).mpr (Nat.cast_le.mpr hp_le_X)
          rw [mul_div_assoc]; push_cast; linarith
        let Good := (boxFinset s X).filter fun x ↦
          k ≤ (Finset.univ.image fun i : Fin s ↦ (x i : ZMod p)).card
        let Bad := (boxFinset s X).filter fun x ↦
          (Finset.univ.image fun i : Fin s ↦ (x i : ZMod p)).card < k
        have hsplit : momentCount k (boxFinset s X) ≤
            2 * momentCount k Good + 2 * momentCount k Bad := by
          have hsub : boxFinset s X ⊆ ({true, false} : Finset Bool).biUnion
              (fun b ↦ if b then Good else Bad) := fun x hx ↦ by
            by_cases h : k ≤ (Finset.univ.image fun i : Fin s ↦ (x i : ZMod p)).card
            · exact Finset.mem_biUnion.mpr ⟨true, by simp, Finset.mem_filter.mpr ⟨hx, h⟩⟩
            · exact Finset.mem_biUnion.mpr
                ⟨false, by simp, Finset.mem_filter.mpr ⟨hx, not_le.mp h⟩⟩
          simpa [mul_add] using momentCount_union_le ({true, false} : Finset Bool)
            (fun b ↦ if b then Good else Bad) (boxFinset s X) hsub
        have hBad_nat : (2 * momentCount k Bad : ℝ) ≤ 2 * ((p : ℝ) ^ (2 * (k - 1)) *
            ((k - 1 : ℕ) : ℝ) ^ (2 * s) * (vinogradovCount s k (X / p + 1) : ℝ)) := by
          exact_mod_cast Nat.mul_le_mul_left 2
            (momentCount_bad_nat_le (s := s) (X := X) hp_gt_k (by dsimp only [s]; nlinarith))
        have hBad_le := hBad_nat.trans (vinogradovCount_bad_real_le hk hp hX (by omega) hX'_le
          (ih_X X' hX'_lt (Nat.succ_pos _)))
        have hGood_nat : (2 * momentCount k Good : ℝ) ≤ 2 * (((s : ℝ) ^ k) ^ 2 *
            (p : ℝ) ^ (2 * s_r) * ((X : ℝ) ^ k * ((Nat.factorial k : ℝ) *
              (p : ℝ) ^ (k * (k - 1) / 2))) * (vinogradovCount s_r k (X / p + 1) : ℝ)) := by
          exact_mod_cast Nat.mul_le_mul_left 2
            (momentCount_good_nat_le (s := s) (k := k) (s_r := s_r) (p := p) (X := X)
              (by dsimp only [s, s_r]; ring) hp_gt_k hk1
              (by dsimp only [s_r]; nlinarith) hX_le_pk)
        have hGood_le := hGood_nat.trans (vinogradovCount_good_real_le hk hp hX hp_le_2root
          hX'_le (ih_r (X := X') (Nat.succ_pos _)))
        have htot : (vinogradovCount s k X : ℝ) ≤
            (2 * momentCount k Good : ℝ) + (2 * momentCount k Bad : ℝ) := by
          rw [vinogradovCount_eq]; exact_mod_cast hsplit
        linarith

/-- Elementary Linnik–Karatsuba–Vinogradov Mean Value Theorem: for `k ≥ 2`, `r : ℕ`,
`X ≥ 1`, and `s = 2 k^2 + r k`, we have
`J_{s, k}(X) ≤ (4 s)^(2 k^3 + 4 r s) * X^(2 s - k(k+1)/2 * (1 - (1 - 1/k)^r))`. -/
theorem vinogradovCount_le {k : ℕ} (hk : 2 ≤ k) (r : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    (vinogradovCount (2 * k ^ 2 + r * k) k X : ℝ) ≤
      (4 * (2 * k ^ 2 + r * k : ℝ)) ^ (2 * k ^ 3 + 4 * r * (2 * k ^ 2 + r * k)) *
        (X : ℝ) ^ ((2 * (2 * k ^ 2 + r * k) : ℝ) -
          (k : ℝ) * ((k : ℝ) + 1) / 2 * (1 - (1 - 1 / (k : ℝ)) ^ r)) := by
  have h1 := vinogradovCount_le_aux hk r hX
  rw [vinogradovExp_eq (by omega)] at h1
  have h1' : (vinogradovCount (2 * k ^ 2 + r * k) k X : ℝ) ≤
      vinogradovConst k r * (X : ℝ) ^ ((2 * (2 * k ^ 2 + r * k) : ℝ) -
        (k : ℝ) * ((k : ℝ) + 1) / 2 * (1 - (1 - 1 / (k : ℝ)) ^ r)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h1
  exact h1'.trans (mul_le_mul_of_nonneg_right (vinogradovConst_le hk r) (by positivity))

end RiemannZeta
