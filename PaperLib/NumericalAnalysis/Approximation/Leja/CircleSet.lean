module

public import PaperLib.NumericalAnalysis.Approximation.Leja.Disk

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Leja Circle Sets and Binary-Carry Structural Closures

Reusable infrastructure for symmetric unit-circle nodal sets arising from $\mathfrak{R}$-Leja
prefixes:

* `Leja.IsLejaCircleSet`: unit-circle nodal sets $Z$ parameterized by dyadic level `s` and binary
  offset `l < 2^s`, with positive witness `Leja.isLejaCircleSet_rootsOfUnity` and negative witness
  `Leja.not_isLejaCircleSet_empty`.
* Exact nodal polynomial factorization and cardinality (`Leja.isLejaCircleSet_prod_eq_of_data`,
  `Leja.isLejaCircleSet_prod_eq`, `Leja.isLejaCircleSet_card`, `Leja.isLejaCircleSet_re_card`).
* Structural closures: disk Leja prefixes (`Leja.isLejaCircleSet_of_isDiskLejaSeq`), $2^d$-th
  power fiber reduction (`Leja.isLejaCircleSet_mem_image_pow_two_of_data`,
  `Leja.isLejaCircleSet_image_pow_two`), and odd-step conjugate-pair deletion
  (`Leja.isLejaCircleSet_mem_erase_bit_zero_of_data`, `Leja.isLejaCircleSet_erase_pair_of_odd`).
-/

public section

open scoped Polynomial

namespace Leja

/-! ### 1. Binary helpers and Leja circle sets -/

/-- Left-shifting by `d` bits translates `Finset.equivBitIndices` by `+ d`. -/
theorem equivBitIndices_mul_two_pow (d m : ℕ) :
    Finset.equivBitIndices (2 ^ d * m) = (Finset.equivBitIndices m).image (· + d) := by
  ext k; simp [Finset.equivBitIndices_apply, List.mem_toFinset]

/-- Every active bit index of `n < 2 ^ s` is strictly less than `s`. -/
theorem equivBitIndices_lt_of_lt_two_pow {n s k : ℕ} (hn : n < 2 ^ s)
    (hk : k ∈ Finset.equivBitIndices n) : k < s := by
  by_contra hge; push Not at hge
  have h1 : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
  have h2 : 2 ^ k ≤ n :=
    Nat.two_pow_le_of_mem_bitIndices (by simpa [Finset.equivBitIndices_apply] using hk)
  omega

/-- Adding `2 ^ r` to `m < 2 ^ r` inserts bit `r` into `Finset.equivBitIndices m`. -/
theorem equivBitIndices_add_two_pow_of_lt {m r : ℕ} (hm : m < 2 ^ r) :
    Finset.equivBitIndices (2 ^ r + m) = insert r (Finset.equivBitIndices m) := by
  have hlor : 2 ^ r + m = 2 ^ r ||| m := by
    rw [Nat.add_eq_lor_iff, ← Nat.disjoint_equivBitIndices_iff]
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    have hkr : k = r := by simpa [Finset.equivBitIndices_apply] using hk1
    exact absurd (equivBitIndices_lt_of_lt_two_pow hm hk2) (by omega)
  have hr : Finset.equivBitIndices (2 ^ r) = {r} := by simp [Finset.equivBitIndices_apply]
  rw [hlor, Finset.equivBitIndices_lor, hr, Finset.singleton_union]

/-- For odd `l`, `Finset.equivBitIndices l` inserts `0` into `Finset.equivBitIndices (l - 1)`. -/
theorem equivBitIndices_odd_eq_insert_zero {l : ℕ} (hl : Odd l) :
    Finset.equivBitIndices l = insert 0 (Finset.equivBitIndices (l - 1)) ∧
      0 ∉ Finset.equivBitIndices (l - 1) := by
  rcases hl with ⟨m, rfl⟩
  rw [show 2 * m + 1 - 1 = 2 * m by omega]
  refine ⟨?_, ?_⟩
  · ext k; simp [Finset.equivBitIndices_apply, List.mem_toFinset]
  · simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.bitIndices_two_mul,
      List.mem_map, not_exists, not_and]
    intro k _; omega

/-- Subtracting `1` from an odd natural number decreases `Nat.popcount` by `1`. -/
theorem popcount_sub_one_of_odd {l : ℕ} (hl : Odd l) :
    (l - 1).popcount = l.popcount - 1 := by
  rcases hl with ⟨m, rfl⟩
  rw [show 2 * m + 1 - 1 = 2 * m by omega]
  simp

/-- For `n ≠ 0`, `binaryTrailingZeros n` belongs to `Finset.equivBitIndices n`. -/
theorem binaryTrailingZeros_mem_equivBitIndices {n : ℕ} (hn : n ≠ 0) :
    binaryTrailingZeros n ∈ Finset.equivBitIndices n := by
  set d := binaryTrailingZeros n
  have hodd := odd_div_two_pow_binaryTrailingZeros hn
  have hmul : 2 ^ d * (n / 2 ^ d) = n := Nat.mul_div_cancel' (two_pow_binaryTrailingZeros_dvd n)
  rw [← hmul, equivBitIndices_mul_two_pow]
  refine Finset.mem_image.mpr ⟨0, ?_, by omega⟩
  rw [(equivBitIndices_odd_eq_insert_zero hodd).1]; simp

private lemma norm_eq_one_of_pow_eq_norm_one {w c : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hw : w ^ k = c) (hc : ‖c‖ = 1) : ‖w‖ = 1 := by
  have h1 : ‖w‖ ^ k = 1 := by rw [← norm_pow, hw, hc]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖w‖ ^ k < 1 :=
      (pow_le_pow_of_le_one (norm_nonneg w) hlt.le hk).trans_lt (by simpa using hlt)
    linarith
  · have : 1 < ‖w‖ ^ k := by
      calc (1 : ℝ) < ‖w‖ := hgt
        _ = ‖w‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖w‖ ^ k := pow_le_pow_right₀ hgt.le hk
    linarith

private lemma eq_neg_pm_I_false {η : ℂ} (hη : η = Complex.I ∨ η = -Complex.I) (h : η = -η) :
    False :=
  mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero (by
    rcases hη with rfl | rfl
    · linear_combination h
    · linear_combination -h)

private lemma pm_I_sq {η : ℂ} (hη : η = Complex.I ∨ η = -Complex.I) : η ^ 2 = -1 := by
  rcases hη with rfl | rfl <;> simp [Complex.I_sq]

private lemma pm_I_conj {η : ℂ} (hη : η = Complex.I ∨ η = -Complex.I) :
    starRingEnd ℂ η = -η := by
  rcases hη with rfl | rfl <;> simp

private lemma exists_pow_two_pow_eq (d : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ 2 ^ d = u := by
  let θ : ℝ := u.arg
  have hu_exp : Complex.exp ((θ : ℂ) * Complex.I) = u := by
    simpa [θ, hu] using Complex.norm_mul_exp_arg_mul_I u
  refine ⟨Complex.exp ((θ / (2 ^ d : ℝ) : ℝ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [← Complex.exp_natCast_mul, ← hu_exp]
  congr 1; push_cast
  have hne : ((2 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  field_simp [hne]

/-- A finite set `Z ⊆ ℂ` is a **Leja circle set** at dyadic level `s` and offset `l < 2^s` if it
consists of the $2^{s+1}$-th roots of unity together with the conjugate pairs of roots of
$X^{2^k} - c_k$ over `k ∈ Finset.equivBitIndices l`, where the unit-modulus constants `c_k`
satisfy the binary-carry relations $c_k^{2^{s - k}} = \eta \in \{i, -i\}$ and
$c_j^{2^{k - j}} = -c_k$ for $j < k$. -/
def IsLejaCircleSet (s l : ℕ) (Z : Finset ℂ) : Prop :=
  l < 2 ^ s ∧
  ∃ (η : ℂ) (c : ℕ → ℂ),
    (η = Complex.I ∨ η = -Complex.I) ∧
    (∀ k ∈ Finset.equivBitIndices l, ‖c k‖ = 1) ∧
    (∀ k ∈ Finset.equivBitIndices l, c k ^ 2 ^ (s - k) = η) ∧
    (∀ j ∈ Finset.equivBitIndices l, ∀ k ∈ Finset.equivBitIndices l,
      j < k → c j ^ 2 ^ (k - j) = -c k) ∧
    (∀ w : ℂ, w ∈ Z ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices l, w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k))

/-- Definitional unfolding of `Leja.IsLejaCircleSet`. -/
theorem isLejaCircleSet_def (s l : ℕ) (Z : Finset ℂ) :
    IsLejaCircleSet s l Z ↔
      l < 2 ^ s ∧
      ∃ (η : ℂ) (c : ℕ → ℂ),
        (η = Complex.I ∨ η = -Complex.I) ∧
        (∀ k ∈ Finset.equivBitIndices l, ‖c k‖ = 1) ∧
        (∀ k ∈ Finset.equivBitIndices l, c k ^ 2 ^ (s - k) = η) ∧
        (∀ j ∈ Finset.equivBitIndices l, ∀ k ∈ Finset.equivBitIndices l,
          j < k → c j ^ 2 ^ (k - j) = -c k) ∧
        (∀ w : ℂ, w ∈ Z ↔
          w ^ 2 ^ (s + 1) = 1 ∨
          ∃ k ∈ Finset.equivBitIndices l,
            w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) := by rfl

/-- Positive witness: the $2^{s+1}$-th roots of unity form a Leja circle set at offset `l = 0`. -/
theorem isLejaCircleSet_rootsOfUnity (s : ℕ) :
    IsLejaCircleSet s 0 ((Finset.univ : Finset (Fin (2 ^ (s + 1)))).image
      (rootOfUnity (2 ^ (s + 1)))) := by
  refine ⟨Nat.two_pow_pos s, Complex.I, fun _ ↦ 1, Or.inl rfl,
    by simp, by simp, by simp, fun w ↦ ?_⟩
  have h0 : Finset.equivBitIndices 0 = ∅ := by simp [Finset.equivBitIndices_apply]
  simp only [h0, Finset.notMem_empty, false_and, exists_false, or_false,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨h, hh⟩ ↦ hh ▸ rootOfUnity_pow _ _, fun hw ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_rootOfUnity_of_pow_eq_one Nat.one_le_two_pow hw
  exact ⟨h, hh.symm⟩

/-- Negative witness: the empty set is never a Leja circle set. -/
theorem not_isLejaCircleSet_empty (s l : ℕ) : ¬ IsLejaCircleSet s l ∅ := by
  rintro ⟨_, _, _, _, _, _, _, hmem⟩
  have h1 : (1 : ℂ) ∈ (∅ : Finset ℂ) := (hmem 1).mpr (Or.inl (one_pow _))
  exact Finset.notMem_empty 1 h1

/-- Every element of a Leja circle set lies on the unit circle. -/
theorem isLejaCircleSet_norm_eq_one {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z)
    {w : ℂ} (hw : w ∈ Z) : ‖w‖ = 1 := by
  obtain ⟨_, _, c, _, hc_norm, _, _, hmem⟩ := hZ
  rcases (hmem w).mp hw with h1 | ⟨k, hk, hck | hck⟩
  · exact norm_eq_one_of_pow_eq_norm_one Nat.one_le_two_pow h1 norm_one
  · exact norm_eq_one_of_pow_eq_norm_one Nat.one_le_two_pow hck (hc_norm k hk)
  · exact norm_eq_one_of_pow_eq_norm_one Nat.one_le_two_pow hck (by simp [hc_norm k hk])

/-- `1` belongs to every Leja circle set. -/
theorem isLejaCircleSet_one_mem {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z) :
    (1 : ℂ) ∈ Z := by
  obtain ⟨_, _, _, _, _, _, _, hmem⟩ := hZ
  exact (hmem 1).mpr (Or.inl (one_pow _))

/-- `-1` belongs to every Leja circle set. -/
theorem isLejaCircleSet_neg_one_mem {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z) :
    (-1 : ℂ) ∈ Z := by
  obtain ⟨_, _, _, _, _, _, _, hmem⟩ := hZ
  refine (hmem (-1)).mpr (Or.inl ?_)
  rw [pow_succ', pow_mul]; norm_num

/-- Every Leja circle set is closed under complex conjugation. -/
theorem isLejaCircleSet_conj_mem_iff {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z)
    (w : ℂ) : starRingEnd ℂ w ∈ Z ↔ w ∈ Z := by
  obtain ⟨_, _, c, _, _, _, _, hmem⟩ := hZ
  rw [hmem, hmem]
  have hpow : ∀ n (a : ℂ), (starRingEnd ℂ w) ^ n = a ↔ w ^ n = starRingEnd ℂ a := fun n a ↦ by
    rw [← map_pow]
    exact ⟨fun h ↦ by simpa using congrArg (starRingEnd ℂ) h,
      fun h ↦ by simpa using congrArg (starRingEnd ℂ) h⟩
  simp only [hpow, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
  constructor
  · rintro (h | ⟨k, hk, h1 | h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, Or.inr h1⟩
    · exact Or.inr ⟨k, hk, Or.inl (by simpa using h2)⟩
  · rintro (h | ⟨k, hk, h1 | h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, Or.inr (by simpa using h1)⟩
    · exact Or.inr ⟨k, hk, Or.inl h2⟩

/-- Every real part of a Leja circle set lies in `[-1, 1]`. -/
theorem isLejaCircleSet_re_mem_Icc {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z)
    {y : ℝ} (hy : y ∈ Z.image Complex.re) : y ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  exact abs_le.mp ((Complex.abs_re_le_norm w).trans (isLejaCircleSet_norm_eq_one hZ hw).le)

/-- A Leja circle set is the exact unit-circle preimage of `Z.image Complex.re`. -/
theorem isLejaCircleSet_mem_iff_re {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z)
    (w : ℂ) : w ∈ Z ↔ ‖w‖ = 1 ∧ w.re ∈ Z.image Complex.re := by
  refine ⟨fun hw ↦ ⟨isLejaCircleSet_norm_eq_one hZ hw, Finset.mem_image_of_mem _ hw⟩,
    fun ⟨hwn, hre⟩ ↦ ?_⟩
  obtain ⟨u, hu, hure⟩ := Finset.mem_image.mp hre
  have him : w.im ^ 2 = u.im ^ 2 := by
    have h1 := Complex.normSq_eq_norm_sq w
    have h2 := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hwn] at h1
    rw [Complex.normSq_apply, isLejaCircleSet_norm_eq_one hZ hu, hure] at h2
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
  · exact (Complex.ext hure.symm h).symm ▸ hu
  · have : w = starRingEnd ℂ u := Complex.ext hure.symm (by simp [h])
    rw [this, isLejaCircleSet_conj_mem_iff hZ]; exact hu

private lemma polynomial_X_pow_sub_C_prod_roots {M : ℕ} (hM : 1 ≤ M) {c : ℂ} (hc : ‖c‖ = 1)
    {S : Finset ℂ} (hS : ∀ w : ℂ, w ∈ S ↔ w ^ M = c) :
    S.card = M ∧ ∏ w ∈ S, (Polynomial.X - Polynomial.C w) = Polynomial.X ^ M - Polynomial.C c := by
  have hc_exp : c = Complex.exp ((c.arg : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I c; rw [hc, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  rw [hc_exp] at hS ⊢
  set θ := c.arg
  set v₀ : ℂ := Complex.exp ((θ / (M : ℝ) : ℝ) * Complex.I)
  have hv₀_ne : v₀ ≠ 0 := Complex.exp_ne_zero _
  have hv₀_pow : v₀ ^ M = Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hM0]
  have hS_eq : S = (Finset.univ : Finset (Fin M)).image (fun h ↦ v₀ * rootOfUnity M h) := by
    ext w; rw [hS, Finset.mem_image]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · have h1 : (w / v₀) ^ M = 1 := by
        rw [div_pow, hw, hv₀_pow, div_self (Complex.exp_ne_zero _)]
      obtain ⟨h, hh⟩ := exists_rootOfUnity_of_pow_eq_one hM h1
      exact ⟨h, Finset.mem_univ _, by rw [← hh, mul_div_cancel₀ _ hv₀_ne]⟩
    · rintro ⟨h, _, rfl⟩
      rw [mul_pow, hv₀_pow, rootOfUnity_pow, mul_one]
  have hcard : S.card = M := by
    rw [hS_eq, Finset.card_image_of_injective _ (fun a b hab ↦
      rootOfUnity_injective M (mul_left_cancel₀ hv₀_ne hab)), Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  have hdeg1 : (∏ w ∈ S, (Polynomial.X - Polynomial.C w)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hdeg2 : (Polynomial.X ^ M - Polynomial.C (Complex.exp (θ * Complex.I))).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have hnat1 : (∏ w ∈ S, (Polynomial.X - Polynomial.C w)).natDegree = M := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp [hcard]
  have hnat2 : (Polynomial.X ^ M - Polynomial.C (Complex.exp (θ * Complex.I))).natDegree = M :=
    Polynomial.natDegree_X_pow_sub_C _
  have hdiff_deg : ((∏ w ∈ S, (Polynomial.X - Polynomial.C w)) -
      (Polynomial.X ^ M - Polynomial.C (Complex.exp (θ * Complex.I)))).degree <
      (S.card : WithBot ℕ) := by
    set p := ∏ w ∈ S, (Polynomial.X - Polynomial.C w)
    set q := (Polynomial.X : ℂ[X]) ^ M - Polynomial.C (Complex.exp (θ * Complex.I))
    by_cases h0 : p - q = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hlt : (p - q).natDegree < M := by
        refine lt_of_le_of_ne
          ((Polynomial.natDegree_sub_le _ _).trans (by rw [hnat1, hnat2]; simp)) fun heq ↦ ?_
        have hpM : p.coeff M = 1 := by rw [← hnat1]; exact hdeg1.leadingCoeff
        have hqM : q.coeff M = 1 := by rw [← hnat2]; exact hdeg2.leadingCoeff
        have hlc : (p - q).coeff M = 0 := by rw [Polynomial.coeff_sub, hpM, hqM, sub_self]
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 (by rw [Polynomial.leadingCoeff, heq, hlc])
      rw [Polynomial.degree_eq_natDegree h0, hcard]; exact WithBot.coe_lt_coe.mpr hlt
  have hdiff0 : (∏ w ∈ S, (Polynomial.X - Polynomial.C w)) -
      (Polynomial.X ^ M - Polynomial.C (Complex.exp (θ * Complex.I))) = 0 := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq S Function.injective_id.injOn
      hdiff_deg (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _) fun w hw ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_zero, id_eq]
    rw [Finset.prod_eq_zero hw (sub_self _), (hS w).mp hw, sub_self, sub_self]
  exact sub_eq_zero.mp hdiff0

/-- Exact nodal polynomial factorization and cardinality of a Leja circle set for a given
witness `(η, c)`. -/
theorem isLejaCircleSet_prod_eq_of_data {s l : ℕ} {Z : Finset ℂ} (hl : l < 2 ^ s)
    {η : ℂ} {c : ℕ → ℂ} (hη : η = Complex.I ∨ η = -Complex.I)
    (hc_norm : ∀ k ∈ Finset.equivBitIndices l, ‖c k‖ = 1)
    (hc_top : ∀ k ∈ Finset.equivBitIndices l, c k ^ 2 ^ (s - k) = η)
    (hc_rel : ∀ j ∈ Finset.equivBitIndices l, ∀ k ∈ Finset.equivBitIndices l,
      j < k → c j ^ 2 ^ (k - j) = -c k)
    (hmem : ∀ w : ℂ, w ∈ Z ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices l, w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) :
    Z.card = 2 ^ (s + 1) + 2 * l ∧
    ∏ w ∈ Z, (Polynomial.X - Polynomial.C w) =
      (Polynomial.X ^ (2 ^ (s + 1)) - 1) *
        ∏ k ∈ Finset.equivBitIndices l,
          ((Polynomial.X ^ (2 ^ k) - Polynomial.C (c k)) *
            (Polynomial.X ^ (2 ^ k) - Polynomial.C (starRingEnd ℂ (c k)))) := by
  classical
  set W₀ : Finset ℂ := Z.filter fun w ↦ w ^ 2 ^ (s + 1) = 1
  set A : ℕ → Finset ℂ := fun k ↦ Z.filter fun w ↦ w ^ 2 ^ k = c k
  set B : ℕ → Finset ℂ := fun k ↦ Z.filter fun w ↦ w ^ 2 ^ k = starRingEnd ℂ (c k)
  have hW₀_mem : ∀ w : ℂ, w ∈ W₀ ↔ w ^ 2 ^ (s + 1) = 1 := fun w ↦ by
    simp only [W₀, Finset.mem_filter, hmem]; exact ⟨And.right, fun h ↦ ⟨Or.inl h, h⟩⟩
  have hA_mem : ∀ k ∈ Finset.equivBitIndices l, ∀ w : ℂ, w ∈ A k ↔ w ^ 2 ^ k = c k :=
    fun k hk w ↦ by
      simp only [A, Finset.mem_filter, hmem]
      exact ⟨And.right, fun h ↦ ⟨Or.inr ⟨k, hk, Or.inl h⟩, h⟩⟩
  have hB_mem : ∀ k ∈ Finset.equivBitIndices l,
      ∀ w : ℂ, w ∈ B k ↔ w ^ 2 ^ k = starRingEnd ℂ (c k) :=
    fun k hk w ↦ by
      simp only [B, Finset.mem_filter, hmem]
      exact ⟨And.right, fun h ↦ ⟨Or.inr ⟨k, hk, Or.inr h⟩, h⟩⟩
  have hA_top : ∀ k ∈ Finset.equivBitIndices l, ∀ w ∈ A k, w ^ 2 ^ s = η := fun k hk w hw ↦ by
    have hk_lt : k < s := equivBitIndices_lt_of_lt_two_pow hl hk
    rw [show 2 ^ s = 2 ^ k * 2 ^ (s - k) by rw [← pow_add, Nat.add_sub_of_le hk_lt.le],
      pow_mul, (hA_mem k hk w).mp hw, hc_top k hk]
  have hB_top : ∀ k ∈ Finset.equivBitIndices l, ∀ w ∈ B k, w ^ 2 ^ s = -η := fun k hk w hw ↦ by
    have hk_lt : k < s := equivBitIndices_lt_of_lt_two_pow hl hk
    rw [show 2 ^ s = 2 ^ k * 2 ^ (s - k) by rw [← pow_add, Nat.add_sub_of_le hk_lt.le],
      pow_mul, (hB_mem k hk w).mp hw, ← map_pow, hc_top k hk, pm_I_conj hη]
  have hW₀_disj : ∀ k ∈ Finset.equivBitIndices l, Disjoint W₀ (A k ∪ B k) := fun k hk ↦
    Finset.disjoint_left.mpr fun w hw0 hw1 ↦ by
      have h1 : w ^ 2 ^ (s + 1) = 1 := (hW₀_mem w).mp hw0
      have h2 : w ^ 2 ^ (s + 1) = -1 := by
        rw [pow_succ, pow_mul]
        rcases Finset.mem_union.mp hw1 with hA | hB
        · rw [hA_top k hk w hA, pm_I_sq hη]
        · rw [hB_top k hk w hB, neg_sq, pm_I_sq hη]
      rw [h1] at h2; norm_num at h2
  have hAB_disj : ∀ j ∈ Finset.equivBitIndices l, ∀ k ∈ Finset.equivBitIndices l,
      Disjoint (A j) (B k) := fun j hj k hk ↦
    Finset.disjoint_left.mpr fun w hwA hwB ↦
      eq_neg_pm_I_false hη ((hA_top j hj w hwA).symm.trans (hB_top k hk w hwB))
  have hAA_disj : ∀ j ∈ Finset.equivBitIndices l, ∀ k ∈ Finset.equivBitIndices l,
      j ≠ k → Disjoint (A j) (A k) := by
    intro j hj k hk hne
    wlog hlt : j < k generalizing j k
    · exact (this k hk j hj hne.symm (by omega)).symm
    refine Finset.disjoint_left.mpr fun w hwj hwk ↦ ?_
    have h1 : w ^ 2 ^ k = -c k := by
      rw [show 2 ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hlt.le],
        pow_mul, (hA_mem j hj w).mp hwj, hc_rel j hj k hk hlt]
    have h2 : c k = -c k := ((hA_mem k hk w).mp hwk).symm.trans h1
    have h3 : c k = 0 := by
      have : (2 : ℂ) * c k = 0 := by linear_combination h2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have := hc_norm k hk; rw [h3, norm_zero] at this; norm_num at this
  have hBB_disj : ∀ j ∈ Finset.equivBitIndices l, ∀ k ∈ Finset.equivBitIndices l,
      j ≠ k → Disjoint (B j) (B k) := by
    intro j hj k hk hne
    wlog hlt : j < k generalizing j k
    · exact (this k hk j hj hne.symm (by omega)).symm
    refine Finset.disjoint_left.mpr fun w hwj hwk ↦ ?_
    have h1 : w ^ 2 ^ k = -starRingEnd ℂ (c k) := by
      rw [show 2 ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hlt.le],
        pow_mul, (hB_mem j hj w).mp hwj, ← map_pow, hc_rel j hj k hk hlt, map_neg]
    have h2 : starRingEnd ℂ (c k) = -starRingEnd ℂ (c k) :=
      ((hB_mem k hk w).mp hwk).symm.trans h1
    have h3 : starRingEnd ℂ (c k) = 0 := by
      have : (2 : ℂ) * starRingEnd ℂ (c k) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have := hc_norm k hk; rw [← Complex.norm_conj, h3, norm_zero] at this; norm_num at this
  have hpair_disj : Set.PairwiseDisjoint (Finset.equivBitIndices l : Set ℕ) (fun k ↦ A k ∪ B k) :=
    fun j hj k hk hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hAA_disj j hj k hk hne, hAB_disj j hj k hk⟩,
        ⟨(hAB_disj k hk j hj).symm, hBB_disj j hj k hk hne⟩⟩
  have hZ_eq : Z = W₀ ∪ (Finset.equivBitIndices l).biUnion (fun k ↦ A k ∪ B k) := by
    ext w; rw [Finset.mem_union, Finset.mem_biUnion, hW₀_mem, hmem]
    constructor
    · rintro (h1 | ⟨k, hk, h2 | h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨k, hk, Finset.mem_union_left _ ((hA_mem k hk w).mpr h2)⟩
      · exact Or.inr ⟨k, hk, Finset.mem_union_right _ ((hB_mem k hk w).mpr h3)⟩
    · rintro (h1 | ⟨k, hk, h2⟩)
      · exact Or.inl h1
      · rcases Finset.mem_union.mp h2 with hA | hB
        · exact Or.inr ⟨k, hk, Or.inl ((hA_mem k hk w).mp hA)⟩
        · exact Or.inr ⟨k, hk, Or.inr ((hB_mem k hk w).mp hB)⟩
  have hdisj_top : Disjoint W₀ ((Finset.equivBitIndices l).biUnion (fun k ↦ A k ∪ B k)) :=
    Finset.disjoint_left.mpr fun w hw0 hw1 ↦ by
      obtain ⟨k, hk, hwk⟩ := Finset.mem_biUnion.mp hw1
      exact Finset.disjoint_left.mp (hW₀_disj k hk) hw0 hwk
  have hW₀_res := polynomial_X_pow_sub_C_prod_roots (M := 2 ^ (s + 1)) Nat.one_le_two_pow
    norm_one hW₀_mem
  have hAB_res : ∀ k ∈ Finset.equivBitIndices l,
      (A k ∪ B k).card = 2 * 2 ^ k ∧
      ∏ w ∈ A k ∪ B k, (Polynomial.X - Polynomial.C w) =
        (Polynomial.X ^ 2 ^ k - Polynomial.C (c k)) *
          (Polynomial.X ^ 2 ^ k - Polynomial.C (starRingEnd ℂ (c k))) := fun k hk ↦ by
    have hA_r := polynomial_X_pow_sub_C_prod_roots (M := 2 ^ k) Nat.one_le_two_pow
      (hc_norm k hk) (hA_mem k hk)
    have hB_r := polynomial_X_pow_sub_C_prod_roots (M := 2 ^ k) Nat.one_le_two_pow
      (by simp [hc_norm k hk]) (hB_mem k hk)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (hAB_disj k hk k hk), hA_r.1, hB_r.1]; ring
    · rw [Finset.prod_union (hAB_disj k hk k hk), hA_r.2, hB_r.2]
  have hsum_two : ∑ k ∈ Finset.equivBitIndices l, 2 ^ k = l :=
    Finset.equivBitIndices.symm_apply_apply l
  have hcard : Z.card = 2 ^ (s + 1) + 2 * l := by
    rw [hZ_eq, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hpair_disj,
      hW₀_res.1, Finset.sum_congr rfl fun k hk ↦ (hAB_res k hk).1, ← Finset.mul_sum, hsum_two]
  refine ⟨hcard, ?_⟩
  rw [hZ_eq, Finset.prod_union hdisj_top, Finset.prod_biUnion hpair_disj, hW₀_res.2, map_one]
  congr 1; exact Finset.prod_congr rfl fun k hk ↦ (hAB_res k hk).2

/-- Exact nodal polynomial factorization and cardinality of a Leja circle set. -/
theorem isLejaCircleSet_prod_eq {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z) :
    Z.card = 2 ^ (s + 1) + 2 * l ∧
    ∃ (η : ℂ) (c : ℕ → ℂ),
      (η = Complex.I ∨ η = -Complex.I) ∧
      (∀ k ∈ Finset.equivBitIndices l, ‖c k‖ = 1) ∧
      (∀ k ∈ Finset.equivBitIndices l, c k ^ 2 ^ (s - k) = η) ∧
      (∀ j ∈ Finset.equivBitIndices l, ∀ k ∈ Finset.equivBitIndices l,
        j < k → c j ^ 2 ^ (k - j) = -c k) ∧
      (∀ w : ℂ, w ∈ Z ↔
        w ^ 2 ^ (s + 1) = 1 ∨
        ∃ k ∈ Finset.equivBitIndices l, w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) ∧
      ∏ w ∈ Z, (Polynomial.X - Polynomial.C w) =
        (Polynomial.X ^ (2 ^ (s + 1)) - 1) *
          ∏ k ∈ Finset.equivBitIndices l,
            ((Polynomial.X ^ (2 ^ k) - Polynomial.C (c k)) *
              (Polynomial.X ^ (2 ^ k) - Polynomial.C (starRingEnd ℂ (c k)))) := by
  obtain ⟨hl, η, c, hη, hc_norm, hc_top, hc_rel, hmem⟩ := hZ
  obtain ⟨hcard, hprod⟩ := isLejaCircleSet_prod_eq_of_data hl hη hc_norm hc_top hc_rel hmem
  exact ⟨hcard, η, c, hη, hc_norm, hc_top, hc_rel, hmem, hprod⟩

/-- Cardinality of a Leja circle set at level `(s, l)`. -/
theorem isLejaCircleSet_card {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z) :
    Z.card = 2 ^ (s + 1) + 2 * l := (isLejaCircleSet_prod_eq hZ).1

/-- Cardinality of the real projection `Z.image Complex.re` of a Leja circle set. -/
theorem isLejaCircleSet_re_card {s l : ℕ} {Z : Finset ℂ} (hZ : IsLejaCircleSet s l Z) :
    (Z.image Complex.re).card = 2 ^ s + 1 + l := by
  have hZcard := card_unit_circle_preimage
    (Finset.mem_image.mpr ⟨1, isLejaCircleSet_one_mem hZ, by simp⟩)
    (Finset.mem_image.mpr ⟨-1, isLejaCircleSet_neg_one_mem hZ, by simp⟩)
    (fun _ hy ↦ isLejaCircleSet_re_mem_Icc hZ hy)
    (isLejaCircleSet_mem_iff_re hZ)
  have hcard := isLejaCircleSet_card hZ
  have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

/-- Symmetrizing a prefix of length `2^(r+1) + l` (`r ≥ 1`, `l < 2^r`) of a disk Leja
sequence produces a Leja circle set `IsLejaCircleSet r l Z`. -/
theorem isLejaCircleSet_of_isDiskLejaSeq {z : ℕ → ℂ} (hz : IsDiskLejaSeq z)
    {r l : ℕ} (hr : 1 ≤ r) (hl : l < 2 ^ r) :
    let Z := ((Finset.range (2 ^ (r + 1) + l)).image z) ∪
      ((Finset.range (2 ^ (r + 1) + l)).image fun k ↦ starRingEnd ℂ (z k))
    IsLejaCircleSet r l Z ∧
    Z.image Complex.re = (Finset.range (2 ^ (r + 1) + l)).image (fun k ↦ (z k).re) := by
  classical
  set n := 2 ^ (r + 1) + l
  set W := (Finset.range n).image z
  set Z := W ∪ (Finset.range n).image fun k ↦ starRingEnd ℂ (z k)
  have hre : Z.image Complex.re = (Finset.range n).image (fun k ↦ (z k).re) := by
    ext y; simp only [Z, W, Finset.mem_image, Finset.mem_union]
    refine ⟨?_, fun ⟨k, hk, hky⟩ ↦ ⟨z k, Or.inl ⟨k, hk, rfl⟩, hky⟩⟩
    rintro ⟨w, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩, rfl⟩
    · exact ⟨k, hk, rfl⟩
    · exact ⟨k, hk, Complex.conj_re _⟩
  refine ⟨?_, hre⟩
  obtain ⟨η, hη, hfirst, _⟩ := isDiskLejaSeq_block_half hz hr
  have hl_lt2 : l < 2 ^ (r + 1) := hl.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r))
  have hbits : Finset.equivBitIndices n = insert (r + 1) (Finset.equivBitIndices l) :=
    equivBitIndices_add_two_pow_of_lt hl_lt2
  have hr1_not : r + 1 ∉ Finset.equivBitIndices l := fun h ↦ by
    have := equivBitIndices_lt_of_lt_two_pow hl h; omega
  obtain ⟨c, hc_norm, hc_rel, hpoly, _⟩ :=
    isDiskLejaSeq_binary_carry_factorization hz (n := n) (by have := Nat.two_pow_pos (r + 1); omega)
  have hcr1 : c (r + 1) = 1 := by
    by_contra hne
    have hroots : ∀ w : ℂ, w ^ 2 ^ (r + 1) = 1 →
        (∏ k ∈ Finset.equivBitIndices l,
          (Polynomial.X ^ 2 ^ k - Polynomial.C (c k))).eval w = 0 := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ :=
        Finset.mem_image.mp ((isDiskLejaSeq_mem_image_two_pow_iff hz (r + 1) w).mpr hw)
      rw [Finset.mem_range] at hk
      have hev := congrArg (Polynomial.eval (z k)) hpoly
      rw [nodalPoly_eval, Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _),
        hbits, Finset.prod_insert hr1_not, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hw] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    set q : ℂ[X] := ∏ k ∈ Finset.equivBitIndices l, (Polynomial.X ^ 2 ^ k - Polynomial.C (c k))
    have hq_monic : q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ ↦
        Polynomial.monic_X_pow_sub_C _ (Nat.two_pow_pos k).ne'
    have hq_deg : q.natDegree = l := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦
        Polynomial.monic_X_pow_sub_C _ (Nat.two_pow_pos k).ne']
      simp
    have hq_ne : q ≠ 0 := hq_monic.ne_zero
    have hsub : (Finset.range (2 ^ (r + 1))).image z ⊆ q.roots.toFinset := fun w hw ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
      exact hroots w ((isDiskLejaSeq_mem_image_two_pow_iff hz (r + 1) w).mp hw)
    have hcard_le : ((Finset.range (2 ^ (r + 1))).image z).card ≤ l := by
      calc ((Finset.range (2 ^ (r + 1))).image z).card
          ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ = l := hq_deg
    rw [Finset.card_image_of_injective _ (isDiskLejaSeq_injective hz),
      Finset.card_range] at hcard_le
    omega
  have hW_mem : ∀ w : ℂ, w ∈ W ↔
      w ^ 2 ^ (r + 1) = 1 ∨ ∃ k ∈ Finset.equivBitIndices l, w ^ 2 ^ k = c k := fun w ↦ by
    have hev := congrArg (Polynomial.eval w) hpoly
    rw [nodalPoly_eval, hbits, Finset.prod_insert hr1_not, hcr1, map_one,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_prod] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    rw [show (w ∈ W) ↔ ∏ k ∈ Finset.range n, (w - z k) = 0 by
      rw [Finset.mem_image, Finset.prod_eq_zero_iff]
      exact ⟨fun ⟨k, hk, hkz⟩ ↦ ⟨k, hk, sub_eq_zero.mpr hkz.symm⟩,
        fun ⟨k, hk, hkz⟩ ↦ ⟨k, hk, (sub_eq_zero.mp hkz).symm⟩⟩,
      hev, mul_eq_zero, sub_eq_zero, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hc_top : ∀ k ∈ Finset.equivBitIndices l, c k ^ 2 ^ (r - k) = η := fun k hk ↦ by
    have hk_lt : k < r := equivBitIndices_lt_of_lt_two_pow hl hk
    have hck_norm : ‖c k‖ = 1 := hc_norm k (by rw [hbits]; exact Finset.mem_insert_of_mem hk)
    obtain ⟨w, _, hw⟩ := exists_pow_two_pow_eq k hck_norm
    have hwW : w ∈ W := (hW_mem w).mpr (Or.inr ⟨k, hk, hw⟩)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hwW
    rw [Finset.mem_range] at hi
    have hi_ge : 2 ^ (r + 1) ≤ i := by
      by_contra hlt; push Not at hlt
      have h1 : (z i) ^ 2 ^ (r + 1) = 1 :=
        (isDiskLejaSeq_mem_image_two_pow_iff hz (r + 1) (z i)).mp
          (Finset.mem_image_of_mem z (Finset.mem_range.mpr hlt))
      have h2 : (z i) ^ 2 ^ (r + 1) = -1 := by
        have hrel := hc_rel k (by rw [hbits]; exact Finset.mem_insert_of_mem hk)
          (r + 1) (by rw [hbits]; exact Finset.mem_insert_self _ _) (by omega)
        have hpow_eq : 2 ^ (r + 1) = 2 ^ k * 2 ^ (r + 1 - k) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow_eq, pow_mul, hw, hrel, hcr1]
      rw [h1] at h2; norm_num at h2
    have hpow := hfirst (i - 2 ^ (r + 1)) (by omega)
    rw [show 2 ^ (r + 1) + (i - 2 ^ (r + 1)) = i by omega] at hpow
    rw [← hw, ← pow_mul, ← pow_add, Nat.add_sub_of_le hk_lt.le, hpow]
  refine ⟨hl, η, c, hη,
    fun k hk ↦ hc_norm k (by rw [hbits]; exact Finset.mem_insert_of_mem hk),
    hc_top,
    fun j hj k hk hlt ↦ hc_rel j (by rw [hbits]; exact Finset.mem_insert_of_mem hj)
      k (by rw [hbits]; exact Finset.mem_insert_of_mem hk) hlt,
    fun w ↦ ?_⟩
  have hstar_mem : w ∈ (Finset.range n).image (fun k ↦ starRingEnd ℂ (z k)) ↔
      starRingEnd ℂ w ∈ W := by
    simp only [W, Finset.mem_image]
    exact ⟨fun ⟨k, hk, hkw⟩ ↦ ⟨k, hk, by rw [← hkw]; simp⟩,
      fun ⟨k, hk, hkw⟩ ↦ ⟨k, hk, by simpa using congrArg (starRingEnd ℂ) hkw⟩⟩
  rw [Finset.mem_union, hstar_mem, hW_mem, hW_mem]
  have hpow : ∀ m (a : ℂ), (starRingEnd ℂ w) ^ m = a ↔ w ^ m = starRingEnd ℂ a := fun m a ↦ by
    rw [← map_pow]
    exact ⟨fun h ↦ by simpa using congrArg (starRingEnd ℂ) h,
      fun h ↦ by simpa using congrArg (starRingEnd ℂ) h⟩
  simp only [hpow, map_one]
  constructor
  · rintro ((h | ⟨k, hk, h⟩) | (h | ⟨k, hk, h⟩))
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, Or.inl h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, Or.inr h⟩
  · rintro (h | ⟨k, hk, h | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨k, hk, h⟩)
    · exact Or.inr (Or.inr ⟨k, hk, h⟩)

/-- Data-level membership characterization of the $2^d$-th power image `Z.image (· ^ 2 ^ d)` for a
binary-carry circle set at offset `2 ^ d * l'`. -/
theorem isLejaCircleSet_mem_image_pow_two_of_data {s d l' : ℕ} {Z : Finset ℂ}
    (hd : d ≤ s) {c : ℕ → ℂ}
    (hc_norm : ∀ k ∈ Finset.equivBitIndices (2 ^ d * l'), ‖c k‖ = 1)
    (hmem : ∀ w : ℂ, w ∈ Z ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (2 ^ d * l'),
        w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) :
    ∀ u : ℂ, u ∈ Z.image (· ^ 2 ^ d) ↔
      u ^ 2 ^ (s - d + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices l',
        u ^ 2 ^ k = c (k + d) ∨ u ^ 2 ^ k = starRingEnd ℂ (c (k + d)) := by
  classical
  have hbits := equivBitIndices_mul_two_pow d l'
  intro u
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (hmem w).mp hw with h1 | ⟨j, hj, h2 | h3⟩
    · left; rw [← pow_mul, ← pow_add, show d + (s - d + 1) = s + 1 by omega]; exact h1
    · rw [hbits] at hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      right; exact ⟨k, hk, Or.inl (by rw [← pow_mul, ← pow_add, add_comm]; exact h2)⟩
    · rw [hbits] at hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      right; exact ⟨k, hk, Or.inr (by rw [← pow_mul, ← pow_add, add_comm]; exact h3)⟩
  · intro hu
    have hu_norm : ‖u‖ = 1 := by
      rcases hu with h1 | ⟨k, hk, h2 | h3⟩
      · exact norm_eq_one_of_pow_eq_norm_one Nat.one_le_two_pow h1 norm_one
      · exact norm_eq_one_of_pow_eq_norm_one Nat.one_le_two_pow h2
          (hc_norm (k + d) (by rw [hbits]; exact Finset.mem_image_of_mem _ hk))
      · exact norm_eq_one_of_pow_eq_norm_one Nat.one_le_two_pow h3
          (by simp [hc_norm (k + d) (by rw [hbits]; exact Finset.mem_image_of_mem _ hk)])
    obtain ⟨w, _, hwu⟩ := exists_pow_two_pow_eq d hu_norm
    refine ⟨w, (hmem w).mpr ?_, hwu⟩
    rcases hu with h1 | ⟨k, hk, h2 | h3⟩
    · left; rw [show 2 ^ (s + 1) = 2 ^ d * 2 ^ (s - d + 1) by
        rw [← pow_add, show d + (s - d + 1) = s + 1 by omega], pow_mul, hwu, h1]
    · right; refine ⟨k + d, by rw [hbits]; exact Finset.mem_image_of_mem _ hk, Or.inl ?_⟩
      rw [show 2 ^ (k + d) = 2 ^ d * 2 ^ k by rw [← pow_add, add_comm], pow_mul, hwu, h2]
    · right; refine ⟨k + d, by rw [hbits]; exact Finset.mem_image_of_mem _ hk, Or.inr ?_⟩
      rw [show 2 ^ (k + d) = 2 ^ d * 2 ^ k by rw [← pow_add, add_comm], pow_mul, hwu, h3]

/-- $2^d$-th power fiber reduction of a Leja circle set at offset `2^d * l'`. -/
theorem isLejaCircleSet_image_pow_two {s d l' : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet s (2 ^ d * l') Z) (hd : d ≤ s) :
    IsLejaCircleSet (s - d) l' (Z.image (· ^ 2 ^ d)) ∧
    ∀ w : ℂ, w ∈ Z ↔ w ^ 2 ^ d ∈ Z.image (· ^ 2 ^ d) := by
  classical
  obtain ⟨hl, η, c, hη, hc_norm, hc_top, hc_rel, hmem⟩ := hZ
  have hl' : l' < 2 ^ (s - d) := by
    have hmul : 2 ^ d * l' < 2 ^ d * 2 ^ (s - d) := by
      rwa [← pow_add, Nat.add_sub_of_le hd]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hbits := equivBitIndices_mul_two_pow d l'
  have hpow_eq := isLejaCircleSet_mem_image_pow_two_of_data hd hc_norm hmem
  refine ⟨⟨hl', η, fun k ↦ c (k + d), hη,
    fun k hk ↦ hc_norm (k + d) (by rw [hbits]; exact Finset.mem_image_of_mem _ hk),
    fun k hk ↦ by
      rw [show s - d - k = s - (k + d) by omega]
      exact hc_top (k + d) (by rw [hbits]; exact Finset.mem_image_of_mem _ hk),
    fun j hj k hk hlt ↦ by
      rw [show k - j = (k + d) - (j + d) by omega]
      exact hc_rel (j + d) (by rw [hbits]; exact Finset.mem_image_of_mem _ hj)
        (k + d) (by rw [hbits]; exact Finset.mem_image_of_mem _ hk) (by omega),
    hpow_eq⟩, fun w ↦ ?_⟩
  rw [hpow_eq, hmem]
  constructor
  · rintro (h1 | ⟨j, hj, h2 | h3⟩)
    · left; rw [← pow_mul, ← pow_add, show d + (s - d + 1) = s + 1 by omega]; exact h1
    · rw [hbits] at hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      right; exact ⟨k, hk, Or.inl (by rw [← pow_mul, ← pow_add, add_comm]; exact h2)⟩
    · rw [hbits] at hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      right; exact ⟨k, hk, Or.inr (by rw [← pow_mul, ← pow_add, add_comm]; exact h3)⟩
  · rintro (h1 | ⟨k, hk, h2 | h3⟩)
    · left; rw [← pow_mul, ← pow_add, show d + (s - d + 1) = s + 1 by omega] at h1; exact h1
    · right; refine ⟨k + d, by rw [hbits]; exact Finset.mem_image_of_mem _ hk, Or.inl ?_⟩
      rwa [← pow_mul, ← pow_add, add_comm] at h2
    · right; refine ⟨k + d, by rw [hbits]; exact Finset.mem_image_of_mem _ hk, Or.inr ?_⟩
      rwa [← pow_mul, ← pow_add, add_comm] at h3

/-- Data-level membership characterization after deleting the bit-`0` conjugate pair
`{c 0, star (c 0)}` from an odd-offset binary-carry circle set. -/
theorem isLejaCircleSet_mem_erase_bit_zero_of_data {s l : ℕ} {Z : Finset ℂ}
    (hl : Odd l) (hl_lt : l < 2 ^ s) {η : ℂ} {c : ℕ → ℂ}
    (hη : η = Complex.I ∨ η = -Complex.I)
    (hc_norm : ∀ k ∈ Finset.equivBitIndices l, ‖c k‖ = 1)
    (hc_top : ∀ k ∈ Finset.equivBitIndices l, c k ^ 2 ^ (s - k) = η)
    (hc_rel : ∀ j ∈ Finset.equivBitIndices l, ∀ k ∈ Finset.equivBitIndices l,
      j < k → c j ^ 2 ^ (k - j) = -c k)
    (hmem : ∀ w : ℂ, w ∈ Z ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices l, w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) :
    ∀ w : ℂ, w ∈ (Z.erase (c 0)).erase (starRingEnd ℂ (c 0)) ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (l - 1), w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k) := by
  classical
  obtain ⟨hins, h0_not⟩ := equivBitIndices_odd_eq_insert_zero hl
  have h0_mem : 0 ∈ Finset.equivBitIndices l := by rw [hins]; exact Finset.mem_insert_self _ _
  have hb_top : c 0 ^ 2 ^ s = η := by simpa using hc_top 0 h0_mem
  intro w
  simp only [Finset.mem_erase, hmem, hins, Finset.mem_insert]
  constructor
  · rintro ⟨hwsb, hwb, h1 | ⟨k, rfl | hk, h2 | h3⟩⟩
    · exact Or.inl h1
    · exfalso; exact hwb (by simpa using h2)
    · exfalso; exact hwsb (by simpa using h3)
    · exact Or.inr ⟨k, hk, Or.inl h2⟩
    · exact Or.inr ⟨k, hk, Or.inr h3⟩
  · rintro (h1 | ⟨k, hk, h2 | h3⟩)
    · refine ⟨fun hwsb ↦ ?_, fun hwb ↦ ?_, Or.inl h1⟩
      · rw [hwsb, pow_succ, pow_mul, ← map_pow, hb_top, pm_I_conj hη, neg_sq, pm_I_sq hη] at h1
        norm_num at h1
      · rw [hwb, pow_succ, pow_mul, hb_top, pm_I_sq hη] at h1; norm_num at h1
    · have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ h0_not (h0 ▸ hk)
      have hk_in : k ∈ Finset.equivBitIndices l := by rw [hins]; exact Finset.mem_insert_of_mem hk
      have hrel := hc_rel 0 h0_mem k hk_in hk0
      have hck_ne : c k ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm k hk_in]; exact one_ne_zero)
      refine ⟨fun hwsb ↦ ?_, fun hwb ↦ ?_, Or.inr ⟨k, Or.inr hk, Or.inl h2⟩⟩
      · have h1 : w ^ 2 ^ s = -η := by rw [hwsb, ← map_pow, hb_top, pm_I_conj hη]
        have hk_lt := equivBitIndices_lt_of_lt_two_pow hl_lt hk_in
        have h2' : w ^ 2 ^ s = η := by
          rw [show 2 ^ s = 2 ^ k * 2 ^ (s - k) by rw [← pow_add, Nat.add_sub_of_le hk_lt.le],
            pow_mul, h2, hc_top k hk_in]
        exact eq_neg_pm_I_false hη (h2'.symm.trans h1)
      · rw [hwb] at h2; simp only [Nat.sub_zero] at hrel
        have : (2 : ℂ) * c k = 0 := by linear_combination hrel - h2
        exact hck_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
    · have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ h0_not (h0 ▸ hk)
      have hk_in : k ∈ Finset.equivBitIndices l := by rw [hins]; exact Finset.mem_insert_of_mem hk
      have hrel := hc_rel 0 h0_mem k hk_in hk0
      have hck_ne : starRingEnd ℂ (c k) ≠ 0 := norm_ne_zero_iff.mp (by
        rw [Complex.norm_conj, hc_norm k hk_in]; exact one_ne_zero)
      refine ⟨fun hwsb ↦ ?_, fun hwb ↦ ?_, Or.inr ⟨k, Or.inr hk, Or.inr h3⟩⟩
      · rw [hwsb, ← map_pow] at h3; simp only [Nat.sub_zero] at hrel
        rw [hrel, map_neg] at h3
        have : (2 : ℂ) * starRingEnd ℂ (c k) = 0 := by linear_combination -h3
        exact hck_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
      · have h1 : w ^ 2 ^ s = η := by rw [hwb, hb_top]
        have hk_lt := equivBitIndices_lt_of_lt_two_pow hl_lt hk_in
        have h2' : w ^ 2 ^ s = -η := by
          rw [show 2 ^ s = 2 ^ k * 2 ^ (s - k) by rw [← pow_add, Nat.add_sub_of_le hk_lt.le],
            pow_mul, h3, ← map_pow, hc_top k hk_in, pm_I_conj hη]
        exact eq_neg_pm_I_false hη (h1.symm.trans h2')

/-- Deleting the leading conjugate pair `{b, star b}` at bit `0` from an odd-offset Leja circle
set `IsLejaCircleSet s l Z` yields a Leja circle set at `(s, l - 1)` with explicit carry relations
for `b`. -/
theorem isLejaCircleSet_erase_pair_of_odd {s l : ℕ} {Z : Finset ℂ}
    (hZ : IsLejaCircleSet s l Z) (hl : Odd l) :
    1 ≤ s ∧
    ∃ (η b : ℂ) (c : ℕ → ℂ),
      (η = Complex.I ∨ η = -Complex.I) ∧
      ‖b‖ = 1 ∧ b ∈ Z ∧ starRingEnd ℂ b ∈ Z ∧ b ≠ starRingEnd ℂ b ∧
      b ^ 2 ^ s = η ∧
      b.re ≠ 0 ∧
      b.re ∉ ((Z.erase b).erase (starRingEnd ℂ b)).image Complex.re ∧
      ((Z.erase b).erase (starRingEnd ℂ b)).image Complex.re = (Z.image Complex.re).erase b.re ∧
      (∀ k ∈ Finset.equivBitIndices (l - 1), ‖c k‖ = 1) ∧
      (∀ k ∈ Finset.equivBitIndices (l - 1), b ^ 2 ^ k = -c k) ∧
      (∀ k ∈ Finset.equivBitIndices (l - 1), c k ^ 2 ^ (s - k) = η) ∧
      (∀ j ∈ Finset.equivBitIndices (l - 1), ∀ k ∈ Finset.equivBitIndices (l - 1),
        j < k → c j ^ 2 ^ (k - j) = -c k) ∧
      (∀ w : ℂ, w ∈ (Z.erase b).erase (starRingEnd ℂ b) ↔
        w ^ 2 ^ (s + 1) = 1 ∨
        ∃ k ∈ Finset.equivBitIndices (l - 1),
          w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k)) ∧
      IsLejaCircleSet s (l - 1) ((Z.erase b).erase (starRingEnd ℂ b)) := by
  classical
  obtain ⟨hl_lt, η, c, hη, hc_norm, hc_top, hc_rel, hmem⟩ := hZ
  obtain ⟨hins, h0_not⟩ := equivBitIndices_odd_eq_insert_zero hl
  have h0_mem : 0 ∈ Finset.equivBitIndices l := by rw [hins]; exact Finset.mem_insert_self _ _
  have hs1 : 1 ≤ s := by have := equivBitIndices_lt_of_lt_two_pow hl_lt h0_mem; omega
  set b : ℂ := c 0
  have hb_norm : ‖b‖ = 1 := hc_norm 0 h0_mem
  have hb_top : b ^ 2 ^ s = η := by simpa [b] using hc_top 0 h0_mem
  have hb_mem : b ∈ Z := (hmem b).mpr (Or.inr ⟨0, h0_mem, Or.inl (by simp [b])⟩)
  have hsb_mem : starRingEnd ℂ b ∈ Z := (isLejaCircleSet_conj_mem_iff
    ⟨hl_lt, η, c, hη, hc_norm, hc_top, hc_rel, hmem⟩ b).mpr hb_mem
  have hb_ne_sb : b ≠ starRingEnd ℂ b := fun heq ↦ by
    have h1 : (starRingEnd ℂ b) ^ 2 ^ s = -η := by rw [← map_pow, hb_top, pm_I_conj hη]
    have h2 : η = -η := hb_top.symm.trans (by rw [heq, h1])
    exact eq_neg_pm_I_false hη h2
  have hb_re_ne : b.re ≠ 0 := fun h0 ↦ by
    have him : b.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq b
      rw [Complex.normSq_apply, hb_norm, h0] at this; nlinarith
    have hbI : b = Complex.I ∨ b = -Complex.I := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : b.im ^ 2 = (1 : ℝ) ^ 2) with h | h
      · exact Or.inl (Complex.ext (by simpa using h0) (by simpa using h))
      · exact Or.inr (Complex.ext (by simpa using h0) (by simpa using h))
    have hpow : b ^ 2 ^ s = (-1 : ℂ) ^ 2 ^ (s - 1) := by
      rw [show 2 ^ s = 2 * 2 ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs1], pow_mul]
      rcases hbI with h | h <;> simp [h, Complex.I_sq]
    rw [hb_top] at hpow
    rcases hη with rfl | rfl
    · have := congrArg Complex.im hpow
      have hreal : ((-1 : ℂ) ^ 2 ^ (s - 1)).im = 0 := by
        rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [Complex.I_im, hreal] at this; norm_num at this
    · have := congrArg Complex.im hpow
      have hreal : ((-1 : ℂ) ^ 2 ^ (s - 1)).im = 0 := by
        rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [Complex.neg_im, Complex.I_im, hreal] at this; norm_num at this
  set Zp := (Z.erase b).erase (starRingEnd ℂ b)
  have hZp_mem : ∀ w : ℂ, w ∈ Zp ↔
      w ^ 2 ^ (s + 1) = 1 ∨
      ∃ k ∈ Finset.equivBitIndices (l - 1),
        w ^ 2 ^ k = c k ∨ w ^ 2 ^ k = starRingEnd ℂ (c k) :=
    isLejaCircleSet_mem_erase_bit_zero_of_data hl hl_lt hη hc_norm hc_top hc_rel hmem
  have hZp_set : IsLejaCircleSet s (l - 1) Zp :=
    ⟨by omega, η, c, hη,
      fun k hk ↦ hc_norm k (by rw [hins]; exact Finset.mem_insert_of_mem hk),
      fun k hk ↦ hc_top k (by rw [hins]; exact Finset.mem_insert_of_mem hk),
      fun j hj k hk hlt ↦ hc_rel j (by rw [hins]; exact Finset.mem_insert_of_mem hj)
        k (by rw [hins]; exact Finset.mem_insert_of_mem hk) hlt,
      hZp_mem⟩
  have hbre_not : b.re ∉ Zp.image Complex.re := fun h ↦ by
    have hbZp : b ∈ Zp := (isLejaCircleSet_mem_iff_re hZp_set b).mpr ⟨hb_norm, h⟩
    simp [Zp] at hbZp
  have him_eq : Zp.image Complex.re = (Z.image Complex.re).erase b.re := by
    ext y; simp only [Finset.mem_image, Finset.mem_erase, Zp]
    constructor
    · rintro ⟨w, ⟨hwsb, hwb, hwZ⟩, rfl⟩
      refine ⟨fun hy ↦ ?_, w, hwZ, rfl⟩
      exact hbre_not (Finset.mem_image.mpr ⟨w, by simp [Zp, hwsb, hwb, hwZ], hy⟩)
    · rintro ⟨hne, w, hwZ, rfl⟩
      refine ⟨w, ⟨fun h ↦ hne (by rw [h, Complex.conj_re]), fun h ↦ hne (by rw [h]), hwZ⟩, rfl⟩
  refine ⟨hs1, η, b, c, hη, hb_norm, hb_mem, hsb_mem, hb_ne_sb, hb_top, hb_re_ne, hbre_not,
    him_eq,
    fun k hk ↦ hc_norm k (by rw [hins]; exact Finset.mem_insert_of_mem hk),
    fun k hk ↦ by
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ h0_not (h0 ▸ hk)
      simpa [b] using hc_rel 0 h0_mem k (by rw [hins]; exact Finset.mem_insert_of_mem hk) hk0,
    fun k hk ↦ hc_top k (by rw [hins]; exact Finset.mem_insert_of_mem hk),
    fun j hj k hk hlt ↦ hc_rel j (by rw [hins]; exact Finset.mem_insert_of_mem hj)
      k (by rw [hins]; exact Finset.mem_insert_of_mem hk) hlt,
    hZp_mem, hZp_set⟩


end Leja

end
