module

public import PaperLib.Analysis.Complex.ExpPoly.LinearIndep

/-!
# Complex Exponential Polynomials: Canonical Normalized Representation

This module establishes the existence and uniqueness of the canonical normalized representation
`Complex.expPolyCanonRepr` of a complex exponential polynomial (supported on exponent polynomials
vanishing at `0`) and develops the core API for exact exponential order (`Complex.exactExpOrder`),
top-order nonzero frequency sets (`Complex.expFreqSet`), degree-`q` multipliers
(`Complex.expMultiplier`), and conjugate frequency sets (`Complex.conjExpFreqSet`,
`Complex.conjExpFreqSetZero`).

## Main declarations

* `Complex.existsUnique_canonRepr_of_isExpPoly`: existence and uniqueness of the canonical
  normalized representation.
* `Complex.expPolyCanonRepr`: canonical `ℂ[X] →₀ ℂ[X]` representation (`0` outside `IsExpPoly`),
  together with support, evaluation, polynomial, and exponential lemmas.
* `Complex.exactExpOrder`: exact exponential order `q_f`, with order characterizations.
* `Complex.expFreqSet`, `Complex.expMultiplier`: top-order nonzero frequency set `Ω_q(f)` and
  multiplier functions `F_w`, with `Complex.sum_expMultiplier_mul_cexp`,
  `Complex.mem_expFreqSet_iff`, and `Complex.eq_zero_and_expFreqSet_eq_of_sum_eq`.
* `Complex.conjExpFreqSet`, `Complex.conjExpFreqSetZero`: conjugate frequency sets `W_q(f)` and
  `W_q^0(f)`.

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Polynomial Set

namespace Complex

private lemma exists_canonRepr_natDegree_le_of_isExpPolyOfOrderLe {q : ℕ} {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) :
    ∃ R : ℂ[X] →₀ ℂ[X], (∀ Q ∈ R.support, Q.eval 0 = 0 ∧ Q.natDegree ≤ q) ∧
      ∀ z : ℂ, f z = ∑ Q ∈ R.support, (R Q).eval z * Complex.exp (Q.eval z) := by
  classical
  obtain ⟨s, P, hs_deg, hf_eq⟩ := isExpPolyOfOrderLe_iff_exists_finset.mp hf
  let R : ℂ[X] →₀ ℂ[X] := ∑ Q ∈ s,
    Finsupp.single (Q - Polynomial.C (Q.eval 0)) (Polynomial.C (Complex.exp (Q.eval 0)) * P Q)
  refine ⟨R, fun Q₀ hQ₀ ↦ ?_, fun z ↦ ?_⟩
  · have hsupp := Finsupp.support_finsetSum (f := fun Q ↦ Finsupp.single
      (Q - Polynomial.C (Q.eval 0)) (Polynomial.C (Complex.exp (Q.eval 0)) * P Q)) (s := s) hQ₀
    obtain ⟨Q, hQs, hQ_single⟩ := Finset.mem_biUnion.mp hsupp
    have hQ₀_eq : Q₀ = Q - Polynomial.C (Q.eval 0) :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hQ_single)
    rw [hQ₀_eq]
    refine ⟨by simp, ?_⟩
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hCn : (Polynomial.C (Q.eval 0)).coeff n = 0 := by
      rw [Polynomial.coeff_C]
      exact ite_eq_right (by omega)
    have hQn : Q.coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hs_deg Q hQs).trans_lt hn)
    simp [hQn, hCn]
  · rw [hf_eq z]
    change _ = R.sum fun Q₀ A ↦ A.eval z * Complex.exp (Q₀.eval z)
    rw [Finsupp.sum_finsetSum _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
    rw [mul_right_comm, ← Complex.exp_add, add_sub_cancel, mul_comm]

/-- Every complex exponential polynomial admits a unique normalized finitely supported
representation `R : ℂ[X] →₀ ℂ[X]` whose support consists of polynomials vanishing at `0`. -/
theorem existsUnique_canonRepr_of_isExpPoly {f : ℂ → ℂ} (hf : IsExpPoly f) :
    ∃! R : ℂ[X] →₀ ℂ[X], (∀ Q ∈ R.support, Q.eval 0 = 0) ∧
      ∀ z : ℂ, f z = ∑ Q ∈ R.support, (R Q).eval z * Complex.exp (Q.eval z) := by
  classical
  obtain ⟨q, hfq⟩ := (isExpPoly_def f).mp hf
  obtain ⟨R, hR_prop, hR_sum⟩ := exists_canonRepr_natDegree_le_of_isExpPolyOfOrderLe hfq
  refine ⟨R, ⟨fun Q hQ ↦ (hR_prop Q hQ).1, hR_sum⟩, fun R' ⟨hR'0, hR'sum⟩ ↦ ?_⟩
  let S : Finset ℂ[X] := R'.support ∪ R.support
  have hS0 : ∀ Q ∈ S, Q.eval 0 = 0 := fun Q hQ ↦ by
    rcases Finset.mem_union.mp hQ with hQ' | hQ
    · exact hR'0 Q hQ'
    · exact (hR_prop Q hQ).1
  have hdiff : ∀ z : ℂ, ∑ Q ∈ S, (R' Q - R Q).eval z * Complex.exp (Q.eval z) = 0 := fun z ↦ by
    have h1 : ∑ Q ∈ S, (R' Q).eval z * Complex.exp (Q.eval z) = f z := by
      rw [← Finset.sum_subset Finset.subset_union_left
        (fun Q _ hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot]), ← hR'sum z]
    have h2 : ∑ Q ∈ S, (R Q).eval z * Complex.exp (Q.eval z) = f z := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun Q _ hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot]), ← hR_sum z]
    calc ∑ Q ∈ S, (R' Q - R Q).eval z * Complex.exp (Q.eval z)
        = (∑ Q ∈ S, (R' Q).eval z * Complex.exp (Q.eval z)) -
            ∑ Q ∈ S, (R Q).eval z * Complex.exp (Q.eval z) := by
          simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
      _ = f z - f z := by rw [h1, h2]
      _ = 0 := sub_self _
  have hzero := eq_zero_of_sum_eval_mul_cexp_eq_zero hS0 hdiff
  refine Finsupp.ext fun Q ↦ ?_
  by_cases hQ : Q ∈ S
  · exact sub_eq_zero.mp (hzero Q hQ)
  · have h1 : R' Q = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hQ (Finset.mem_union_left _ h)
    have h2 : R Q = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hQ (Finset.mem_union_right _ h)
    rw [h1, h2]

/-- Canonical normalized representation `R_f : ℂ[X] →₀ ℂ[X]` of a complex exponential
polynomial `f` (returning `0` when `¬ IsExpPoly f`). -/
noncomputable def expPolyCanonRepr (f : ℂ → ℂ) : ℂ[X] →₀ ℂ[X] := by
  classical
  exact if hf : IsExpPoly f then (existsUnique_canonRepr_of_isExpPoly hf).choose else 0

/-- Definitional expansion of `Complex.expPolyCanonRepr`. -/
theorem expPolyCanonRepr_def (f : ℂ → ℂ) :
    expPolyCanonRepr f =
      by classical exact if hf : IsExpPoly f then (existsUnique_canonRepr_of_isExpPoly hf).choose
        else 0 := rfl

/-- Outside `IsExpPoly`, `Complex.expPolyCanonRepr f` is `0`. -/
@[simp, grind =]
theorem expPolyCanonRepr_eq_zero_of_not_isExpPoly {f : ℂ → ℂ} (hf : ¬ IsExpPoly f) :
    expPolyCanonRepr f = 0 := by
  classical
  rw [expPolyCanonRepr_def, dite_eq_right hf]

/-- Every polynomial in the support of `Complex.expPolyCanonRepr f` vanishes at `0`. -/
theorem eval_zero_of_mem_support_expPolyCanonRepr {f : ℂ → ℂ} {Q : ℂ[X]}
    (hQ : Q ∈ (expPolyCanonRepr f).support) : Q.eval 0 = 0 := by
  classical
  by_cases hf : IsExpPoly f
  · have hspec := (existsUnique_canonRepr_of_isExpPoly hf).choose_spec.1
    rw [expPolyCanonRepr_def, dite_eq_left hf] at hQ
    exact hspec.1 Q hQ
  · simp [hf] at hQ

/-- Pointwise expansion of an exponential polynomial `f` via `Complex.expPolyCanonRepr f`. -/
theorem sum_expPolyCanonRepr {f : ℂ → ℂ} (hf : IsExpPoly f) (z : ℂ) :
    ∑ Q ∈ (expPolyCanonRepr f).support,
      (expPolyCanonRepr f Q).eval z * Complex.exp (Q.eval z) = f z := by
  classical
  have hspec := (existsUnique_canonRepr_of_isExpPoly hf).choose_spec.1
  rw [expPolyCanonRepr_def, dite_eq_left hf]
  exact (hspec.2 z).symm

/-- Uniqueness characterization of `Complex.expPolyCanonRepr`: any normalized representation
`R : ℂ[X] →₀ ℂ[X]` of `f` equals `expPolyCanonRepr f`. -/
theorem expPolyCanonRepr_eq_of_sum_eq {f : ℂ → ℂ} {R : ℂ[X] →₀ ℂ[X]}
    (hR0 : ∀ Q ∈ R.support, Q.eval 0 = 0)
    (hf : ∀ z : ℂ, f z = ∑ Q ∈ R.support, (R Q).eval z * Complex.exp (Q.eval z)) :
    expPolyCanonRepr f = R := by
  classical
  have hf_ep : IsExpPoly f := (isExpPoly_def f).mpr ⟨R.support.sup Polynomial.natDegree,
    isExpPolyOfOrderLe_iff_exists_finset.mpr
      ⟨R.support, R, fun Q hQ ↦ Finset.le_sup hQ, hf⟩⟩
  rw [expPolyCanonRepr_def, dite_eq_left hf_ep]
  exact ((existsUnique_canonRepr_of_isExpPoly hf_ep).choose_spec.2 R ⟨hR0, hf⟩).symm

/-- Canonical representation of the zero function is `0`. -/
@[simp, grind =]
theorem expPolyCanonRepr_zero : expPolyCanonRepr 0 = 0 :=
  expPolyCanonRepr_eq_of_sum_eq (by simp) (fun _ ↦ by simp)

/-- For `f ∈ Exp_q`, every exponent polynomial in `(expPolyCanonRepr f).support` has
`natDegree ≤ q`. -/
theorem natDegree_le_of_mem_support_expPolyCanonRepr {q : ℕ} {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) {Q : ℂ[X]} (hQ : Q ∈ (expPolyCanonRepr f).support) :
    Q.natDegree ≤ q := by
  obtain ⟨R, hR_prop, hR_sum⟩ := exists_canonRepr_natDegree_le_of_isExpPolyOfOrderLe hf
  rw [expPolyCanonRepr_eq_of_sum_eq (fun T hT ↦ (hR_prop T hT).1) hR_sum] at hQ
  exact (hR_prop Q hQ).2

/-- Order characterization via canonical support: for `IsExpPoly f`, `IsExpPolyOfOrderLe q f` holds
iff every `Q ∈ (expPolyCanonRepr f).support` has `Q.natDegree ≤ q`. -/
theorem isExpPolyOfOrderLe_iff_forall_natDegree_le {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPoly f) :
    IsExpPolyOfOrderLe q f ↔ ∀ Q ∈ (expPolyCanonRepr f).support, Q.natDegree ≤ q :=
  ⟨fun hfq _ hQ ↦ natDegree_le_of_mem_support_expPolyCanonRepr hfq hQ, fun hdeg ↦
    isExpPolyOfOrderLe_iff_exists_finset.mpr
      ⟨(expPolyCanonRepr f).support, expPolyCanonRepr f, hdeg,
        fun z ↦ (sum_expPolyCanonRepr hf z).symm⟩⟩

/-- Canonical representation of a polynomial `P.eval`. -/
theorem expPolyCanonRepr_polynomial_eval (P : ℂ[X]) :
    expPolyCanonRepr P.eval = Finsupp.single 0 P := by
  refine expPolyCanonRepr_eq_of_sum_eq (fun Q hQ ↦ ?_) (fun z ↦ ?_)
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hQ)]
    simp
  · by_cases hP : P = 0
    · simp [hP]
    · simp [Finsupp.support_single _ hP]

/-- Canonical representation of `z ↦ Complex.exp (Q.eval z)`. -/
theorem expPolyCanonRepr_cexp_eval (Q : ℂ[X]) :
    expPolyCanonRepr (fun z ↦ Complex.exp (Q.eval z)) =
      Finsupp.single (Q - Polynomial.C (Q.eval 0)) (Polynomial.C (Complex.exp (Q.eval 0))) := by
  refine expPolyCanonRepr_eq_of_sum_eq (fun T hT ↦ ?_) (fun z ↦ ?_)
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hT)]
    simp
  · have hne : Polynomial.C (Complex.exp (Q.eval 0)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Complex.exp_ne_zero _)
    rw [Finsupp.support_single _ hne, Finset.sum_singleton, Finsupp.single_eq_same,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_C, ← Complex.exp_add]
    congr 1
    ring

/-- Exact exponential order `q_f` of a complex exponential polynomial `f`, defined as the supremum
of `Q.natDegree` over `(expPolyCanonRepr f).support` (`0` when `¬ IsExpPoly f` or `f = 0`). -/
noncomputable def exactExpOrder (f : ℂ → ℂ) : ℕ :=
  (expPolyCanonRepr f).support.sup Polynomial.natDegree

/-- Definitional expansion of `Complex.exactExpOrder`. -/
theorem exactExpOrder_def (f : ℂ → ℂ) :
    exactExpOrder f = (expPolyCanonRepr f).support.sup Polynomial.natDegree := rfl

/-- Outside `IsExpPoly`, `Complex.exactExpOrder f = 0`. -/
@[simp, grind =]
theorem exactExpOrder_eq_zero_of_not_isExpPoly {f : ℂ → ℂ} (hf : ¬ IsExpPoly f) :
    exactExpOrder f = 0 := by
  simp [exactExpOrder_def, hf]

/-- The exact exponential order of `0` is `0`. -/
@[simp, grind =]
theorem exactExpOrder_zero : exactExpOrder 0 = 0 := by
  simp [exactExpOrder_def]

/-- Every exponential polynomial `f` satisfies `IsExpPolyOfOrderLe (exactExpOrder f) f`. -/
theorem isExpPolyOfOrderLe_exactExpOrder {f : ℂ → ℂ} (hf : IsExpPoly f) :
    IsExpPolyOfOrderLe (exactExpOrder f) f :=
  (isExpPolyOfOrderLe_iff_forall_natDegree_le hf).mpr fun _ hQ ↦ Finset.le_sup hQ

/-- For `IsExpPoly f`, `exactExpOrder f ≤ q` iff `IsExpPolyOfOrderLe q f`. -/
theorem exactExpOrder_le_iff {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPoly f) :
    exactExpOrder f ≤ q ↔ IsExpPolyOfOrderLe q f := by
  rw [exactExpOrder_def, Finset.sup_le_iff, isExpPolyOfOrderLe_iff_forall_natDegree_le hf]

/-- Any order bound `IsExpPolyOfOrderLe q f` gives `exactExpOrder f ≤ q`. -/
theorem exactExpOrder_le_of_isExpPolyOfOrderLe {q : ℕ} {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) : exactExpOrder f ≤ q :=
  (exactExpOrder_le_iff hf.isExpPoly).mpr hf

/-- For `IsExpPoly f`, `exactExpOrder f = 0` iff `f` is a polynomial. -/
theorem exactExpOrder_eq_zero_iff {f : ℂ → ℂ} (hf : IsExpPoly f) :
    exactExpOrder f = 0 ↔ ∃ P : ℂ[X], f = P.eval := by
  rw [← Nat.le_zero, exactExpOrder_le_iff hf, isExpPolyOfOrderLe_zero_iff_exists_polynomial]

/-- A polynomial has exact exponential order `0`. -/
@[simp]
theorem exactExpOrder_polynomial_eval (P : ℂ[X]) : exactExpOrder P.eval = 0 :=
  Nat.le_zero.mp (exactExpOrder_le_of_isExpPolyOfOrderLe (isExpPolyOfOrderLe_polynomial_eval 0 P))

/-- Exact exponential order of `z ↦ Complex.exp (Q.eval z)` is `Q.natDegree`. -/
@[simp]
theorem exactExpOrder_cexp_eval (Q : ℂ[X]) :
    exactExpOrder (fun z ↦ Complex.exp (Q.eval z)) = Q.natDegree := by
  have hne : Polynomial.C (Complex.exp (Q.eval 0)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Complex.exp_ne_zero _)
  rw [exactExpOrder_def, expPolyCanonRepr_cexp_eval, Finsupp.support_single _ hne,
    Finset.sup_singleton]
  rcases eq_or_ne Q.natDegree 0 with h0 | hpos
  · nth_rw 2 [Polynomial.eq_C_of_natDegree_eq_zero h0]
    simp [h0]
  · exact Polynomial.natDegree_sub_C

/-- The nonzero degree-`q` frequency set `Ω_q(f)` of a complex exponential polynomial. -/
noncomputable def expFreqSet (q : ℕ) (f : ℂ → ℂ) : Finset ℂ :=
  ((expPolyCanonRepr f).support.image fun Q ↦ Q.coeff q).erase 0

/-- Definitional expansion of `Complex.expFreqSet`. -/
theorem expFreqSet_def (q : ℕ) (f : ℂ → ℂ) :
    expFreqSet q f = ((expPolyCanonRepr f).support.image fun Q ↦ Q.coeff q).erase 0 := rfl

/-- Outside `IsExpPoly`, `Complex.expFreqSet q f` is empty. -/
@[simp, grind =]
theorem expFreqSet_eq_empty_of_not_isExpPoly (q : ℕ) {f : ℂ → ℂ} (hf : ¬ IsExpPoly f) :
    expFreqSet q f = ∅ := by
  simp [expFreqSet_def, hf]

/-- The degree-`q` frequency set of `0` is empty. -/
@[simp, grind =]
theorem expFreqSet_zero (q : ℕ) : expFreqSet q 0 = ∅ := by
  simp [expFreqSet_def]

/-- `0` never belongs to `Complex.expFreqSet q f`. -/
@[simp]
theorem zero_notMem_expFreqSet (q : ℕ) (f : ℂ → ℂ) : (0 : ℂ) ∉ expFreqSet q f :=
  Finset.notMem_erase 0 _

/-- If `1 ≤ q` and `IsExpPolyOfOrderLe (q - 1) f`, then `expFreqSet q f = ∅`. -/
theorem expFreqSet_eq_empty_of_isExpPolyOfOrderLe_pred {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe (q - 1) f) : expFreqSet q f = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have hne : w ≠ 0 := Finset.ne_of_mem_erase hw
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hw)
  have hdeg := natDegree_le_of_mem_support_expPolyCanonRepr hf hQ
  have hlt : Q.natDegree < q := by omega
  exact hne (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)

/-- If `IsExpPolyOfOrderLe 0 f`, then `expFreqSet 0 f = ∅`. -/
theorem expFreqSet_zero_of_isExpPolyOfOrderLe {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe 0 f) :
    expFreqSet 0 f = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have hne : w ≠ 0 := Finset.ne_of_mem_erase hw
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hw)
  have hdeg0 : Q.natDegree = 0 :=
    Nat.le_zero.mp (natDegree_le_of_mem_support_expPolyCanonRepr hf hQ)
  have hQ0 := eval_zero_of_mem_support_expPolyCanonRepr hQ
  rw [← Polynomial.coeff_zero_eq_eval_zero] at hQ0
  exact hne hQ0

/-- The degree-`q` exponential multiplier `F_w(z)` associated to frequency `w : ℂ`. -/
noncomputable def expMultiplier (q : ℕ) (f : ℂ → ℂ) (w z : ℂ) : ℂ :=
  ∑ Q ∈ (expPolyCanonRepr f).support.filter (fun Q ↦ Q.coeff q = w),
    (expPolyCanonRepr f Q).eval z *
      Complex.exp ((Q - Polynomial.C w * Polynomial.X ^ q).eval z)

/-- Definitional expansion of `Complex.expMultiplier`. -/
theorem expMultiplier_def (q : ℕ) (f : ℂ → ℂ) (w z : ℂ) :
    expMultiplier q f w z =
      ∑ Q ∈ (expPolyCanonRepr f).support.filter (fun Q ↦ Q.coeff q = w),
        (expPolyCanonRepr f Q).eval z *
          Complex.exp ((Q - Polynomial.C w * Polynomial.X ^ q).eval z) := rfl

/-- Outside `IsExpPoly`, `Complex.expMultiplier q f w` vanishes identically. -/
@[simp, grind =]
theorem expMultiplier_eq_zero_of_not_isExpPoly (q : ℕ) {f : ℂ → ℂ} (hf : ¬ IsExpPoly f)
    (w : ℂ) : expMultiplier q f w = 0 := by
  ext z
  simp [expMultiplier_def, hf]

/-- The degree-`q` multiplier of `0` vanishes identically. -/
@[simp, grind =]
theorem expMultiplier_zero (q : ℕ) (w : ℂ) : expMultiplier q 0 w = 0 := by
  ext z
  simp [expMultiplier_def]

/-- For `1 ≤ q` and `f ∈ Exp_q`, every multiplier `expMultiplier q f w` lies in `Exp_{q - 1}`. -/
theorem isExpPolyOfOrderLe_expMultiplier {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (w : ℂ) :
    IsExpPolyOfOrderLe (q - 1) (expMultiplier q f w) := by
  change IsExpPolyOfOrderLe (q - 1) fun z ↦
    ∑ Q ∈ (expPolyCanonRepr f).support.filter (fun Q ↦ Q.coeff q = w),
      (expPolyCanonRepr f Q).eval z *
        Complex.exp ((Q - Polynomial.C w * Polynomial.X ^ q).eval z)
  refine IsExpPolyOfOrderLe.sum fun Q hQ ↦ ?_
  have hQR : Q ∈ (expPolyCanonRepr f).support := (Finset.mem_filter.mp hQ).1
  have hQw : Q.coeff q = w := (Finset.mem_filter.mp hQ).2
  have hQdeg := natDegree_le_of_mem_support_expPolyCanonRepr hf hQR
  have hdeg : (Q - Polynomial.C w * Polynomial.X ^ q).natDegree ≤ q - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    have hnq : q ≤ n := by omega
    rcases eq_or_lt_of_le hnq with rfl | hgt
    · simp [hQw]
    · have hQn : Q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt hgt)
      simp [hQn, hgt.ne']
  exact (isExpPolyOfOrderLe_polynomial_eval (q - 1) _).mul (isExpPolyOfOrderLe_cexp_eval hdeg)

/-- Normalized degree-`q` decomposition identity: for any `IsExpPoly f` and `q : ℕ`,
`f z = expMultiplier q f 0 z + ∑ w ∈ expFreqSet q f, expMultiplier q f w z * exp (w * z ^ q)`. -/
theorem sum_expMultiplier_mul_cexp (q : ℕ) {f : ℂ → ℂ} (hf : IsExpPoly f) (z : ℂ) :
    expMultiplier q f 0 z +
      ∑ w ∈ expFreqSet q f, expMultiplier q f w z * Complex.exp (w * z ^ q) = f z := by
  let R := expPolyCanonRepr f
  let Wall : Finset ℂ := R.support.image fun Q ↦ Q.coeff q
  have hfib : ∑ w ∈ Wall, ∑ Q ∈ R.support.filter (fun Q ↦ Q.coeff q = w),
      (R Q).eval z * Complex.exp (Q.eval z) = f z := by
    rw [Finset.sum_fiberwise_of_maps_to (fun Q hQ ↦ Finset.mem_image_of_mem _ hQ)
      (fun Q ↦ (R Q).eval z * Complex.exp (Q.eval z))]
    exact sum_expPolyCanonRepr hf z
  have hterm : ∀ w : ℂ, expMultiplier q f w z * Complex.exp (w * z ^ q) =
      ∑ Q ∈ R.support.filter (fun Q ↦ Q.coeff q = w),
        (R Q).eval z * Complex.exp (Q.eval z) := fun w ↦ by
    rw [expMultiplier_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  rw [← hfib]
  have h0_split : ∑ w ∈ Wall, ∑ Q ∈ R.support.filter (fun Q ↦ Q.coeff q = w),
      (R Q).eval z * Complex.exp (Q.eval z) =
      (∑ Q ∈ R.support.filter (fun Q ↦ Q.coeff q = 0),
        (R Q).eval z * Complex.exp (Q.eval z)) +
      ∑ w ∈ Wall.erase 0, ∑ Q ∈ R.support.filter (fun Q ↦ Q.coeff q = w),
        (R Q).eval z * Complex.exp (Q.eval z) := by
    by_cases h0 : (0 : ℂ) ∈ Wall
    · exact (Finset.add_sum_erase Wall _ h0).symm
    · have hfilt0 : R.support.filter (fun Q ↦ Q.coeff q = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Q hQ
        have hQR := (Finset.mem_filter.mp hQ).1
        have hQ0 := (Finset.mem_filter.mp hQ).2
        exact h0 (Finset.mem_image.mpr ⟨Q, hQR, hQ0⟩)
      rw [hfilt0, Finset.sum_empty, zero_add, Finset.erase_eq_of_notMem h0]
  rw [h0_split]
  have h0_eq : expMultiplier q f 0 z =
      ∑ Q ∈ R.support.filter (fun Q ↦ Q.coeff q = 0),
        (R Q).eval z * Complex.exp (Q.eval z) := by
    simp [expMultiplier_def, R]
  rw [h0_eq]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ hterm w

/-- Frequency membership characterization: for `1 ≤ q`, `w ∈ expFreqSet q f` if and only if
`w ≠ 0` and `expMultiplier q f w ≠ 0`. -/
theorem mem_expFreqSet_iff {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} {w : ℂ} :
    w ∈ expFreqSet q f ↔ w ≠ 0 ∧ expMultiplier q f w ≠ 0 := by
  constructor
  · intro hw
    have hw_ne : w ≠ 0 := Finset.ne_of_mem_erase hw
    refine ⟨hw_ne, fun h0 ↦ ?_⟩
    obtain ⟨Q₀, hQ₀, hQ₀w⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hw)
    let R := expPolyCanonRepr f
    let Sw : Finset ℂ[X] := R.support.filter (fun Q ↦ Q.coeff q = w)
    let shift : ℂ[X] → ℂ[X] := fun Q ↦ Q - Polynomial.C w * Polynomial.X ^ q
    have hshift_inj : Function.Injective shift := fun Q₁ Q₂ h ↦ by
      have h' := congrArg (· + Polynomial.C w * Polynomial.X ^ q) h
      dsimp only [shift] at h'
      rwa [sub_add_cancel, sub_add_cancel] at h'
    let S' : Finset ℂ[X] := Sw.image shift
    have hS'0 : ∀ T ∈ S', T.eval 0 = 0 := fun T hT ↦ by
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hT
      have hQR := (Finset.mem_filter.mp hQ).1
      simp [shift, eval_zero_of_mem_support_expPolyCanonRepr hQR, show q ≠ 0 by omega]
    let P' : ℂ[X] → ℂ[X] := fun T ↦ R (T + Polynomial.C w * Polynomial.X ^ q)
    have hsum0 : ∀ z : ℂ, ∑ T ∈ S', (P' T).eval z * Complex.exp (T.eval z) = 0 := fun z ↦ by
      rw [Finset.sum_image (fun Q₁ _ Q₂ _ h ↦ hshift_inj h)]
      have heq : ∑ Q ∈ Sw, (P' (shift Q)).eval z * Complex.exp ((shift Q).eval z) =
          expMultiplier q f w z := by
        rw [expMultiplier_def]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        simp only [P', shift, sub_add_cancel]
        rfl
      rw [heq, h0, Pi.zero_apply]
    have hzero := eq_zero_of_sum_eval_mul_cexp_eq_zero hS'0 hsum0
    have hQ₀_Sw : Q₀ ∈ Sw := Finset.mem_filter.mpr ⟨hQ₀, hQ₀w⟩
    have hRQ₀ := hzero (shift Q₀) (Finset.mem_image_of_mem shift hQ₀_Sw)
    have hR0 : R Q₀ = 0 := by simpa [P', shift] using hRQ₀
    exact (Finsupp.mem_support_iff.mp hQ₀) hR0
  · rintro ⟨hw_ne, hM_ne⟩
    refine Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_image.mpr ?_⟩
    by_contra! hnot
    apply hM_ne
    ext z
    rw [expMultiplier_def, Pi.zero_apply]
    have hfilt : (expPolyCanonRepr f).support.filter (fun Q ↦ Q.coeff q = w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Q hQ
      exact hnot Q (Finset.mem_filter.mp hQ).1 (Finset.mem_filter.mp hQ).2
    rw [hfilt, Finset.sum_empty]

/-- For `IsExpPolyOfOrderLe q f`, `exactExpOrder f = q` iff `q = 0 ∨ (expFreqSet q f).Nonempty`. -/
theorem exactExpOrder_eq_iff {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    exactExpOrder f = q ↔ q = 0 ∨ (expFreqSet q f).Nonempty := by
  have hle : exactExpOrder f ≤ q := exactExpOrder_le_of_isExpPolyOfOrderLe hf
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [Nat.le_zero.mp hle]
  · constructor
    · intro heq
      right
      have hpos : 0 < exactExpOrder f := by omega
      have hne_supp : (expPolyCanonRepr f).support.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        simp [exactExpOrder_def, hem] at hpos
      obtain ⟨Q, hQ, hQdeg⟩ := Finset.exists_mem_eq_sup' hne_supp Polynomial.natDegree
      have hQ_eq : Q.natDegree = q := by
        rw [← heq, exactExpOrder_def, ← Finset.sup'_eq_sup hne_supp]
        exact hQdeg.symm
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hq0 (by subst h0; simpa using hQ_eq.symm)
      refine ⟨Q.coeff q, Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ hQ⟩⟩
      simpa [← hQ_eq] using Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    · rintro (rfl | ⟨w, hw⟩)
      · exact absurd rfl hq0
      · have hw_ne : w ≠ 0 := Finset.ne_of_mem_erase hw
        obtain ⟨Q, hQ, hQw⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hw)
        have hq_le_Q : q ≤ Q.natDegree := by
          by_contra! hlt
          exact hw_ne (hQw ▸ Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
        exact le_antisymm hle (hq_le_Q.trans (Finset.le_sup hQ))

/-- Every exponential polynomial of exact order `≥ 1` has a nonempty top frequency set. -/
theorem expFreqSet_nonempty_of_exactExpOrder {f : ℂ → ℂ} (hf : IsExpPoly f)
    (hq : 1 ≤ exactExpOrder f) : (expFreqSet (exactExpOrder f) f).Nonempty := by
  have h := (exactExpOrder_eq_iff (isExpPolyOfOrderLe_exactExpOrder hf)).mp rfl
  exact h.resolve_left (by omega)

/-- Uniqueness of normalized degree-`q` representation: if `1 ≤ q`, `0 ∉ W`, `F₀` and `F w`
(`w ∈ W`) are nonzero exponential polynomials of order `≤ q - 1` representing `f`, then
`IsExpPolyOfOrderLe q f`, `expFreqSet q f = W`, `expMultiplier q f 0 = F₀`,
`expMultiplier q f w = F w` for `w ∈ W`, and `expMultiplier q f w = 0` outside `insert 0 W`. -/
theorem eq_zero_and_expFreqSet_eq_of_sum_eq {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} {W : Finset ℂ}
    (hW0 : (0 : ℂ) ∉ W) {F₀ : ℂ → ℂ} {F : ℂ → ℂ → ℂ}
    (hF₀ : IsExpPolyOfOrderLe (q - 1) F₀)
    (hF : ∀ w ∈ W, IsExpPolyOfOrderLe (q - 1) (F w)) (hF_ne : ∀ w ∈ W, F w ≠ 0)
    (hf_eq : ∀ z : ℂ, f z = F₀ z + ∑ w ∈ W, F w z * Complex.exp (w * z ^ q)) :
    IsExpPolyOfOrderLe q f ∧ expFreqSet q f = W ∧ expMultiplier q f 0 = F₀ ∧
      (∀ w ∈ W, expMultiplier q f w = F w) ∧ ∀ w ∉ insert 0 W, expMultiplier q f w = 0 := by
  classical
  have hf_ep : IsExpPolyOfOrderLe q f := by
    have hfun : f = fun z ↦ F₀ z + ∑ w ∈ W, F w z * Complex.exp (w * z ^ q) := funext hf_eq
    rw [hfun]
    refine (hF₀.mono (Nat.sub_le q 1)).add (IsExpPolyOfOrderLe.sum fun w hw ↦ ?_)
    refine ((hF w hw).mono (Nat.sub_le q 1)).mul (isExpPolyOfOrderLe_cexp_mul_pow w le_rfl)
  let U : Finset ℂ := W ∪ expFreqSet q f
  have hU0 : (0 : ℂ) ∉ U := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hW0 h1
    · exact zero_notMem_expFreqSet q f h2
  let G : ℂ → ℂ → ℂ := fun w ↦ (if w ∈ W then F w else 0) - expMultiplier q f w
  have hG_ep : ∀ w ∈ U, IsExpPolyOfOrderLe (q - 1) (G w) := fun w _ ↦ by
    dsimp only [G]
    by_cases hw : w ∈ W
    · rw [ite_eq_left hw]
      exact (hF w hw).sub (isExpPolyOfOrderLe_expMultiplier hq hf_ep w)
    · rw [ite_eq_right hw, zero_sub]
      exact (isExpPolyOfOrderLe_expMultiplier hq hf_ep w).neg
  have hG_sum : ∀ z : ℂ, (F₀ z - expMultiplier q f 0 z) +
      ∑ w ∈ U, G w z * Complex.exp (w * z ^ q) = 0 := fun z ↦ by
    have h1 : ∑ w ∈ U, (if w ∈ W then F w z else 0) * Complex.exp (w * z ^ q) =
        ∑ w ∈ W, F w z * Complex.exp (w * z ^ q) := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun w _ hnot ↦ by simp [hnot])]
      refine Finset.sum_congr rfl fun w hw ↦ by simp [hw]
    have h2 : ∑ w ∈ U, expMultiplier q f w z * Complex.exp (w * z ^ q) =
        ∑ w ∈ expFreqSet q f, expMultiplier q f w z * Complex.exp (w * z ^ q) :=
      (Finset.sum_subset Finset.subset_union_right fun w hwU hnot ↦ by
        have hw0 : w ≠ 0 := fun h0 ↦ hU0 (h0 ▸ hwU)
        have hM0 : expMultiplier q f w = 0 := by
          by_contra hne
          exact hnot ((mem_expFreqSet_iff hq).mpr ⟨hw0, hne⟩)
        simp [hM0]).symm
    calc (F₀ z - expMultiplier q f 0 z) + ∑ w ∈ U, G w z * Complex.exp (w * z ^ q)
        = (F₀ z + ∑ w ∈ U, (if w ∈ W then F w z else 0) * Complex.exp (w * z ^ q)) -
            (expMultiplier q f 0 z +
              ∑ w ∈ U, expMultiplier q f w z * Complex.exp (w * z ^ q)) := by
          simp_rw [G, Pi.sub_apply, ite_apply, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
          ring
      _ = (F₀ z + ∑ w ∈ W, F w z * Complex.exp (w * z ^ q)) -
            (expMultiplier q f 0 z +
              ∑ w ∈ expFreqSet q f, expMultiplier q f w z * Complex.exp (w * z ^ q)) := by
          rw [h1, h2]
      _ = f z - f z := by rw [← hf_eq z, sum_expMultiplier_mul_cexp q hf_ep.isExpPoly z]
      _ = 0 := sub_self _
  have hzero := eq_zero_of_add_sum_mul_cexp_eq_zero hq hU0
    (hF₀.sub (isExpPolyOfOrderLe_expMultiplier hq hf_ep 0)) hG_ep hG_sum
  have h0_eq : expMultiplier q f 0 = F₀ := (sub_eq_zero.mp hzero.1).symm
  have hU_eq : ∀ w ∈ U, expMultiplier q f w = if w ∈ W then F w else 0 := fun w hw ↦
    (sub_eq_zero.mp (hzero.2 w hw)).symm
  have hW_eq : expFreqSet q f = W := by
    ext w
    constructor
    · intro hw
      have hM_ne : expMultiplier q f w ≠ 0 := ((mem_expFreqSet_iff hq).mp hw).2
      have heq := hU_eq w (Finset.mem_union_right _ hw)
      by_contra hnot
      rw [ite_eq_right hnot] at heq
      exact hM_ne heq
    · intro hw
      have hw0 : w ≠ 0 := fun h0 ↦ hW0 (h0 ▸ hw)
      have heq := hU_eq w (Finset.mem_union_left _ hw)
      rw [ite_eq_left hw] at heq
      exact (mem_expFreqSet_iff hq).mpr ⟨hw0, heq ▸ hF_ne w hw⟩
  refine ⟨hf_ep, hW_eq, h0_eq, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · simpa [hw] using hU_eq w (Finset.mem_union_left _ hw)
  · have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ Finset.mem_insert_self 0 W)
    have hwW : w ∉ expFreqSet q f := by
      rw [hW_eq]
      exact fun h ↦ hw (Finset.mem_insert_of_mem h)
    by_contra hne
    exact hwW ((mem_expFreqSet_iff hq).mpr ⟨hw0, hne⟩)

/-- Conjugate frequency set `W_q(f)` of a complex exponential polynomial at order `q`. -/
noncomputable def conjExpFreqSet (q : ℕ) (f : ℂ → ℂ) : Finset ℂ := by
  classical
  exact if expMultiplier q f 0 = 0 then (expFreqSet q f).image star
    else insert 0 ((expFreqSet q f).image star)

/-- Zero-augmented conjugate frequency set `W_q^0(f) = insert 0 (conjExpFreqSet q f)`. -/
noncomputable def conjExpFreqSetZero (q : ℕ) (f : ℂ → ℂ) : Finset ℂ :=
  insert 0 (conjExpFreqSet q f)

/-- Definitional expansion of `Complex.conjExpFreqSet`. -/
theorem conjExpFreqSet_def (q : ℕ) (f : ℂ → ℂ) :
    conjExpFreqSet q f =
      by classical exact if expMultiplier q f 0 = 0 then (expFreqSet q f).image star
        else insert 0 ((expFreqSet q f).image star) := rfl

/-- Definitional expansion of `Complex.conjExpFreqSetZero`. -/
theorem conjExpFreqSetZero_def (q : ℕ) (f : ℂ → ℂ) :
    conjExpFreqSetZero q f = insert 0 (conjExpFreqSet q f) := rfl

/-- Outside `IsExpPoly`, `Complex.conjExpFreqSet q f` is empty. -/
@[simp, grind =]
theorem conjExpFreqSet_eq_empty_of_not_isExpPoly (q : ℕ) {f : ℂ → ℂ} (hf : ¬ IsExpPoly f) :
    conjExpFreqSet q f = ∅ := by
  simp [conjExpFreqSet_def, hf]

/-- The conjugate frequency set of `0` is empty. -/
@[simp, grind =]
theorem conjExpFreqSet_zero (q : ℕ) : conjExpFreqSet q 0 = ∅ := by
  simp [conjExpFreqSet_def]

/-- Outside `IsExpPoly`, `Complex.conjExpFreqSetZero q f = {0}`. -/
@[simp, grind =]
theorem conjExpFreqSetZero_eq_singleton_of_not_isExpPoly (q : ℕ) {f : ℂ → ℂ}
    (hf : ¬ IsExpPoly f) : conjExpFreqSetZero q f = {0} := by
  simp [conjExpFreqSetZero_def, hf]

/-- Membership characterization for `Complex.conjExpFreqSet`. -/
@[simp, grind =]
theorem mem_conjExpFreqSet_iff (q : ℕ) (f : ℂ → ℂ) (w : ℂ) :
    w ∈ conjExpFreqSet q f ↔ (w = 0 ∧ expMultiplier q f 0 ≠ 0) ∨ star w ∈ expFreqSet q f := by
  classical
  rw [conjExpFreqSet_def]
  split_ifs with h0
  · simp only [h0, ne_eq, not_true_eq_false, and_false, false_or, Finset.mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ by simpa [← heq] using hu,
      fun hw ↦ ⟨star w, hw, star_star w⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_image, h0, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro (rfl | ⟨u, hu, heq⟩)
      · exact Or.inl rfl
      · exact Or.inr (by simpa [← heq] using hu)
    · rintro (rfl | hw)
      · exact Or.inl rfl
      · exact Or.inr ⟨star w, hw, star_star w⟩

/-- `0 ∈ conjExpFreqSet q f` iff `expMultiplier q f 0 ≠ 0`. -/
theorem zero_mem_conjExpFreqSet_iff (q : ℕ) (f : ℂ → ℂ) :
    (0 : ℂ) ∈ conjExpFreqSet q f ↔ expMultiplier q f 0 ≠ 0 := by
  simp

/-- Membership characterization for `Complex.conjExpFreqSetZero`. -/
@[simp, grind =]
theorem mem_conjExpFreqSetZero_iff (q : ℕ) (f : ℂ → ℂ) (w : ℂ) :
    w ∈ conjExpFreqSetZero q f ↔ w = 0 ∨ star w ∈ expFreqSet q f := by
  rw [conjExpFreqSetZero_def, Finset.mem_insert, mem_conjExpFreqSet_iff]
  tauto

/-- Any nonzero function `f ∈ Exp_q` has nonempty `conjExpFreqSet q f`. -/
theorem conjExpFreqSet_nonempty_of_ne_zero (q : ℕ) {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (hne : f ≠ 0) : (conjExpFreqSet q f).Nonempty := by
  by_cases hW : (expFreqSet q f).Nonempty
  · obtain ⟨w, hw⟩ := hW
    exact ⟨star w, (mem_conjExpFreqSet_iff q f (star w)).mpr (Or.inr (by simpa using hw))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hW
    refine ⟨0, (zero_mem_conjExpFreqSet_iff q f).mpr fun h0 ↦ hne ?_⟩
    ext z
    have hsum := sum_expMultiplier_mul_cexp q hf.isExpPoly z
    rw [h0, hW, Finset.sum_empty, Pi.zero_apply, add_zero] at hsum
    exact hsum.symm

end Complex
