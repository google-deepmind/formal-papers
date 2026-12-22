module

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.Order.Filter.Germ

import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Bidirectional Criterion, Characteristic Shifting, and Ultrapowers of Algebraically Closed Fields

This module extends the dependent filter reduced product `Filter.Product` and filter-germ ultrapower
`Filter.Germ` infrastructure from `PaperLib.FieldTheory.IsRealClosed.Ultraproduct` and
`TauCeti.Order.Filter.Germ` with the sharp bidirectional Łoś-type criterion for algebraic closure,
characteristic criteria for field ultraproducts, relative algebraic closure and proper transcendence
of ultrapowers, and nonprincipal ultraproduct constructions over `Nat.Primes` shifting positive
characteristic into characteristic zero:

1. **Bidirectional ultraproduct criterion for `IsAlgClosed`**:
   for any family of fields `K : α → Type*` and ultrafilter `φ : Ultrafilter α`,
   `Filter.Product.isAlgClosed_tfae` proves the three-way equivalence between:
   - `IsAlgClosed ((φ : Filter α).Product K)`,
   - `φ`-eventual existence of roots for all monic polynomials of positive natural degree `d`, and
   - `φ`-eventual existence of roots for all polynomials of positive natural degree `d`,
   yielding `Filter.Product.isAlgClosed_iff_monic`, `Filter.Product.isAlgClosed_iff`,
   `Filter.Product.isAlgClosed_of_eventually`, and `Filter.Product.instIsAlgClosed`.
2. **Characteristic criteria for field ultraproducts**:
   `Filter.Product.natCast_eq_zero_iff`, `Filter.Product.charP_iff_eventually_ringChar_eq`,
   `Filter.Product.ringChar_eq_prime_iff`, `Filter.Product.charZero_iff`,
   `Filter.Product.ringChar_eq_zero_iff`, `Filter.Product.charZero_of_le_cofinite`, and
   `Filter.Product.charZero_of_le_cofinite_primes` characterize prime and zero characteristic of
   field ultraproducts.
3. **Ultrapowers `Filter.Germ` and relative algebraic closure**:
   for any field `K` and ultrafilter `φ : Ultrafilter α`, `Filter.Germ.isAlgClosed_iff` proves that
   `Germ (φ : Filter α) K` is algebraically closed if and only if `K` is algebraically closed
   (`Filter.Germ.instIsAlgClosed`). Moreover, for every field `K`, the constant scalar image is
   relatively algebraically closed inside `Germ (φ : Filter α) K`
   (`Filter.Germ.mem_range_constRingHom_of_isRoot_of_isDomain`,
   `Filter.Germ.mem_bot_iff_isAlgebraic`, `Filter.Germ.algebraicClosure_eq_bot`), whereas along any
   nonprincipal ultrafilter on `ℕ` over an infinite field `K`, `Germ (φ : Filter ℕ) K` is a proper
   transcendental extension of `K` (`Filter.Germ.exists_transcendental_of_le_cofinite`,
   `Filter.Germ.not_isAlgebraic_of_le_cofinite`).
4. **Characteristic shifting and separating pseudo-finite ultraproducts**:
   specializing to `Nat.Primes`, any cofinite-extending ultrafilter produces an algebraically closed
   field of characteristic zero from positive-characteristic factors `AlgebraicClosure (ZMod p)`
   (`Filter.Product.isAlgClosed_and_charZero_algebraicClosure_zmod`,
   `Filter.Product.exists_ultrafilter_primes_isAlgClosed_and_charZero`), whereas concentrating along
   the infinite set `{p : Nat.Primes | p.1 % 4 = 3}` produces a characteristic-zero ultraproduct of
   `ZMod p` that is not algebraically closed (`Nat.Primes.infinite_setOf_mod_four_eq_three`,
   `Filter.Product.charZero_and_not_isAlgClosed_zmod_of_mod_four_eq_three`,
   `Filter.Product.exists_ultrafilter_primes_charZero_and_not_isAlgClosed_zmod`).

## Main declarations

- `Filter.Product.isAlgClosed_iff_monic`, `Filter.Product.isAlgClosed_iff`,
  `Filter.Product.isAlgClosed_tfae`, `Filter.Product.isAlgClosed_of_eventually`,
  `Filter.Product.instIsAlgClosed`
- `Filter.Product.natCast_eq_zero_iff`, `Filter.Product.charP_iff_eventually_ringChar_eq`,
  `Filter.Product.ringChar_eq_prime_iff`, `Filter.Product.charZero_iff`,
  `Filter.Product.ringChar_eq_zero_iff`, `Filter.Product.charZero_of_le_cofinite`,
  `Filter.Product.charZero_of_le_cofinite_primes`
- `Filter.Germ.instIsAlgClosed`, `Filter.Germ.isAlgClosed_iff`,
  `Filter.Germ.mem_range_constRingHom_of_isRoot_of_isDomain`,
  `Filter.Germ.mem_bot_iff_isAlgebraic`, `Filter.Germ.algebraicClosure_eq_bot`,
  `Filter.Germ.exists_transcendental_of_le_cofinite`,
  `Filter.Germ.not_isAlgebraic_of_le_cofinite`,
  `Filter.Germ.isAlgClosed_and_not_isAlgebraic_hyperfilter_algebraicClosure_rat`
- `Nat.Primes.infinite_setOf_mod_four_eq_three`,
  `Filter.Product.exists_ultrafilter_primes_le_cofinite`,
  `Filter.Product.isAlgClosed_and_charZero_algebraicClosure_zmod`,
  `Filter.Product.exists_ultrafilter_primes_isAlgClosed_and_charZero`,
  `Filter.Product.charZero_and_not_isAlgClosed_zmod_of_mod_four_eq_three`,
  `Filter.Product.exists_ultrafilter_primes_charZero_and_not_isAlgClosed_zmod`

## References

* Emmanuel Breuillard, *An exposition of Jordan's original proof of his theorem on finite
  subgroups of $\GL_n(\C)$*, arXiv:2305.00722 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial

/-! ### Bidirectional Ultraproduct Criterion for `IsAlgClosed` -/

namespace Filter.Product

section IsAlgClosedCriterion

variable {α : Type*} {φ : Ultrafilter α} {K : α → Type*}

private lemma monic_roots_eventually_of_isAlgClosed [∀ i, Field (K i)]
    [IsAlgClosed ((φ : Filter α).Product K)] {d : ℕ} (hd : 0 < d) :
    ∀ᶠ i in (φ : Filter α),
      ∀ f : (K i)[X], f.Monic → f.natDegree = d → ∃ x : K i, f.IsRoot x := by
  by_contra hnot
  rw [← Ultrafilter.eventually_not] at hnot
  simp only [not_forall, not_exists] at hnot
  classical
  let F : (i : α) → (K i)[X] := fun i ↦
    if hi : ∃ f : (K i)[X], f.Monic ∧ f.natDegree = d ∧ ∀ x : K i, ¬ f.IsRoot x then
      hi.choose
    else
      X ^ d
  have hF_monic : ∀ i, (F i).Monic := fun i ↦ by
    by_cases hi : ∃ f : (K i)[X], f.Monic ∧ f.natDegree = d ∧ ∀ x : K i, ¬ f.IsRoot x
    · simp only [F, dite_eq_left hi]; exact hi.choose_spec.1
    · simp only [F, dite_eq_right hi]; exact monic_X_pow d
  have hF_deg : ∀ i, (F i).natDegree = d := fun i ↦ by
    by_cases hi : ∃ f : (K i)[X], f.Monic ∧ f.natDegree = d ∧ ∀ x : K i, ¬ f.IsRoot x
    · simp only [F, dite_eq_left hi]; exact hi.choose_spec.2.1
    · simp only [F, dite_eq_right hi, natDegree_X_pow]
  let c : ℕ → (i : α) → K i := fun k i ↦ if k ≤ d then (F i).coeff k else 0
  let P : ((φ : Filter α).Product K)[X] :=
    ∑ k ∈ Finset.range (d + 1), monomial k (c k : (φ : Filter α).Product K)
  have hP_coeff : ∀ k ≤ d, P.coeff k = (c k : (φ : Filter α).Product K) := fun k hk ↦ by
    simp [P, Finsupp.single_apply, Nat.lt_succ_of_le hk]
  have hP_deg_le : P.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hP_top : P.coeff d = 1 := by
    rw [hP_coeff d le_rfl, ← coe_one, coe_eq]
    refine Eventually.of_forall fun i ↦ ?_
    simp only [c, le_rfl, ite_true, Pi.one_apply]
    have hm := (hF_monic i).leadingCoeff
    rwa [leadingCoeff, hF_deg i] at hm
  have hP_deg : P.natDegree = d :=
    le_antisymm hP_deg_le (le_natDegree_of_ne_zero (hP_top.symm ▸ one_ne_zero))
  have hP_ne0 : P.degree ≠ 0 := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (hP_deg.symm ▸ hd))]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr (hP_deg.symm ▸ hd))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hP_ne0
  induction r using inductionOn with
  | h x =>
    have hPc : ∀ k, P.coeff k = (c k : (φ : Filter α).Product K) := fun k ↦ by
      by_cases hk : k ≤ d
      · exact hP_coeff k hk
      · rw [coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ not_le.mp hk), ← coe_zero]
        congr 1; ext i; simp [c, hk]
    have heval := eval_coe_eq_of_lift P c hPc x
    rw [hP_deg] at heval
    rw [IsRoot.def, heval, ← coe_zero, coe_eq] at hr
    obtain ⟨i, hi, hri⟩ := (hnot.and hr).exists
    have hi' : ∃ f : (K i)[X], f.Monic ∧ f.natDegree = d ∧ ∀ y : K i, ¬ f.IsRoot y := by
      rcases hi with ⟨f, hfm, hfd, hfn⟩
      exact ⟨f, hfm, hfd, hfn⟩
    have hFi_eval : (F i).eval (x i) = 0 := by
      rw [eval_eq_sum_range, hF_deg i]
      refine Eq.trans ?_ hri
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [c, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    have hno : ∀ y : K i, ¬ (F i).IsRoot y := by
      simp only [F, dite_eq_left hi']; exact hi'.choose_spec.2.2
    exact hno (x i) hFi_eval

private lemma isAlgClosed_of_monic_eventually [∀ i, Field (K i)]
    (hmonic : ∀ d : ℕ, 0 < d → ∀ᶠ i in (φ : Filter α),
      ∀ f : (K i)[X], f.Monic → f.natDegree = d → ∃ x : K i, f.IsRoot x) :
    IsAlgClosed ((φ : Filter α).Product K) := by
  refine IsAlgClosed.of_exists_root _ fun p hp_monic hp_irr ↦ ?_
  set d := p.natDegree
  have hd : 0 < d := hp_irr.natDegree_pos
  obtain ⟨c, hc, -⟩ := exists_lift_poly p
  have hcd_eq : (c d : (φ : Filter α).Product K) = 1 := by
    rw [← hc d]; exact hp_monic.leadingCoeff
  have hev_top : ∀ᶠ i in (φ : Filter α), c d i = 1 :=
    coe_eq.mp (hcd_eq.trans coe_one.symm)
  let F : (i : α) → (K i)[X] :=
    fun i ↦ X ^ d + ∑ k ∈ Finset.range d, monomial k (c k i)
  have hF_monic_deg : ∀ i, (F i).Monic ∧ (F i).natDegree = d := fun i ↦ by
    have hdeg_sum : (∑ k ∈ Finset.range d, monomial k (c k i)).degree < (d : WithBot ℕ) := by
      refine (degree_sum_le (Finset.range d) (fun k ↦ monomial k (c k i))).trans_lt ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk ↦
        (degree_monomial_le k (c k i)).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    have hmon : (F i).Monic := monic_X_pow_add hdeg_sum
    have hdegF : (F i).degree = (d : WithBot ℕ) := by
      rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact ⟨hmon, natDegree_eq_of_degree_eq_some hdegF⟩
  have hev_root : ∀ᶠ i in (φ : Filter α), ∃ x : K i, (F i).IsRoot x := by
    filter_upwards [hmonic d hd] with i hi
    exact hi (F i) (hF_monic_deg i).1 (hF_monic_deg i).2
  classical
  let x : (i : α) → K i := fun i ↦ if hi : ∃ y : K i, (F i).IsRoot y then hi.choose else 0
  refine ⟨x, ?_⟩
  rw [eval_coe_eq_of_lift p c hc x, ← coe_zero, coe_eq]
  filter_upwards [hev_top, hev_root] with i hci hri
  change ∑ k ∈ Finset.range (d + 1), c k i * x i ^ k = 0
  have hroot : (F i).eval (x i) = 0 := by
    simp only [x, dite_eq_left hri]; exact hri.choose_spec
  rw [Finset.sum_range_succ, hci, one_mul, add_comm, ← hroot]
  simp [F, eval_finsetSum]

/-- **Bidirectional ultraproduct criterion for algebraic closure (monic form)**:
for any family of fields `K : α → Type*` and ultrafilter `φ : Ultrafilter α`, the ultraproduct
`(φ : Filter α).Product K` is algebraically closed if and only if for every `d > 0`, `φ`-eventually
every monic polynomial in `(K i)[X]` of natural degree `d` has a root in `K i`. -/
theorem isAlgClosed_iff_monic [∀ i, Field (K i)] :
    IsAlgClosed ((φ : Filter α).Product K) ↔
      ∀ d : ℕ, 0 < d → ∀ᶠ i in (φ : Filter α),
        ∀ f : (K i)[X], f.Monic → f.natDegree = d → ∃ x : K i, f.IsRoot x :=
  ⟨fun _ _ hd ↦ monic_roots_eventually_of_isAlgClosed hd, isAlgClosed_of_monic_eventually⟩

/-- **Bidirectional ultraproduct criterion for algebraic closure**:
for any family of fields `K : α → Type*` and ultrafilter `φ : Ultrafilter α`, the ultraproduct
`(φ : Filter α).Product K` is algebraically closed if and only if for every `d > 0`, `φ`-eventually
every polynomial in `(K i)[X]` of natural degree `d` has a root in `K i`. -/
theorem isAlgClosed_iff [∀ i, Field (K i)] :
    IsAlgClosed ((φ : Filter α).Product K) ↔
      ∀ d : ℕ, 0 < d → ∀ᶠ i in (φ : Filter α),
        ∀ f : (K i)[X], f.natDegree = d → ∃ x : K i, f.IsRoot x := by
  rw [isAlgClosed_iff_monic]
  refine forall₂_congr fun d hd ↦ Filter.eventually_congr <| Eventually.of_forall fun i ↦ ?_
  refine ⟨fun hmon f hfd ↦ ?_, fun hall f _ hfd ↦ hall f hfd⟩
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (hfd.symm ▸ hd)
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  let g : (K i)[X] := f * C f.leadingCoeff⁻¹
  have hg_monic : g.Monic := monic_mul_leadingCoeff_inv hf0
  have hg_deg : g.natDegree = d := by
    rw [natDegree_mul hf0 (C_ne_zero.mpr (inv_ne_zero hlc)), natDegree_C, add_zero, hfd]
  obtain ⟨x, hx⟩ := hmon g hg_monic hg_deg
  refine ⟨x, ?_⟩
  rw [IsRoot.def, eval_mul, eval_C, mul_eq_zero] at hx
  exact hx.resolve_right (inv_ne_zero hlc)

/-- Three-way `List.TFAE` equivalence characterizing `IsAlgClosed ((φ : Filter α).Product K)` via
`φ`-eventual root existence for monic or arbitrary polynomials of each positive degree `d`. -/
theorem isAlgClosed_tfae [∀ i, Field (K i)] :
    List.TFAE
      [IsAlgClosed ((φ : Filter α).Product K),
       ∀ d : ℕ, 0 < d → ∀ᶠ i in (φ : Filter α),
         ∀ f : (K i)[X], f.Monic → f.natDegree = d → ∃ x : K i, f.IsRoot x,
       ∀ d : ℕ, 0 < d → ∀ᶠ i in (φ : Filter α),
         ∀ f : (K i)[X], f.natDegree = d → ∃ x : K i, f.IsRoot x] := by
  tfae_have 1 ↔ 2 := isAlgClosed_iff_monic
  tfae_have 1 ↔ 3 := isAlgClosed_iff
  tfae_finish

/-- If `K i` is algebraically closed `φ`-eventually, then `(φ : Filter α).Product K` is
algebraically closed. -/
theorem isAlgClosed_of_eventually [∀ i, Field (K i)]
    (h : ∀ᶠ i in (φ : Filter α), IsAlgClosed (K i)) :
    IsAlgClosed ((φ : Filter α).Product K) := by
  rw [isAlgClosed_iff]
  intro d hd
  filter_upwards [h] with i hac f hfd
  have hdeg : f.degree ≠ 0 := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (hfd.symm ▸ hd))]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr (hfd.symm ▸ hd))
  exact @IsAlgClosed.exists_root (K i) _ hac f hdeg

/-- Any ultraproduct of algebraically closed fields along an ultrafilter `φ` is algebraically
closed. -/
instance instIsAlgClosed [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)] :
    IsAlgClosed ((φ : Filter α).Product K) :=
  isAlgClosed_of_eventually (Eventually.of_forall fun _ ↦ inferInstance)

end IsAlgClosedCriterion

/-! ### Characteristic Criteria for Field Ultraproducts -/

section Characteristic

section

variable {α : Type*} {φ : Ultrafilter α} {K : α → Type*} [∀ i, Field (K i)]

/-- In `(φ : Filter α).Product K`, `(n : (φ : Filter α).Product K) = 0` holds if and only if
`(n : K i) = 0` holds `φ`-eventually. -/
theorem natCast_eq_zero_iff (n : ℕ) :
    ((n : (φ : Filter α).Product K) = 0) ↔ ∀ᶠ i in (φ : Filter α), (n : K i) = 0 := by
  rw [← coe_natCast, ← coe_zero, coe_eq]
  rfl

/-- For a prime `p`, the ultraproduct `(φ : Filter α).Product K` has characteristic `p` if and only
if `ringChar (K i) = p` holds `φ`-eventually. -/
theorem charP_iff_eventually_ringChar_eq {p : ℕ} (hp : p.Prime) :
    CharP ((φ : Filter α).Product K) p ↔ ∀ᶠ i in (φ : Filter α), ringChar (K i) = p := by
  rw [CharP.charP_iff_prime_eq_zero hp, natCast_eq_zero_iff]
  refine Filter.eventually_congr <| Eventually.of_forall fun i ↦ ?_
  rw [← CharP.charP_iff_prime_eq_zero hp]
  exact ⟨fun h ↦ @ringChar.eq (K i) _ p h, fun h ↦ h ▸ ringChar.charP (K i)⟩

/-- For a prime `p`, `ringChar ((φ : Filter α).Product K) = p` holds if and only if
`ringChar (K i) = p` holds `φ`-eventually. -/
theorem ringChar_eq_prime_iff {p : ℕ} (hp : p.Prime) :
    ringChar ((φ : Filter α).Product K) = p ↔ ∀ᶠ i in (φ : Filter α), ringChar (K i) = p := by
  rw [← charP_iff_eventually_ringChar_eq hp]
  exact ⟨fun h ↦ h ▸ ringChar.charP _, fun h ↦ @ringChar.eq _ _ p h⟩

/-- The ultraproduct `(φ : Filter α).Product K` of fields has characteristic zero if and only if
for every prime `p`, `{i : α | ringChar (K i) = p}` does not belong to `φ`. -/
theorem charZero_iff :
    CharZero ((φ : Filter α).Product K) ↔
      ∀ p : ℕ, p.Prime → ¬ (∀ᶠ i in (φ : Filter α), ringChar (K i) = p) := by
  refine ⟨fun hcz p hp hev ↦ ?_, fun hall ↦ ?_⟩
  · have hcp : CharP ((φ : Filter α).Product K) p := (charP_iff_eventually_ringChar_eq hp).mpr hev
    have h0 : CharP ((φ : Filter α).Product K) 0 := CharP.ofCharZero _
    exact hp.ne_zero (CharP.eq ((φ : Filter α).Product K) hcp h0)
  · rcases CharP.char_is_prime_or_zero ((φ : Filter α).Product K)
        (ringChar ((φ : Filter α).Product K)) with hp | h0
    · exact (hall _ hp ((ringChar_eq_prime_iff hp).mp rfl)).elim
    · have hcp0 : CharP ((φ : Filter α).Product K) 0 := h0 ▸ ringChar.charP _
      exact CharP.charP_to_charZero ((φ : Filter α).Product K)

/-- `ringChar ((φ : Filter α).Product K) = 0` holds if and only if for every prime `p`,
`{i : α | ringChar (K i) = p}` does not belong to `φ`. -/
theorem ringChar_eq_zero_iff :
    ringChar ((φ : Filter α).Product K) = 0 ↔
      ∀ p : ℕ, p.Prime → ¬ (∀ᶠ i in (φ : Filter α), ringChar (K i) = p) := by
  rw [← charZero_iff]
  exact ⟨fun h ↦ @CharP.charP_to_charZero _ _ (h ▸ ringChar.charP _),
    fun _ ↦ ringChar.eq_zero⟩

/-- If `(φ : Filter α) ≤ Filter.cofinite` and each prime-characteristic fiber
`{i : α | ringChar (K i) = p}` is finite, then `(φ : Filter α).Product K` has characteristic zero.
-/
theorem charZero_of_le_cofinite (hφ : (φ : Filter α) ≤ cofinite)
    (hfin : ∀ p : ℕ, p.Prime → {i : α | ringChar (K i) = p}.Finite) :
    CharZero ((φ : Filter α).Product K) := by
  rw [charZero_iff]
  intro p hp hev
  have hcompl : {i : α | ringChar (K i) = p}ᶜ ∈ (φ : Filter α) :=
    hφ (mem_cofinite.mpr (by simpa using hfin p hp))
  obtain ⟨_, h⟩ := ((hev.and hcompl).mono fun _ h ↦ h.2 h.1).exists
  exact h

end

/-- If `φ : Ultrafilter Nat.Primes` is nonprincipal (`≤ cofinite`) and each fiber `K p` is a
field of characteristic `p`, then `(φ : Filter Nat.Primes).Product K` has characteristic zero. -/
theorem charZero_of_le_cofinite_primes {φ : Ultrafilter Nat.Primes}
    (hφ : (φ : Filter Nat.Primes) ≤ cofinite) {K : Nat.Primes → Type*}
    [∀ p : Nat.Primes, Field (K p)] [∀ p : Nat.Primes, CharP (K p) (p : ℕ)] :
    CharZero ((φ : Filter Nat.Primes).Product K) := by
  refine charZero_of_le_cofinite hφ fun q _ ↦ ?_
  refine Set.Subsingleton.finite fun p₁ hp₁ p₂ hp₂ ↦ Subtype.ext ?_
  exact (ringChar.eq (K p₁) p₁).symm.trans
    (hp₁.trans (hp₂.symm.trans (ringChar.eq (K p₂) p₂)))

end Characteristic

end Filter.Product

/-! ### Ultrapowers `Filter.Germ`, Relative Algebraic Closure, and Transcendental Elements -/

namespace Filter.Germ

section UltrapowerAlgClosed

variable {α K : Type*} {φ : Ultrafilter α}

/-- Any ultrapower `Germ (φ : Filter α) K` of an algebraically closed field `K` is algebraically
closed. -/
instance instIsAlgClosed [Field K] [IsAlgClosed K] : IsAlgClosed (Germ (φ : Filter α) K) :=
  (productRingEquiv (φ : Filter α) K).symm.isAlgClosed

/-- An ultrapower `Germ (φ : Filter α) K` of a field `K` along an ultrafilter `φ` is algebraically
closed if and only if `K` is algebraically closed. -/
theorem isAlgClosed_iff [Field K] : IsAlgClosed (Germ (φ : Filter α) K) ↔ IsAlgClosed K := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have hprod : IsAlgClosed ((φ : Filter α).Product (fun _ : α ↦ K)) :=
    (productRingEquiv (φ : Filter α) K).isAlgClosed
  have hall := (Product.isAlgClosed_iff_monic (φ := φ) (K := fun _ : α ↦ K)).mp hprod
  simp only [eventually_const] at hall
  exact IsAlgClosed.of_exists_root K fun p hpm hpi ↦ hall p.natDegree hpi.natDegree_pos p hpm rfl

/-- Over any integral domain `R` and ultrafilter `φ : Ultrafilter α`, every root in
`Germ (φ : Filter α) R` of a nonzero polynomial `p : R[X]` mapped along `Filter.Germ.constRingHom`
lies in `Set.range constRingHom`. -/
theorem mem_range_constRingHom_of_isRoot_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    {p : R[X]} (hp : p ≠ 0) {x : Germ (φ : Filter α) R}
    (hx : (p.map (constRingHom (l := (φ : Filter α)))).IsRoot x) :
    x ∈ Set.range (constRingHom (l := (φ : Filter α)) (β := R)) := by
  induction x using Germ.inductionOn with
  | h f =>
    classical
    have heval : (p.map (constRingHom (l := (φ : Filter α)))).eval (f : Germ (φ : Filter α) R) =
        ((fun i ↦ p.eval (f i) : α → R) : Germ (φ : Filter α) R) := by
      rw [eval_map, eval₂_eq_sum_range]
      have hterm : ∀ k, constRingHom (l := (φ : Filter α)) (p.coeff k) *
            (f : Germ (φ : Filter α) R) ^ k =
          ((fun i ↦ p.coeff k * f i ^ k : α → R) : Germ (φ : Filter α) R) :=
        fun _ ↦ rfl
      simp_rw [hterm]
      change ∑ k ∈ Finset.range (p.natDegree + 1),
          (coeRingHom (φ : Filter α)) (fun i ↦ p.coeff k * f i ^ k) = _
      rw [← map_sum, coe_coeRingHom]
      congr 1; ext i; simp [eval_eq_sum_range, Finset.sum_apply]
    rw [IsRoot.def, heval] at hx
    have hev0 : ∀ᶠ i in (φ : Filter α), p.eval (f i) = 0 := Germ.coe_eq.mp hx
    let S : Set R := (p.roots.toFinset : Set R)
    have hS_fin : S.Finite := Finset.finite_toSet p.roots.toFinset
    have hsub : {i : α | p.eval (f i) = 0} ⊆ ⋃ r ∈ S, {i : α | f i = r} := by
      intro i hi
      simp only [S, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
      exact ⟨f i, hi, rfl⟩
    have hunion : (⋃ r ∈ S, {i : α | f i = r}) ∈ φ :=
      Filter.mem_of_superset hev0 hsub
    obtain ⟨r, _, hr_mem⟩ := (φ.finite_biUnion_mem_iff hS_fin).mp hunion
    exact ⟨r, (Germ.coe_eq.mpr hr_mem).symm⟩

/-- An element of `Germ (φ : Filter α) K` over a field `K` is algebraic over `K` if and only if it
lies in the bottom intermediate field `⊥`. -/
@[simp]
theorem mem_bot_iff_isAlgebraic [Field K] {x : Germ (φ : Filter α) K} :
    x ∈ (⊥ : IntermediateField K (Germ (φ : Filter α) K)) ↔ IsAlgebraic K x := by
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp0, hpx⟩ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact isAlgebraic_algebraMap c
  · have hmap_eq : algebraMap K (Germ (φ : Filter α) K) = constRingHom (l := (φ : Filter α)) := by
      ext c; rfl
    have hroot : (p.map (constRingHom (l := (φ : Filter α)))).IsRoot x := by
      rwa [IsRoot.def, eval_map, ← hmap_eq, ← aeval_def]
    obtain ⟨c, hc⟩ := mem_range_constRingHom_of_isRoot_of_isDomain (φ := φ) hp0 hroot
    exact IntermediateField.mem_bot.mpr ⟨c, hmap_eq.symm ▸ hc⟩

/-- **Relative algebraic closure of a field inside its ultrapower**:
for any field `K` and ultrafilter `φ : Ultrafilter α`, `K` is relatively algebraically closed in
`Germ (φ : Filter α) K`. -/
@[simp]
theorem algebraicClosure_eq_bot [Field K] :
    algebraicClosure K (Germ (φ : Filter α) K) = ⊥ := by
  ext x
  rw [mem_algebraicClosure_iff, mem_bot_iff_isAlgebraic]

/-- Along any cofinite-extending ultrafilter `φ : Ultrafilter ℕ` over an infinite field `K`, there
exists an element of `Germ (φ : Filter ℕ) K` that is transcendental over `K`. -/
theorem exists_transcendental_of_le_cofinite [Field K] [Infinite K] {φ : Ultrafilter ℕ}
    (hφ : (φ : Filter ℕ) ≤ cofinite) :
    ∃ x : Germ (φ : Filter ℕ) K, Transcendental K x := by
  let f : ℕ ↪ K := Infinite.natEmbedding K
  refine ⟨(f : ℕ → K), fun halg ↦ ?_⟩
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp ((mem_bot_iff_isAlgebraic (φ := φ)).mpr halg)
  have heq : ∀ᶠ n in (φ : Filter ℕ), f n = c := Germ.coe_eq.mp hc.symm
  have hfin : {n : ℕ | f n = c}.Finite :=
    Set.Subsingleton.finite fun _ ha _ hb ↦ f.injective (ha.trans hb.symm)
  have hcompl : {n : ℕ | f n = c}ᶜ ∈ (φ : Filter ℕ) :=
    hφ (mem_cofinite.mpr (by simpa using hfin))
  exact Filter.NeBot.ne (f := (φ : Filter ℕ)) inferInstance
    (eventually_false_iff_eq_bot.mp ((heq.and hcompl).mono fun _ h ↦ h.2 h.1))

/-- Along any cofinite-extending ultrafilter `φ : Ultrafilter ℕ` over an infinite field `K`, the
ultrapower `Germ (φ : Filter ℕ) K` is not algebraic over `K`. -/
theorem not_isAlgebraic_of_le_cofinite [Field K] [Infinite K] {φ : Ultrafilter ℕ}
    (hφ : (φ : Filter ℕ) ≤ cofinite) :
    ¬ Algebra.IsAlgebraic K (Germ (φ : Filter ℕ) K) := by
  intro halg
  obtain ⟨x, hx⟩ := exists_transcendental_of_le_cofinite (K := K) hφ
  exact hx (halg.isAlgebraic x)

/-- Non-vacuity witness: `Germ (hyperfilter ℕ : Filter ℕ) (AlgebraicClosure ℚ)` is an algebraically
closed field of characteristic zero that is a proper transcendental extension of
`AlgebraicClosure ℚ`, while `AlgebraicClosure ℚ` remains relatively algebraically closed inside it.
-/
theorem isAlgClosed_and_not_isAlgebraic_hyperfilter_algebraicClosure_rat :
    IsAlgClosed (Germ (hyperfilter ℕ : Filter ℕ) (AlgebraicClosure ℚ)) ∧
      algebraicClosure (AlgebraicClosure ℚ)
        (Germ (hyperfilter ℕ : Filter ℕ) (AlgebraicClosure ℚ)) = ⊥ ∧
      ¬ Algebra.IsAlgebraic (AlgebraicClosure ℚ)
        (Germ (hyperfilter ℕ : Filter ℕ) (AlgebraicClosure ℚ)) :=
  ⟨inferInstance, algebraicClosure_eq_bot, not_isAlgebraic_of_le_cofinite hyperfilter_le_cofinite⟩

end UltrapowerAlgClosed

end Filter.Germ

/-! ### Characteristic Shifting Over `Nat.Primes` and Pseudo-Finite Separating Witnesses -/

section PrimesUltraproductWitnesses

/-- The set of primes `p : Nat.Primes` satisfying `p ≡ 3 (mod 4)` is infinite. -/
theorem Nat.Primes.infinite_setOf_mod_four_eq_three :
    {p : Nat.Primes | p.val % 4 = 3}.Infinite := by
  have hex : ∀ n : ℕ, ∃ q ≥ n, q.Prime ∧ q % 4 = 3 := fun n ↦ by
    let M : ℕ := 4 * (n + 3).factorial - 1
    have hfac_pos : 1 ≤ (n + 3).factorial := Nat.factorial_pos (n + 3)
    have hM_mod : M % 4 = 3 := by omega
    have hM_pos : 0 < M := by omega
    have hodd : ∀ q ∈ M.primeFactorsList, q % 4 = 1 ∨ q % 4 = 3 := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
      have hqdvd : q ∣ M := Nat.dvd_of_mem_primeFactorsList hq
      have hq2 : q ≠ 2 := by rintro rfl; omega
      have hqodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
      omega
    have hex_q : ∃ q ∈ M.primeFactorsList, q % 4 = 3 := by
      by_contra! hall
      have hprod_mod : ∀ L : List ℕ, (∀ q ∈ L, q % 4 = 1) → L.prod % 4 = 1 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons a tl ih =>
          rw [List.prod_cons, Nat.mul_mod, hL a List.mem_cons_self,
            ih (fun q hq ↦ hL q (List.mem_cons_of_mem a hq))]
      have h1 : M.primeFactorsList.prod % 4 = 1 :=
        hprod_mod _ fun q hq ↦ (hodd q hq).resolve_right (hall q hq)
      rw [Nat.prod_primeFactorsList hM_pos.ne'] at h1
      omega
    obtain ⟨q, hq_mem, hq3⟩ := hex_q
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    have hqdvd : q ∣ M := Nat.dvd_of_mem_primeFactorsList hq_mem
    refine ⟨q, ?_, hqp, hq3⟩
    by_contra! hlt
    have hq_le : q ≤ n + 3 := by omega
    have hq_fac : q ∣ 4 * (n + 3).factorial :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hqp.pos hq_le) 4
    have hsum : M + 1 = 4 * (n + 3).factorial := by omega
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hqdvd).mp (hsum ▸ hq_fac)
    exact hqp.not_dvd_one hq1
  have hnat_inf : {q : ℕ | q.Prime ∧ q % 4 = 3}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
    obtain ⟨q, hq_ge, hqp, hq3⟩ := hex (B + 1)
    exact (Nat.lt_of_succ_le hq_ge).not_ge (hB ⟨hqp, hq3⟩)
  intro hfin
  have himg : (Subtype.val '' {p : Nat.Primes | p.val % 4 = 3}) = {q : ℕ | q.Prime ∧
      q % 4 = 3} := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨a, ha_p, ha_3, hqa⟩ ↦ hqa ▸ ⟨ha_p, ha_3⟩, fun ⟨hqp, hq3⟩ ↦ ⟨q, hqp, hq3, rfl⟩⟩
  exact hnat_inf (himg ▸ hfin.image Subtype.val)

namespace Filter.Product

/-- There exists a nonprincipal (`≤ cofinite`) ultrafilter on `Nat.Primes`. -/
theorem exists_ultrafilter_primes_le_cofinite :
    ∃ φ : Ultrafilter Nat.Primes, (φ : Filter Nat.Primes) ≤ cofinite :=
  Ultrafilter.exists_le cofinite

/-- For any cofinite-extending ultrafilter `φ : Ultrafilter Nat.Primes`, the ultraproduct of
`fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p)` is an algebraically closed field of
characteristic zero, whereas every fiber has positive prime characteristic `p.1`. -/
theorem isAlgClosed_and_charZero_algebraicClosure_zmod {φ : Ultrafilter Nat.Primes}
    (hφ : (φ : Filter Nat.Primes) ≤ cofinite) :
    IsAlgClosed ((φ : Filter Nat.Primes).Product
      (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p))) ∧
    CharZero ((φ : Filter Nat.Primes).Product
      (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p))) ∧
    ∀ p : Nat.Primes, ringChar (AlgebraicClosure (ZMod p)) = (p : ℕ) :=
  ⟨inferInstance, charZero_of_le_cofinite_primes hφ,
    fun p ↦ ringChar.eq (AlgebraicClosure (ZMod p)) (p : ℕ)⟩

/-- Existence of a nonprincipal ultraproduct of positive-characteristic algebraically closed fields
that is algebraically closed of characteristic zero. -/
theorem exists_ultrafilter_primes_isAlgClosed_and_charZero :
    ∃ φ : Ultrafilter Nat.Primes,
      (φ : Filter Nat.Primes) ≤ cofinite ∧
      IsAlgClosed ((φ : Filter Nat.Primes).Product
        (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p))) ∧
      CharZero ((φ : Filter Nat.Primes).Product
        (fun p : Nat.Primes ↦ AlgebraicClosure (ZMod p))) := by
  obtain ⟨φ, hφ⟩ := exists_ultrafilter_primes_le_cofinite
  have h := isAlgClosed_and_charZero_algebraicClosure_zmod hφ
  exact ⟨φ, hφ, h.1, h.2.1⟩

/-- For any cofinite-extending ultrafilter `φ : Ultrafilter Nat.Primes` containing
`{p : Nat.Primes | p.1 % 4 = 3}`, the ultraproduct of prime fields `ZMod p` has characteristic
zero yet is not algebraically closed (`X ^ 2 + 1` has no root). -/
theorem charZero_and_not_isAlgClosed_zmod_of_mod_four_eq_three {φ : Ultrafilter Nat.Primes}
    (hφ : (φ : Filter Nat.Primes) ≤ cofinite)
    (hmod : {p : Nat.Primes | p.val % 4 = 3} ∈ φ) :
    CharZero ((φ : Filter Nat.Primes).Product (fun p : Nat.Primes ↦ ZMod p)) ∧
    ¬ IsAlgClosed ((φ : Filter Nat.Primes).Product (fun p : Nat.Primes ↦ ZMod p)) := by
  refine ⟨charZero_of_le_cofinite_primes hφ, fun hac ↦ ?_⟩
  have hsq : IsSquare (-1 : (φ : Filter Nat.Primes).Product (fun p : Nat.Primes ↦ ZMod p)) :=
    @IsAlgClosed.isSquare _ _ hac (-1)
  let negOneSec : (p : Nat.Primes) → ZMod p := fun p ↦ (-1 : ZMod p)
  have hneg : (-1 : (φ : Filter Nat.Primes).Product (fun p : Nat.Primes ↦ ZMod p)) =
      (negOneSec : (φ : Filter Nat.Primes).Product (fun p : Nat.Primes ↦ ZMod p)) := by
    rw [← coe_one, ← coe_neg]; rfl
  rw [hneg, isSquare_coe_iff] at hsq
  obtain ⟨p, hpsq, hp3⟩ := (hsq.and hmod).exists
  exact (ZMod.exists_sq_eq_neg_one_iff (p := (p : ℕ))).mp hpsq hp3

/-- Separating witness: there exists a cofinite-extending ultrafilter `φ : Ultrafilter Nat.Primes`
whose prime-field ultraproduct `(φ : Filter Nat.Primes).Product (fun p ↦ ZMod p)` has
characteristic zero and is not algebraically closed. -/
theorem exists_ultrafilter_primes_charZero_and_not_isAlgClosed_zmod :
    ∃ φ : Ultrafilter Nat.Primes,
      (φ : Filter Nat.Primes) ≤ cofinite ∧
      CharZero ((φ : Filter Nat.Primes).Product (fun p : Nat.Primes ↦ ZMod p)) ∧
      ¬ IsAlgClosed ((φ : Filter Nat.Primes).Product (fun p : Nat.Primes ↦ ZMod p)) := by
  let S : Set Nat.Primes := {p : Nat.Primes | p.val % 4 = 3}
  have hne : Filter.NeBot (cofinite ⊓ 𝓟 S) :=
    Filter.cofinite_inf_principal_neBot_iff.mpr Nat.Primes.infinite_setOf_mod_four_eq_three
  obtain ⟨φ, hφ_le⟩ := @Ultrafilter.exists_le _ (cofinite ⊓ 𝓟 S) hne
  have hφ_cof : (φ : Filter Nat.Primes) ≤ cofinite := hφ_le.trans inf_le_left
  have hφ_S : S ∈ φ := Filter.le_principal_iff.mp (hφ_le.trans inf_le_right)
  have h := charZero_and_not_isAlgClosed_zmod_of_mod_four_eq_three hφ_cof hφ_S
  exact ⟨φ, hφ_cof, h.1, h.2⟩

end Filter.Product

end PrimesUltraproductWitnesses

end
