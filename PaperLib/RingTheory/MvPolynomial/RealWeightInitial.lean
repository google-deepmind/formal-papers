module

public import TauCeti.RingTheory.MvPolynomial.Initial.Weight

/-!
# Real-Weighted Degrees and Initial Forms

For arbitrary real weights `w : σ → ℝ` (including zero and negative weights), this module develops
the real-weighted degree `MvPolynomial.realWeightedDeg` (totalized to `-1` at `0`), initial forms
`MvPolynomial.realWeightInitialForm`, initial homogeneity
`MvPolynomial.IsRealWeightedInitialHomogeneous`, initial algebras
`MvPolynomial.realWeightInitialAlgebra`, `G`-monomials `MvPolynomial.gMonomialEval` and
`MvPolynomial.gMonomialSet`, and weighted isobaric lifts `MvPolynomial.IsWeightedIsobaricFor` /
`MvPolynomial.isobaricLift`.

## Main declarations

* `MvPolynomial.realWeightedDeg`, `MvPolynomial.realWeightInitialForm`: real-weighted degree and
  maximal-weight homogeneous component.
* `MvPolynomial.realWeightInitialForm_natCast`: agreement with `MvPolynomial.weightInitialForm`.
* `MvPolynomial.realWeightInitialForm_mul`: multiplicativity over `[NoZeroDivisors R]`.
* `MvPolynomial.IsRealWeightedInitialHomogeneous`: `realWeightInitialForm w f = f`.
* `MvPolynomial.realWeightInitialFormSet`, `MvPolynomial.realWeightInitialAlgebra`: initial form
  sets and generated `R`-subalgebras.
* `MvPolynomial.gMonomialEval`, `MvPolynomial.gMonomialSet`: finite generator power products.
* `MvPolynomial.IsWeightedIsobaricFor`, `MvPolynomial.isobaricLift`: weighted isobaric lifting.
-/

public section

namespace MvPolynomial

open Finsupp

section RealWeightedDeg

variable {σ R : Type*} [CommSemiring R]

/-- The real-weighted degree of `f : MvPolynomial σ R` for weights `w : σ → ℝ`, equal to the
maximum of `Finsupp.weight w d` over `d ∈ f.support`, and totalized to `-1` at `0`. -/
@[expose] noncomputable def realWeightedDeg (w : σ → ℝ) (f : MvPolynomial σ R) : ℝ :=
  (f.weightedTotalDegree' w).unbotD (-1)

theorem realWeightedDeg_def (w : σ → ℝ) (f : MvPolynomial σ R) :
    realWeightedDeg w f = (f.weightedTotalDegree' w).unbotD (-1) := rfl

/-- The zero polynomial has `realWeightedDeg` equal to `-1`. -/
@[simp] theorem realWeightedDeg_zero (w : σ → ℝ) :
    realWeightedDeg w (0 : MvPolynomial σ R) = -1 := by
  simp [realWeightedDeg_def, weightedTotalDegree'_zero]

theorem weightedTotalDegree'_eq_coe_realWeightedDeg (w : σ → ℝ) {f : MvPolynomial σ R}
    (hf : f ≠ 0) : f.weightedTotalDegree' w = (realWeightedDeg w f : WithBot ℝ) := by
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp ((weightedTotalDegree'_eq_bot_iff w f).not.mpr hf)
  rw [realWeightedDeg_def, ← hr, WithBot.unbotD_coe]

/-- Every monomial in `f.support` has `w`-weight at most `realWeightedDeg w f`. -/
theorem le_realWeightedDeg (w : σ → ℝ) {f : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : d ∈ f.support) :
    Finsupp.weight w d ≤ realWeightedDeg w f := by
  have hf : f ≠ 0 := ne_zero_iff.mpr ⟨d, mem_support_iff.mp hd⟩
  have hsup : (Finsupp.weight w d : WithBot ℝ) ≤ f.weightedTotalDegree' w :=
    Finset.le_sup (f := fun s ↦ (Finsupp.weight w s : WithBot ℝ)) hd
  rwa [weightedTotalDegree'_eq_coe_realWeightedDeg w hf, WithBot.coe_le_coe] at hsup

/-- Every nonzero polynomial attains its `realWeightedDeg` at some exponent in its support. -/
theorem exists_mem_support_weight_eq_realWeightedDeg (w : σ → ℝ) {f : MvPolynomial σ R}
    (hf : f ≠ 0) : ∃ d ∈ f.support, Finsupp.weight w d = realWeightedDeg w f := by
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
    fun s ↦ (Finsupp.weight w s : WithBot ℝ)
  exact ⟨d, hd, WithBot.coe_injective
    (hsup.symm.trans (weightedTotalDegree'_eq_coe_realWeightedDeg w hf))⟩

theorem realWeightedDeg_le_iff (w : σ → ℝ) {f : MvPolynomial σ R} (hf : f ≠ 0) {r : ℝ} :
    realWeightedDeg w f ≤ r ↔ ∀ d ∈ f.support, Finsupp.weight w d ≤ r :=
  ⟨fun h _ hd ↦ (le_realWeightedDeg w hd).trans h, fun h ↦
    let ⟨d, hd, hdw⟩ := exists_mem_support_weight_eq_realWeightedDeg w hf; hdw ▸ h d hd⟩

/-- A nonzero polynomial has `realWeightedDeg w f < r` iff every support exponent has weight `< r`.
-/
theorem realWeightedDeg_lt_iff (w : σ → ℝ) {f : MvPolynomial σ R} (hf : f ≠ 0) {r : ℝ} :
    realWeightedDeg w f < r ↔ ∀ d ∈ f.support, Finsupp.weight w d < r :=
  ⟨fun h _ hd ↦ (le_realWeightedDeg w hd).trans_lt h, fun h ↦
    let ⟨d, hd, hdw⟩ := exists_mem_support_weight_eq_realWeightedDeg w hf; hdw ▸ h d hd⟩

theorem realWeightedDeg_monomial (w : σ → ℝ) (d : σ →₀ ℕ) {r : R} (hr : r ≠ 0) :
    realWeightedDeg w (monomial d r) = Finsupp.weight w d := by
  classical
  refine le_antisymm ((realWeightedDeg_le_iff w (mt monomial_eq_zero.mp hr)).mpr fun e he ↦ ?_)
    (le_realWeightedDeg w (by rw [support_monomial, ite_eq_right hr, Finset.mem_singleton]))
  rw [support_monomial, ite_eq_right hr, Finset.mem_singleton] at he; rw [he]

theorem realWeightedDeg_C (w : σ → ℝ) {r : R} (hr : r ≠ 0) :
    realWeightedDeg w (C r : MvPolynomial σ R) = 0 := by
  rw [C_apply, realWeightedDeg_monomial w 0 hr, map_zero]

theorem realWeightedDeg_one (w : σ → ℝ) [Nontrivial R] :
    realWeightedDeg w (1 : MvPolynomial σ R) = 0 := by rw [← C_1, realWeightedDeg_C w one_ne_zero]

theorem realWeightedDeg_X (w : σ → ℝ) [Nontrivial R] (i : σ) :
    realWeightedDeg w (X i : MvPolynomial σ R) = w i := by
  rw [X, realWeightedDeg_monomial w (Finsupp.single i 1) one_ne_zero, Finsupp.weight_single,
    one_smul]

/-- Real-weighted degree of a nonzero sum is bounded by the maximum of the summands' degrees. -/
theorem realWeightedDeg_add_le (w : σ → ℝ) {f g : MvPolynomial σ R} (hfg : f + g ≠ 0) :
    realWeightedDeg w (f + g) ≤ max (realWeightedDeg w f) (realWeightedDeg w g) := by
  classical
  exact (realWeightedDeg_le_iff w hfg).mpr fun _ hd ↦ (Finset.mem_union.mp (support_add hd)).elim
    (fun h ↦ le_max_of_le_left (le_realWeightedDeg w h))
    (fun h ↦ le_max_of_le_right (le_realWeightedDeg w h))

theorem IsWeightedHomogeneous.realWeightedDeg_eq {w : σ → ℝ} {p : MvPolynomial σ R} {r : ℝ}
    (hp : p.IsWeightedHomogeneous w r) (hp0 : p ≠ 0) : realWeightedDeg w p = r :=
  WithBot.coe_injective
    ((weightedTotalDegree'_eq_coe_realWeightedDeg w hp0).symm.trans (hp.weighted_total_degree hp0))

private lemma weight_natCast (w : σ → ℕ) (d : σ →₀ ℕ) :
    Finsupp.weight (fun i ↦ (w i : ℝ)) d = (Finsupp.weight w d : ℝ) := by
  simp [Finsupp.weight_apply, Finsupp.sum]

/-- For integral weights `w : σ → ℕ`, `realWeightedDeg` casts `weightedTotalDegree` to `ℝ`. -/
theorem realWeightedDeg_natCast (w : σ → ℕ) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    realWeightedDeg (fun i ↦ (w i : ℝ)) p = ((weightedTotalDegree w p : ℕ) : ℝ) := by
  obtain ⟨d, hd, hdw⟩ := exists_mem_support_weight_eq_realWeightedDeg (fun i ↦ (w i : ℝ)) hp
  obtain ⟨e, he, hew⟩ :=
    Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp) (Finsupp.weight w)
  have hwe : weightedTotalDegree w p = Finsupp.weight w e := hew
  exact le_antisymm (hdw ▸ weight_natCast w d ▸ Nat.cast_le.mpr (le_weightedTotalDegree w hd))
    (hwe ▸ weight_natCast w e ▸ le_realWeightedDeg (fun i ↦ (w i : ℝ)) he)

end RealWeightedDeg

@[simp] theorem realWeightedDeg_neg {σ R : Type*} [CommRing R] (w : σ → ℝ)
    (f : MvPolynomial σ R) : realWeightedDeg w (-f) = realWeightedDeg w f := by
  simp [realWeightedDeg_def, weightedTotalDegree', MvPolynomial.support_neg]

section RealWeightInitialForm

variable {σ R : Type*} [CommSemiring R]

/-- The real-weighted initial form of `f : MvPolynomial σ R` with respect to `w : σ → ℝ`,
retaining all terms of maximal `w`-weight (and equal to `0` at `f = 0`). -/
@[expose] noncomputable def realWeightInitialForm (w : σ → ℝ) (f : MvPolynomial σ R) :
    MvPolynomial σ R :=
  weightedHomogeneousComponent w (realWeightedDeg w f) f

theorem realWeightInitialForm_def (w : σ → ℝ) (f : MvPolynomial σ R) :
    realWeightInitialForm w f = weightedHomogeneousComponent w (realWeightedDeg w f) f := rfl

@[simp] theorem realWeightInitialForm_zero (w : σ → ℝ) :
    realWeightInitialForm w (0 : MvPolynomial σ R) = 0 := map_zero _

theorem coeff_realWeightInitialForm (w : σ → ℝ) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (realWeightInitialForm w f).coeff d =
      if Finsupp.weight w d = realWeightedDeg w f then f.coeff d else 0 := by
  classical exact coeff_weightedHomogeneousComponent _ _ _

theorem support_realWeightInitialForm (w : σ → ℝ) (f : MvPolynomial σ R) :
    (realWeightInitialForm w f).support =
      {d ∈ f.support | Finsupp.weight w d = realWeightedDeg w f} := by
  classical exact support_weightedHomogeneousComponent _ _

theorem support_realWeightInitialForm_subset (w : σ → ℝ) (f : MvPolynomial σ R) :
    (realWeightInitialForm w f).support ⊆ f.support := by
  rw [support_realWeightInitialForm]; exact Finset.filter_subset _ _

/-- A polynomial vanishes if and only if its real-weighted initial form vanishes. -/
@[simp] theorem realWeightInitialForm_eq_zero_iff (w : σ → ℝ) (f : MvPolynomial σ R) :
    realWeightInitialForm w f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hf; obtain ⟨d, hd, he⟩ := exists_mem_support_weight_eq_realWeightedDeg w hf
  have hc := congrArg (fun q : MvPolynomial σ R ↦ q.coeff d) h
  rw [coeff_realWeightInitialForm, ite_eq_left he] at hc; exact mem_support_iff.mp hd hc

/-- The real-weighted initial form of `f` is weighted homogeneous of weight `realWeightedDeg w f`.
-/
theorem isWeightedHomogeneous_realWeightInitialForm (w : σ → ℝ) (f : MvPolynomial σ R) :
    (realWeightInitialForm w f).IsWeightedHomogeneous w (realWeightedDeg w f) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem IsWeightedHomogeneous.realWeightInitialForm {w : σ → ℝ} {p : MvPolynomial σ R} {r : ℝ}
    (hp : p.IsWeightedHomogeneous w r) : realWeightInitialForm w p = p := by
  by_cases h : p = 0; · simp [h]
  rw [realWeightInitialForm_def, hp.realWeightedDeg_eq h, weightedHomogeneousComponent_eq_self hp]

@[simp] theorem realWeightedDeg_realWeightInitialForm (w : σ → ℝ) (f : MvPolynomial σ R) :
    realWeightedDeg w (realWeightInitialForm w f) = realWeightedDeg w f := by
  by_cases hf : f = 0; · simp [hf]
  exact (isWeightedHomogeneous_realWeightInitialForm w f).realWeightedDeg_eq
    ((realWeightInitialForm_eq_zero_iff w f).not.mpr hf)

@[simp] theorem realWeightInitialForm_realWeightInitialForm (w : σ → ℝ) (f : MvPolynomial σ R) :
    realWeightInitialForm w (realWeightInitialForm w f) = realWeightInitialForm w f :=
  (isWeightedHomogeneous_realWeightInitialForm w f).realWeightInitialForm

@[simp] theorem realWeightInitialForm_monomial (w : σ → ℝ) (d : σ →₀ ℕ) (r : R) :
    realWeightInitialForm w (monomial d r) = monomial d r :=
  (isWeightedHomogeneous_monomial w d r rfl).realWeightInitialForm

@[simp] theorem realWeightInitialForm_C (w : σ → ℝ) (r : R) :
    realWeightInitialForm w (C r : MvPolynomial σ R) = C r :=
  (isWeightedHomogeneous_C w r).realWeightInitialForm

@[simp] theorem realWeightInitialForm_one (w : σ → ℝ) :
    realWeightInitialForm w (1 : MvPolynomial σ R) = 1 :=
  (isWeightedHomogeneous_one R w).realWeightInitialForm

@[simp] theorem realWeightInitialForm_X (w : σ → ℝ) (i : σ) :
    realWeightInitialForm w (X i : MvPolynomial σ R) = X i :=
  (isWeightedHomogeneous_X R w i).realWeightInitialForm

private lemma weightedHomogeneousComponent_eq_zero_of_realWeightedDeg_lt
    (w : σ → ℝ) {f : MvPolynomial σ R} {r : ℝ} (h : realWeightedDeg w f < r) :
    weightedHomogeneousComponent w r f = 0 := by
  by_cases hf : f = 0; · simp [hf]
  exact weightedHomogeneousComponent_eq_zero' r f fun _ hd ↦
    ((le_realWeightedDeg w hd).trans_lt h).ne

private lemma realWeightedDeg_eq_of_component_ne_zero {w : σ → ℝ} {f : MvPolynomial σ R} {r : ℝ}
    (hne : weightedHomogeneousComponent w r f ≠ 0) (hle : realWeightedDeg w f ≤ r) :
    realWeightedDeg w f = r :=
  le_antisymm hle (le_of_not_gt fun hlt ↦
    hne (weightedHomogeneousComponent_eq_zero_of_realWeightedDeg_lt w hlt))

/-- If `q ≠ 0` and `realWeightedDeg w p < realWeightedDeg w q`, the initial form of `p + q` equals
the initial form of `q`. -/
theorem realWeightInitialForm_add_of_lt (w : σ → ℝ) {p q : MvPolynomial σ R} (hq : q ≠ 0)
    (h : realWeightedDeg w p < realWeightedDeg w q) :
    realWeightInitialForm w (p + q) = realWeightInitialForm w q := by
  have hc : weightedHomogeneousComponent w (realWeightedDeg w q) (p + q) =
      realWeightInitialForm w q := by
    rw [map_add, weightedHomogeneousComponent_eq_zero_of_realWeightedDeg_lt w h, zero_add,
      realWeightInitialForm_def]
  have hne : weightedHomogeneousComponent w (realWeightedDeg w q) (p + q) ≠ 0 :=
    hc.symm ▸ (realWeightInitialForm_eq_zero_iff w q).not.mpr hq
  rw [realWeightInitialForm_def, realWeightedDeg_eq_of_component_ne_zero hne
    ((realWeightedDeg_add_le w fun h0 ↦ hne (by simp [h0])).trans (max_le h.le le_rfl)), hc]

/-- Symmetric form of `realWeightInitialForm_add_of_lt`. -/
theorem realWeightInitialForm_add_of_gt (w : σ → ℝ) {p q : MvPolynomial σ R} (hp : p ≠ 0)
    (h : realWeightedDeg w q < realWeightedDeg w p) :
    realWeightInitialForm w (p + q) = realWeightInitialForm w p := by
  rw [add_comm]; exact realWeightInitialForm_add_of_lt w hp h

/-- If `realWeightedDeg w p = realWeightedDeg w q` and the initial forms do not cancel, the initial
form of `p + q` is the sum of the initial forms. -/
theorem realWeightInitialForm_add_of_eq (w : σ → ℝ) {p q : MvPolynomial σ R}
    (h : realWeightedDeg w p = realWeightedDeg w q)
    (hne : realWeightInitialForm w p + realWeightInitialForm w q ≠ 0) :
    realWeightInitialForm w (p + q) = realWeightInitialForm w p + realWeightInitialForm w q := by
  have hc : weightedHomogeneousComponent w (realWeightedDeg w p) (p + q) =
      realWeightInitialForm w p + realWeightInitialForm w q := by
    simp only [map_add, realWeightInitialForm_def, h]
  rw [realWeightInitialForm_def, realWeightedDeg_eq_of_component_ne_zero (hc.symm ▸ hne)
    ((realWeightedDeg_add_le w fun h0 ↦ hne (hc.symm.trans (by simp [h0]))).trans
      (by simp [h])), hc]

/-- For integral weights `w : σ → ℕ`, `realWeightInitialForm` coincides with
`MvPolynomial.weightInitialForm`. -/
theorem realWeightInitialForm_natCast (w : σ → ℕ) (p : MvPolynomial σ R) :
    realWeightInitialForm (fun i ↦ (w i : ℝ)) p = weightInitialForm w p := by
  by_cases hp : p = 0; · simp [hp]
  ext d; simp only [coeff_realWeightInitialForm, coeff_weightInitialForm,
    realWeightedDeg_natCast w hp, weight_natCast w d, Nat.cast_inj]

end RealWeightInitialForm

section RealWeightInitialFormRing

variable {σ R : Type*} [CommRing R]

@[simp] theorem realWeightInitialForm_neg (w : σ → ℝ) (f : MvPolynomial σ R) :
    realWeightInitialForm w (-f) = -realWeightInitialForm w f := by
  rw [realWeightInitialForm_def, realWeightedDeg_neg, map_neg, realWeightInitialForm_def]

/-- Every monomial in `f - realWeightInitialForm w f` has `w`-weight strictly less than
`realWeightedDeg w f`. -/
theorem weight_lt_of_mem_support_sub_realWeightInitialForm (w : σ → ℝ)
    {f : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : d ∈ (f - realWeightInitialForm w f).support) :
    Finsupp.weight w d < realWeightedDeg w f := by
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_realWeightInitialForm] at hd
  have hf : f.coeff d ≠ 0 := fun hf0 ↦ by simp [hf0] at hd
  have hne : Finsupp.weight w d ≠ realWeightedDeg w f := fun heq ↦ by simp [heq] at hd
  exact lt_of_le_of_ne (le_realWeightedDeg w (mem_support_iff.mpr hf)) hne

/-- If `h ≠ 0` and all terms of `f - h` have `w`-weight `< realWeightedDeg w h`, then `f` and `h`
share the same real-weighted initial form. -/
theorem realWeightInitialForm_eq_of_sub_support_lt (w : σ → ℝ) {f h : MvPolynomial σ R}
    (hh : h ≠ 0) (hlt : ∀ d ∈ (f - h).support, Finsupp.weight w d < realWeightedDeg w h) :
    realWeightInitialForm w f = realWeightInitialForm w h := by
  by_cases hfh : f - h = 0; · rw [sub_eq_zero.mp hfh]
  rw [← sub_add_cancel f h]
  exact realWeightInitialForm_add_of_lt w hh ((realWeightedDeg_lt_iff w hfh).mpr hlt)

/-- If `h ≠ 0` and all terms of `f - h` have `w`-weight `< realWeightedDeg w h`, then
`realWeightedDeg w f = realWeightedDeg w h`. -/
theorem realWeightedDeg_eq_of_sub_support_lt (w : σ → ℝ) {f h : MvPolynomial σ R} (hh : h ≠ 0)
    (hlt : ∀ d ∈ (f - h).support, Finsupp.weight w d < realWeightedDeg w h) :
    realWeightedDeg w f = realWeightedDeg w h := by
  rw [← realWeightedDeg_realWeightInitialForm w f,
    realWeightInitialForm_eq_of_sub_support_lt w hh hlt, realWeightedDeg_realWeightInitialForm]

end RealWeightInitialFormRing

section Multiplicativity

variable {σ R : Type*} [CommSemiring R]

private lemma weightedHomogeneousComponent_realWeightedDeg_add (w : σ → ℝ)
    (p q : MvPolynomial σ R) :
    weightedHomogeneousComponent w (realWeightedDeg w p + realWeightedDeg w q) (p * q) =
      realWeightInitialForm w p * realWeightInitialForm w q := by
  classical
  ext d; rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [coeff_realWeightInitialForm, coeff_realWeightInitialForm]
    by_cases hxp : p.coeff x.1 = 0; · simp [hxp]
    by_cases hxq : q.coeff x.2 = 0; · simp [hxq]
    have hp := le_realWeightedDeg w (mem_support_iff.mpr hxp)
    have hq := le_realWeightedDeg w (mem_support_iff.mpr hxq)
    have hxw : Finsupp.weight w x.1 + Finsupp.weight w x.2 =
        realWeightedDeg w p + realWeightedDeg w q := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    simp [show Finsupp.weight w x.1 = realWeightedDeg w p by linarith,
      show Finsupp.weight w x.2 = realWeightedDeg w q by linarith]
  · symm; refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_realWeightInitialForm, coeff_realWeightInitialForm]
    have hxw : Finsupp.weight w x.1 + Finsupp.weight w x.2 = Finsupp.weight w d := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx]
    split_ifs <;> simp_all

variable [NoZeroDivisors R]

/-- Over a semiring without zero divisors, real-weighted degree is additive on nonzero products
for arbitrary real weights `w : σ → ℝ`. -/
theorem realWeightedDeg_mul (w : σ → ℝ) {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    realWeightedDeg w (f * g) = realWeightedDeg w f + realWeightedDeg w g := by
  classical
  have hne : weightedHomogeneousComponent w
      (realWeightedDeg w f + realWeightedDeg w g) (f * g) ≠ 0 :=
    weightedHomogeneousComponent_realWeightedDeg_add w f g ▸
      mul_ne_zero ((realWeightInitialForm_eq_zero_iff w f).not.mpr hf)
        ((realWeightInitialForm_eq_zero_iff w g).not.mpr hg)
  refine realWeightedDeg_eq_of_component_ne_zero hne
    ((realWeightedDeg_le_iff w (mul_ne_zero hf hg)).mpr fun d hd ↦ ?_)
  rw [mem_support_iff, coeff_mul] at hd
  obtain ⟨x, hx, hxz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [← Finset.mem_antidiagonal.mp hx, map_add]
  exact add_le_add (le_realWeightedDeg w (mem_support_iff.mpr (left_ne_zero_of_mul hxz)))
    (le_realWeightedDeg w (mem_support_iff.mpr (right_ne_zero_of_mul hxz)))

/-- Over a semiring without zero divisors, `realWeightInitialForm` preserves multiplication for
arbitrary real weights `w : σ → ℝ`. -/
@[simp] theorem realWeightInitialForm_mul (w : σ → ℝ) (f g : MvPolynomial σ R) :
    realWeightInitialForm w (f * g) = realWeightInitialForm w f * realWeightInitialForm w g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  rw [realWeightInitialForm_def, realWeightedDeg_mul w hf hg,
    weightedHomogeneousComponent_realWeightedDeg_add]

/-- Multiplication by a constant polynomial commutes with taking real-weighted initial forms. -/
theorem realWeightInitialForm_C_mul (w : σ → ℝ) (r : R) (f : MvPolynomial σ R) :
    realWeightInitialForm w (C r * f) = C r * realWeightInitialForm w f := by
  rw [realWeightInitialForm_mul, realWeightInitialForm_C]

/-- Powers commute with taking real-weighted initial forms. -/
theorem realWeightInitialForm_pow (w : σ → ℝ) (f : MvPolynomial σ R) (n : ℕ) :
    realWeightInitialForm w (f ^ n) = realWeightInitialForm w f ^ n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [pow_succ, pow_succ, realWeightInitialForm_mul, ih]

/-- Finite products commute with taking real-weighted initial forms. -/
theorem realWeightInitialForm_prod {ι : Type*} (w : σ → ℝ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    realWeightInitialForm w (∏ i ∈ s, f i) = ∏ i ∈ s, realWeightInitialForm w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, realWeightInitialForm_mul, ih]

theorem realWeightedDeg_pow (w : σ → ℝ) {f : MvPolynomial σ R} (hf : f ≠ 0) (n : ℕ) :
    realWeightedDeg w (f ^ n) = n * realWeightedDeg w f := by
  induction n with
  | zero =>
    obtain ⟨d, hd⟩ := support_nonempty.mpr hf
    have : Nontrivial R := ⟨⟨f.coeff d, 0, mem_support_iff.mp hd⟩⟩; simp [realWeightedDeg_one]
  | succ _ ih => rw [pow_succ, realWeightedDeg_mul w (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem realWeightedDeg_prod {ι : Type*} [Nontrivial R] (w : σ → ℝ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, f i ≠ 0) :
    realWeightedDeg w (∏ i ∈ s, f i) = ∑ i ∈ s, realWeightedDeg w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realWeightedDeg_one]
  | insert i s his ih =>
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert his, Finset.sum_insert his, realWeightedDeg_mul w
      (hf i (Finset.mem_insert_self i s)) (Finset.prod_ne_zero_iff.mpr hfs), ih hfs]

end Multiplicativity

section InitialHomogeneous

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `f` is `w`-initial homogeneous if `realWeightInitialForm w f = f`. -/
def IsRealWeightedInitialHomogeneous (w : σ → ℝ) (f : MvPolynomial σ R) : Prop :=
  realWeightInitialForm w f = f

theorem isRealWeightedInitialHomogeneous_iff (w : σ → ℝ) (f : MvPolynomial σ R) :
    IsRealWeightedInitialHomogeneous w f ↔ realWeightInitialForm w f = f := Iff.rfl

theorem isRealWeightedInitialHomogeneous_iff_isWeightedHomogeneous (w : σ → ℝ)
    (f : MvPolynomial σ R) :
    IsRealWeightedInitialHomogeneous w f ↔ f.IsWeightedHomogeneous w (realWeightedDeg w f) :=
  ⟨fun h ↦ by have h' := isWeightedHomogeneous_realWeightInitialForm w f; rwa [h] at h',
    fun h ↦ h.realWeightInitialForm⟩

/-- A polynomial is `w`-initial homogeneous iff it is weighted homogeneous of some real weight. -/
theorem isRealWeightedInitialHomogeneous_iff_exists_isWeightedHomogeneous (w : σ → ℝ)
    (f : MvPolynomial σ R) :
    IsRealWeightedInitialHomogeneous w f ↔ ∃ r : ℝ, f.IsWeightedHomogeneous w r :=
  ⟨fun h ↦ ⟨_, (isRealWeightedInitialHomogeneous_iff_isWeightedHomogeneous w f).mp h⟩,
    fun ⟨_, hr⟩ ↦ hr.realWeightInitialForm⟩

theorem IsWeightedHomogeneous.isRealWeightedInitialHomogeneous {w : σ → ℝ}
    {f : MvPolynomial σ R} {r : ℝ} (hf : f.IsWeightedHomogeneous w r) :
    IsRealWeightedInitialHomogeneous w f := hf.realWeightInitialForm

@[simp] theorem isRealWeightedInitialHomogeneous_zero (w : σ → ℝ) :
    IsRealWeightedInitialHomogeneous w (0 : MvPolynomial σ R) := realWeightInitialForm_zero w

@[simp] theorem isRealWeightedInitialHomogeneous_one (w : σ → ℝ) :
    IsRealWeightedInitialHomogeneous w (1 : MvPolynomial σ R) := realWeightInitialForm_one w

@[simp] theorem isRealWeightedInitialHomogeneous_C (w : σ → ℝ) (r : R) :
    IsRealWeightedInitialHomogeneous w (C r : MvPolynomial σ R) := realWeightInitialForm_C w r

@[simp] theorem isRealWeightedInitialHomogeneous_X (w : σ → ℝ) (i : σ) :
    IsRealWeightedInitialHomogeneous w (X i : MvPolynomial σ R) := realWeightInitialForm_X w i

@[simp] theorem isRealWeightedInitialHomogeneous_monomial (w : σ → ℝ) (d : σ →₀ ℕ) (r : R) :
    IsRealWeightedInitialHomogeneous w (monomial d r) := realWeightInitialForm_monomial w d r

@[simp] theorem isRealWeightedInitialHomogeneous_realWeightInitialForm (w : σ → ℝ)
    (f : MvPolynomial σ R) : IsRealWeightedInitialHomogeneous w (realWeightInitialForm w f) :=
  realWeightInitialForm_realWeightInitialForm w f

theorem IsRealWeightedInitialHomogeneous.mul {w : σ → ℝ} {f g : MvPolynomial σ R}
    (hf : IsRealWeightedInitialHomogeneous w f) (hg : IsRealWeightedInitialHomogeneous w g) :
    IsRealWeightedInitialHomogeneous w (f * g) := by
  rw [isRealWeightedInitialHomogeneous_iff_exists_isWeightedHomogeneous] at hf hg ⊢
  obtain ⟨r₁, hr₁⟩ := hf; obtain ⟨r₂, hr₂⟩ := hg; exact ⟨r₁ + r₂, hr₁.mul hr₂⟩

theorem IsRealWeightedInitialHomogeneous.C_mul {w : σ → ℝ} {f : MvPolynomial σ R}
    (hf : IsRealWeightedInitialHomogeneous w f) (r : R) :
    IsRealWeightedInitialHomogeneous w (C r * f) := (isRealWeightedInitialHomogeneous_C w r).mul hf

theorem IsRealWeightedInitialHomogeneous.pow {w : σ → ℝ} {f : MvPolynomial σ R}
    (hf : IsRealWeightedInitialHomogeneous w f) (n : ℕ) :
    IsRealWeightedInitialHomogeneous w (f ^ n) := by
  induction n with | zero => simp | succ _ ih => simpa [pow_succ] using ih.mul hf

theorem IsRealWeightedInitialHomogeneous.prod {ι : Type*} (w : σ → ℝ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, IsRealWeightedInitialHomogeneous w (f i)) :
    IsRealWeightedInitialHomogeneous w (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end InitialHomogeneous

theorem IsRealWeightedInitialHomogeneous.neg {σ R : Type*} [CommRing R] {w : σ → ℝ}
    {f : MvPolynomial σ R} (hf : IsRealWeightedInitialHomogeneous w f) :
    IsRealWeightedInitialHomogeneous w (-f) := by
  rw [IsRealWeightedInitialHomogeneous, realWeightInitialForm_neg, hf]

section InitialAlgebra

variable {σ R : Type*} [CommSemiring R]

/-- The set of `w`-initial forms of a set of polynomials `G`. -/
@[expose] noncomputable def realWeightInitialFormSet (w : σ → ℝ) (G : Set (MvPolynomial σ R)) :
    Set (MvPolynomial σ R) := realWeightInitialForm w '' G

theorem realWeightInitialFormSet_def (w : σ → ℝ) (G : Set (MvPolynomial σ R)) :
    realWeightInitialFormSet w G = realWeightInitialForm w '' G := rfl

theorem mem_realWeightInitialFormSet_iff (w : σ → ℝ) (G : Set (MvPolynomial σ R))
    (h : MvPolynomial σ R) :
    h ∈ realWeightInitialFormSet w G ↔ ∃ f ∈ G, realWeightInitialForm w f = h := Iff.rfl

theorem realWeightInitialFormSet_mono (w : σ → ℝ) {G₁ G₂ : Set (MvPolynomial σ R)} (h : G₁ ⊆ G₂) :
    realWeightInitialFormSet w G₁ ⊆ realWeightInitialFormSet w G₂ := Set.image_mono h

@[simp] theorem realWeightInitialFormSet_idem (w : σ → ℝ) (G : Set (MvPolynomial σ R)) :
    realWeightInitialFormSet w (realWeightInitialFormSet w G) = realWeightInitialFormSet w G := by
  simp [realWeightInitialFormSet_def, Set.image_image]

/-- The real-weight initial `R`-subalgebra generated by the `w`-initial forms of `G`. -/
@[expose] noncomputable def realWeightInitialAlgebra (w : σ → ℝ) (G : Set (MvPolynomial σ R)) :
    Subalgebra R (MvPolynomial σ R) := Algebra.adjoin R (realWeightInitialFormSet w G)

theorem realWeightInitialAlgebra_def (w : σ → ℝ) (G : Set (MvPolynomial σ R)) :
    realWeightInitialAlgebra w G = Algebra.adjoin R (realWeightInitialFormSet w G) := rfl

/-- Monotonicity of `realWeightInitialAlgebra` with respect to generating sets. -/
theorem realWeightInitialAlgebra_mono (w : σ → ℝ) {G₁ G₂ : Set (MvPolynomial σ R)} (h : G₁ ⊆ G₂) :
    realWeightInitialAlgebra w G₁ ≤ realWeightInitialAlgebra w G₂ :=
  Algebra.adjoin_mono (realWeightInitialFormSet_mono w h)

/-- Every `w`-initial form of an element of `G` belongs to `realWeightInitialAlgebra w G`. -/
theorem subset_realWeightInitialAlgebra (w : σ → ℝ) (G : Set (MvPolynomial σ R)) :
    realWeightInitialFormSet w G ⊆ realWeightInitialAlgebra w G := Algebra.subset_adjoin

theorem realWeightInitialForm_mem_realWeightInitialAlgebra (w : σ → ℝ)
    {G : Set (MvPolynomial σ R)} {f : MvPolynomial σ R} (hf : f ∈ G) :
    realWeightInitialForm w f ∈ realWeightInitialAlgebra w G := Algebra.subset_adjoin ⟨f, hf, rfl⟩

theorem realWeightInitialAlgebra_range {ι : Type*} (w : σ → ℝ) (g : ι → MvPolynomial σ R) :
    realWeightInitialAlgebra w (Set.range g) =
      Algebra.adjoin R (Set.range (realWeightInitialForm w ∘ g)) := by
  rw [realWeightInitialAlgebra_def, realWeightInitialFormSet_def, Set.range_comp]

/-- Every weighted homogeneous component of an element of `realWeightInitialAlgebra w G` stays in
`realWeightInitialAlgebra w G`. -/
theorem weightedHomogeneousComponent_mem_realWeightInitialAlgebra (w : σ → ℝ)
    (G : Set (MvPolynomial σ R)) {p : MvPolynomial σ R} (hp : p ∈ realWeightInitialAlgebra w G)
    (r : ℝ) : weightedHomogeneousComponent w r p ∈ realWeightInitialAlgebra w G := by
  rw [realWeightInitialAlgebra_def, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hp
  rw [← Subalgebra.mem_toSubmodule]
  induction hp using Submodule.span_induction with
  | mem x hx =>
    have hhom : IsRealWeightedInitialHomogeneous w x := by
      induction hx using Submonoid.closure_induction with
      | mem _ hy =>
        obtain ⟨f, -, rfl⟩ := hy; exact isRealWeightedInitialHomogeneous_realWeightInitialForm w f
      | one => exact isRealWeightedInitialHomogeneous_one w
      | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul ih₂
    classical
    rw [weightedHomogeneousComponent_of_mem
      ((isRealWeightedInitialHomogeneous_iff_isWeightedHomogeneous w x).mp hhom)]
    split_ifs
    · rw [realWeightInitialAlgebra_def, Algebra.adjoin_eq_span]; exact Submodule.subset_span hx
    · exact zero_mem _
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- Every element of `realWeightInitialAlgebra w G` has its `w`-initial form in the algebra. -/
theorem realWeightInitialForm_mem_of_mem_realWeightInitialAlgebra (w : σ → ℝ)
    (G : Set (MvPolynomial σ R)) {p : MvPolynomial σ R} (hp : p ∈ realWeightInitialAlgebra w G) :
    realWeightInitialForm w p ∈ realWeightInitialAlgebra w G :=
  weightedHomogeneousComponent_mem_realWeightInitialAlgebra w G hp (realWeightedDeg w p)

/-- Taking the real-weight initial algebra is idempotent. -/
@[simp] theorem realWeightInitialAlgebra_idem (w : σ → ℝ) (G : Set (MvPolynomial σ R)) :
    realWeightInitialAlgebra w (realWeightInitialAlgebra w G) = realWeightInitialAlgebra w G :=
  le_antisymm
    (Algebra.adjoin_le fun _ ⟨_, hp, h⟩ ↦
      h ▸ realWeightInitialForm_mem_of_mem_realWeightInitialAlgebra w G hp)
    (Algebra.adjoin_mono fun _ ⟨f, hf, h⟩ ↦ h ▸ ⟨_,
      realWeightInitialForm_mem_realWeightInitialAlgebra w hf,
      realWeightInitialForm_realWeightInitialForm w f⟩)

end InitialAlgebra

section GMonomial

variable {σ R : Type*} [CommSemiring R]

/-- The `g`-monomial (finite power product) `∏ i, g i ^ α i` associated to `α : ι →₀ ℕ`. -/
@[expose] noncomputable def gMonomialEval {ι : Type*} (g : ι → MvPolynomial σ R) (α : ι →₀ ℕ) :
    MvPolynomial σ R := α.prod fun i k ↦ g i ^ k

theorem gMonomialEval_def {ι : Type*} (g : ι → MvPolynomial σ R) (α : ι →₀ ℕ) :
    gMonomialEval g α = α.prod fun i k ↦ g i ^ k := rfl

@[simp] theorem gMonomialEval_zero {ι : Type*} (g : ι → MvPolynomial σ R) :
    gMonomialEval g 0 = 1 := by simp [gMonomialEval_def]

@[simp] theorem gMonomialEval_single {ι : Type*} (g : ι → MvPolynomial σ R) (i : ι) (n : ℕ) :
    gMonomialEval g (Finsupp.single i n) = g i ^ n := by
  simp [gMonomialEval_def, Finsupp.prod_single_index]

theorem gMonomialEval_add {ι : Type*} (g : ι → MvPolynomial σ R) (α β : ι →₀ ℕ) :
    gMonomialEval g (α + β) = gMonomialEval g α * gMonomialEval g β := by
  simp only [gMonomialEval_def]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- The set of all `G`-monomials, i.e., finite power products of elements of `G`. -/
@[expose] noncomputable def gMonomialSet (G : Set (MvPolynomial σ R)) : Set (MvPolynomial σ R) :=
  Set.range (gMonomialEval (Subtype.val : G → MvPolynomial σ R))

theorem gMonomialSet_def (G : Set (MvPolynomial σ R)) :
    gMonomialSet G = Set.range (gMonomialEval (Subtype.val : G → MvPolynomial σ R)) := rfl

theorem mem_gMonomialSet_iff (G : Set (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    f ∈ gMonomialSet G ↔ ∃ α : G →₀ ℕ, gMonomialEval Subtype.val α = f := Iff.rfl

private lemma range_gMonomialEval_eq_coe_submonoidClosure {ι : Type*} (g : ι → MvPolynomial σ R) :
    Set.range (gMonomialEval g) = (Submonoid.closure (Set.range g) : Set (MvPolynomial σ R)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨α, rfl⟩; rw [gMonomialEval_def, Finsupp.prod]
    exact SetLike.mem_coe.mpr (Submonoid.prod_mem _ fun i _ ↦
      pow_mem (Submonoid.subset_closure (Set.mem_range_self i)) _)
  · intro f hf
    induction hf using Submonoid.closure_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact ⟨Finsupp.single i 1, by simp⟩
    | one => exact ⟨0, gMonomialEval_zero _⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨α, rfl⟩ := ih₁; obtain ⟨β, rfl⟩ := ih₂; exact ⟨α + β, gMonomialEval_add g α β⟩

theorem gMonomialSet_eq_coe_submonoidClosure (G : Set (MvPolynomial σ R)) :
    gMonomialSet G = (Submonoid.closure G : Set (MvPolynomial σ R)) := by
  rw [gMonomialSet_def, range_gMonomialEval_eq_coe_submonoidClosure, Subtype.range_coe]

theorem mem_gMonomialSet_iff_exists_fin (G : Set (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    f ∈ gMonomialSet G ↔
      ∃ (m : ℕ) (g : Fin m → G) (α : Fin m → ℕ), ∏ i, (g i : MvPolynomial σ R) ^ α i = f := by
  rw [gMonomialSet_eq_coe_submonoidClosure]
  refine ⟨fun hf ↦ ?_, fun ⟨_, g, α, h⟩ ↦
    h ▸ Submonoid.prod_mem _ fun i _ ↦ pow_mem (Submonoid.subset_closure (g i).property) _⟩
  induction hf using Submonoid.closure_induction with
  | mem x hx => exact ⟨1, fun _ ↦ ⟨x, hx⟩, fun _ ↦ 1, by simp⟩
  | one => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨m₁, g₁, α₁, rfl⟩ := ih₁; obtain ⟨m₂, g₂, α₂, rfl⟩ := ih₂
    exact ⟨m₁ + m₂, Fin.append g₁ g₂, Fin.append α₁ α₂, by simp [Fin.prod_univ_add]⟩

/-- The `R`-linear span of `gMonomialSet G` equals the `R`-subalgebra generated by `G`. -/
theorem span_gMonomialSet_eq_adjoin (G : Set (MvPolynomial σ R)) :
    Submodule.span R (gMonomialSet G) = (Algebra.adjoin R G).toSubmodule := by
  rw [gMonomialSet_eq_coe_submonoidClosure, Algebra.adjoin_eq_span]

theorem span_gMonomialSet_range_eq_adjoin {ι : Type*} (g : ι → MvPolynomial σ R) :
    Submodule.span R (Set.range (gMonomialEval g)) =
      (Algebra.adjoin R (Set.range g)).toSubmodule := by
  rw [range_gMonomialEval_eq_coe_submonoidClosure, Algebra.adjoin_eq_span]

/-- Over a semiring without zero divisors, `realWeightInitialForm` commutes with `g`-monomial
products. -/
theorem realWeightInitialForm_gMonomialEval [NoZeroDivisors R] {ι : Type*} (w : σ → ℝ)
    (g : ι → MvPolynomial σ R) (α : ι →₀ ℕ) :
    realWeightInitialForm w (gMonomialEval g α) =
      gMonomialEval (fun i ↦ realWeightInitialForm w (g i)) α := by
  simp only [gMonomialEval_def, Finsupp.prod]; rw [realWeightInitialForm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ realWeightInitialForm_pow w (g i) (α i)

/-- Under nonzero generator hypotheses on `α.support`, the real-weighted degree of a `g`-monomial
equals the weighted sum of `realWeightedDeg w (g i)`. -/
theorem realWeightedDeg_gMonomialEval [NoZeroDivisors R] [Nontrivial R] {ι : Type*} (w : σ → ℝ)
    (g : ι → MvPolynomial σ R) {α : ι →₀ ℕ} (hg : ∀ i ∈ α.support, g i ≠ 0) :
    realWeightedDeg w (gMonomialEval g α) =
      Finsupp.weight (fun i ↦ realWeightedDeg w (g i)) α := by
  simp only [gMonomialEval_def, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  rw [realWeightedDeg_prod w α.support _ fun i hi ↦ pow_ne_zero (α i) (hg i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [realWeightedDeg_pow w (hg i hi) (α i), nsmul_eq_mul]

end GMonomial

section IsobaricLift

variable {σ ι R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- A polynomial `P : MvPolynomial ι R` is a weighted isobaric lift of `h : MvPolynomial σ R`
along `g : ι → MvPolynomial σ R` for weights `w` if substituting `realWeightInitialForm w (g i)`
into `P` gives `h`, every variable in `P` indexes a nonzero `g i`, and every monomial of `P` has
weighted degree `realWeightedDeg w h` under `i ↦ realWeightedDeg w (g i)`. -/
def IsWeightedIsobaricFor (w : σ → ℝ) (g : ι → MvPolynomial σ R) (h : MvPolynomial σ R)
    (P : MvPolynomial ι R) : Prop :=
  aeval (fun i ↦ realWeightInitialForm w (g i)) P = h ∧
    ∀ α ∈ P.support, (∀ i ∈ α.support, g i ≠ 0) ∧
      Finsupp.weight (fun i ↦ realWeightedDeg w (g i)) α = realWeightedDeg w h

theorem isWeightedIsobaricFor_iff (w : σ → ℝ) (g : ι → MvPolynomial σ R)
    (h : MvPolynomial σ R) (P : MvPolynomial ι R) :
    IsWeightedIsobaricFor w g h P ↔
      aeval (fun i ↦ realWeightInitialForm w (g i)) P = h ∧
        ∀ α ∈ P.support, (∀ i ∈ α.support, g i ≠ 0) ∧
          Finsupp.weight (fun i ↦ realWeightedDeg w (g i)) α = realWeightedDeg w h := Iff.rfl

theorem IsWeightedIsobaricFor.aeval_eq {w : σ → ℝ} {g : ι → MvPolynomial σ R}
    {h : MvPolynomial σ R} {P : MvPolynomial ι R} (hP : IsWeightedIsobaricFor w g h P) :
    aeval (fun i ↦ realWeightInitialForm w (g i)) P = h := hP.1

theorem IsWeightedIsobaricFor.ne_zero_of_mem_support {w : σ → ℝ} {g : ι → MvPolynomial σ R}
    {h : MvPolynomial σ R} {P : MvPolynomial ι R} (hP : IsWeightedIsobaricFor w g h P)
    {α : ι →₀ ℕ} (hα : α ∈ P.support) (i : ι) (hi : i ∈ α.support) : g i ≠ 0 := (hP.2 α hα).1 i hi

theorem IsWeightedIsobaricFor.weight_eq {w : σ → ℝ} {g : ι → MvPolynomial σ R}
    {h : MvPolynomial σ R} {P : MvPolynomial ι R} (hP : IsWeightedIsobaricFor w g h P)
    {α : ι →₀ ℕ} (hα : α ∈ P.support) :
    Finsupp.weight (fun i ↦ realWeightedDeg w (g i)) α = realWeightedDeg w h := (hP.2 α hα).2

/-- A weighted isobaric lift target `h` is weighted homogeneous of weight `realWeightedDeg w h`.
-/
theorem IsWeightedIsobaricFor.isWeightedHomogeneous {w : σ → ℝ} {g : ι → MvPolynomial σ R}
    {h : MvPolynomial σ R} {P : MvPolynomial ι R} (hP : IsWeightedIsobaricFor w g h P) :
    h.IsWeightedHomogeneous w (realWeightedDeg w h) := by
  conv_lhs => rw [← hP.1, P.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum P.support _ (realWeightedDeg w h) fun α hα ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine IsWeightedHomogeneous.C_mul ?_ (P.coeff α)
  rw [← hP.weight_eq hα]; simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  exact IsWeightedHomogeneous.prod α.support _ _ fun i _ ↦
    (isWeightedHomogeneous_realWeightInitialForm w (g i)).pow (α i)

theorem IsWeightedIsobaricFor.isRealWeightedInitialHomogeneous {w : σ → ℝ}
    {g : ι → MvPolynomial σ R} {h : MvPolynomial σ R} {P : MvPolynomial ι R}
    (hP : IsWeightedIsobaricFor w g h P) : IsRealWeightedInitialHomogeneous w h :=
  hP.isWeightedHomogeneous.isRealWeightedInitialHomogeneous

private lemma aeval_realWeightInitialForm_of_eq_zero_or_X (w : σ → ℝ)
    (g : ι → MvPolynomial σ R) {s : ι → MvPolynomial ι R}
    (hs0 : ∀ i, g i = 0 → s i = 0) (hs1 : ∀ i, g i ≠ 0 → s i = X i) (Q : MvPolynomial ι R) :
    aeval (fun i ↦ realWeightInitialForm w (g i)) (aeval s Q) =
      aeval (fun i ↦ realWeightInitialForm w (g i)) Q := by
  suffices h : (aeval (fun i ↦ realWeightInitialForm w (g i))).comp (aeval s) =
      aeval (fun i ↦ realWeightInitialForm w (g i)) from DFunLike.congr_fun h Q
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, aeval_X, aeval_X]
  by_cases hi : g i = 0; · rw [hs0 i hi, map_zero, hi, realWeightInitialForm_zero]
  · rw [hs1 i hi, aeval_X]

private lemma support_aeval_of_eq_zero_or_X (g : ι → MvPolynomial σ R)
    {s : ι → MvPolynomial ι R} (hs0 : ∀ i, g i = 0 → s i = 0) (hs1 : ∀ i, g i ≠ 0 → s i = X i)
    (Q : MvPolynomial ι R) : ∀ α ∈ (aeval s Q).support, ∀ i ∈ α.support, g i ≠ 0 := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial d r =>
    intro α hα i hi; rw [aeval_monomial, algebraMap_eq] at hα
    by_cases hd : ∀ j ∈ d.support, g j ≠ 0
    · have hprod : (d.prod fun j k ↦ s j ^ k) = d.prod fun j k ↦ X j ^ k :=
        Finset.prod_congr rfl fun j hj ↦ by dsimp only; rw [hs1 j (hd j hj)]
      rw [hprod, ← monomial_eq, support_monomial, ite_eq_right (fun hr ↦ by simp [hr] at hα),
        Finset.mem_singleton] at hα; subst hα; exact hd i hi
    · push Not at hd; obtain ⟨j, hj, hgj⟩ := hd
      have hprod : (d.prod fun j k ↦ s j ^ k) = 0 := Finset.prod_eq_zero hj (by
        dsimp only; rw [hs0 j hgj, zero_pow (Finsupp.mem_support_iff.mp hj)])
      simp [hprod] at hα
  | add p q hp hq =>
    intro α hα i hi
    exact (Finset.mem_union.mp (support_add (by rwa [map_add] at hα))).elim
      (fun h ↦ hp α h i hi) (fun h ↦ hq α h i hi)

/-- Classical-choice weighted isobaric lift of `h` in the initial subalgebra `R[In_w(g)]`:
equals `0` when `h = 0` or `h ∉ Algebra.adjoin R (Set.range (realWeightInitialForm w ∘ g))`;
otherwise lifts `h`, zeroes variables with `g i = 0`, and projects onto weight
`realWeightedDeg w h`. -/
noncomputable def isobaricLift (w : σ → ℝ) (g : ι → MvPolynomial σ R)
    (h : MvPolynomial σ R) : MvPolynomial ι R := by
  classical
  exact if h = 0 then 0
  else if hm : h ∈ Algebra.adjoin R (Set.range (realWeightInitialForm w ∘ g)) then
    weightedHomogeneousComponent (fun i ↦ realWeightedDeg w (g i)) (realWeightedDeg w h)
      (aeval (fun i ↦ if g i = 0 then 0 else X i) (Classical.choose
        ((SetLike.ext_iff.mp (MvPolynomial.aeval_range (R := R)
          (realWeightInitialForm w ∘ g)) h).mpr hm)))
  else 0

@[simp] theorem isobaricLift_zero (w : σ → ℝ) (g : ι → MvPolynomial σ R) :
    isobaricLift w g 0 = 0 := by classical simp [isobaricLift]

/-- For any `h ∈ Algebra.adjoin R (Set.range (realWeightInitialForm w ∘ g))`, `isobaricLift w g h`
is a weighted isobaric lift of `realWeightInitialForm w h`. -/
theorem isWeightedIsobaricFor_realWeightInitialForm_isobaricLift (w : σ → ℝ)
    (g : ι → MvPolynomial σ R) {h : MvPolynomial σ R}
    (hm : h ∈ Algebra.adjoin R (Set.range (realWeightInitialForm w ∘ g))) :
    IsWeightedIsobaricFor w g (realWeightInitialForm w h) (isobaricLift w g h) := by
  classical
  by_cases hh : h = 0; · subst hh; simp [IsWeightedIsobaricFor]
  set Q₀ := Classical.choose ((SetLike.ext_iff.mp (MvPolynomial.aeval_range (R := R)
    (realWeightInitialForm w ∘ g)) h).mpr hm)
  let s : ι → MvPolynomial ι R := fun i ↦ if g i = 0 then 0 else X i
  have hs0 : ∀ i, g i = 0 → s i = 0 := fun i hi ↦ by simp [s, hi]
  have hs1 : ∀ i, g i ≠ 0 → s i = X i := fun i hi ↦ by simp [s, hi]
  rw [show isobaricLift w g h = weightedHomogeneousComponent (fun i ↦ realWeightedDeg w (g i))
      (realWeightedDeg w h) (aeval s Q₀) by simp [isobaricLift, hh, hm, s, Q₀]]
  refine ⟨?_, fun α hα ↦ ⟨?_, ?_⟩⟩
  · have hQ₀ : aeval (fun i ↦ realWeightInitialForm w (g i)) Q₀ = h :=
      Classical.choose_spec ((SetLike.ext_iff.mp (MvPolynomial.aeval_range (R := R)
        (realWeightInitialForm w ∘ g)) h).mpr hm)
    rw [← weightedHomogeneousComponent_aeval (w := fun i ↦ realWeightedDeg w (g i))
      (v := w) (g := fun i ↦ realWeightInitialForm w (g i))
      (fun i ↦ isWeightedHomogeneous_realWeightInitialForm w (g i)),
      aeval_realWeightInitialForm_of_eq_zero_or_X w g hs0 hs1, hQ₀, realWeightInitialForm_def]
  · refine support_aeval_of_eq_zero_or_X g hs0 hs1 Q₀ α ?_
    rw [support_weightedHomogeneousComponent] at hα; exact (Finset.filter_subset _ _) hα
  · rw [realWeightedDeg_realWeightInitialForm]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.mp hα)

/-- If `h ∈ Algebra.adjoin R (Set.range (realWeightInitialForm w ∘ g))` is `w`-initial
homogeneous, then `isobaricLift w g h` is a weighted isobaric lift of `h`. -/
theorem isWeightedIsobaricFor_isobaricLift (w : σ → ℝ) (g : ι → MvPolynomial σ R)
    {h : MvPolynomial σ R} (hm : h ∈ Algebra.adjoin R (Set.range (realWeightInitialForm w ∘ g)))
    (hhom : IsRealWeightedInitialHomogeneous w h) :
    IsWeightedIsobaricFor w g h (isobaricLift w g h) := by
  have hres := isWeightedIsobaricFor_realWeightInitialForm_isobaricLift w g hm; rwa [hhom] at hres

end CommSemiring

section CommRing

variable [CommRing R] [NoZeroDivisors R]

/-- If `P` is a weighted isobaric lift of `h` along `g`, then every monomial in `aeval g P - h` has
`w`-weight strictly less than `realWeightedDeg w h`. -/
theorem weight_lt_of_mem_support_aeval_sub_of_isWeightedIsobaricFor {w : σ → ℝ}
    {g : ι → MvPolynomial σ R} {h : MvPolynomial σ R} {P : MvPolynomial ι R}
    (hP : IsWeightedIsobaricFor w g h P) {d : σ →₀ ℕ} (hd : d ∈ (aeval g P - h).support) :
    Finsupp.weight w d < realWeightedDeg w h := by
  classical
  rcases subsingleton_or_nontrivial R with hR | _
  · exfalso; simp [Subsingleton.elim (aeval g P - h) 0] at hd
  have hdiff : aeval g P - h = ∑ α ∈ P.support, C (P.coeff α) *
      (gMonomialEval g α - realWeightInitialForm w (gMonomialEval g α)) := by
    conv_lhs => rw [← hP.aeval_eq, P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [aeval_monomial, aeval_monomial, algebraMap_eq, ← mul_sub, ← gMonomialEval_def,
      ← gMonomialEval_def, realWeightInitialForm_gMonomialEval]
  rw [hdiff, mem_support_iff, coeff_sum] at hd
  obtain ⟨α, hα, hdα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsub : d ∈ (gMonomialEval g α - realWeightInitialForm w (gMonomialEval g α)).support :=
    mem_support_iff.mpr fun hz ↦ hdα (by rw [coeff_C_mul, hz, mul_zero])
  calc Finsupp.weight w d < realWeightedDeg w (gMonomialEval g α) :=
      weight_lt_of_mem_support_sub_realWeightInitialForm w hsub
    _ = Finsupp.weight (fun i ↦ realWeightedDeg w (g i)) α :=
      realWeightedDeg_gMonomialEval w g (hP.ne_zero_of_mem_support hα)
    _ = realWeightedDeg w h := hP.weight_eq hα

/-- Substituting `g` into a weighted isobaric lift of `h ≠ 0` preserves `realWeightedDeg`. -/
theorem realWeightedDeg_aeval_eq_of_isWeightedIsobaricFor {w : σ → ℝ}
    {g : ι → MvPolynomial σ R} {h : MvPolynomial σ R} {P : MvPolynomial ι R}
    (hh : h ≠ 0) (hP : IsWeightedIsobaricFor w g h P) :
    realWeightedDeg w (aeval g P) = realWeightedDeg w h :=
  realWeightedDeg_eq_of_sub_support_lt w hh fun _ hd ↦
    weight_lt_of_mem_support_aeval_sub_of_isWeightedIsobaricFor hP hd

/-- Substituting `g` into a weighted isobaric lift of `h ≠ 0` recovers `h` as its real-weighted
initial form. -/
theorem realWeightInitialForm_aeval_eq_of_isWeightedIsobaricFor {w : σ → ℝ}
    {g : ι → MvPolynomial σ R} {h : MvPolynomial σ R} {P : MvPolynomial ι R}
    (hh : h ≠ 0) (hP : IsWeightedIsobaricFor w g h P) :
    realWeightInitialForm w (aeval g P) = h := by
  rw [realWeightInitialForm_eq_of_sub_support_lt w hh fun _ hd ↦
      weight_lt_of_mem_support_aeval_sub_of_isWeightedIsobaricFor hP hd,
    hP.isRealWeightedInitialHomogeneous]

end CommRing

end IsobaricLift

section Witnesses

private lemma ne_zero_of_eval {f : MvPolynomial (Fin 2) ℚ} (x : Fin 2 → ℚ) (hx : eval x f ≠ 0) :
    f ≠ 0 := fun h ↦ hx (by simp [h])

/-- Positive witness for `IsRealWeightedInitialHomogeneous` on `MvPolynomial (Fin 2) ℚ`. -/
private theorem isRealWeightedInitialHomogeneous_witness :
    let w : Fin 2 → ℝ := ![(1 : ℝ) / 2, 1]
    let h : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 + X 1
    IsRealWeightedInitialHomogeneous w h ∧ realWeightedDeg w h = 1 := by
  intro w h
  have hx0 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous w 1 := by
    simpa [w, nsmul_eq_mul] using (isWeightedHomogeneous_X ℚ w 0).pow 2
  have hhom := hx0.add (by simpa [w] using isWeightedHomogeneous_X ℚ w 1)
  exact ⟨hhom.isRealWeightedInitialHomogeneous,
    hhom.realWeightedDeg_eq (ne_zero_of_eval ![1, 0] (by simp))⟩

/-- Negative witness for `IsRealWeightedInitialHomogeneous` on `MvPolynomial (Fin 2) ℚ`. -/
private theorem not_isRealWeightedInitialHomogeneous_witness :
    let w : Fin 2 → ℝ := ![(1 : ℝ) / 2, 1]
    let f : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 + X 1 + 1
    realWeightInitialForm w f = X 0 ^ 2 + X 1 ∧ ¬ IsRealWeightedInitialHomogeneous w f := by
  intro w f; obtain ⟨h1, h2⟩ := isRealWeightedInitialHomogeneous_witness
  have hinit : realWeightInitialForm w f = X 0 ^ 2 + X 1 := by
    rw [show f = (X 0 ^ 2 + X 1) + 1 from rfl, realWeightInitialForm_add_of_gt w
      (ne_zero_of_eval ![1, 0] (by simp)) (by rw [realWeightedDeg_one, h2]; norm_num), h1]
  exact ⟨hinit, fun hbad ↦ by simpa [f] using congrArg (eval ![0, 0]) (hbad.symm.trans hinit)⟩

/-- Witness with negative weights `![-1, -2]` showing multiplicativity and nonzero degree `-1`. -/
private theorem realWeightInitialForm_mul_negWeight_witness :
    let w : Fin 2 → ℝ := ![-1, -2]
    let f : MvPolynomial (Fin 2) ℚ := X 0 + X 1
    let g : MvPolynomial (Fin 2) ℚ := X 0 + X 1 ^ 2
    f ≠ 0 ∧ realWeightedDeg w f = -1 ∧ realWeightInitialForm w (f * g) = X 0 ^ 2 := by
  intro w f g
  have hx0 : (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := ne_zero_of_eval ![1, 0] (by simp)
  have hd0 : realWeightedDeg w (X 0 : MvPolynomial (Fin 2) ℚ) = -1 := by simp [realWeightedDeg_X, w]
  have hif : realWeightInitialForm w f = X 0 := by
    simpa [f] using realWeightInitialForm_add_of_gt w hx0 (by simp [realWeightedDeg_X, w])
  have hig : realWeightInitialForm w g = X 0 := by
    simpa [g] using realWeightInitialForm_add_of_gt w hx0 (by
      rw [realWeightedDeg_pow w (ne_zero_of_eval ![0, 1] (by simp)) 2, realWeightedDeg_X, hd0]
      simp [w]; norm_num)
  exact ⟨ne_zero_of_eval ![1, 0] (by simp [f]),
    by rw [← realWeightedDeg_realWeightInitialForm w f, hif, hd0],
    by rw [realWeightInitialForm_mul, hif, hig, sq]⟩

/-- Positive witness for `IsWeightedIsobaricFor` and
`realWeightInitialForm_aeval_eq_of_isWeightedIsobaricFor`. -/
private theorem isWeightedIsobaricFor_witness :
    let w : Fin 2 → ℝ := ![(1 : ℝ) / 2, 1]
    let g : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0 ^ 2 + X 1 + 1, X 0 - 1]
    let h : MvPolynomial (Fin 2) ℚ := (X 0 ^ 2 + X 1) * X 0
    let P : MvPolynomial (Fin 2) ℚ := X 0 * X 1
    IsWeightedIsobaricFor w g h P ∧ realWeightInitialForm w (aeval g P) = h := by
  intro w g h P
  have hg0 : realWeightInitialForm w (g 0) = X 0 ^ 2 + X 1 :=
    not_isRealWeightedInitialHomogeneous_witness.1
  have hg1 : realWeightInitialForm w (g 1) = X 0 := by
    simpa [g, sub_eq_add_neg] using realWeightInitialForm_add_of_gt w (p := X 0) (q := -1)
      (ne_zero_of_eval ![1, 0] (by simp)) (by simp [realWeightedDeg_one, realWeightedDeg_X, w])
  have hP_iso : IsWeightedIsobaricFor w g h P := by
    refine ⟨by simp [P, hg0, hg1, h], fun α hα ↦ ⟨fun i _ ↦ ?_, ?_⟩⟩
    · fin_cases i <;> exact ne_zero_of_eval ![0, 0] (by simp [g])
    · classical
      rw [show P = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) by simp [P, X],
        support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
      have hd0 : realWeightedDeg w (g 0) = 1 := by
        rw [← realWeightedDeg_realWeightInitialForm, hg0]
        exact isRealWeightedInitialHomogeneous_witness.2
      have hd1 : realWeightedDeg w (g 1) = 1 / 2 := by
        rw [← realWeightedDeg_realWeightInitialForm, hg1, realWeightedDeg_X]; simp [w]
      have hdh : realWeightedDeg w h = 3 / 2 := by
        rw [show h = (X 0 ^ 2 + X 1) * X 0 from rfl, realWeightedDeg_mul w
          (ne_zero_of_eval ![1, 0] (by simp)) (ne_zero_of_eval ![1, 0] (by simp)),
          isRealWeightedInitialHomogeneous_witness.2, realWeightedDeg_X]; simp [w]; norm_num
      rw [hα, map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul, one_smul,
        hd0, hd1, hdh]; norm_num
  exact ⟨hP_iso, realWeightInitialForm_aeval_eq_of_isWeightedIsobaricFor
    (ne_zero_of_eval ![1, 0] (by simp [h])) hP_iso⟩

/-- Sharpness witness for `IsWeightedIsobaricFor`: a non-`w`-homogeneous polynomial admits no
weighted isobaric lift. -/
private theorem not_exists_isWeightedIsobaricFor_witness :
    let w : Fin 2 → ℝ := ![(1 : ℝ) / 2, 1]
    let g : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0 ^ 2 + X 1 + 1, X 0 - 1]
    ¬ ∃ P : MvPolynomial (Fin 2) ℚ, IsWeightedIsobaricFor w g (X 0 ^ 2 + X 1 + 1) P :=
  fun ⟨_, hP⟩ ↦ not_isRealWeightedInitialHomogeneous_witness.2 hP.isRealWeightedInitialHomogeneous

end Witnesses

end MvPolynomial
