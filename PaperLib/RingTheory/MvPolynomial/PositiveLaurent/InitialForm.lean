module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Directional Initial Forms for Multivariate Laurent Polynomials

This module develops real-weighted directional degrees and initial forms for multivariate Laurent
polynomials `AddMonoidAlgebra ℝ (Fin k →₀ ℤ)`, establishes closure properties of positive Laurent
polynomials, and proves openness of directional positivity cones.

## Main declarations

* `PaperLib.laurentWeight`, `PaperLib.laurentWeightedDeg`, `PaperLib.laurentInitialForm`:
  real-weighted inner product, maximal weight degree, and directional initial form of a Laurent
  polynomial.
* `PaperLib.isPosLaurent_add`, `PaperLib.isPosLaurent_mul`, `PaperLib.isPosLaurent_finset_sum`,
  `PaperLib.isPosLaurent_finset_prod`, `PaperLib.isPosLaurent_laurentInitialForm_of_isPosLaurent`:
  closure properties of positive Laurent polynomials and their initial forms.
* `PaperLib.laurentInitialForm_pos_finset_sum`:
  directional degree and initial-form positivity of a finite sum whose top-weight summands have
  positive initial forms.
* `PaperLib.isOpen_setOf_isPosLaurent_laurentInitialForm`:
  for any Laurent polynomial `f`, the set of directions `v` where `laurentInitialForm v f` is
  positive is open in `Fin k → ℝ`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open BigOperators

namespace PaperLib

section LaurentInitialForm

variable {k : ℕ}

/-- Real weight of an integer exponent vector `m : Fin k →₀ ℤ` along a direction `v : Fin k → ℝ`. -/
noncomputable def laurentWeight (v : Fin k → ℝ) (m : Fin k →₀ ℤ) : ℝ :=
  ∑ j : Fin k, v j * (m j : ℝ)

theorem laurentWeight_def (v : Fin k → ℝ) (m : Fin k →₀ ℤ) :
    laurentWeight v m = ∑ j : Fin k, v j * (m j : ℝ) := by
  rfl

@[simp]
theorem laurentWeight_zero (v : Fin k → ℝ) : laurentWeight v 0 = 0 := by
  simp [laurentWeight_def]

@[simp]
theorem laurentWeight_add (v : Fin k → ℝ) (m₁ m₂ : Fin k →₀ ℤ) :
    laurentWeight v (m₁ + m₂) = laurentWeight v m₁ + laurentWeight v m₂ := by
  simp only [laurentWeight_def, add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

@[simp]
theorem laurentWeight_neg (v : Fin k → ℝ) (m : Fin k →₀ ℤ) :
    laurentWeight v (-m) = -laurentWeight v m := by
  simp only [laurentWeight_def, neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem laurentWeight_smul_dir (c : ℝ) (v : Fin k → ℝ) (m : Fin k →₀ ℤ) :
    laurentWeight (c • v) m = c * laurentWeight v m := by
  simp only [laurentWeight_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem continuous_laurentWeight (m : Fin k →₀ ℤ) :
    Continuous (fun v : Fin k → ℝ ↦ laurentWeight v m) := by
  unfold laurentWeight
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((continuous_apply a).mul continuous_const).add ih

theorem coeff_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) (m : Fin k →₀ ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, add_apply,
      ih]

/-- Maximum `v`-weight over the support of a real Laurent polynomial `f` (totalized to `0` when
`f = 0`). -/
noncomputable def laurentWeightedDeg (v : Fin k → ℝ)
    (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) : ℝ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.sup' h (laurentWeight v) else 0

theorem laurentWeightedDeg_def (v : Fin k → ℝ) (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentWeightedDeg v f =
      if h : f.coeff.support.Nonempty then f.coeff.support.sup' h (laurentWeight v) else 0 := by
  rfl

@[simp]
theorem laurentWeightedDeg_zero (v : Fin k → ℝ) :
    laurentWeightedDeg v (0 : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) = 0 := by
  simp [laurentWeightedDeg_def]

theorem le_laurentWeightedDeg (v : Fin k → ℝ) {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    {m : Fin k →₀ ℤ} (hm : m ∈ f.coeff.support) :
    laurentWeight v m ≤ laurentWeightedDeg v f := by
  have hne : f.coeff.support.Nonempty := ⟨m, hm⟩
  rw [laurentWeightedDeg_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (laurentWeight v) hm

theorem exists_mem_support_laurentWeight_eq (v : Fin k → ℝ)
    {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)} (hf : f ≠ 0) :
    ∃ m ∈ f.coeff.support, laurentWeight v m = laurentWeightedDeg v f := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, ne_eq, AddMonoidAlgebra.coeff_eq_zero]
    exact hf
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup' hne (laurentWeight v)
  refine ⟨m, hm, ?_⟩
  rw [laurentWeightedDeg_def]
  simp only [hne, ↓reduceDIte, hsup]

theorem laurentWeightedDeg_le_iff (v : Fin k → ℝ) {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : f ≠ 0) {r : ℝ} :
    laurentWeightedDeg v f ≤ r ↔ ∀ m ∈ f.coeff.support, laurentWeight v m ≤ r := by
  refine ⟨fun h m hm ↦ (le_laurentWeightedDeg v hm).trans h, fun h ↦ ?_⟩
  obtain ⟨m, hm, hmw⟩ := exists_mem_support_laurentWeight_eq v hf
  exact hmw ▸ h m hm

theorem laurentWeightedDeg_lt_iff (v : Fin k → ℝ) {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : f ≠ 0) {r : ℝ} :
    laurentWeightedDeg v f < r ↔ ∀ m ∈ f.coeff.support, laurentWeight v m < r := by
  refine ⟨fun h m hm ↦ (le_laurentWeightedDeg v hm).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨m, hm, hmw⟩ := exists_mem_support_laurentWeight_eq v hf
  exact hmw ▸ h m hm

theorem laurentWeightedDeg_single (v : Fin k → ℝ) (m : Fin k →₀ ℤ) {r : ℝ} (hr : r ≠ 0) :
    laurentWeightedDeg v (AddMonoidAlgebra.single m r) = laurentWeight v m := by
  have hsupp : (AddMonoidAlgebra.single m r).coeff.support = {m} := by
    ext e
    simp [AddMonoidAlgebra.coeff_single, hr]
  have hne : (AddMonoidAlgebra.single m r).coeff.support.Nonempty := by
    rw [hsupp]; exact Finset.singleton_nonempty m
  rw [laurentWeightedDeg_def]
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun e he ↦ ?_
    have hem : e = m := by
      rw [hsupp] at he
      exact Finset.mem_singleton.mp he
    rw [hem]
  · exact Finset.le_sup' (laurentWeight v) (hsupp ▸ Finset.mem_singleton_self m)

/-- The directional initial form `laurentInitialForm v f` of a real Laurent polynomial `f`,
retaining all monomials in `f` of maximal `v`-weight. -/
noncomputable def laurentInitialForm (v : Fin k → ℝ)
    (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) :=
  ∑ m ∈ f.coeff.support.filter (fun m ↦ laurentWeight v m = laurentWeightedDeg v f),
    AddMonoidAlgebra.single m (f.coeff m)

theorem laurentInitialForm_def (v : Fin k → ℝ) (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentInitialForm v f =
      ∑ m ∈ f.coeff.support.filter (fun m ↦ laurentWeight v m = laurentWeightedDeg v f),
        AddMonoidAlgebra.single m (f.coeff m) := by
  rfl

@[simp]
theorem laurentInitialForm_zero (v : Fin k → ℝ) :
    laurentInitialForm v (0 : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) = 0 := by
  simp [laurentInitialForm_def]

theorem coeff_laurentInitialForm (v : Fin k → ℝ) (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    (m : Fin k →₀ ℤ) :
    (laurentInitialForm v f).coeff m =
      if laurentWeight v m = laurentWeightedDeg v f then f.coeff m else 0 := by
  classical
  rw [laurentInitialForm_def, coeff_finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : m ∈ f.coeff.support ∧ laurentWeight v m = laurentWeightedDeg v f
  · rw [Finset.sum_eq_single m]
    · simp [hm.2]
    · intro b _ hbm; simp [hbm.symm]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr hm)).elim
  · rw [Finset.sum_eq_zero]
    · split_ifs with hw
      · by_contra hne
        exact hm ⟨Finsupp.mem_support_iff.mpr (Ne.symm hne), hw⟩
      · rfl
    · intro b hb
      have hbm : b ≠ m := fun hEq ↦ hm (hEq ▸ Finset.mem_filter.mp hb)
      simp [hbm.symm]

theorem support_laurentInitialForm (v : Fin k → ℝ) (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    (laurentInitialForm v f).coeff.support =
      f.coeff.support.filter (fun m ↦ laurentWeight v m = laurentWeightedDeg v f) := by
  ext m
  simp only [Finsupp.mem_support_iff, coeff_laurentInitialForm, Finset.mem_filter]
  split_ifs with h <;> simp [h]

@[simp]
theorem laurentInitialForm_eq_zero_iff (v : Fin k → ℝ) (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentInitialForm v f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hf
  obtain ⟨m, hm, hmw⟩ := exists_mem_support_laurentWeight_eq v hf
  have hc := congrArg (fun p : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) ↦ p.coeff m) h
  rw [coeff_laurentInitialForm] at hc
  simp only [hmw, ↓reduceIte, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  exact Finsupp.mem_support_iff.mp hm hc

theorem isNonnegLaurent_add {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsNonnegLaurent f) (hg : AddMonoidAlgebra.IsNonnegLaurent g) :
    AddMonoidAlgebra.IsNonnegLaurent (f + g) := fun m ↦ by
  rw [AddMonoidAlgebra.coeff_add, add_apply]
  exact add_nonneg (hf m) (hg m)

theorem isNonnegLaurent_mul {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsNonnegLaurent f) (hg : AddMonoidAlgebra.IsNonnegLaurent g) :
    AddMonoidAlgebra.IsNonnegLaurent (f * g) := fun m ↦ by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (hf x) (hg y)
  · exact le_rfl

theorem isNonnegLaurent_pow {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsNonnegLaurent f) (n : ℕ) :
    AddMonoidAlgebra.IsNonnegLaurent (f ^ n) := by
  induction n with
  | zero =>
    intro m
    classical
    change 0 ≤ (AddMonoidAlgebra.single (0 : Fin k →₀ ℤ) (1 : ℝ)).coeff m
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ]
    exact isNonnegLaurent_mul ih hf

theorem isNonnegLaurent_smul {c : ℝ} (hc : 0 ≤ c) {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsNonnegLaurent f) :
    AddMonoidAlgebra.IsNonnegLaurent (c • f) := fun m ↦ by
  rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
  exact mul_nonneg hc (hf m)

theorem isPosLaurent_add {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsPosLaurent f) (hg : AddMonoidAlgebra.IsPosLaurent g) :
    AddMonoidAlgebra.IsPosLaurent (f + g) := by
  refine ⟨isNonnegLaurent_add hf.1 hg.1, fun h0 ↦ ?_⟩
  have h1 := AddMonoidAlgebra.evalLaurent_pos_of_isPosLaurent
    (a := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hf
  have h2 := AddMonoidAlgebra.evalLaurent_pos_of_isPosLaurent
    (a := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hg
  have hsum := congrArg (AddMonoidAlgebra.evalLaurent fun _ ↦ (1 : ℝ)) h0
  rw [AddMonoidAlgebra.evalLaurent_add, AddMonoidAlgebra.evalLaurent_zero] at hsum
  linarith

theorem isPosLaurent_add_nonneg {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsPosLaurent f) (hg : AddMonoidAlgebra.IsNonnegLaurent g) :
    AddMonoidAlgebra.IsPosLaurent (f + g) := by
  by_cases hg0 : g = 0
  · simpa [hg0] using hf
  · exact isPosLaurent_add hf ⟨hg, hg0⟩

theorem isPosLaurent_smul {c : ℝ} (hc : 0 < c) {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsPosLaurent f) :
    AddMonoidAlgebra.IsPosLaurent (c • f) := by
  refine ⟨isNonnegLaurent_smul hc.le hf.1, fun h0 ↦ hf.2 ?_⟩
  exact (smul_eq_zero.mp h0).resolve_left hc.ne'

theorem isPosLaurent_mul {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsPosLaurent f) (hg : AddMonoidAlgebra.IsPosLaurent g) :
    AddMonoidAlgebra.IsPosLaurent (f * g) := by
  refine ⟨isNonnegLaurent_mul hf.1 hg.1, fun h0 ↦ ?_⟩
  have h1 := AddMonoidAlgebra.evalLaurent_pos_of_isPosLaurent
    (a := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hf
  have h2 := AddMonoidAlgebra.evalLaurent_pos_of_isPosLaurent
    (a := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hg
  have hmul := congrArg (AddMonoidAlgebra.evalLaurent fun _ ↦ (1 : ℝ)) h0
  rw [AddMonoidAlgebra.evalLaurent_mul (fun _ ↦ one_ne_zero),
    AddMonoidAlgebra.evalLaurent_zero] at hmul
  have hpos : 0 < AddMonoidAlgebra.evalLaurent (fun _ ↦ 1) f *
      AddMonoidAlgebra.evalLaurent (fun _ ↦ 1) g := mul_pos h1 h2
  linarith

theorem isPosLaurent_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) (hs : s.Nonempty)
    (hf : ∀ i ∈ s, AddMonoidAlgebra.IsPosLaurent (f i)) :
    AddMonoidAlgebra.IsPosLaurent (∑ i ∈ s, f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact isPosLaurent_add (hf a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

theorem isPosLaurent_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    (hf : ∀ i ∈ s, AddMonoidAlgebra.IsPosLaurent (f i)) :
    AddMonoidAlgebra.IsPosLaurent (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact isPosLaurent_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isPosLaurent_pow {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsPosLaurent f) (n : ℕ) :
    AddMonoidAlgebra.IsPosLaurent (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact AddMonoidAlgebra.isPosLaurent_single_iff.mpr zero_lt_one
  | succ n ih =>
    rw [pow_succ]
    exact isPosLaurent_mul ih hf

theorem isPosLaurent_laurentInitialForm_of_isPosLaurent (v : Fin k → ℝ)
    {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)} (hf : AddMonoidAlgebra.IsPosLaurent f) :
    AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v f) := by
  refine ⟨fun m ↦ ?_, (laurentInitialForm_eq_zero_iff v f).not.mpr hf.2⟩
  rw [coeff_laurentInitialForm]
  split_ifs
  · exact hf.1 m
  · exact le_rfl

theorem laurentWeightedDeg_single_mul (v : Fin k → ℝ) (m : Fin k →₀ ℤ) {r : ℝ} (hr : r ≠ 0)
    {f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)} (hf : f ≠ 0) :
    laurentWeightedDeg v (AddMonoidAlgebra.single m r * f) =
      laurentWeight v m + laurentWeightedDeg v f := by
  have hne : AddMonoidAlgebra.single m r * f ≠ 0 := by
    intro h0
    apply hf
    ext e
    have he := congrArg (fun p : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) ↦ p.coeff (m + e)) h0
    rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_cancel_left] at he
    exact (mul_eq_zero.mp he).resolve_left hr
  apply le_antisymm
  · rw [laurentWeightedDeg_le_iff v hne]
    intro e he
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_apply] at he
    have hfe : -m + e ∈ f.coeff.support :=
      Finsupp.mem_support_iff.mpr fun h0 ↦ he (by simp [h0])
    have hle := le_laurentWeightedDeg v hfe
    rw [laurentWeight_add, laurentWeight_neg] at hle
    linarith
  · obtain ⟨e, he, hew⟩ := exists_mem_support_laurentWeight_eq v hf
    have hme : m + e ∈ (AddMonoidAlgebra.single m r * f).coeff.support := by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_cancel_left]
      exact mul_ne_zero hr (Finsupp.mem_support_iff.mp he)
    have hle := le_laurentWeightedDeg v hme
    rw [laurentWeight_add, hew] at hle
    exact hle

theorem laurentInitialForm_single_mul (v : Fin k → ℝ) (m : Fin k →₀ ℤ) {r : ℝ} (hr : r ≠ 0)
    (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentInitialForm v (AddMonoidAlgebra.single m r * f) =
      AddMonoidAlgebra.single m r * laurentInitialForm v f := by
  by_cases hf : f = 0
  · simp [hf]
  ext e
  rw [coeff_laurentInitialForm, AddMonoidAlgebra.coeff_single_mul_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, coeff_laurentInitialForm,
    laurentWeightedDeg_single_mul v m hr hf]
  have hiff : laurentWeight v e = laurentWeight v m + laurentWeightedDeg v f ↔
      laurentWeight v (-m + e) = laurentWeightedDeg v f := by
    rw [laurentWeight_add, laurentWeight_neg]
    constructor <;> intro h <;> linarith
  by_cases h : laurentWeight v e = laurentWeight v m + laurentWeightedDeg v f
  · simp [h, hiff.mp h]
  · have h' : ¬ laurentWeight v (-m + e) = laurentWeightedDeg v f := mt hiff.mpr h
    simp only [h, h', ↓reduceIte, mul_zero]

theorem laurentWeightedDeg_add_le (v : Fin k → ℝ) {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hfg : f + g ≠ 0) :
    laurentWeightedDeg v (f + g) ≤ max (laurentWeightedDeg v f) (laurentWeightedDeg v g) := by
  rw [laurentWeightedDeg_le_iff v hfg]
  intro m hm
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, add_apply] at hm
  by_cases hfm : f.coeff m = 0
  · have hgm : m ∈ g.coeff.support := Finsupp.mem_support_iff.mpr (by simpa [hfm] using hm)
    exact le_max_of_le_right (le_laurentWeightedDeg v hgm)
  · exact le_max_of_le_left (le_laurentWeightedDeg v (Finsupp.mem_support_iff.mpr hfm))

theorem laurentWeightedDeg_add_of_lt (v : Fin k → ℝ) {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hg : g ≠ 0) (hlt : laurentWeightedDeg v f < laurentWeightedDeg v g) :
    laurentWeightedDeg v (f + g) = laurentWeightedDeg v g := by
  obtain ⟨m, hm, hmw⟩ := exists_mem_support_laurentWeight_eq v hg
  have hfm : f.coeff m = 0 := by
    by_contra hne
    have hle := le_laurentWeightedDeg v (Finsupp.mem_support_iff.mpr hne)
    linarith
  have hmfg : m ∈ (f + g).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, add_apply, hfm, zero_add]
    exact Finsupp.mem_support_iff.mp hm
  have hfg : f + g ≠ 0 := by
    intro h0; exact (Finsupp.mem_support_iff.mp hmfg) (by simp [h0])
  exact le_antisymm
    ((laurentWeightedDeg_add_le v hfg).trans (max_le hlt.le le_rfl))
    (hmw ▸ le_laurentWeightedDeg v hmfg)

theorem laurentInitialForm_add_of_lt (v : Fin k → ℝ) {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hg : g ≠ 0) (hlt : laurentWeightedDeg v f < laurentWeightedDeg v g) :
    laurentInitialForm v (f + g) = laurentInitialForm v g := by
  ext m
  rw [coeff_laurentInitialForm, coeff_laurentInitialForm, laurentWeightedDeg_add_of_lt v hg hlt]
  split_ifs with hw
  · have hfm : f.coeff m = 0 := by
      by_contra hne
      have hle := le_laurentWeightedDeg v (Finsupp.mem_support_iff.mpr hne)
      linarith
    simp [AddMonoidAlgebra.coeff_add, hfm]
  · rfl

theorem laurentWeightedDeg_finset_sum_le {ι : Type*} (v : Fin k → ℝ) (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) {r : ℝ}
    (hsum : ∑ i ∈ s, f i ≠ 0)
    (hle : ∀ i ∈ s, f i ≠ 0 → laurentWeightedDeg v (f i) ≤ r) :
    laurentWeightedDeg v (∑ i ∈ s, f i) ≤ r := by
  rw [laurentWeightedDeg_le_iff v hsum]
  intro m hm
  rw [Finsupp.mem_support_iff, coeff_finset_sum_apply] at hm
  obtain ⟨i, hi, hmi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hfi : f i ≠ 0 := fun h0 ↦ hmi (by rw [h0]; rfl)
  exact (le_laurentWeightedDeg v (Finsupp.mem_support_iff.mpr hmi)).trans (hle i hi hfi)

theorem laurentInitialForm_pos_finset_sum {ι : Type*} (v : Fin k → ℝ) (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
    (D : ℝ) (hD_le : ∀ i ∈ s, laurentWeightedDeg v (f i) ≤ D)
    (hD_att : ∃ i ∈ s, laurentWeightedDeg v (f i) = D)
    (hpos : ∀ i ∈ s, laurentWeightedDeg v (f i) = D →
      AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (f i))) :
    laurentWeightedDeg v (∑ i ∈ s, f i) = D ∧
      AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v (∑ i ∈ s, f i)) := by
  classical
  let sTop := s.filter fun i ↦ laurentWeightedDeg v (f i) = D
  have hsTop_ne : sTop.Nonempty := by
    obtain ⟨i, hi, hdeg⟩ := hD_att
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hdeg⟩⟩
  have hsum_top_pos :
      AddMonoidAlgebra.IsPosLaurent (∑ i ∈ sTop, laurentInitialForm v (f i)) :=
    isPosLaurent_finset_sum sTop (fun i ↦ laurentInitialForm v (f i)) hsTop_ne fun i hi ↦
      hpos i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hcoeff_D : ∀ m : Fin k →₀ ℤ, laurentWeight v m = D →
      (∑ i ∈ s, f i).coeff m = (∑ i ∈ sTop, laurentInitialForm v (f i)).coeff m := by
    intro m hm
    rw [coeff_finset_sum_apply, coeff_finset_sum_apply]
    symm
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
      (Finset.sum_subset (Finset.filter_subset (fun i ↦ laurentWeightedDeg v (f i) = D) s) ?_)
    · have hdeg := (Finset.mem_filter.mp hi).2
      rw [coeff_laurentInitialForm]
      simp only [hm.trans hdeg.symm, ↓reduceIte]
    · intro i hi hnot
      have hlt : laurentWeightedDeg v (f i) < D :=
        lt_of_le_of_ne (hD_le i hi) fun heq ↦ hnot (Finset.mem_filter.mpr ⟨hi, heq⟩)
      by_contra hne
      have hle := le_laurentWeightedDeg v (Finsupp.mem_support_iff.mpr hne)
      linarith
  have htop_ne : (∑ i ∈ sTop, laurentInitialForm v (f i)) ≠ 0 := hsum_top_pos.2
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, (∑ i ∈ sTop, laurentInitialForm v (f i)).coeff m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htop_ne (by ext m; exact hall m)
  have hm₀_wt : laurentWeight v m₀ = D := by
    rw [coeff_finset_sum_apply] at hm₀
    obtain ⟨i, hi, hmi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm₀
    rw [coeff_laurentInitialForm] at hmi
    split_ifs at hmi with hw
    · exact hw.trans (Finset.mem_filter.mp hi).2
    · exact (hmi rfl).elim
  have hsum_ne : ∑ i ∈ s, f i ≠ 0 := by
    intro h0
    have hc := hcoeff_D m₀ hm₀_wt
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc
    exact hm₀ hc.symm
  have hdeg_eq : laurentWeightedDeg v (∑ i ∈ s, f i) = D := by
    apply le_antisymm
    · exact laurentWeightedDeg_finset_sum_le v s f hsum_ne fun i hi _ ↦ hD_le i hi
    · rw [← hm₀_wt]
      refine le_laurentWeightedDeg v (Finsupp.mem_support_iff.mpr ?_)
      rw [hcoeff_D m₀ hm₀_wt]
      exact hm₀
  refine ⟨hdeg_eq, ?_⟩
  have hinit_eq : laurentInitialForm v (∑ i ∈ s, f i) =
      ∑ i ∈ sTop, laurentInitialForm v (f i) := by
    ext m
    rw [coeff_laurentInitialForm, hdeg_eq]
    split_ifs with hm
    · exact hcoeff_D m hm
    · symm
      rw [coeff_finset_sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [coeff_laurentInitialForm, (Finset.mem_filter.mp hi).2]
      simp [hm]
  rw [hinit_eq]
  exact hsum_top_pos

/-- Openness of the directional positivity cone `{v | IsPosLaurent (laurentInitialForm v f)}`. -/
theorem isOpen_setOf_isPosLaurent_laurentInitialForm (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    IsOpen {v : Fin k → ℝ | AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v f)} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have hf0 : f ≠ 0 := by
    intro h0; simp [h0] at hv
  let S := f.coeff.support
  let F := S.filter fun m ↦ laurentWeight v m = laurentWeightedDeg v f
  let R := S.filter fun m ↦ laurentWeight v m < laurentWeightedDeg v f
  have hF_ne : F.Nonempty := by
    obtain ⟨m, hm, hmw⟩ := exists_mem_support_laurentWeight_eq v hf0
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmw⟩⟩
  have hF_pos : ∀ m ∈ F, 0 < f.coeff m := fun m hm ↦ by
    have hmf := Finset.mem_filter.mp hm
    have hnn : 0 ≤ (laurentInitialForm v f).coeff m := hv.1 m
    rw [coeff_laurentInitialForm] at hnn
    simp only [hmf.2, ↓reduceIte] at hnn
    exact lt_of_le_of_ne hnn (Ne.symm (Finsupp.mem_support_iff.mp hmf.1))
  have hSR : ∀ m ∈ S, m ∈ F ∨ m ∈ R := fun m hm ↦ by
    rcases eq_or_lt_of_le (le_laurentWeightedDeg v hm) with heq | hlt
    · exact Or.inl (Finset.mem_filter.mpr ⟨hm, heq⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hm, hlt⟩)
  let U : Set (Fin k → ℝ) :=
    ⋂ m ∈ R, ⋂ m' ∈ F, {w : Fin k → ℝ | laurentWeight w m < laurentWeight w m'}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun m _ ↦ isOpen_biInter_finset fun m' _ ↦ ?_
    exact isOpen_lt (continuous_laurentWeight m) (continuous_laurentWeight m')
  have hvU : v ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro m hm m' hm'
    rw [(Finset.mem_filter.mp hm').2]
    exact (Finset.mem_filter.mp hm).2
  refine Filter.mem_of_superset (hU_open.mem_nhds hvU) fun w hw ↦ ?_
  have hw_lt : ∀ m ∈ R, ∀ m' ∈ F, laurentWeight w m < laurentWeight w m' := by
    simpa [U] using hw
  refine ⟨fun m ↦ ?_, (laurentInitialForm_eq_zero_iff w f).not.mpr hf0⟩
  rw [coeff_laurentInitialForm]
  split_ifs with hmw
  · by_cases hmS : m ∈ S
    · rcases hSR m hmS with hmF | hmR
      · exact le_of_lt (hF_pos m hmF)
      · obtain ⟨m', hm'⟩ := hF_ne
        have hlt := hw_lt m hmR m' hm'
        have hle := le_laurentWeightedDeg w (Finset.mem_filter.mp hm').1
        linarith
    · rw [Finsupp.notMem_support_iff.mp hmS]
  · exact le_rfl

end LaurentInitialForm

end PaperLib
