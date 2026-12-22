module

public import PaperLib.Analysis.Complex.NonarchimedeanNevanlinna.Basic
import PaperLib.RingTheory.PowerSeries.UltrametricProduct
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.RingTheory.PowerSeries.Entire.Basic
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Common-Zero-Free Entire Representations of Non-Archimedean Meromorphic Functions

Over an algebraically closed complete ultrametric field `K`, every meromorphic function
`f : MeromorphicFun K` can be written as a quotient `f = ofEntire K h / ofEntire K g` of two
entire power series `h, g` having no common zeros in `K` (`AreCoprimeEntire h g`), unique up to
multiplication by a nonzero scalar in `Kˣ`.

## Main declarations

* `PaperLib.NonarchimedeanNevanlinna.AreCoprimeEntire`: predicate asserting two entire series share
  no zero in `K`.
* `PaperLib.NonarchimedeanNevanlinna.exists_const_of_forall_evalAt_ne_zero`: a zero-free entire
  series over `[IsAlgClosed K]` is a nonzero constant.
* `PaperLib.NonarchimedeanNevanlinna.exists_coprime_entire_rep`: existence of common-zero-free
  entire representations.
* `PaperLib.NonarchimedeanNevanlinna.coprime_entire_rep_unique`: uniqueness up to a nonzero scalar
  in `Kˣ`.

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *Non-Archimedean second main theorem sharing small
  functions*, arXiv:2111.08917 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NonarchimedeanNevanlinna

open Filter PowerSeries
open scoped Topology

section CoprimeRepresentation

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Two entire series are *coprime* (common-zero-free) if they have no common zero in `K`. -/
def AreCoprimeEntire (h g : PowerSeries.IsEntire.subring K) : Prop :=
  ∀ z : K, (h : K⟦X⟧).evalAt z ≠ 0 ∨ (g : K⟦X⟧).evalAt z ≠ 0

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Unfolding of `AreCoprimeEntire`. -/
theorem areCoprimeEntire_def (h g : PowerSeries.IsEntire.subring K) :
    AreCoprimeEntire h g ↔ ∀ z : K, (h : K⟦X⟧).evalAt z ≠ 0 ∨ (g : K⟦X⟧).evalAt z ≠ 0 :=
  Iff.rfl

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem order_eq_zero_of_constantCoeff_ne_zero {u : K⟦X⟧}
    (hu : constantCoeff u ≠ 0) : u.order = 0 :=
  (PowerSeries.order_eq_nat (n := 0)).mpr
    ⟨by simpa using hu, fun i hi ↦ absurd hi i.not_lt_zero⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem taylor_C (z c : K) : PowerSeries.taylor z (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_taylor, PowerSeries.coeff_C]
  rcases n with _ | n
  · simp
  · have h0 : PowerSeries.hasseDeriv (n + 1) (PowerSeries.C c) = 0 := by
      ext m
      simp [PowerSeries.coeff_hasseDeriv, PowerSeries.coeff_C]
    simp [h0]

/-- An entire series over an algebraically closed complete ultrametric field without zeros in `K`
is a nonzero constant. -/
theorem exists_const_of_forall_evalAt_ne_zero [IsAlgClosed K] {h : K⟦X⟧} (hh : h.IsEntire)
    (h0 : h ≠ 0) (hne : ∀ z : K, h.evalAt z ≠ 0) : ∃ c : K, c ≠ 0 ∧ h = PowerSeries.C c := by
  have hfin : {z : K | h.evalAt z = 0}.Finite := by
    have hempty : {z : K | h.evalAt z = 0} = ∅ := by
      ext z
      simpa using hne z
    rw [hempty]
    exact Set.finite_empty
  obtain ⟨p, hp⟩ := hh.exists_polynomial_eq_of_finite hfin
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hp)
  have hroots : p.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro z hz
    have hev : h.evalAt z = 0 := by
      rw [hp, PowerSeries.evalAt_coe, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        Algebra.algebraMap_self, Polynomial.map_id]
      exact (Polynomial.mem_roots'.mp hz).2
    exact hne z hev
  have hdeg : p.natDegree = 0 := by
    have hcard := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
    rw [hroots, Multiset.card_zero] at hcard
    exact hcard.symm
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  refine ⟨c, fun hc0 ↦ hp0 ?_, ?_⟩
  · rw [← hc, hc0, Polynomial.C_0]
  · rw [hp, ← hc, Polynomial.coe_C]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem isEntire_of_X_pow_mul {v : K⟦X⟧} {m : ℕ} (h : (X ^ m * v).IsEntire) :
    v.IsEntire := by
  induction m generalizing v with
  | zero => simpa using h
  | succ m ih =>
    have hv : v = PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (X * v) := by
      ext n
      simp
    have h' : (X ^ m * (X * v)).IsEntire := by
      simpa only [pow_succ, mul_assoc] using h
    exact hv ▸ (ih h').mk_coeff_succ

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem exists_X_pow_mul_constantCoeff_ne_zero {h : K⟦X⟧} (hh : h.IsEntire)
    (h0 : h ≠ 0) :
    ∃ (m : ℕ) (v : K⟦X⟧), v.IsEntire ∧ constantCoeff v ≠ 0 ∧ h = X ^ m * v := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr h0)
  obtain ⟨hc, hlt⟩ := PowerSeries.order_eq_nat.mp hm.symm
  obtain ⟨v, hv⟩ := PowerSeries.X_pow_dvd_iff.mpr fun j hj ↦ hlt j hj
  refine ⟨m, v, isEntire_of_X_pow_mul (hv ▸ hh), ?_, hv⟩
  simpa [hv, PowerSeries.coeff_X_pow_mul'] using hc

/-- Common zero multiset of two nonzero entire series on the closed disc of radius `r > 0`. -/
private noncomputable def commonZeroMultiset [DecidableEq K] (h g : K⟦X⟧) (r : ℝ) :
    Multiset K :=
  h.zeroMultiset r K ∩ g.zeroMultiset r K

private theorem zero_notMem_commonZeroMultiset [DecidableEq K] {h g : K⟦X⟧}
    (hh : h.IsEntire) (hg : g.IsEntire) (hh0 : h ≠ 0) (hg0 : g ≠ 0)
    (hconst : constantCoeff h ≠ 0 ∨ constantCoeff g ≠ 0) {r : ℝ} (hr : 0 < r) :
    (0 : K) ∉ commonZeroMultiset h g r := by
  intro hz
  obtain ⟨hz1, hz2⟩ := Multiset.mem_inter.mp hz
  have he1 := ((hh.isRestricted r).mem_zeroMultiset_iff hr hh0).mp hz1
  have he2 := ((hg.isRestricted r).mem_zeroMultiset_iff hr hg0).mp hz2
  simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at he1 he2
  rw [← PowerSeries.constantCoeff_taylor, PowerSeries.taylor_zero] at he1 he2
  rcases hconst with hc | hc
  · exact hc he1.2
  · exact hc he2.2

private theorem filter_commonZeroMultiset_eq [DecidableEq K] {h g : K⟦X⟧}
    (hh : h.IsEntire) (hg : g.IsEntire) (hh0 : h ≠ 0) (hg0 : g ≠ 0)
    {r s : ℝ} (hs : 0 < s) (hrs : r ≤ s) :
    (commonZeroMultiset h g s).filter (‖·‖ ≤ r) = commonZeroMultiset h g r := by
  simp only [commonZeroMultiset, Multiset.filter_inter,
    (hh.isRestricted s).filter_zeroMultiset_eq hs hh0 hrs,
    (hg.isRestricted s).filter_zeroMultiset_eq hs hg0 hrs]

private noncomputable def annulusZeroMultiset [DecidableEq K] (h g : K⟦X⟧) (N : ℕ) :
    Multiset K :=
  (commonZeroMultiset h g (N + 2)).filter (fun α ↦ (N + 1 : ℝ) < ‖α‖)

private theorem commonZeroMultiset_succ_eq_add [DecidableEq K] (h g : K⟦X⟧)
    (hh : h.IsEntire) (hg : g.IsEntire) (hh0 : h ≠ 0) (hg0 : g ≠ 0) (N : ℕ) :
    commonZeroMultiset h g (N + 2) =
      commonZeroMultiset h g (N + 1) + annulusZeroMultiset h g N := by
  have hsplit := Multiset.filter_add_not (fun α : K ↦ ‖α‖ ≤ (N + 1 : ℝ))
    (commonZeroMultiset h g (N + 2))
  have hle : (commonZeroMultiset h g (N + 2)).filter (fun α : K ↦ ‖α‖ ≤ (N + 1 : ℝ)) =
      commonZeroMultiset h g (N + 1) :=
    filter_commonZeroMultiset_eq hh hg hh0 hg0 (by positivity) (by linarith)
  have hgt : (commonZeroMultiset h g (N + 2)).filter (fun α : K ↦ ¬ ‖α‖ ≤ (N + 1 : ℝ)) =
      annulusZeroMultiset h g N := by
    simp only [annulusZeroMultiset, not_le]
  rw [← hle, ← hgt, hsplit]

private noncomputable def discCommonPoly [DecidableEq K] (h g : K⟦X⟧) (N : ℕ) : Polynomial K :=
  ((commonZeroMultiset h g (N + 1)).map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod

private noncomputable def annulusCommonPoly [DecidableEq K] (h g : K⟦X⟧) (N : ℕ) :
    Polynomial K :=
  ((annulusZeroMultiset h g N).map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod

private theorem discCommonPoly_succ [DecidableEq K] (h g : K⟦X⟧)
    (hh : h.IsEntire) (hg : g.IsEntire) (hh0 : h ≠ 0) (hg0 : g ≠ 0) (N : ℕ) :
    discCommonPoly h g (N + 1) = discCommonPoly h g N * annulusCommonPoly h g N := by
  simp only [discCommonPoly, annulusCommonPoly, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two]
  rw [commonZeroMultiset_succ_eq_add h g hh hg hh0 hg0 N, Multiset.map_add, Multiset.prod_add]

omit [CompleteSpace K] in
private theorem norm_coeff_prod_one_sub_inv_mul_X_le (S : Multiset K) (N : ℕ)
    (hS : ∀ α ∈ S, (N + 1 : ℝ) < ‖α‖) (k : ℕ) :
    ‖(((S.map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod : Polynomial K) : K⟦X⟧).coeff
        k‖ ≤
      ((N : ℝ) + 1)⁻¹ ^ k := by
  induction S using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coe_one]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [PowerSeries.coeff_one, hk, ↓reduceIte, norm_zero]
      exact pow_nonneg (inv_nonneg.mpr (by positivity)) k
  | @cons α S ih =>
    have ih' : ∀ m, ‖(((S.map fun β ↦ 1 - Polynomial.C β⁻¹ * Polynomial.X).prod : Polynomial K) :
        K⟦X⟧).coeff m‖ ≤ ((N : ℝ) + 1)⁻¹ ^ m :=
      ih fun β hβ ↦ hS β (Multiset.mem_cons_of_mem hβ)
    set P : K⟦X⟧ :=
      (((S.map fun β ↦ 1 - Polynomial.C β⁻¹ * Polynomial.X).prod : Polynomial K) : K⟦X⟧)
    have hsplit :
        ((((α ::ₘ S).map fun β ↦ 1 - Polynomial.C β⁻¹ * Polynomial.X).prod : Polynomial K) :
          K⟦X⟧) = P - PowerSeries.C α⁻¹ * (PowerSeries.X * P) := by
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      ring
    rw [hsplit]
    rcases k with _ | k
    · have h0 : PowerSeries.coeff 0 (P - PowerSeries.C α⁻¹ * (PowerSeries.X * P)) =
          PowerSeries.coeff 0 P := by
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simpa [h0] using ih' 0
    · have hk1 : PowerSeries.coeff (k + 1) (P - PowerSeries.C α⁻¹ * (PowerSeries.X * P)) =
          PowerSeries.coeff (k + 1) P + -(α⁻¹ * PowerSeries.coeff k P) := by
        rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, sub_eq_add_neg]
      rw [hk1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih' (k + 1)) ?_)
      have hα : (N + 1 : ℝ) < ‖α‖ := hS α (Multiset.mem_cons_self α S)
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
      rw [norm_neg, norm_mul, norm_inv, pow_succ']
      exact mul_le_mul (inv_anti₀ hpos hα.le) (ih' k) (norm_nonneg _) (inv_nonneg.mpr hpos.le)

omit [CompleteSpace K] in
private theorem norm_coeff_annulusCommonPoly_le [DecidableEq K] (h g : K⟦X⟧) (N k : ℕ) :
    ‖(annulusCommonPoly h g N : K⟦X⟧).coeff k‖ ≤ (N + 1 : ℝ)⁻¹ ^ k :=
  norm_coeff_prod_one_sub_inv_mul_X_le (annulusZeroMultiset h g N) N
    (fun _ hmem ↦ (Multiset.mem_filter.mp hmem).2) k

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem constantCoeff_prod_one_sub_inv_mul_X (S : Multiset K) :
    PowerSeries.constantCoeff
      (((S.map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod : Polynomial K) : K⟦X⟧) =
      1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons α S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, map_mul, ih, mul_one]
    simp

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem constantCoeff_discCommonPoly [DecidableEq K] (h g : K⟦X⟧) (N : ℕ) :
    PowerSeries.constantCoeff (discCommonPoly h g N : K⟦X⟧) = 1 :=
  constantCoeff_prod_one_sub_inv_mul_X (commonZeroMultiset h g (N + 1))

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem constantCoeff_annulusCommonPoly [DecidableEq K] (h g : K⟦X⟧) (N : ℕ) :
    PowerSeries.constantCoeff (annulusCommonPoly h g N : K⟦X⟧) = 1 :=
  constantCoeff_prod_one_sub_inv_mul_X (annulusZeroMultiset h g N)

omit [CompleteSpace K] in
private theorem entireGaussNorm_prod_one_sub_inv_mul_X_sub_one_lt (S : Multiset K) {r : ℝ}
    (hr : 0 < r) (hS : ∀ α ∈ S, r < ‖α‖) :
    entireGaussNorm
        (PowerSeries.IsEntire.polynomialHom
          ((S.map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod) - 1) r <
      1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons α S ih =>
    have hα : r < ‖α‖ := hS α (Multiset.mem_cons_self α S)
    have ih' : entireGaussNorm
        (PowerSeries.IsEntire.polynomialHom
          ((S.map fun β ↦ 1 - Polynomial.C β⁻¹ * Polynomial.X).prod) - 1) r < 1 :=
      ih fun β hβ ↦ hS β (Multiset.mem_cons_of_mem hβ)
    set Q : PowerSeries.IsEntire.subring K :=
      PowerSeries.IsEntire.polynomialHom
        ((S.map fun β ↦ 1 - Polynomial.C β⁻¹ * Polynomial.X).prod) - 1
    let cSub : PowerSeries.IsEntire.subring K :=
      ⟨PowerSeries.C α⁻¹, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C _)⟩
    let xSub : PowerSeries.IsEntire.subring K :=
      ⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩
    let L : PowerSeries.IsEntire.subring K := -(cSub * xSub)
    have hL : entireGaussNorm L r < 1 := by
      rw [entireGaussNorm_neg, entireGaussNorm_mul _ _ hr, entireGaussNorm_C _ r,
        entireGaussNorm_X hr.le, norm_inv, inv_mul_eq_div]
      exact (div_lt_one (hr.trans hα)).mpr hα
    have hsplit :
        PowerSeries.IsEntire.polynomialHom
            (((α ::ₘ S).map fun β ↦ 1 - Polynomial.C β⁻¹ * Polynomial.X).prod) - 1 =
          L * Q + L + Q := by
      have hlin : PowerSeries.IsEntire.polynomialHom
          (1 - Polynomial.C α⁻¹ * Polynomial.X) = 1 + L := by
        apply Subtype.ext
        rw [PowerSeries.IsEntire.coe_polynomialHom, Polynomial.coe_sub, Polynomial.coe_one,
          Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
        exact sub_eq_add_neg (1 : K⟦X⟧) (PowerSeries.C α⁻¹ * PowerSeries.X)
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hlin]
      have hQ1 : PowerSeries.IsEntire.polynomialHom
          ((S.map fun β ↦ 1 - Polynomial.C β⁻¹ * Polynomial.X).prod) = 1 + Q := by
        dsimp [Q]
        ring
      rw [hQ1]
      ring
    rw [hsplit]
    have h12 : entireGaussNorm (L * Q + L) r < 1 := by
      refine (entireGaussNorm_add_le _ _ hr.le).trans_lt (max_lt ?_ hL)
      rw [entireGaussNorm_mul _ _ hr]
      calc entireGaussNorm L r * entireGaussNorm Q r
          ≤ entireGaussNorm L r * 1 :=
            mul_le_mul_of_nonneg_left ih'.le (entireGaussNorm_nonneg L r)
        _ = entireGaussNorm L r := mul_one _
        _ < 1 := hL
    exact (entireGaussNorm_add_le _ _ hr.le).trans_lt (max_lt h12 ih')

omit [CompleteSpace K] in
private theorem gaussNorm_annulusCommonPoly_sub_one_le [DecidableEq K] (h g : K⟦X⟧) {r : ℝ}
    (hr : 0 < r) {N : ℕ} (hN : r ≤ N + 1) :
    ((annulusCommonPoly h g N : K⟦X⟧) - 1).gaussNorm norm r ≤ r / (N + 1) := by
  rw [PowerSeries.gaussNorm_eq]
  refine ciSup_le fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : PowerSeries.constantCoeff ((annulusCommonPoly h g N : K⟦X⟧) - 1) = 0 := by
      rw [map_sub, constantCoeff_annulusCommonPoly, map_one, sub_self]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simp [h0, div_nonneg hr.le (by positivity : (0 : ℝ) ≤ N + 1)]
  · have hcoeff : ((annulusCommonPoly h g N : K⟦X⟧) - 1).coeff k =
        (annulusCommonPoly h g N : K⟦X⟧).coeff k := by
      simp [PowerSeries.coeff_one, hk]
    rw [hcoeff]
    calc ‖(annulusCommonPoly h g N : K⟦X⟧).coeff k‖ * r ^ k
        ≤ (N + 1 : ℝ)⁻¹ ^ k * r ^ k :=
          mul_le_mul_of_nonneg_right (norm_coeff_annulusCommonPoly_le h g N k) (pow_nonneg hr.le k)
      _ = (r / (N + 1)) ^ k := by rw [div_eq_inv_mul, mul_pow]
      _ ≤ r / (N + 1) :=
          pow_le_of_le_one (div_nonneg hr.le (by positivity))
            ((div_le_one (by positivity : (0 : ℝ) < N + 1)).mpr hN) hk

private theorem cauchySeq_of_tendsto_norm_sub_succ {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {u : ℕ → E} (hu : Tendsto (fun n ↦ ‖u (n + 1) - u n‖) atTop (𝓝 0)) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  rw [dist_eq_norm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using hε
  | succ k ih =>
    have hsplit : u m - u (m + (k + 1)) = (u m - u (m + k)) + (u (m + k) - u (m + k + 1)) := by
      abel
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (ih (by omega) (Nat.le_add_right m k)) ?_)
    rw [norm_sub_rev]
    have hmk := hN (m + k) (by omega)
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hmk

private noncomputable def annulusPartialProd [DecidableEq K] (h g : K⟦X⟧) (M N : ℕ) :
    PowerSeries.IsEntire.subring K :=
  PowerSeries.IsEntire.polynomialHom
    (∏ k ∈ Finset.Ico M N, annulusCommonPoly h g k)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem annulusPartialProd_succ [DecidableEq K] (h g : K⟦X⟧) {M N : ℕ} (hMN : M ≤ N) :
    annulusPartialProd h g M (N + 1) =
      annulusPartialProd h g M N *
        PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h g N) := by
  simp only [annulusPartialProd, ← map_mul]
  congr 1
  exact Finset.prod_Ico_succ_top hMN (annulusCommonPoly h g)

private instance instFactPosIoi (r : Set.Ioi (0 : ℝ)) : Fact (0 < (r : ℝ)) := ⟨r.property⟩

private theorem tendsto_annulusPartialProd [DecidableEq K] (h g : K⟦X⟧) (M : ℕ) :
    ∃ V : PowerSeries.IsEntire.subring K,
      Tendsto (annulusPartialProd h g M) atTop (𝓝 V) := by
  have hcauchy : CauchySeq (annulusPartialProd h g M) := by
    apply TauCeti.PowerSeries.IsEntire.isUniformInducing_restrictFamily.cauchy_map_iff.mp
    rw [cauchy_pi_iff']
    intro r
    refine cauchySeq_of_tendsto_norm_sub_succ ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (2 * (r : ℝ)) M)
    have hMN₀ : M ≤ N₀ := Nat.cast_le.mp ((le_max_right (2 * (r : ℝ)) M).trans hN₀)
    have hnorm_const : ∀ N ≥ N₀,
        ‖TauCeti.PowerSeries.IsEntire.restrict r (annulusPartialProd h g M N)‖ =
          ‖TauCeti.PowerSeries.IsEntire.restrict r (annulusPartialProd h g M N₀)‖ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ N hN ih =>
        rw [annulusPartialProd_succ h g (hMN₀.trans hN), map_mul, norm_mul, ih]
        have hq : ‖TauCeti.PowerSeries.IsEntire.restrict r
            (PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h g N))‖ = 1 := by
          have hsub : ‖TauCeti.PowerSeries.IsEntire.restrict r
              (PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h g N)) - 1‖ < 1 := by
            rw [TauCeti.PowerSeries.norm_eq_gaussNorm, AddSubgroupClass.coe_sub,
              OneMemClass.coe_one, TauCeti.PowerSeries.IsEntire.coe_restrict,
              PowerSeries.IsEntire.coe_polynomialHom]
            have hle := gaussNorm_annulusCommonPoly_sub_one_le h g r.property (N := N) (by
              have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
              linarith [r.property, le_max_left (2 * (r : ℝ)) M])
            have hlt : (r : ℝ) / (N + 1) < 1 := by
              rw [div_lt_one (by positivity)]
              have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
              linarith [r.property, le_max_left (2 * (r : ℝ)) M]
            exact hle.trans_lt hlt
          exact TauCeti.norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])
        rw [hq, mul_one]
    have hlim : Tendsto (fun N : ℕ ↦
        ‖TauCeti.PowerSeries.IsEntire.restrict r (annulusPartialProd h g M N₀)‖ *
          ((r : ℝ) / (N + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (r : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.const_mul _
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    rw [eventually_atTop]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    simp only [Function.eval, TauCeti.PowerSeries.IsEntire.restrictFamily_apply]
    rw [annulusPartialProd_succ h g (hMN₀.trans hN), map_mul, ← mul_sub_one, norm_mul,
      hnorm_const N hN]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm, AddSubgroupClass.coe_sub, OneMemClass.coe_one,
      TauCeti.PowerSeries.IsEntire.coe_restrict, PowerSeries.IsEntire.coe_polynomialHom]
    exact gaussNorm_annulusCommonPoly_sub_one_le h g r.property (by
      have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
      linarith [r.property, le_max_left (2 * (r : ℝ)) M])
  exact cauchySeq_tendsto_of_complete hcauchy

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem rootMultiplicity_prod_one_sub_inv_mul_X [DecidableEq K] (S : Multiset K)
    (h0 : (0 : K) ∉ S) (z : K) :
    ((S.map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod : Polynomial K).rootMultiplicity
        z =
      S.count z := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons α S ih =>
    have hα0 : α ≠ 0 := fun h ↦ h0 (by simp [h])
    have hS0 : (0 : K) ∉ S := fun h ↦ h0 (Multiset.mem_cons_of_mem h)
    have hlin : (1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) ≠ 0 := by
      intro h
      have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h
      simp at hc0
    have hprod0 :
        ((S.map fun β ↦ 1 - Polynomial.C β⁻¹ * Polynomial.X).prod : Polynomial K) ≠ 0 := by
      intro h
      obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
      have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hq0
      simp at hc0
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hlin hprod0), ih hS0, Multiset.count_cons,
      add_comm _ (S.count z)]
    congr 1
    have hlin_eq : (1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) =
        Polynomial.C (-α⁻¹) * (Polynomial.X - Polynomial.C α) := by
      rw [map_neg, mul_sub, neg_mul, neg_mul, sub_neg_eq_add, ← map_mul, inv_mul_cancel₀ hα0,
        map_one]
      ring
    rw [hlin_eq, Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr (inv_ne_zero hα0)),
      Polynomial.rootMultiplicity_X_sub_C]

/-- Every meromorphic function `f : MeromorphicFun K` over an algebraically closed complete
ultrametric field admits a common-zero-free representation `f = h / g` with `h, g` entire and
`g ≠ 0`. -/
theorem exists_coprime_entire_rep [IsAlgClosed K] (f : MeromorphicFun K) :
    ∃ h g : PowerSeries.IsEntire.subring K,
      g ≠ 0 ∧ AreCoprimeEntire h g ∧ f = ofEntire K h / ofEntire K g := by
  classical
  induction f using MeromorphicFun.induction_on with
  | H h₀ g₀ hg₀ =>
    rcases eq_or_ne h₀ 0 with rfl | hh₀
    · refine ⟨0, 1, one_ne_zero, fun z ↦ Or.inr (by simp), by simp⟩
    obtain ⟨mh, h₁, hh₁E, hh₁c, hh₁eq⟩ :=
      exists_X_pow_mul_constantCoeff_ne_zero (isEntire_coe h₀) (Subtype.coe_ne_coe.mpr hh₀)
    obtain ⟨mg, g₁, hg₁E, hg₁c, hg₁eq⟩ :=
      exists_X_pow_mul_constantCoeff_ne_zero (isEntire_coe g₀) (Subtype.coe_ne_coe.mpr hg₀)
    let m := min mh mg
    let h₂ : K⟦X⟧ := X ^ (mh - m) * h₁
    let g₂ : K⟦X⟧ := X ^ (mg - m) * g₁
    have hh₂E : h₂.IsEntire := (PowerSeries.isEntire_X.pow _).mul hh₁E
    have hg₂E : g₂.IsEntire := (PowerSeries.isEntire_X.pow _).mul hg₁E
    have hh₂0 : h₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
      (fun h ↦ hh₁c (by simp [h]))
    have hg₂0 : g₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
      (fun h ↦ hg₁c (by simp [h]))
    have hconst : constantCoeff h₂ ≠ 0 ∨ constantCoeff g₂ ≠ 0 := by
      rcases le_total mh mg with hle | hle
      · have hm : mh - m = 0 := Nat.sub_eq_zero_of_le (le_min_iff.mpr ⟨le_rfl, hle⟩)
        exact Or.inl (by simpa [h₂, hm] using hh₁c)
      · have hm : mg - m = 0 := Nat.sub_eq_zero_of_le (le_min_iff.mpr ⟨hle, le_rfl⟩)
        exact Or.inr (by simpa [g₂, hm] using hg₁c)
    have hfrac0 : ofEntire K h₀ / ofEntire K g₀ =
        ofEntire K ⟨h₂, PowerSeries.IsEntire.mem_subring.mpr hh₂E⟩ /
          ofEntire K ⟨g₂, PowerSeries.IsEntire.mem_subring.mpr hg₂E⟩ := by
      have hmE : (X ^ m : K⟦X⟧) ∈ PowerSeries.IsEntire.subring K :=
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X.pow m)
      have hsub1 : m + (mh - m) = mh := Nat.add_sub_cancel' (min_le_left mh mg)
      have hsub2 : m + (mg - m) = mg := Nat.add_sub_cancel' (min_le_right mh mg)
      have hh0' : h₀ = ⟨X ^ m, hmE⟩ * ⟨h₂, PowerSeries.IsEntire.mem_subring.mpr hh₂E⟩ :=
        Subtype.ext <| by
          simp only [Subring.coe_mul, hh₁eq, h₂, ← mul_assoc, ← pow_add, hsub1]
      have hg0' : g₀ = ⟨X ^ m, hmE⟩ * ⟨g₂, PowerSeries.IsEntire.mem_subring.mpr hg₂E⟩ :=
        Subtype.ext <| by
          simp only [Subring.coe_mul, hg₁eq, g₂, ← mul_assoc, ← pow_add, hsub2]
      rw [hh0', hg0', map_mul, map_mul]
      have hm_mer : ofEntire K ⟨X ^ m, hmE⟩ ≠ 0 := by
        rw [ne_eq, ofEntire_eq_zero_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
        exact pow_ne_zero m PowerSeries.X_ne_zero
      field_simp
    obtain ⟨D₀, hD₀⟩ := tendsto_annulusPartialProd h₂ g₂ 0
    have hdisc_eq (N : ℕ) : PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ N) =
        PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ 0) *
          annulusPartialProd h₂ g₂ 0 N := by
      induction N with
      | zero => simp [annulusPartialProd]
      | succ N ih =>
        rw [discCommonPoly_succ h₂ g₂ hh₂E hg₂E hh₂0 hg₂0 N, map_mul, ih,
          annulusPartialProd_succ h₂ g₂ (Nat.zero_le N), mul_assoc]
    let D := PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ 0) * D₀
    have hD : Tendsto (fun N ↦ PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ N))
        atTop (𝓝 D) :=
      (tendsto_const_nhds.mul hD₀).congr fun N ↦ (hdisc_eq N).symm
    have hD_factor (M : ℕ) : ∃ V : PowerSeries.IsEntire.subring K,
        D = PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ M) * V ∧
          ((V : K⟦X⟧) - 1).gaussNorm norm ((M : ℝ) + 1) < 1 ∧
          (∀ z : K, ‖z‖ ≤ M + 1 → (V : K⟦X⟧).evalAt z ≠ 0) := by
      obtain ⟨V, hV⟩ := tendsto_annulusPartialProd h₂ g₂ M
      have hV_lim : Tendsto (fun N ↦ PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ M) *
          annulusPartialProd h₂ g₂ M N) atTop
          (𝓝 (PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ M) * V)) :=
        tendsto_const_nhds.mul hV
      have hdisc_M (N : ℕ) (hMN : M ≤ N) :
          PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ N) =
            PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ M) *
              annulusPartialProd h₂ g₂ M N := by
        induction N, hMN using Nat.le_induction with
        | base => simp [annulusPartialProd]
        | succ N hMN ih =>
          rw [discCommonPoly_succ h₂ g₂ hh₂E hg₂E hh₂0 hg₂0 N, map_mul, ih,
            annulusPartialProd_succ h₂ g₂ hMN, mul_assoc]
      have hev : (fun N ↦ PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ M) *
          annulusPartialProd h₂ g₂ M N) =ᶠ[atTop]
          (fun N ↦ PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ N)) :=
        eventually_atTop.mpr ⟨M, fun N hMN ↦ (hdisc_M N hMN).symm⟩
      have hDV : D = PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ M) * V :=
        tendsto_nhds_unique hD (hV_lim.congr' hev)
      let r : Set.Ioi (0 : ℝ) := ⟨(M : ℝ) + 1, Nat.cast_add_one_pos M⟩
      have hfact : Fact (0 < (r : ℝ)) := ⟨r.property⟩
      have hM2 : (0 : ℝ) < (M : ℝ) + 2 := by
        linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
      let θ : ℝ := max (((M : ℝ) + 1) / ((M : ℝ) + 2))
        ‖TauCeti.PowerSeries.IsEntire.restrict r
          (PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h₂ g₂ M) - 1)‖
      have hθ_nonneg : 0 ≤ θ := le_max_of_le_right (norm_nonneg _)
      have hθ_lt : θ < 1 := by
        refine max_lt ((div_lt_one hM2).mpr (by linarith)) ?_
        rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.IsEntire.coe_restrict,
          ← entireGaussNorm_def]
        exact entireGaussNorm_prod_one_sub_inv_mul_X_sub_one_lt _ r.property
          fun _ hmem ↦ (Multiset.mem_filter.mp hmem).2
      have hV_sub_le : ‖TauCeti.PowerSeries.IsEntire.restrict r (V - 1)‖ ≤ θ := by
        have hcont : Continuous fun x : PowerSeries.IsEntire.subring K ↦
            ‖TauCeti.PowerSeries.IsEntire.restrict r (x - 1)‖ :=
          ((TauCeti.PowerSeries.IsEntire.uniformContinuous_restrict r).continuous.comp
            (continuous_id.sub continuous_const)).norm
        refine le_of_tendsto (hcont.tendsto V |>.comp hV) ?_
        rw [eventually_atTop]
        refine ⟨M, fun N hMN ↦ ?_⟩
        induction N, hMN using Nat.le_induction with
        | base =>
          have h0 : annulusPartialProd h₂ g₂ M M - 1 = 0 := by
            simp [annulusPartialProd]
          dsimp only [Function.comp_apply]
          rw [h0, map_zero, norm_zero]
          exact hθ_nonneg
        | succ N hMN ih =>
          have hsplit : annulusPartialProd h₂ g₂ M (N + 1) - 1 =
              (annulusPartialProd h₂ g₂ M N - 1) *
                (PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h₂ g₂ N) - 1) +
              (annulusPartialProd h₂ g₂ M N - 1) +
              (PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h₂ g₂ N) - 1) := by
            rw [annulusPartialProd_succ h₂ g₂ hMN]
            ring
          have hq : ‖TauCeti.PowerSeries.IsEntire.restrict r
              (PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h₂ g₂ N) - 1)‖ ≤ θ := by
            rcases Nat.eq_or_lt_of_le hMN with rfl | hltN
            · exact le_max_right _ _
            · refine le_max_of_le_left ?_
              rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.IsEntire.coe_restrict,
                AddSubgroupClass.coe_sub, OneMemClass.coe_one,
                PowerSeries.IsEntire.coe_polynomialHom]
              have h1 := gaussNorm_annulusCommonPoly_sub_one_le h₂ g₂ r.property (N := N)
                (by have : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN; simp [r]; linarith)
              have hr_eq : (r : ℝ) = (M : ℝ) + 1 := rfl
              rw [hr_eq] at h1
              refine h1.trans (div_le_div_of_nonneg_left (Nat.cast_add_one_pos M).le hM2 ?_)
              have : (M : ℝ) + 1 ≤ N := by exact_mod_cast hltN
              linarith
          dsimp only [Function.comp_apply] at ih ⊢
          rw [hsplit, map_add, map_add, map_mul]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)) hq)
          calc ‖TauCeti.PowerSeries.IsEntire.restrict r (annulusPartialProd h₂ g₂ M N - 1) *
                  TauCeti.PowerSeries.IsEntire.restrict r
                    (PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h₂ g₂ N) - 1)‖
              ≤ ‖TauCeti.PowerSeries.IsEntire.restrict r (annulusPartialProd h₂ g₂ M N - 1)‖ *
                  ‖TauCeti.PowerSeries.IsEntire.restrict r
                    (PowerSeries.IsEntire.polynomialHom (annulusCommonPoly h₂ g₂ N) - 1)‖ :=
                norm_mul_le _ _
            _ ≤ θ * θ := mul_le_mul ih hq (norm_nonneg _) hθ_nonneg
            _ ≤ θ * 1 := mul_le_mul_of_nonneg_left hθ_lt.le hθ_nonneg
            _ = θ := mul_one _
      have hV_lt : ‖TauCeti.PowerSeries.IsEntire.restrict r (V - 1)‖ < 1 :=
        hV_sub_le.trans_lt hθ_lt
      have hV_gn : ((V : K⟦X⟧) - 1).gaussNorm norm ((M : ℝ) + 1) < 1 := by
        have h1 := hV_lt
        rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.IsEntire.coe_restrict,
          AddSubgroupClass.coe_sub, OneMemClass.coe_one] at h1
        exact h1
      refine ⟨V, hDV, hV_gn, fun z hz hVz ↦ ?_⟩
      have hVz_lt : ‖((V - 1 : PowerSeries.IsEntire.subring K) : K⟦X⟧).evalAt z‖ < 1 := by
        have h1 := hV_lt
        rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.IsEntire.coe_restrict,
          AddSubgroupClass.coe_sub, OneMemClass.coe_one] at h1
        exact (PowerSeries.norm_evalAt_le_gaussNorm
          (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
            ((isEntire_coe (V - 1)).isRestricted r)) hz).trans_lt h1
      have hV_eq : ((V : K⟦X⟧) - 1).evalAt z = -1 := by
        have hv1 : (V : K⟦X⟧) = ((V : K⟦X⟧) - 1) + 1 := by ring
        have hv := congrArg (fun s : K⟦X⟧ ↦ s.evalAt z) hv1
        rw [hVz, ((isEntire_coe V).sub PowerSeries.isEntire_one).evalAt_add
          PowerSeries.isEntire_one, PowerSeries.evalAt_one, eq_comm, add_eq_zero_iff_eq_neg] at hv
        exact hv
      rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, hV_eq, norm_neg, norm_one] at hVz_lt
      exact absurd hVz_lt (lt_irrefl 1)
    have hD0 : D ≠ 0 := by
      intro hDzero
      have hc0 : Tendsto (fun N : ℕ ↦ PowerSeries.coeff 0
          ((PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ N) :
            PowerSeries.IsEntire.subring K) : K⟦X⟧)) atTop
          (𝓝 (PowerSeries.coeff 0 (D : K⟦X⟧))) :=
        ((TauCeti.PowerSeries.IsEntire.uniformContinuous_coeff (R := K)
          0).continuous.tendsto D).comp hD
      have h1 : (fun N : ℕ ↦ PowerSeries.coeff 0
          ((PowerSeries.IsEntire.polynomialHom (discCommonPoly h₂ g₂ N) :
            PowerSeries.IsEntire.subring K) : K⟦X⟧)) = fun _ ↦ (1 : K) := by
        ext N
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.IsEntire.coe_polynomialHom, constantCoeff_discCommonPoly]
      rw [h1, hDzero, ZeroMemClass.coe_zero, map_zero] at hc0
      exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : K))) hc0)
    have hdvd_of_sub (u : PowerSeries.IsEntire.subring K) (hu0 : u ≠ 0)
        (hsub : ∀ M : ℕ, commonZeroMultiset h₂ g₂ (M + 1) ≤ (u : K⟦X⟧).zeroMultiset (M + 1) K) :
        D ∣ u := by
      obtain ⟨mu, u₁, hu₁E, hu₁c, hu₁eq⟩ :=
        exists_X_pow_mul_constantCoeff_ne_zero (isEntire_coe u) (Subtype.coe_ne_coe.mpr hu0)
      have hzero_u₁ : ∀ M : ℕ, commonZeroMultiset h₂ g₂ (M + 1) ≤ u₁.zeroMultiset (M + 1) K := by
        intro M
        have hu₁0 : u₁ ≠ 0 := fun h ↦ hu₁c (by simp [h])
        have hz_eq : (u : K⟦X⟧).zeroMultiset (M + 1) K =
            Multiset.replicate mu (0 : K) + u₁.zeroMultiset (M + 1) K := by
          classical
          refine PowerSeries.zeroMultiset_eq_of_order_taylor_eq
            (fun z hz ↦ ?_) (fun z hz ↦ ?_)
          · rcases Multiset.mem_add.mp hz with hz | hz
            · rw [Multiset.eq_of_mem_replicate hz, norm_zero]
              positivity
            · exact PowerSeries.norm_le_of_mem_zeroMultiset hz
          · have hXmE : (X ^ mu : K⟦X⟧).IsEntire := PowerSeries.isEntire_X.pow mu
            have hc1 := (hu₁E.isRestricted (M + 1)).order_taylor_eq_count_zeroMultiset
              (by positivity) hu₁0 hz
            simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hc1
            rw [hu₁eq]
            simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
            rw [hXmE.taylor_mul hu₁E z, PowerSeries.order_mul, hc1,
              Multiset.count_add, Multiset.count_replicate, Nat.cast_add]
            congr 1
            rcases eq_or_ne z 0 with rfl | hz0
            · rw [PowerSeries.taylor_zero, PowerSeries.order_X_pow, ite_eq_left rfl]
            · rw [ite_eq_right hz0.symm, Nat.cast_zero]
              have hnz : (PowerSeries.taylor z (X ^ mu : K⟦X⟧)).constantCoeff ≠ 0 := by
                rw [PowerSeries.constantCoeff_taylor, ← Polynomial.coe_X, ← Polynomial.coe_pow,
                  PowerSeries.evalAt_coe, Polynomial.aeval_X_pow]
                exact pow_ne_zero _ hz0
              exact order_eq_zero_of_constantCoeff_ne_zero hnz
        have hsubM := hsub M
        rw [hz_eq] at hsubM
        rw [Multiset.le_iff_count]
        intro z
        rcases eq_or_ne z 0 with rfl | hz0
        · have h0mem := zero_notMem_commonZeroMultiset hh₂E hg₂E hh₂0 hg₂0 hconst
            (r := M + 1) (by positivity)
          simp [Multiset.count_eq_zero.mpr h0mem]
        · have hc0 : (Multiset.replicate mu (0 : K)).count z = 0 := by
            simp [Multiset.count_replicate, hz0.symm]
          simpa [hc0] using Multiset.le_iff_count.mp hsubM z
      have hquot_disc (M : ℕ) : ∃ qM : PowerSeries.IsRestricted.subring (R := K) (M + 1),
          (u : K⟦X⟧) = (D : K⟦X⟧) * (qM : K⟦X⟧) := by
        let r : ℝ := M + 1
        have hr : 0 < r := by positivity
        let cu := PowerSeries.constantCoeff u₁
        have hcu : cu ≠ 0 := hu₁c
        let u₂ : K⟦X⟧ := PowerSeries.C cu⁻¹ * u₁
        have hu₂E : u₂.IsEntire := (PowerSeries.isEntire_C _).mul hu₁E
        have hu₂c : PowerSeries.constantCoeff u₂ = 1 := by simp [u₂, cu, hcu]
        obtain ⟨du, Uu, hprep⟩ := (hu₂E.isRestricted r).exists_isDiscPreparation_prod_zeroMultiset
          hr hu₂c
        have hzu₂ : u₂.zeroMultiset r K = u₁.zeroMultiset r K := by
          classical
          refine PowerSeries.zeroMultiset_eq_of_order_taylor_eq
            (fun z hz ↦ PowerSeries.norm_le_of_mem_zeroMultiset hz) (fun z hz ↦ ?_)
          have hc1 := (hu₁E.isRestricted r).order_taylor_eq_count_zeroMultiset hr
            (fun h ↦ hu₁c (by simp [h])) hz
          simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hc1 ⊢
          rw [(PowerSeries.isEntire_C cu⁻¹).taylor_mul hu₁E z,
            PowerSeries.order_mul, taylor_C,
            order_eq_zero_of_constantCoeff_ne_zero (by simp [hcu]),
            zero_add, hc1]
        have hdvd_poly : discCommonPoly h₂ g₂ M ∣
            ((u₂.zeroMultiset r K).map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod := by
          rw [hzu₂]
          exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (hzero_u₁ M))
        obtain ⟨S, hS⟩ := hdvd_poly
        obtain ⟨V, hDV, hV_gn, hVz⟩ := hD_factor M
        have hVr : (V : K⟦X⟧).IsRestricted r := (isEntire_coe V).isRestricted r
        have hfact : Fact (0 < r) := ⟨hr⟩
        let Vres : PowerSeries.IsRestricted.subring (R := K) r := ⟨(V : K⟦X⟧), hVr⟩
        have h1V : ‖1 - Vres‖ < 1 := by
          rw [TauCeti.PowerSeries.norm_eq_gaussNorm]
          have hneg : ((1 - Vres : PowerSeries.IsRestricted.subring (R := K) r) : K⟦X⟧) =
              ((-(V - 1) : PowerSeries.IsEntire.subring K) : K⟦X⟧) := by
            simp [Vres]
          rw [hneg, ← entireGaussNorm_def, entireGaussNorm_neg, entireGaussNorm_def]
          exact hV_gn
        obtain ⟨Vinv, hVinv⟩ := (Units.oneSub (1 - Vres) h1V).isUnit.exists_right_inv
        have hVinv' : (V : K⟦X⟧) * (Vinv : K⟦X⟧) = 1 := by
          have h := congrArg Subtype.val hVinv
          simpa [Vres] using h
        have hD_coe : (D : K⟦X⟧) = (discCommonPoly h₂ g₂ M : K⟦X⟧) * (V : K⟦X⟧) := by
          have hval := congrArg Subtype.val hDV
          simpa using hval
        have hXr : (X : K⟦X⟧).IsRestricted r := by
          rw [PowerSeries.X_eq]
          exact PowerSeries.isRestricted_monomial r 1 (1 : K)
        have hq_res :
            (X ^ mu * PowerSeries.C cu * (S : K⟦X⟧) * Uu * (Vinv : K⟦X⟧)).IsRestricted r :=
          (((hXr.pow mu).mul (PowerSeries.isRestricted_C r cu)).mul
            (TauCeti.PowerSeries.isRestricted_polynomial S)).mul hprep.isRestricted |>.mul
                Vinv.property
        refine ⟨⟨_, hq_res⟩, ?_⟩
        have hu₂_eq : u₂ = (discCommonPoly h₂ g₂ M : K⟦X⟧) * (S : K⟦X⟧) * Uu := by
          have hmul_eq := hprep.eq_mul
          rwa [hS, Polynomial.coe_mul] at hmul_eq
        have hu₁_eq : u₁ = PowerSeries.C cu * u₂ := by
          dsimp [u₂]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcu, map_one, one_mul]
        rw [hu₁eq, hu₁_eq, hu₂_eq, hD_coe]
        calc X ^ mu * (PowerSeries.C cu * ((discCommonPoly h₂ g₂ M : K⟦X⟧) * (S : K⟦X⟧) * Uu))
            = (discCommonPoly h₂ g₂ M : K⟦X⟧) * 1 *
                (X ^ mu * PowerSeries.C cu * (S : K⟦X⟧) * Uu) := by ring
          _ = (discCommonPoly h₂ g₂ M : K⟦X⟧) * ((V : K⟦X⟧) * (Vinv : K⟦X⟧)) *
                (X ^ mu * PowerSeries.C cu * (S : K⟦X⟧) * Uu) := by rw [hVinv']
          _ = ((discCommonPoly h₂ g₂ M : K⟦X⟧) * (V : K⟦X⟧)) *
                (X ^ mu * PowerSeries.C cu * (S : K⟦X⟧) * Uu * (Vinv : K⟦X⟧)) := by ring
      choose qM hqM using hquot_disc
      have hq_eq (M : ℕ) : (qM M : K⟦X⟧) = (qM 0 : K⟦X⟧) := by
        apply mul_left_cancel₀ (Subtype.coe_ne_coe.mpr hD0)
        rw [← hqM M, ← hqM 0]
      have hqE : (qM 0 : K⟦X⟧).IsEntire := by
        rw [PowerSeries.isEntire_iff_of_tendsto (ρ := fun M : ℕ ↦ (M : ℝ) + 1)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)]
        intro M
        rw [← hq_eq M]
        exact (qM M).property
      exact ⟨⟨(qM 0 : K⟦X⟧), PowerSeries.IsEntire.mem_subring.mpr hqE⟩, Subtype.ext (hqM 0)⟩
    obtain ⟨qh, hqh⟩ := hdvd_of_sub ⟨h₂, PowerSeries.IsEntire.mem_subring.mpr hh₂E⟩
      (by simp [hh₂0]) fun _ ↦ Multiset.inter_le_left
    obtain ⟨qg, hqg⟩ := hdvd_of_sub ⟨g₂, PowerSeries.IsEntire.mem_subring.mpr hg₂E⟩
      (by simp [hg₂0]) fun _ ↦ Multiset.inter_le_right
    have hqg0 : qg ≠ 0 := by
      rintro rfl
      apply hg₂0
      have hval := congrArg Subtype.val hqg
      simpa using hval
    refine ⟨qh, qg, hqg0, fun z ↦ ?_, ?_⟩
    · by_contra! hboth
      rcases hboth with ⟨hzh, hzg⟩
      obtain ⟨M, hM⟩ := exists_nat_ge ‖z‖
      have hr : (0 : ℝ) < M + 1 := by positivity
      have hzr : ‖z‖ ≤ (M : ℝ) + 1 := hM.trans (by linarith)
      obtain ⟨V, hDV, _, hVz⟩ := hD_factor M
      have hD_eval : (D : K⟦X⟧).evalAt z =
          ((discCommonPoly h₂ g₂ M : K⟦X⟧).evalAt z) * (V : K⟦X⟧).evalAt z := by
        have hDV' : (D : K⟦X⟧) = (discCommonPoly h₂ g₂ M : K⟦X⟧) * (V : K⟦X⟧) := by
          simpa using congrArg Subtype.val hDV
        rw [hDV', (TauCeti.PowerSeries.isRestricted_polynomial _).evalAt_mul
          ((isEntire_coe V).isRestricted ((M : ℝ) + 1)) hzr]
      have hzero_h₂ : (h₂ : K⟦X⟧).evalAt z = 0 := by
        have h1 : h₂ = (D : K⟦X⟧) * (qh : K⟦X⟧) := by simpa using congrArg Subtype.val hqh
        rw [h1, (isEntire_coe D).evalAt_mul (isEntire_coe qh), hzh, mul_zero]
      have hzero_g₂ : (g₂ : K⟦X⟧).evalAt z = 0 := by
        have h1 : g₂ = (D : K⟦X⟧) * (qg : K⟦X⟧) := by simpa using congrArg Subtype.val hqg
        rw [h1, (isEntire_coe D).evalAt_mul (isEntire_coe qg), hzg, mul_zero]
      have hz_mem_common : z ∈ commonZeroMultiset h₂ g₂ (M + 1) := by
        classical
        exact Multiset.mem_inter.mpr
          ⟨((hh₂E.isRestricted (M + 1)).mem_zeroMultiset_iff hr hh₂0).mpr
              ⟨hzr, by simpa using hzero_h₂⟩,
           ((hg₂E.isRestricted (M + 1)).mem_zeroMultiset_iff hr hg₂0).mpr
              ⟨hzr, by simpa using hzero_g₂⟩⟩
      have hpoly_zero : (discCommonPoly h₂ g₂ M : K⟦X⟧).evalAt z = 0 := by
        rw [PowerSeries.evalAt_coe, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          Algebra.algebraMap_self, Polynomial.map_id]
        simp only [discCommonPoly, Polynomial.eval_multiset_prod]
        rw [Multiset.prod_eq_zero_iff, Multiset.mem_map]
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact zero_notMem_commonZeroMultiset hh₂E hg₂E hh₂0 hg₂0 hconst hr hz_mem_common
        exact ⟨1 - Polynomial.C z⁻¹ * Polynomial.X,
          Multiset.mem_map.mpr ⟨z, hz_mem_common, rfl⟩, by simp [hz0]⟩
      have hDz : (D : K⟦X⟧).evalAt z = 0 := by rw [hD_eval, hpoly_zero, zero_mul]
      classical
      have hord_D : (PowerSeries.taylor z (D : K⟦X⟧)).order =
          (commonZeroMultiset h₂ g₂ (M + 1)).count z := by
        have hDV' : (D : K⟦X⟧) = (discCommonPoly h₂ g₂ M : K⟦X⟧) * (V : K⟦X⟧) := by
          simpa using congrArg Subtype.val hDV
        rw [hDV', (TauCeti.PowerSeries.isRestricted_polynomial _).taylor_mul
          ((isEntire_coe V).isRestricted ((M : ℝ) + 1)) hzr, PowerSeries.order_mul]
        have hV0 : (PowerSeries.taylor z (V : K⟦X⟧)).order = 0 :=
          order_eq_zero_of_constantCoeff_ne_zero (by simpa using hVz z hzr)
        rw [hV0, add_zero]
        have hP0 : discCommonPoly h₂ g₂ M ≠ 0 := by
          intro hP
          have hcc := constantCoeff_discCommonPoly h₂ g₂ M
          rw [hP, Polynomial.coe_zero, map_zero] at hcc
          exact zero_ne_one hcc
        rw [PowerSeries.isGoodZero_iff_order_taylor_eq.mp
          (PowerSeries.isGoodZero_coe_iff_of_field.mpr ⟨hP0, rfl⟩)]
        have hmult : (discCommonPoly h₂ g₂ M).rootMultiplicity z =
            (commonZeroMultiset h₂ g₂ (M + 1)).count z :=
          rootMultiplicity_prod_one_sub_inv_mul_X (commonZeroMultiset h₂ g₂ (M + 1))
            (zero_notMem_commonZeroMultiset hh₂E hg₂E hh₂0 hg₂0 hconst hr) z
        rw [hmult]
      have hqh0 : qh ≠ 0 := by
        rintro rfl
        apply hh₂0
        simpa using congrArg Subtype.val hqh
      have hD_netop : (PowerSeries.taylor z (D : K⟦X⟧)).order ≠ ⊤ :=
        PowerSeries.order_eq_top.not.mpr
          (((isEntire_coe D).taylor_eq_zero_iff z).not.mpr (Subtype.coe_ne_coe.mpr hD0))
      have hpos_qh : 1 ≤ (PowerSeries.taylor z (qh : K⟦X⟧)).order.toNat := by
        have hne0 : (PowerSeries.taylor z (qh : K⟦X⟧)).order ≠ 0 :=
          PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr (by simpa using hzh)
        have hnetop : (PowerSeries.taylor z (qh : K⟦X⟧)).order ≠ ⊤ :=
          PowerSeries.order_eq_top.not.mpr
            (((isEntire_coe qh).taylor_eq_zero_iff z).not.mpr (Subtype.coe_ne_coe.mpr hqh0))
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hnetop
        rw [← hk] at hne0 ⊢
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        simpa using Nat.one_le_iff_ne_zero.mpr hk0
      have hpos_qg : 1 ≤ (PowerSeries.taylor z (qg : K⟦X⟧)).order.toNat := by
        have hne0 : (PowerSeries.taylor z (qg : K⟦X⟧)).order ≠ 0 :=
          PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr (by simpa using hzg)
        have hnetop : (PowerSeries.taylor z (qg : K⟦X⟧)).order ≠ ⊤ :=
          PowerSeries.order_eq_top.not.mpr
            (((isEntire_coe qg).taylor_eq_zero_iff z).not.mpr (Subtype.coe_ne_coe.mpr hqg0))
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hnetop
        rw [← hk] at hne0 ⊢
        have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        simpa using Nat.one_le_iff_ne_zero.mpr hk0
      have hcount_h : (commonZeroMultiset h₂ g₂ (M + 1)).count z + 1 ≤
          (h₂.zeroMultiset (M + 1) K).count z := by
        have h1 : h₂ = (D : K⟦X⟧) * (qh : K⟦X⟧) := by simpa using congrArg Subtype.val hqh
        have hc_h := (hh₂E.isRestricted (M + 1)).order_taylor_eq_count_zeroMultiset hr hh₂0 hzr
        simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hc_h
        have hord_h : (PowerSeries.taylor z h₂).order =
            (PowerSeries.taylor z (D : K⟦X⟧)).order +
              (PowerSeries.taylor z (qh : K⟦X⟧)).order := by
          rw [h1, (isEntire_coe D).taylor_mul (isEntire_coe qh) z, PowerSeries.order_mul]
        have hc_eq : ((h₂.zeroMultiset (M + 1) K).count z : ℕ∞) =
            (PowerSeries.taylor z (D : K⟦X⟧)).order +
              (PowerSeries.taylor z (qh : K⟦X⟧)).order := hc_h.symm.trans hord_h
        have hqh_netop : (PowerSeries.taylor z (qh : K⟦X⟧)).order ≠ ⊤ :=
          PowerSeries.order_eq_top.not.mpr
            (((isEntire_coe qh).taylor_eq_zero_iff z).not.mpr (Subtype.coe_ne_coe.mpr hqh0))
        have htoNat := congrArg ENat.toNat hc_eq
        rw [ENat.toNat_natCast, ENat.toNat_add hD_netop hqh_netop, hord_D, ENat.toNat_natCast]
          at htoNat
        omega
      have hcount_g : (commonZeroMultiset h₂ g₂ (M + 1)).count z + 1 ≤
          (g₂.zeroMultiset (M + 1) K).count z := by
        have h1 : g₂ = (D : K⟦X⟧) * (qg : K⟦X⟧) := by simpa using congrArg Subtype.val hqg
        have hc_g := (hg₂E.isRestricted (M + 1)).order_taylor_eq_count_zeroMultiset hr hg₂0 hzr
        simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hc_g
        have hord_g : (PowerSeries.taylor z g₂).order =
            (PowerSeries.taylor z (D : K⟦X⟧)).order +
              (PowerSeries.taylor z (qg : K⟦X⟧)).order := by
          rw [h1, (isEntire_coe D).taylor_mul (isEntire_coe qg) z, PowerSeries.order_mul]
        have hc_eq : ((g₂.zeroMultiset (M + 1) K).count z : ℕ∞) =
            (PowerSeries.taylor z (D : K⟦X⟧)).order +
              (PowerSeries.taylor z (qg : K⟦X⟧)).order := hc_g.symm.trans hord_g
        have hqg_netop : (PowerSeries.taylor z (qg : K⟦X⟧)).order ≠ ⊤ :=
          PowerSeries.order_eq_top.not.mpr
            (((isEntire_coe qg).taylor_eq_zero_iff z).not.mpr (Subtype.coe_ne_coe.mpr hqg0))
        have htoNat := congrArg ENat.toNat hc_eq
        rw [ENat.toNat_natCast, ENat.toNat_add hD_netop hqg_netop, hord_D, ENat.toNat_natCast]
          at htoNat
        omega
      have hmin := Multiset.count_inter z (h₂.zeroMultiset (M + 1) K) (g₂.zeroMultiset (M + 1) K)
      change (commonZeroMultiset h₂ g₂ (M + 1)).count z = _ at hmin
      omega
    · rw [hfrac0]
      have hh2' :
          (⟨h₂, PowerSeries.IsEntire.mem_subring.mpr hh₂E⟩ : PowerSeries.IsEntire.subring K) =
            D * qh := hqh
      have hg2' :
          (⟨g₂, PowerSeries.IsEntire.mem_subring.mpr hg₂E⟩ : PowerSeries.IsEntire.subring K) =
            D * qg := hqg
      rw [hh2', hg2']
      have hD_mer : ofEntire K D ≠ 0 := by simpa using hD0
      rw [map_mul (ofEntire K) D qh, map_mul (ofEntire K) D qg, mul_div_mul_left _ _ hD_mer]

/-- Uniqueness of common-zero-free entire representations up to a nonzero scalar in `Kˣ`. -/
theorem coprime_entire_rep_unique [IsAlgClosed K]
    {h₁ g₁ h₂ g₂ : PowerSeries.IsEntire.subring K} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hc₁ : AreCoprimeEntire h₁ g₁) (hc₂ : AreCoprimeEntire h₂ g₂)
    (heq : ofEntire K h₁ / ofEntire K g₁ = ofEntire K h₂ / ofEntire K g₂) :
    ∃ u : K, u ≠ 0 ∧
      h₁ = ⟨PowerSeries.C u,
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C u)⟩ * h₂ ∧
      g₁ = ⟨PowerSeries.C u,
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C u)⟩ * g₂ := by
  have hcross : h₁ * g₂ = h₂ * g₁ := by
    apply ofEntire_injective
    rw [map_mul, map_mul]
    have hg₁' : ofEntire K g₁ ≠ 0 := by simpa using hg₁
    have hg₂' : ofEntire K g₂ ≠ 0 := by simpa using hg₂
    rw [div_eq_div_iff hg₁' hg₂'] at heq
    exact heq
  have hord_eq : ∀ z : K,
      (PowerSeries.taylor z (g₁ : K⟦X⟧)).order = (PowerSeries.taylor z (g₂ : K⟦X⟧)).order := by
    intro z
    have hmul : (PowerSeries.taylor z (h₁ : K⟦X⟧)).order +
          (PowerSeries.taylor z (g₂ : K⟦X⟧)).order =
        (PowerSeries.taylor z (h₂ : K⟦X⟧)).order +
          (PowerSeries.taylor z (g₁ : K⟦X⟧)).order := by
      rw [← PowerSeries.order_mul, ← PowerSeries.order_mul,
        ← (isEntire_coe h₁).taylor_mul (isEntire_coe g₂) z,
        ← (isEntire_coe h₂).taylor_mul (isEntire_coe g₁) z]
      congr 2
      exact congrArg Subtype.val hcross
    rcases eq_or_ne ((PowerSeries.taylor z (g₁ : K⟦X⟧)).order) 0 with hg1z | hg1z
    · rcases eq_or_ne ((PowerSeries.taylor z (g₂ : K⟦X⟧)).order) 0 with hg2z | hg2z
      · exact hg1z.trans hg2z.symm
      · have hg2_eval : (g₂ : K⟦X⟧).evalAt z = 0 := by
          rw [← PowerSeries.constantCoeff_taylor,
            ← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero]
          exact hg2z
        have hh2_eval : (h₂ : K⟦X⟧).evalAt z ≠ 0 := (hc₂ z).resolve_right (not_not.mpr hg2_eval)
        have hh2z : (PowerSeries.taylor z (h₂ : K⟦X⟧)).order = 0 :=
          order_eq_zero_of_constantCoeff_ne_zero (by simpa using hh2_eval)
        rw [hg1z, hh2z, add_zero, add_eq_zero] at hmul
        rw [hg1z, hmul.2]
    · have hg1_eval : (g₁ : K⟦X⟧).evalAt z = 0 := by
        rw [← PowerSeries.constantCoeff_taylor,
          ← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero]
        exact hg1z
      have hh1_eval : (h₁ : K⟦X⟧).evalAt z ≠ 0 := (hc₁ z).resolve_right (not_not.mpr hg1_eval)
      have hh1z : (PowerSeries.taylor z (h₁ : K⟦X⟧)).order = 0 :=
        order_eq_zero_of_constantCoeff_ne_zero (by simpa using hh1_eval)
      rcases eq_or_ne ((PowerSeries.taylor z (g₂ : K⟦X⟧)).order) 0 with hg2z | hg2z
      · rw [hh1z, hg2z, zero_add] at hmul
        have hg1_eq : (PowerSeries.taylor z (g₁ : K⟦X⟧)).order = 0 :=
          (add_eq_zero.mp hmul.symm).2
        rw [hg1_eq]
        exact hg2z.symm
      · have hg2_eval : (g₂ : K⟦X⟧).evalAt z = 0 := by
          rw [← PowerSeries.constantCoeff_taylor,
            ← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero]
          exact hg2z
        have hh2_eval : (h₂ : K⟦X⟧).evalAt z ≠ 0 := (hc₂ z).resolve_right (not_not.mpr hg2_eval)
        have hh2z : (PowerSeries.taylor z (h₂ : K⟦X⟧)).order = 0 :=
          order_eq_zero_of_constantCoeff_ne_zero (by simpa using hh2_eval)
        rw [hh1z, hh2z, zero_add, zero_add] at hmul
        exact hmul.symm
  obtain ⟨m₁, v₁, hv₁E, hv₁c, hv₁eq⟩ :=
    exists_X_pow_mul_constantCoeff_ne_zero (isEntire_coe g₁) (Subtype.coe_ne_coe.mpr hg₁)
  obtain ⟨m₂, v₂, hv₂E, hv₂c, hv₂eq⟩ :=
    exists_X_pow_mul_constantCoeff_ne_zero (isEntire_coe g₂) (Subtype.coe_ne_coe.mpr hg₂)
  have hm_eq : m₁ = m₂ := by
    have h0 := hord_eq 0
    simp only [PowerSeries.taylor_zero] at h0
    have ho1 : (g₁ : K⟦X⟧).order = m₁ := by
      rw [hv₁eq, PowerSeries.order_mul, PowerSeries.order_X_pow,
        order_eq_zero_of_constantCoeff_ne_zero hv₁c, add_zero]
    have ho2 : (g₂ : K⟦X⟧).order = m₂ := by
      rw [hv₂eq, PowerSeries.order_mul, PowerSeries.order_X_pow,
        order_eq_zero_of_constantCoeff_ne_zero hv₂c, add_zero]
    rw [ho1, ho2] at h0
    exact Nat.cast_injective h0
  subst hm_eq
  let c₁ := PowerSeries.constantCoeff v₁
  let c₂ := PowerSeries.constantCoeff v₂
  let w₁ : K⟦X⟧ := PowerSeries.C c₁⁻¹ * v₁
  let w₂ : K⟦X⟧ := PowerSeries.C c₂⁻¹ * v₂
  have hw₁E : w₁.IsEntire := (PowerSeries.isEntire_C _).mul hv₁E
  have hw₂E : w₂.IsEntire := (PowerSeries.isEntire_C _).mul hv₂E
  have hw_eq : w₁ = w₂ := by
    refine PowerSeries.IsEntire.eq_of_order_taylor_eq hw₁E hw₂E
      (by simp [w₁, c₁, hv₁c]) (by simp [w₂, c₂, hv₂c]) fun z ↦ ?_
    have hg1z : (PowerSeries.taylor z (g₁ : K⟦X⟧)).order =
        (PowerSeries.taylor z (X ^ m₁ : K⟦X⟧)).order + (PowerSeries.taylor z w₁).order := by
      have hg1w : (g₁ : K⟦X⟧) = PowerSeries.C c₁ * (X ^ m₁ * w₁) := by
        simp only [w₁, hv₁eq]
        have hc : PowerSeries.C c₁ * PowerSeries.C c₁⁻¹ = (1 : K⟦X⟧) := by
          rw [← map_mul, mul_inv_cancel₀ hv₁c, map_one]
        linear_combination (-(X ^ m₁ * v₁)) * hc
      rw [hg1w, (PowerSeries.isEntire_C c₁).taylor_mul
        ((PowerSeries.isEntire_X.pow m₁).mul hw₁E) z, PowerSeries.order_mul,
        taylor_C, order_eq_zero_of_constantCoeff_ne_zero (by simpa [c₁] using hv₁c), zero_add,
        (PowerSeries.isEntire_X.pow m₁).taylor_mul hw₁E z, PowerSeries.order_mul]
    have hg2z : (PowerSeries.taylor z (g₂ : K⟦X⟧)).order =
        (PowerSeries.taylor z (X ^ m₁ : K⟦X⟧)).order + (PowerSeries.taylor z w₂).order := by
      have hg2w : (g₂ : K⟦X⟧) = PowerSeries.C c₂ * (X ^ m₁ * w₂) := by
        simp only [w₂, hv₂eq]
        have hc : PowerSeries.C c₂ * PowerSeries.C c₂⁻¹ = (1 : K⟦X⟧) := by
          rw [← map_mul, mul_inv_cancel₀ hv₂c, map_one]
        linear_combination (-(X ^ m₁ * v₂)) * hc
      rw [hg2w, (PowerSeries.isEntire_C c₂).taylor_mul
        ((PowerSeries.isEntire_X.pow m₁).mul hw₂E) z, PowerSeries.order_mul,
        taylor_C, order_eq_zero_of_constantCoeff_ne_zero (by simpa [c₂] using hv₂c), zero_add,
        (PowerSeries.isEntire_X.pow m₁).taylor_mul hw₂E z, PowerSeries.order_mul]
    have hXne : (PowerSeries.taylor z (X ^ m₁ : K⟦X⟧)).order ≠ ⊤ := by
      rw [ne_eq, PowerSeries.order_eq_top]
      exact ((PowerSeries.isEntire_X.pow m₁).taylor_eq_zero_iff z).not.mpr
        (pow_ne_zero m₁ PowerSeries.X_ne_zero)
    have hsum := hord_eq z
    rw [hg1z, hg2z] at hsum
    exact WithTop.add_left_cancel hXne hsum
  have hg_rel : g₁ = ⟨PowerSeries.C (c₁ * c₂⁻¹),
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C _)⟩ * g₂ := by
    ext n
    have hv12 : v₁ = PowerSeries.C (c₁ * c₂⁻¹) * v₂ := by
      have h1 : v₁ = PowerSeries.C c₁ * w₁ := by
        dsimp [w₁]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv₁c, map_one, one_mul]
      have h2 : v₂ = PowerSeries.C c₂ * w₂ := by
        dsimp [w₂]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv₂c, map_one, one_mul]
      calc v₁ = PowerSeries.C c₁ * w₂ := by rw [h1, hw_eq]
        _ = PowerSeries.C c₁ * (PowerSeries.C c₂⁻¹ * (PowerSeries.C c₂ * w₂)) := by
          rw [← mul_assoc (PowerSeries.C c₂⁻¹), ← map_mul, inv_mul_cancel₀ hv₂c, map_one, one_mul]
        _ = PowerSeries.C (c₁ * c₂⁻¹) * v₂ := by
          rw [← h2, map_mul, mul_assoc]
    have hg12 : (g₁ : K⟦X⟧) = PowerSeries.C (c₁ * c₂⁻¹) * (g₂ : K⟦X⟧) := by
      rw [hv₁eq, hv₂eq, hv12]
      ring
    rw [Subring.coe_mul, hg12]
  have hh_rel : h₁ = ⟨PowerSeries.C (c₁ * c₂⁻¹),
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C _)⟩ * h₂ := by
    apply mul_left_cancel₀ hg₂
    calc g₂ * h₁ = h₁ * g₂ := mul_comm g₂ h₁
      _ = h₂ * g₁ := hcross
      _ = (⟨PowerSeries.C (c₁ * c₂⁻¹),
            PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C _)⟩ * g₂) * h₂ := by
          rw [hg_rel, mul_comm]
      _ = g₂ * (⟨PowerSeries.C (c₁ * c₂⁻¹),
            PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C _)⟩ * h₂) := by
          ring
  exact ⟨c₁ * c₂⁻¹, mul_ne_zero hv₁c (inv_ne_zero hv₂c), hh_rel, hg_rel⟩

end CoprimeRepresentation

end PaperLib.NonarchimedeanNevanlinna
