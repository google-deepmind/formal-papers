module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.UnitInterval

import PaperLib.Analysis.Complex.OrderedRoots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.Algebra.Polynomial.Basic

/-!
# Kato's Continuous Roots and Eigenvalue Parameterization on Compact Intervals

In contrast to multidimensional parameter spaces where monodromy around the discriminant locus
obstructs global continuous root selection (`Complex.not_exists_continuous_rootSelector`), Kato's
one-dimensional perturbation theorem guarantees that every continuous family of monic complex
polynomials of fixed degree $n$ parameterized by a compact real interval $[a, b]$ admits $n$
globally continuous complex root functions $r_0, \dots, r_{n-1} \colon [a, b] \to \mathbb{C}$
factoring $P(t)(X) = \prod_{j=0}^{n-1} (X - r_j(t))$ pointwise on $[a, b]$. Applied to the
characteristic polynomial $\det(X I - A(t))$, any continuous family of complex $n \times n$
matrices on $[a, b]$ admits globally continuous eigenvalue branches on $[a, b]$.

## Main declarations

* `Polynomial.exists_continuous_roots_Icc`: Kato's one-dimensional continuous root parameterization
  on a closed interval `Set.Icc a b` for any continuous family of monic complex polynomials of
  fixed degree `n`, proved under standard Lean axioms.
* `Polynomial.exists_continuous_roots_unitInterval`: specialization of
  `Polynomial.exists_continuous_roots_Icc` to `unitInterval`.
* `Matrix.exists_continuous_eigenvalues_Icc`: continuous eigenvalue branches on `Set.Icc a b`
  for any continuous family of complex square matrices.
* `Matrix.exists_continuous_eigenvalues_unitInterval`: specialization of
  `Matrix.exists_continuous_eigenvalues_Icc` to `unitInterval`.
* `Matrix.katoCrossingMatrix`, `Matrix.continuous_katoCrossingMatrix`,
  `Matrix.charpoly_katoCrossingMatrix`: the canonical $2 \times 2$ eigenvalue-crossing family
  $\begin{pmatrix} 0 & t \\ 1 & 0 \end{pmatrix}$ with characteristic polynomial $X^2 - t$.

## References

* Cheng Guo, Shanhui Fan, *Winding number criterion for the origin to belong to the numerical
  range of a matrix on a loop of matrices*, arXiv:2311.00849 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Topology

namespace Polynomial

section Tschirnhaus

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The Tschirnhaus trace-zero shift `-p.coeff (n - 1) / n` centering the root sum at zero. -/
private noncomputable def tschirnhausShift (n : ℕ) (p : ℂ[X]) : ℂ :=
  -p.coeff (n - 1) / (n : ℂ)

/-- The trace-centered polynomial `p.comp (X + C (tschirnhausShift n p))`. -/
private noncomputable def tschirnhausPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  p.comp (X + C (tschirnhausShift n p))

private lemma tschirnhausPoly_monic {n : ℕ} {p : ℂ[X]} (hp : p.Monic) :
    (tschirnhausPoly n p).Monic :=
  hp.comp (monic_X_add_C _) (by simp)

private lemma natDegree_tschirnhausPoly {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree = n) :
    (tschirnhausPoly n p).natDegree = n := by
  simp [tschirnhausPoly, natDegree_comp, hdeg]

private lemma coeff_tschirnhausPoly_pred {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    (tschirnhausPoly n p).coeff (n - 1) = 0 := by
  set μ := tschirnhausShift n p
  have hp_sum : p = ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * X ^ i := by
    rw [← hdeg]
    exact p.as_sum_range_C_mul_X_pow
  have hcomp : p.comp (X + C μ) =
      ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * (X + C μ) ^ i := by
    conv_lhs => rw [hp_sum, sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comp, C_comp, pow_comp]
  change (p.comp (X + C μ)).coeff (n - 1) = 0
  rw [hcomp, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hn1_mem : n - 1 ∈ (Finset.range (n + 1)).erase n :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hn_mem, ← Finset.add_sum_erase _ _ hn1_mem]
  have hrest : ∑ i ∈ ((Finset.range (n + 1)).erase n).erase (n - 1),
      (C (p.coeff i) * (X + C μ) ^ i).coeff (n - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hi
    have hlt : i < n - 1 := by omega
    have hzero_coeff : ((X + C μ) ^ i).coeff (n - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa using hlt)
    rw [coeff_C_mul, hzero_coeff, mul_zero]
  have hdeg_pow : ((X + C μ) ^ (n - 1)).natDegree = n - 1 := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have hlc : ((X + C μ) ^ (n - 1)).coeff (n - 1) = 1 := by
    conv_lhs =>
      arg 2
      rw [← hdeg_pow]
    exact ((monic_X_add_C μ).pow (n - 1)).coeff_natDegree
  have h1 : (C (p.coeff (n - 1)) * (X + C μ) ^ (n - 1)).coeff (n - 1) =
      p.coeff (n - 1) := by
    rw [coeff_C_mul, hlc, mul_one]
  have hpn : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  have h2 : (C (p.coeff n) * (X + C μ) ^ n).coeff (n - 1) =
      (n : ℂ) * μ := by
    rw [hpn, map_one, one_mul, coeff_X_add_C_pow]
    have hsub : n - (n - 1) = 1 := by omega
    simp [hsub, Nat.choose_symm_of_eq_add (show n = (n - 1) + 1 by omega), mul_comm]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hrest, add_zero, h2, h1, show μ = tschirnhausShift n p from rfl,
    tschirnhausShift, mul_div_cancel₀ _ hnC, neg_add_cancel]

private lemma prod_X_sub_C_coeff_pred {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hs : s.Nonempty) :
    (∏ j ∈ s, (X - C (z j))).coeff (s.card - 1) = -∑ j ∈ s, z j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hsc : s.card = (s.card - 1) + 1 := (Nat.sub_add_cancel hne.card_pos).symm
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel,
        Finset.sum_insert ha, sub_mul, coeff_sub, coeff_C_mul]
      conv_lhs =>
        arg 1
        arg 2
        rw [hsc]
      rw [coeff_X_mul]
      have hmon : (∏ j ∈ s, (X - C (z j))).Monic :=
        monic_prod_of_monic s _ fun j _ ↦ monic_X_sub_C (z j)
      have hdeg : (∏ j ∈ s, (X - C (z j))).natDegree = s.card := by
        rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (z j)]
        simp
      have htop : (∏ j ∈ s, (X - C (z j))).coeff s.card = 1 := by
        rw [← hdeg]
        exact hmon.coeff_natDegree
      rw [ih hne, htop, mul_one]
      ring

private lemma eq_X_pow_of_prod_eq_of_coeff_pred_eq_zero {n : ℕ} (hn : 2 ≤ n) {q : ℂ[X]}
    {z : Fin n → ℂ} (hq : q = ∏ j : Fin n, (X - C (z j))) (hpred : q.coeff (n - 1) = 0)
    (hall : ∀ j : Fin n, z j = z ⟨0, by omega⟩) :
    q = X ^ n := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsum : -∑ j : Fin n, z j = 0 := by
    have h := prod_X_sub_C_coeff_pred Finset.univ z Finset.univ_nonempty
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [← h, ← hq, hpred]
  have hmul : (n : ℂ) * z ⟨0, by omega⟩ = 0 := by
    have hs : ∑ j : Fin n, z j = (n : ℂ) * z ⟨0, by omega⟩ := by simp [hall]
    linear_combination -hsum - hs
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : z ⟨0, by omega⟩ = 0 := (mul_eq_zero.mp hmul).resolve_left hnC
  have hzero : ∀ j : Fin n, z j = 0 := fun j ↦ (hall j).trans hz0
  simp [hq, hzero]

private lemma eq_prod_of_tschirnhausPoly_eq_prod {n : ℕ} {p : ℂ[X]} {w : Fin n → ℂ}
    (hw : tschirnhausPoly n p = ∏ j : Fin n, (X - C (w j))) :
    p = ∏ j : Fin n, (X - C (w j + tschirnhausShift n p)) := by
  set μ := tschirnhausShift n p
  have hcomp : (tschirnhausPoly n p).comp (X - C μ) = p := by
    rw [tschirnhausPoly, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [← hcomp, hw, prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [sub_comp, X_comp, C_comp, map_add]
  ring

private lemma continuousOn_coeff_tschirnhausPoly {a b : ℝ} {n : ℕ} (hn : 2 ≤ n) {P : ℝ → ℂ[X]}
    (hmonic : ∀ t ∈ Set.Icc a b, (P t).Monic)
    (hdeg : ∀ t ∈ Set.Icc a b, (P t).natDegree = n)
    (hcont : ∀ k < n, ContinuousOn (fun t ↦ (P t).coeff k) (Set.Icc a b)) (k : ℕ) :
    ContinuousOn (fun t ↦ (tschirnhausPoly n (P t)).coeff k) (Set.Icc a b) := by
  set μ : ℝ → ℂ := fun t ↦ tschirnhausShift n (P t)
  have hμ : ContinuousOn μ (Set.Icc a b) :=
    ((hcont (n - 1) (by omega)).neg).div_const _
  have hform : ∀ t ∈ Set.Icc a b,
      (tschirnhausPoly n (P t)).coeff k =
        ∑ i ∈ Finset.range (n + 1),
          (P t).coeff i * (if k ≤ i then (i.choose k : ℂ) * μ t ^ (i - k) else 0) := by
    intro t ht
    have hp_sum : P t = ∑ i ∈ Finset.range (n + 1), C ((P t).coeff i) * X ^ i := by
      rw [← hdeg t ht]
      exact (P t).as_sum_range_C_mul_X_pow
    have hcomp : (P t).comp (X + C (μ t)) =
        ∑ i ∈ Finset.range (n + 1), C ((P t).coeff i) * (X + C (μ t)) ^ i := by
      conv_lhs => rw [hp_sum, sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comp, C_comp, pow_comp]
    change ((P t).comp (X + C (μ t))).coeff k = _
    rw [hcomp, ← lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lcoeff_apply, coeff_C_mul, coeff_X_add_C_pow]
    split_ifs with hki
    · ring
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hki)]
  refine (continuousOn_sum (Finset.range (n + 1)) fun i hi ↦ ?_).congr hform
  rw [Finset.mem_range] at hi
  have hci : ContinuousOn (fun t ↦ (P t).coeff i) (Set.Icc a b) := by
    by_cases hin : i < n
    · exact hcont i hin
    · have hieq : i = n := by omega
      subst hieq
      refine (continuousOn_const (c := (1 : ℂ))).congr fun t ht ↦ ?_
      exact (hdeg t ht) ▸ (hmonic t ht).coeff_natDegree
  by_cases hki : k ≤ i
  · simp only [hki, ↓reduceIte]
    exact hci.mul (continuousOn_const.mul (hμ.pow (i - k)))
  · simp [hki, continuousOn_const]

end Tschirnhaus

section ClusterSplitting

/-- Lower coefficients `Fin n → ℂ` of a polynomial. -/
private noncomputable def lowerCoeffs (n : ℕ) (p : ℂ[X]) : Fin n → ℂ :=
  fun i ↦ p.coeff i

private lemma eq_monicCoeffPoly_lowerCoeffs {n : ℕ} {p : ℂ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    p = monicCoeffPoly (lowerCoeffs n p) := by
  ext k
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [lowerCoeffs, hk]
  · simp [hdeg ▸ hp.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk),
      coeff_eq_zero_of_natDegree_lt ((natDegree_monicCoeffPoly _).trans_lt hk)]

private lemma exists_prod_X_sub_C_of_monic_natDegree_eq {n : ℕ} {p : ℂ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    ∃ z : Fin n → ℂ, p = ∏ j : Fin n, (X - C (z j)) := by
  obtain ⟨z, hz⟩ := exists_ofFn_eq_roots_monicCoeffPoly (lowerCoeffs n p)
  refine ⟨z, ?_⟩
  have h1 : monicCoeffPoly (lowerCoeffs n p) = ∏ j : Fin n, (X - C (z j)) := by
    rw [monicCoeffPoly_eq_prod_roots, ← hz, Multiset.map_coe, List.map_ofFn,
      Multiset.prod_coe, List.prod_ofFn]
    simp only [Function.comp_apply]
  rwa [eq_monicCoeffPoly_lowerCoeffs hp hdeg]

private lemma sym_coeffEquiv_ofFn_eq_lowerCoeffs {n : ℕ} {p : ℂ[X]} {z : Fin n → ℂ}
    (hp : p = ∏ j : Fin n, (X - C (z j))) :
    Sym.coeffEquiv ℂ n (Sym.ofFn z) = lowerCoeffs n p := by
  ext i
  rw [Sym.coeffEquiv_ofFn_apply, hp, lowerCoeffs]

private lemma eq_prod_of_sym_ofFn_eq_coeffEquiv_symm {n : ℕ} {p : ℂ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) {z : Fin n → ℂ}
    (hz : Sym.ofFn z = (Sym.coeffEquiv ℂ n).symm (lowerCoeffs n p)) :
    p = ∏ j : Fin n, (X - C (z j)) := by
  have h1 : (Sym.toMonic (Sym.ofFn z) : ℂ[X]) = ∏ j : Fin n, (X - C (z j)) :=
    Sym.toMonic_ofFn z
  have h2 : (Sym.toMonic ((Sym.coeffEquiv ℂ n).symm (lowerCoeffs n p)) : ℂ[X]) = p := by
    rw [Sym.toMonic_coeffEquiv_symm]
    ext k
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [lowerCoeffs] using TauCeti.Polynomial.coeff_monicOfCoeff (lowerCoeffs n p) ⟨k, hk⟩
    · simp [hdeg ▸ hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt
          ((TauCeti.Polynomial.natDegree_monicOfCoeff _).trans_lt hk),
        coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)]
  rw [← h1, hz, h2]

/-- Local cluster splitting of a trace-zero monic family around any point where `Q t₀ ≠ X ^ n`. -/
private lemma exists_local_factorization {a b : ℝ} {n : ℕ} (hn : 2 ≤ n) {Q : ℝ → ℂ[X]}
    (hmonic : ∀ t ∈ Set.Icc a b, (Q t).Monic)
    (hdeg : ∀ t ∈ Set.Icc a b, (Q t).natDegree = n)
    (hcont : ∀ k < n, ContinuousOn (fun t ↦ (Q t).coeff k) (Set.Icc a b))
    (htrace : ∀ t ∈ Set.Icc a b, (Q t).coeff (n - 1) = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hne : Q t₀ ≠ X ^ n) :
    ∃ δ > 0, ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
      ∃ Q₁ Q₂ : ℝ → ℂ[X],
        (∀ t ∈ Metric.ball t₀ δ ∩ Set.Icc a b,
          (Q₁ t).Monic ∧ (Q₁ t).natDegree = k ∧
          (Q₂ t).Monic ∧ (Q₂ t).natDegree = n - k ∧
          Q t = Q₁ t * Q₂ t) ∧
        (∀ j < k, ContinuousOn (fun t ↦ (Q₁ t).coeff j) (Metric.ball t₀ δ ∩ Set.Icc a b)) ∧
        (∀ j < n - k, ContinuousOn (fun t ↦ (Q₂ t).coeff j) (Metric.ball t₀ δ ∩ Set.Icc a b)) := by
  classical
  obtain ⟨z₀, hQ₀_prod⟩ := exists_prod_X_sub_C_of_monic_natDegree_eq (hmonic t₀ ht₀) (hdeg t₀ ht₀)
  let i₀ : Fin n := ⟨0, by omega⟩
  set w₀ : ℂ := z₀ i₀
  have hnot_all : ¬ ∀ j : Fin n, z₀ j = w₀ := fun hall ↦
    hne (eq_X_pow_of_prod_eq_of_coeff_pred_eq_zero hn hQ₀_prod (htrace t₀ ht₀) hall)
  push Not at hnot_all
  let I₁ : Finset (Fin n) := Finset.univ.filter fun j ↦ z₀ j = w₀
  let I₂ : Finset (Fin n) := Finset.univ.filter fun j ↦ z₀ j ≠ w₀
  have hI₁_ne : I₁.Nonempty := ⟨i₀, by simp [I₁, w₀]⟩
  have hI₂_ne : I₂.Nonempty := by
    obtain ⟨j₁, hj₁⟩ := hnot_all
    exact ⟨j₁, by simp [I₂, hj₁]⟩
  have hcard_add : I₁.card + I₂.card = n := by
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : I₁ ∪ I₂ = Finset.univ := by
      ext j
      simp [I₁, I₂, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  set k : ℕ := I₁.card
  have hk_ge : 1 ≤ k := Finset.card_pos.mpr hI₁_ne
  have hk_lt : k < n := by
    have : 1 ≤ I₂.card := Finset.card_pos.mpr hI₂_ne
    omega
  set dmin : ℝ := I₂.inf' hI₂_ne fun j ↦ ‖z₀ j - w₀‖
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hj)
  have hI₂_sep : ∀ j ∈ I₂, 3 * (dmin / 3) ≤ ‖z₀ j - w₀‖ := by
    intro j hj
    have hle : dmin ≤ ‖z₀ j - w₀‖ := Finset.inf'_le _ hj
    linarith
  set ε : ℝ := dmin / 3
  have hε : 0 < ε := by positivity
  have hc_cont : ContinuousOn (fun t ↦ lowerCoeffs n (Q t)) (Set.Icc a b) :=
    continuousOn_pi.mpr fun i ↦ hcont i i.isLt
  have hev0 := Sym.eventually_exists_ofFn_eq_coeffEquiv_symm z₀ hε
  rw [sym_coeffEquiv_ofFn_eq_lowerCoeffs hQ₀_prod] at hev0
  have hev_nhds : ∀ᶠ t in nhdsWithin t₀ (Set.Icc a b),
      ∃ z : Fin n → ℂ, Sym.ofFn z = (Sym.coeffEquiv ℂ n).symm (lowerCoeffs n (Q t)) ∧
        ∀ j : Fin n, ‖z₀ j - z j‖ < ε :=
    (hc_cont t₀ ht₀).eventually hev0
  obtain ⟨δ, hδ, hball⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_ball (Set.Icc a b)).eventually_iff.mp hev_nhds
  have hspec : ∀ t ∈ Metric.ball t₀ δ ∩ Set.Icc a b,
      ∃ z : Fin n → ℂ, Q t = ∏ j : Fin n, (X - C (z j)) ∧ ∀ j : Fin n, ‖z₀ j - z j‖ < ε := by
    intro t ht
    obtain ⟨z, hz_sym, hz_dist⟩ := hball ht
    exact ⟨z, eq_prod_of_sym_ofFn_eq_coeffEquiv_symm (hmonic t ht.2) (hdeg t ht.2) hz_sym, hz_dist⟩
  let zPick : ℝ → Fin n → ℂ := fun t ↦
    if ht : t ∈ Metric.ball t₀ δ ∩ Set.Icc a b then (hspec t ht).choose else fun _ ↦ 0
  have hzPick_prod : ∀ t ∈ Metric.ball t₀ δ ∩ Set.Icc a b,
      Q t = ∏ j : Fin n, (X - C (zPick t j)) := by
    intro t ht
    dsimp only [zPick]
    split_ifs
    exact (hspec t ht).choose_spec.1
  have hzPick_dist : ∀ t ∈ Metric.ball t₀ δ ∩ Set.Icc a b, ∀ j : Fin n,
      ‖z₀ j - zPick t j‖ < ε := by
    intro t ht
    dsimp only [zPick]
    split_ifs
    exact (hspec t ht).choose_spec.2
  have hzPick_in : ∀ t ∈ Metric.ball t₀ δ ∩ Set.Icc a b, ∀ j ∈ I₁, ‖zPick t j - w₀‖ < ε := by
    intro t ht j hj
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [← hj, norm_sub_rev]
    exact hzPick_dist t ht j
  have hzPick_out : ∀ t ∈ Metric.ball t₀ δ ∩ Set.Icc a b, ∀ j ∈ I₂, 2 * ε < ‖zPick t j - w₀‖ := by
    intro t ht j hj
    have h1 : 3 * ε ≤ ‖z₀ j - w₀‖ := hI₂_sep j hj
    have h2 := hzPick_dist t ht j
    have htri : ‖z₀ j - w₀‖ ≤ ‖z₀ j - zPick t j‖ + ‖zPick t j - w₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  let Q₁ : ℝ → ℂ[X] := fun t ↦ ∏ j ∈ I₁, (X - C (zPick t j))
  let Q₂ : ℝ → ℂ[X] := fun t ↦ ∏ j ∈ I₂, (X - C (zPick t j))
  refine ⟨δ, hδ, k, hk_ge, hk_lt, Q₁, Q₂, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨monic_prod_of_monic I₁ _ fun _ _ ↦ monic_X_sub_C _, ?_,
      monic_prod_of_monic I₂ _ fun _ _ ↦ monic_X_sub_C _, ?_, ?_⟩
    · rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simp [k]
    · rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    · rw [hzPick_prod t ht]
      symm
      simpa [Q₁, Q₂, I₁, I₂] using
        Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
          (p := fun j : Fin n ↦ z₀ j = w₀) (f := fun j : Fin n ↦ X - C (zPick t j))
  · intro j _
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨t₁, ht₁⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ζ hζ
    have hcoeff_cont : Continuous fun u : Fin n → ℂ ↦ (∏ i ∈ I₁, (X - C (u i))).coeff j :=
      TauCeti.Polynomial.continuous_coeff_prod_X_sub_C I₁ j
    obtain ⟨η₁, hη₁, hη₁_ball⟩ :=
      Metric.continuousAt_iff.mp (hcoeff_cont.continuousAt (x := zPick t₁)) ζ hζ
    set ρ : ℝ := min (ε / 2) η₁
    have hρ : 0 < ρ := lt_min (by positivity) hη₁
    have hev1 := Sym.eventually_exists_ofFn_eq_coeffEquiv_symm (zPick t₁) hρ
    rw [sym_coeffEquiv_ofFn_eq_lowerCoeffs (hzPick_prod t₁ ht₁)] at hev1
    have hev1' : ∀ᶠ t in nhdsWithin t₁ (Set.Icc a b),
        ∃ w : Fin n → ℂ, Sym.ofFn w = (Sym.coeffEquiv ℂ n).symm (lowerCoeffs n (Q t)) ∧
          ∀ i : Fin n, ‖zPick t₁ i - w i‖ < ρ :=
      (hc_cont t₁ ht₁.2).eventually hev1
    have hev_sub : ∀ᶠ x : ↥(Metric.ball t₀ δ ∩ Set.Icc a b) in nhds ⟨t₁, ht₁⟩,
        ∃ w : Fin n → ℂ, Sym.ofFn w = (Sym.coeffEquiv ℂ n).symm (lowerCoeffs n (Q x.val)) ∧
          ∀ i : Fin n, ‖zPick t₁ i - w i‖ < ρ := by
      have hev_comap : ∀ᶠ x : ↥(Metric.ball t₀ δ ∩ Set.Icc a b) in
          Filter.comap Subtype.val (nhds t₁),
          x.val ∈ Set.Icc a b →
            ∃ w : Fin n → ℂ, Sym.ofFn w = (Sym.coeffEquiv ℂ n).symm (lowerCoeffs n (Q x.val)) ∧
              ∀ i : Fin n, ‖zPick t₁ i - w i‖ < ρ :=
        (eventually_nhdsWithin_iff.mp hev1').comap Subtype.val
      rw [nhds_subtype_eq_comap]
      filter_upwards [hev_comap] with x hx
      exact hx x.property.2
    filter_upwards [hev_sub] with ⟨t, ht⟩ ⟨w, hw_sym, hw_dist⟩
    have hw_prod : Q t = ∏ i : Fin n, (X - C (w i)) :=
      eq_prod_of_sym_ofFn_eq_coeffEquiv_symm (hmonic t ht.2) (hdeg t ht.2) hw_sym
    have hsym_eq : Sym.ofFn w = Sym.ofFn (zPick t) := by
      apply Sym.toMonic_injective
      apply Subtype.ext
      rw [Sym.toMonic_ofFn, Sym.toMonic_ofFn, ← hw_prod, ← hzPick_prod t ht]
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym_eq
    have hmaps : Set.MapsTo σ.symm I₁ I₁ := by
      intro i hi
      have h1 : ‖zPick t₁ i - w i‖ < ε / 2 := (hw_dist i).trans_le (min_le_left _ _)
      have h2 : ‖zPick t₁ i - w₀‖ < ε := hzPick_in t₁ ht₁ i hi
      have h3 : ‖w i - w₀‖ < 2 * ε := by
        have htri : ‖w i - w₀‖ ≤ ‖w i - zPick t₁ i‖ + ‖zPick t₁ i - w₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [norm_sub_rev (w i) (zPick t₁ i)] at htri
        linarith
      simp only [I₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot
      have hmem2 : σ.symm i ∈ I₂ := by simp [I₂, hnot]
      have h4 := hzPick_out t ht (σ.symm i) hmem2
      have hwi : w i = zPick t (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
      rw [hwi] at h3
      linarith
    have himg : I₁.image σ.symm = I₁ :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i hi ↦ hmaps hi)
        (by rw [Finset.card_image_of_injective _ σ.symm.injective])
    have hQ₁_eq : Q₁ t = ∏ i ∈ I₁, (X - C (w i)) := by
      simp only [Q₁]
      symm
      refine Finset.prod_bij (fun i _ ↦ σ.symm i) (fun i hi ↦ hmaps hi)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ by
          obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp (himg ▸ hj)
          exact ⟨i, hi, hij⟩)
        (fun i _ ↦ by simpa using congrFun hσ (σ.symm i))
    change dist ((Q₁ t).coeff j) ((Q₁ t₁).coeff j) < ζ
    rw [hQ₁_eq]
    refine hη₁_ball ?_
    rw [dist_pi_lt_iff hη₁]
    intro i
    rw [dist_eq_norm, norm_sub_rev]
    exact (hw_dist i).trans_le (min_le_right _ _)
  · intro j _
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨t₁, ht₁⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ζ hζ
    have hcoeff_cont : Continuous fun u : Fin n → ℂ ↦ (∏ i ∈ I₂, (X - C (u i))).coeff j :=
      TauCeti.Polynomial.continuous_coeff_prod_X_sub_C I₂ j
    obtain ⟨η₂, hη₂, hη₂_ball⟩ :=
      Metric.continuousAt_iff.mp (hcoeff_cont.continuousAt (x := zPick t₁)) ζ hζ
    set ρ : ℝ := min (ε / 2) η₂
    have hρ : 0 < ρ := lt_min (by positivity) hη₂
    have hev1 := Sym.eventually_exists_ofFn_eq_coeffEquiv_symm (zPick t₁) hρ
    rw [sym_coeffEquiv_ofFn_eq_lowerCoeffs (hzPick_prod t₁ ht₁)] at hev1
    have hev1' : ∀ᶠ t in nhdsWithin t₁ (Set.Icc a b),
        ∃ w : Fin n → ℂ, Sym.ofFn w = (Sym.coeffEquiv ℂ n).symm (lowerCoeffs n (Q t)) ∧
          ∀ i : Fin n, ‖zPick t₁ i - w i‖ < ρ :=
      (hc_cont t₁ ht₁.2).eventually hev1
    have hev_sub : ∀ᶠ x : ↥(Metric.ball t₀ δ ∩ Set.Icc a b) in nhds ⟨t₁, ht₁⟩,
        ∃ w : Fin n → ℂ, Sym.ofFn w = (Sym.coeffEquiv ℂ n).symm (lowerCoeffs n (Q x.val)) ∧
          ∀ i : Fin n, ‖zPick t₁ i - w i‖ < ρ := by
      have hev_comap : ∀ᶠ x : ↥(Metric.ball t₀ δ ∩ Set.Icc a b) in
          Filter.comap Subtype.val (nhds t₁),
          x.val ∈ Set.Icc a b →
            ∃ w : Fin n → ℂ, Sym.ofFn w = (Sym.coeffEquiv ℂ n).symm (lowerCoeffs n (Q x.val)) ∧
              ∀ i : Fin n, ‖zPick t₁ i - w i‖ < ρ :=
        (eventually_nhdsWithin_iff.mp hev1').comap Subtype.val
      rw [nhds_subtype_eq_comap]
      filter_upwards [hev_comap] with x hx
      exact hx x.property.2
    filter_upwards [hev_sub] with ⟨t, ht⟩ ⟨w, hw_sym, hw_dist⟩
    have hw_prod : Q t = ∏ i : Fin n, (X - C (w i)) :=
      eq_prod_of_sym_ofFn_eq_coeffEquiv_symm (hmonic t ht.2) (hdeg t ht.2) hw_sym
    have hsym_eq : Sym.ofFn w = Sym.ofFn (zPick t) := by
      apply Sym.toMonic_injective
      apply Subtype.ext
      rw [Sym.toMonic_ofFn, Sym.toMonic_ofFn, ← hw_prod, ← hzPick_prod t ht]
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym_eq
    have hmaps : Set.MapsTo σ.symm I₂ I₂ := by
      intro i hi
      have h1 : ‖zPick t₁ i - w i‖ < ε / 2 := (hw_dist i).trans_le (min_le_left _ _)
      have h2 : 2 * ε < ‖zPick t₁ i - w₀‖ := hzPick_out t₁ ht₁ i hi
      have h3 : ε < ‖w i - w₀‖ := by
        have htri : ‖zPick t₁ i - w₀‖ ≤ ‖zPick t₁ i - w i‖ + ‖w i - w₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith
      simp only [I₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot
      have hmem1 : σ.symm i ∈ I₁ := by simp [I₁, hnot]
      have h4 := hzPick_in t ht (σ.symm i) hmem1
      have hwi : w i = zPick t (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
      rw [hwi] at h3
      linarith
    have himg : I₂.image σ.symm = I₂ :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i hi ↦ hmaps hi)
        (by rw [Finset.card_image_of_injective _ σ.symm.injective])
    have hQ₂_eq : Q₂ t = ∏ i ∈ I₂, (X - C (w i)) := by
      simp only [Q₂]
      symm
      refine Finset.prod_bij (fun i _ ↦ σ.symm i) (fun i hi ↦ hmaps hi)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ by
          obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp (himg ▸ hj)
          exact ⟨i, hi, hij⟩)
        (fun i _ ↦ by simpa using congrFun hσ (σ.symm i))
    change dist ((Q₂ t).coeff j) ((Q₂ t₁).coeff j) < ζ
    rw [hQ₂_eq]
    refine hη₂_ball ?_
    rw [dist_pi_lt_iff hη₂]
    intro i
    rw [dist_eq_norm, norm_sub_rev]
    exact (hw_dist i).trans_le (min_le_right _ _)

end ClusterSplitting

section Gluing

/-- Pasting two continuous root families across a shared boundary point `x`. -/
private lemma exists_continuous_roots_paste {u x v : ℝ} (hux : u ≤ x) (hxv : x ≤ v) {n : ℕ}
    {Q : ℝ → ℂ[X]}
    {r₁ : Fin n → ℝ → ℂ} (hr₁_cont : ∀ j : Fin n, ContinuousOn (r₁ j) (Set.Icc u x))
    (hr₁_prod : ∀ t ∈ Set.Icc u x, Q t = ∏ j : Fin n, (X - C (r₁ j t)))
    {r₂ : Fin n → ℝ → ℂ} (hr₂_cont : ∀ j : Fin n, ContinuousOn (r₂ j) (Set.Icc x v))
    (hr₂_prod : ∀ t ∈ Set.Icc x v, Q t = ∏ j : Fin n, (X - C (r₂ j t))) :
    ∃ r : Fin n → ℝ → ℂ,
      (∀ j : Fin n, ContinuousOn (r j) (Set.Icc u v)) ∧
      (∀ t ∈ Set.Icc u v, Q t = ∏ j : Fin n, (X - C (r j t))) := by
  have hx1 : x ∈ Set.Icc u x := ⟨hux, le_rfl⟩
  have hx2 : x ∈ Set.Icc x v := ⟨le_rfl, hxv⟩
  have hsym : Sym.ofFn (fun j ↦ r₁ j x) = Sym.ofFn (fun j ↦ r₂ j x) := by
    apply Sym.toMonic_injective
    apply Subtype.ext
    rw [Sym.toMonic_ofFn, Sym.toMonic_ofFn, ← hr₁_prod x hx1, ← hr₂_prod x hx2]
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
  refine ⟨fun j t ↦ if t ≤ x then r₁ j t else r₂ (σ.symm j) t, fun j ↦ ?_, fun t ht ↦ ?_⟩
  · have hunion : Set.Icc u v = Set.Icc u x ∪ Set.Icc x v := (Set.Icc_union_Icc_eq_Icc hux hxv).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed (hr₁_cont j |>.congr fun t ht ↦ by simp [ht.2])
      ((hr₂_cont (σ.symm j)).congr fun t ht ↦ ?_) isClosed_Icc isClosed_Icc
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · have hxj : r₁ j x = r₂ (σ.symm j) x := by simpa using congrFun hσ (σ.symm j)
      simp [hxj]
    · simp [not_le.mpr hlt]
  · by_cases htx : t ≤ x
    · simp only [htx, ↓reduceIte]
      exact hr₁_prod t ⟨ht.1, htx⟩
    · simp only [htx, ↓reduceIte]
      have hxt : x ≤ t := le_of_not_ge htx
      rw [hr₂_prod t ⟨hxt, ht.2⟩]
      exact (Equiv.prod_comp σ.symm fun i ↦ X - C (r₂ i t)).symm

/-- Given the strong induction hypothesis for degrees `< n`, a trace-zero monic family `Q`
with `Q t ≠ X ^ n` on `[u, v] ⊆ [a, b]` admits continuous roots on `[u, v]`. -/
private lemma exists_continuous_roots_of_Icc_subset {a b u v : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m < n, ∀ {a' b' : ℝ} {P' : ℝ → ℂ[X]},
      (∀ t ∈ Set.Icc a' b', (P' t).Monic) →
      (∀ t ∈ Set.Icc a' b', (P' t).natDegree = m) →
      (∀ k < m, ContinuousOn (fun t ↦ (P' t).coeff k) (Set.Icc a' b')) →
      ∃ r : Fin m → ℝ → ℂ,
        (∀ j : Fin m, ContinuousOn (r j) (Set.Icc a' b')) ∧
        (∀ t ∈ Set.Icc a' b', P' t = ∏ j : Fin m, (X - C (r j t))))
    {Q : ℝ → ℂ[X]}
    (hmonic : ∀ t ∈ Set.Icc a b, (Q t).Monic)
    (hdeg : ∀ t ∈ Set.Icc a b, (Q t).natDegree = n)
    (hcont : ∀ k < n, ContinuousOn (fun t ↦ (Q t).coeff k) (Set.Icc a b))
    (htrace : ∀ t ∈ Set.Icc a b, (Q t).coeff (n - 1) = 0)
    (hsub : Set.Icc u v ⊆ Set.Icc a b)
    (hne : ∀ t ∈ Set.Icc u v, Q t ≠ X ^ n) :
    ∃ r : Fin n → ℝ → ℂ,
      (∀ j : Fin n, ContinuousOn (r j) (Set.Icc u v)) ∧
      (∀ t ∈ Set.Icc u v, Q t = ∏ j : Fin n, (X - C (r j t))) := by
  by_cases huv : u ≤ v
  · have hloc : ∀ t₀ ∈ Set.Icc u v, ∃ δ > 0, ∀ x y : ℝ,
        Set.Icc x y ⊆ Metric.ball t₀ δ ∩ Set.Icc u v →
        ∃ r : Fin n → ℝ → ℂ,
          (∀ j : Fin n, ContinuousOn (r j) (Set.Icc x y)) ∧
          (∀ t ∈ Set.Icc x y, Q t = ∏ j : Fin n, (X - C (r j t))) := by
      intro t₀ ht₀
      obtain ⟨δ, hδ, k, hk_ge, hk_lt, Q₁, Q₂, hQ_split, hQ₁_cont, hQ₂_cont⟩ :=
        exists_local_factorization hn hmonic hdeg hcont htrace (hsub ht₀) (hne t₀ ht₀)
      refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
      have hxy_ab : Set.Icc x y ⊆ Metric.ball t₀ δ ∩ Set.Icc a b :=
        hxy.trans (Set.inter_subset_inter_right _ hsub)
      obtain ⟨r₁, hr₁_cont, hr₁_prod⟩ := ih k hk_lt
        (fun t ht ↦ (hQ_split t (hxy_ab ht)).1)
        (fun t ht ↦ (hQ_split t (hxy_ab ht)).2.1)
        (fun j hj ↦ (hQ₁_cont j hj).mono hxy_ab)
      obtain ⟨r₂, hr₂_cont, hr₂_prod⟩ := ih (n - k) (by omega)
        (fun t ht ↦ (hQ_split t (hxy_ab ht)).2.2.1)
        (fun t ht ↦ (hQ_split t (hxy_ab ht)).2.2.2.1)
        (fun j hj ↦ (hQ₂_cont j hj).mono hxy_ab)
      have hkn : k + (n - k) = n := Nat.add_sub_of_le hk_lt.le
      let e : Fin n ≃ Fin k ⊕ Fin (n - k) := (finCongr hkn.symm).trans finSumFinEquiv.symm
      refine ⟨fun j t ↦ Sum.elim (fun i ↦ r₁ i t) (fun i ↦ r₂ i t) (e j), fun j ↦ ?_,
        fun t ht ↦ ?_⟩
      · cases hj : e j with
        | inl i => simpa [hj] using hr₁_cont i
        | inr i => simpa [hj] using hr₂_cont i
      · rw [(hQ_split t (hxy_ab ht)).2.2.2.2, hr₁_prod t ht, hr₂_prod t ht]
        have hsum_elim :
            (fun j : Fin n ↦ X - C (Sum.elim (fun i ↦ r₁ i t) (fun i ↦ r₂ i t) (e j))) =
              fun j : Fin n ↦
                Sum.elim (fun i ↦ X - C (r₁ i t)) (fun i ↦ X - C (r₂ i t)) (e j) := by
          ext j
          cases e j <;> rfl
        simp_rw [hsum_elim]
        rw [Equiv.prod_comp e (fun s ↦ Sum.elim (fun i ↦ X - C (r₁ i t))
          (fun i ↦ X - C (r₂ i t)) s)]
        exact (Fintype.prod_sum_type fun s : Fin k ⊕ Fin (n - k) ↦
          Sum.elim (fun i ↦ X - C (r₁ i t)) (fun i ↦ X - C (r₂ i t)) s).symm
    choose δ_fn hδ_pos hδ_roots using hloc
    have hcover : Set.Icc u v ⊆ ⋃ t₀ : ↥(Set.Icc u v), Metric.ball t₀.val
        (δ_fn t₀.val t₀.property) := by
      intro t ht
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos t ht)⟩
    obtain ⟨η, hη_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (fun t₀ : ↥(Set.Icc u v) ↦ Metric.isOpen_ball) hcover
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((v - u) / η)
    set M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hstep_lt : (v - u) / (M : ℝ) < η := by
      rw [div_lt_iff₀ hM_pos]
      have h1 : v - u < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN_gt
      have hM_ge : (N : ℝ) + 1 = (M : ℝ) := by simp [M]
      nlinarith
    let grid : ℕ → ℝ := fun m ↦ u + (m : ℝ) * ((v - u) / (M : ℝ))
    have hgrid_mono : Monotone grid := by
      intro m₁ m₂ hm
      simp only [grid]
      have hnonneg : 0 ≤ (v - u) / (M : ℝ) := div_nonneg (sub_nonneg.mpr huv) hM_pos.le
      have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    have hgrid_zero : grid 0 = u := by simp [grid]
    have hgrid_M : grid M = v := by
      simp only [grid]
      rw [mul_div_cancel₀ _ hM_pos.ne', add_sub_cancel]
    have hgrid_mem : ∀ m ≤ M, grid m ∈ Set.Icc u v := by
      intro m hm
      exact ⟨hgrid_zero ▸ hgrid_mono (Nat.zero_le m), hgrid_M ▸ hgrid_mono hm⟩
    have hpiece : ∀ m < M,
        ∃ r : Fin n → ℝ → ℂ,
          (∀ j : Fin n, ContinuousOn (r j) (Set.Icc (grid m) (grid (m + 1)))) ∧
          (∀ t ∈ Set.Icc (grid m) (grid (m + 1)), Q t = ∏ j : Fin n, (X - C (r j t))) := by
      intro m hm
      have hgm : grid m ∈ Set.Icc u v := hgrid_mem m (by omega)
      obtain ⟨⟨t₀, ht₀⟩, hball_sub⟩ := hleb (grid m) hgm
      refine hδ_roots t₀ ht₀ (grid m) (grid (m + 1)) fun t ht ↦ ⟨hball_sub ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hdiff : grid (m + 1) - grid m = (v - u) / (M : ℝ) := by
          simp only [grid, Nat.cast_add, Nat.cast_one]
          ring
        linarith [ht.2]
      · exact ⟨(hgrid_mem m (by omega)).1.trans ht.1, ht.2.trans (hgrid_mem (m + 1) (by omega)).2⟩
    have hind : ∀ m ≤ M,
        ∃ r : Fin n → ℝ → ℂ,
          (∀ j : Fin n, ContinuousOn (r j) (Set.Icc u (grid m))) ∧
          (∀ t ∈ Set.Icc u (grid m), Q t = ∏ j : Fin n, (X - C (r j t))) := by
      intro m
      induction m with
      | zero =>
        intro _
        obtain ⟨z₀, hQu_prod⟩ := exists_prod_X_sub_C_of_monic_natDegree_eq
          (hmonic u (hsub ⟨le_rfl, huv⟩)) (hdeg u (hsub ⟨le_rfl, huv⟩))
        refine ⟨fun j _ ↦ z₀ j, fun _ ↦ continuousOn_const, fun t ht ↦ ?_⟩
        rw [hgrid_zero] at ht
        have htu : t = u := le_antisymm ht.2 ht.1
        subst htu
        exact hQu_prod
      | succ m ih_m =>
        intro hm
        obtain ⟨rL, hrL_cont, hrL_prod⟩ := ih_m (by omega)
        obtain ⟨rR, hrR_cont, hrR_prod⟩ := hpiece m (by omega)
        exact exists_continuous_roots_paste (hgrid_zero ▸ hgrid_mono (Nat.zero_le m))
          (hgrid_mono (Nat.le_succ m)) hrL_cont hrL_prod hrR_cont hrR_prod
    obtain ⟨r, hr_cont, hr_prod⟩ := hind M le_rfl
    rw [hgrid_M] at hr_cont hr_prod
    exact ⟨r, hr_cont, hr_prod⟩
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ ?_, fun t ht ↦ False.elim (huv (ht.1.trans ht.2))⟩
    have hemp : Set.Icc u v = ∅ := Set.Icc_eq_empty huv
    rw [hemp]
    exact continuousOn_empty _

end Gluing

section ComponentExhaustion

/-- Exhausting a nonempty order-connected subset `S ⊆ [a, b]` by nested compact intervals and
extending continuous roots across all of `S`. -/
private lemma exists_continuous_roots_of_component {a b : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m < n, ∀ {a' b' : ℝ} {P' : ℝ → ℂ[X]},
      (∀ t ∈ Set.Icc a' b', (P' t).Monic) →
      (∀ t ∈ Set.Icc a' b', (P' t).natDegree = m) →
      (∀ k < m, ContinuousOn (fun t ↦ (P' t).coeff k) (Set.Icc a' b')) →
      ∃ r : Fin m → ℝ → ℂ,
        (∀ j : Fin m, ContinuousOn (r j) (Set.Icc a' b')) ∧
        (∀ t ∈ Set.Icc a' b', P' t = ∏ j : Fin m, (X - C (r j t))))
    {Q : ℝ → ℂ[X]}
    (hmonic : ∀ t ∈ Set.Icc a b, (Q t).Monic)
    (hdeg : ∀ t ∈ Set.Icc a b, (Q t).natDegree = n)
    (hcont : ∀ k < n, ContinuousOn (fun t ↦ (Q t).coeff k) (Set.Icc a b))
    (htrace : ∀ t ∈ Set.Icc a b, (Q t).coeff (n - 1) = 0)
    {S : Set ℝ} (hS_sub : S ⊆ Set.Icc a b) (hS_ne : ∀ t ∈ S, Q t ≠ X ^ n)
    (hS_ord : S.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ S) :
    ∃ r : Fin n → ℝ → ℂ,
      (∀ j : Fin n, ContinuousOn (r j) S) ∧
      (∀ t ∈ S, Q t = ∏ j : Fin n, (X - C (r j t))) := by
  classical
  have hS_nonempty : S.Nonempty := ⟨t₀, ht₀⟩
  have hS_bddBelow : BddBelow S := ⟨a, fun _ hx ↦ (hS_sub hx).1⟩
  have hS_bddAbove : BddAbove S := ⟨b, fun _ hx ↦ (hS_sub hx).2⟩
  set c : ℝ := sInf S
  set d : ℝ := sSup S
  have hc_le : ∀ t ∈ S, c ≤ t := fun _ ht ↦ csInf_le hS_bddBelow ht
  have hle_d : ∀ t ∈ S, t ≤ d := fun _ ht ↦ le_csSup hS_bddAbove ht
  have hex_left : ∀ (m : ℕ) (u : ℝ), u ∈ S →
      ∃ u' ∈ S, u' ≤ u ∧ (c ∈ S → u' = c) ∧
        (c ∉ S → u' < min (c + 1 / ((m : ℝ) + 1)) u) := by
    intro m u hu
    by_cases hc : c ∈ S
    · exact ⟨c, hc, hc_le u hu, fun _ ↦ rfl, fun hnc ↦ False.elim (hnc hc)⟩
    · have hcu : c < u := lt_of_le_of_ne (hc_le u hu) (fun h ↦ hc (h ▸ hu))
      have hlt : c < min (c + 1 / ((m : ℝ) + 1)) u :=
        lt_min (lt_add_of_pos_right c (by positivity)) hcu
      obtain ⟨x, hxS, hxu'⟩ := exists_lt_of_csInf_lt hS_nonempty hlt
      exact ⟨x, hxS, (lt_min_iff.mp hxu').2.le, fun hc' ↦ False.elim (hc hc'), fun _ ↦ hxu'⟩
  have hex_right : ∀ (m : ℕ) (v : ℝ), v ∈ S →
      ∃ v' ∈ S, v ≤ v' ∧ (d ∈ S → v' = d) ∧
        (d ∉ S → max (d - 1 / ((m : ℝ) + 1)) v < v') := by
    intro m v hv
    by_cases hd : d ∈ S
    · exact ⟨d, hd, hle_d v hv, fun _ ↦ rfl, fun hnd ↦ False.elim (hnd hd)⟩
    · have hvd : v < d := lt_of_le_of_ne (hle_d v hv) (fun h ↦ hd (h ▸ hv))
      have hgt : max (d - 1 / ((m : ℝ) + 1)) v < d :=
        max_lt (sub_lt_self d (by positivity)) hvd
      obtain ⟨y, hyS, hyv'⟩ := exists_lt_of_lt_csSup hS_nonempty hgt
      exact ⟨y, hyS, (max_lt_iff.mp hyv').2.le, fun hd' ↦ False.elim (hd hd'), fun _ ↦ hyv'⟩
  let seq : ℕ → { p : ℝ × ℝ // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 } :=
    Nat.rec (motive := fun _ ↦ { p : ℝ × ℝ // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 })
      ⟨(t₀, t₀), ht₀, ht₀, le_rfl⟩ fun m prev ↦
      let u' := (hex_left m prev.val.1 prev.property.1).choose
      let hu' := (hex_left m prev.val.1 prev.property.1).choose_spec
      let v' := (hex_right m prev.val.2 prev.property.2.1).choose
      let hv' := (hex_right m prev.val.2 prev.property.2.1).choose_spec
      ⟨(u', v'), hu'.1, hv'.1, hu'.2.1.trans (prev.property.2.2.trans hv'.2.1)⟩
  let u : ℕ → ℝ := fun m ↦ (seq m).val.1
  let v : ℕ → ℝ := fun m ↦ (seq m).val.2
  have hu_mem : ∀ m, u m ∈ S := fun m ↦ (seq m).property.1
  have hv_mem : ∀ m, v m ∈ S := fun m ↦ (seq m).property.2.1
  have huv_le : ∀ m, u m ≤ v m := fun m ↦ (seq m).property.2.2
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun m ↦
    ((hex_left m (u m) (hu_mem m)).choose_spec).2.1
  have hv_mono : Monotone v := monotone_nat_of_le_succ fun m ↦
    ((hex_right m (v m) (hv_mem m)).choose_spec).2.1
  have hIcc_sub_S : ∀ m, Set.Icc (u m) (v m) ⊆ S := fun m ↦
    hS_ord.out (hu_mem m) (hv_mem m)
  have hnhds_S : ∀ t ∈ S, ∃ M : ℕ, Set.Icc (u M) (v M) ∈ nhdsWithin t S := by
    intro t ht
    have hL : ∃ M₁ : ℕ, ∀ᶠ y in nhdsWithin t S, u M₁ ≤ y := by
      by_cases hc : c ∈ S
      · refine ⟨1, eventually_nhdsWithin_of_forall fun y hy ↦ ?_⟩
        have hu1 : u 1 = c := ((hex_left 0 (u 0) (hu_mem 0)).choose_spec).2.2.1 hc
        rw [hu1]
        exact hc_le y hy
      · have hct : c < t := lt_of_le_of_ne (hc_le t ht) (fun h ↦ hc (h ▸ ht))
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - c))
        refine ⟨N + 1, nhdsWithin_le_nhds ?_⟩
        have hstep : u (N + 1) < min (c + 1 / ((N : ℝ) + 1)) (u N) :=
          ((hex_left N (u N) (hu_mem N)).choose_spec).2.2.2 hc
        have hpos : 0 < t - c := sub_pos.mpr hct
        have hinv : 1 / ((N : ℝ) + 1) < t - c := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (N : ℝ) * (t - c) := (div_lt_iff₀ hpos).mp hN
          nlinarith
        have hlt : u (N + 1) < t := by linarith [(lt_min_iff.mp hstep).1]
        filter_upwards [Ioi_mem_nhds hlt] with y hy
        exact le_of_lt hy
    have hR : ∃ M₂ : ℕ, ∀ᶠ y in nhdsWithin t S, y ≤ v M₂ := by
      by_cases hd : d ∈ S
      · refine ⟨1, eventually_nhdsWithin_of_forall fun y hy ↦ ?_⟩
        have hv1 : v 1 = d := ((hex_right 0 (v 0) (hv_mem 0)).choose_spec).2.2.1 hd
        rw [hv1]
        exact hle_d y hy
      · have htd : t < d := lt_of_le_of_ne (hle_d t ht) (fun h ↦ hd (h ▸ ht))
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (d - t))
        refine ⟨N + 1, nhdsWithin_le_nhds ?_⟩
        have hstep : max (d - 1 / ((N : ℝ) + 1)) (v N) < v (N + 1) :=
          ((hex_right N (v N) (hv_mem N)).choose_spec).2.2.2 hd
        have hpos : 0 < d - t := sub_pos.mpr htd
        have hinv : 1 / ((N : ℝ) + 1) < d - t := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (N : ℝ) * (d - t) := (div_lt_iff₀ hpos).mp hN
          nlinarith
        have hlt : t < v (N + 1) := by linarith [(max_lt_iff.mp hstep).1]
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact le_of_lt hy
    obtain ⟨M₁, hM₁⟩ := hL
    obtain ⟨M₂, hM₂⟩ := hR
    refine ⟨max M₁ M₂, ?_⟩
    filter_upwards [hM₁, hM₂] with y hy₁ hy₂
    exact ⟨(hu_anti (le_max_left M₁ M₂)).trans hy₁, hy₂.trans (hv_mono (le_max_right M₁ M₂))⟩
  have hstep_ext : ∀ (m : ℕ) (r : Fin n → ℝ → ℂ),
      (∀ j : Fin n, ContinuousOn (r j) (Set.Icc (u m) (v m))) →
      (∀ t ∈ Set.Icc (u m) (v m), Q t = ∏ j : Fin n, (X - C (r j t))) →
      ∃ r' : Fin n → ℝ → ℂ,
        (∀ j : Fin n, ContinuousOn (r' j) (Set.Icc (u (m + 1)) (v (m + 1)))) ∧
        (∀ t ∈ Set.Icc (u (m + 1)) (v (m + 1)), Q t = ∏ j : Fin n, (X - C (r' j t))) ∧
        (∀ j : Fin n, ∀ t ∈ Set.Icc (u m) (v m), r' j t = r j t) := by
    intro m r hr_cont hr_prod
    have hL_sub : Set.Icc (u (m + 1)) (u m) ⊆ S :=
      (Set.Icc_subset_Icc le_rfl ((huv_le m).trans (hv_mono (Nat.le_succ m)))).trans
        (hIcc_sub_S (m + 1))
    have hR_sub : Set.Icc (v m) (v (m + 1)) ⊆ S :=
      (Set.Icc_subset_Icc ((hu_anti (Nat.le_succ m)).trans (huv_le m)) le_rfl).trans
        (hIcc_sub_S (m + 1))
    obtain ⟨rL0, hrL0_cont, hrL0_prod⟩ := exists_continuous_roots_of_Icc_subset hn ih hmonic hdeg
      hcont htrace (hL_sub.trans hS_sub) (fun t ht ↦ hS_ne t (hL_sub ht))
    obtain ⟨rR0, hrR0_cont, hrR0_prod⟩ := exists_continuous_roots_of_Icc_subset hn ih hmonic hdeg
      hcont htrace (hR_sub.trans hS_sub) (fun t ht ↦ hS_ne t (hR_sub ht))
    have hum_mem1 : u m ∈ Set.Icc (u m) (v m) := ⟨le_rfl, huv_le m⟩
    have hum_memL : u m ∈ Set.Icc (u (m + 1)) (u m) := ⟨hu_anti (Nat.le_succ m), le_rfl⟩
    have hsymL : Sym.ofFn (fun j ↦ r j (u m)) = Sym.ofFn (fun j ↦ rL0 j (u m)) := by
      apply Sym.toMonic_injective
      apply Subtype.ext
      rw [Sym.toMonic_ofFn, Sym.toMonic_ofFn, ← hr_prod (u m) hum_mem1, ← hrL0_prod (u m) hum_memL]
    obtain ⟨σL, hσL⟩ := Sym.ofFn_eq_ofFn_iff.mp hsymL
    have hvm_mem1 : v m ∈ Set.Icc (u m) (v m) := ⟨huv_le m, le_rfl⟩
    have hvm_memR : v m ∈ Set.Icc (v m) (v (m + 1)) := ⟨le_rfl, hv_mono (Nat.le_succ m)⟩
    have hsymR : Sym.ofFn (fun j ↦ r j (v m)) = Sym.ofFn (fun j ↦ rR0 j (v m)) := by
      apply Sym.toMonic_injective
      apply Subtype.ext
      rw [Sym.toMonic_ofFn, Sym.toMonic_ofFn, ← hr_prod (v m) hvm_mem1, ← hrR0_prod (v m) hvm_memR]
    obtain ⟨σR, hσR⟩ := Sym.ofFn_eq_ofFn_iff.mp hsymR
    let r' : Fin n → ℝ → ℂ := fun j t ↦
      if t < u m then rL0 (σL.symm j) t else if t ≤ v m then r j t else rR0 (σR.symm j) t
    have hr'_agree : ∀ j : Fin n, ∀ t ∈ Set.Icc (u m) (v m), r' j t = r j t := by
      intro j t ht
      simp [r', not_lt.mpr ht.1, ht.2]
    refine ⟨r', fun j ↦ ?_, fun t ht ↦ ?_, hr'_agree⟩
    · have hunion1 : Set.Icc (u (m + 1)) (v (m + 1)) =
          Set.Icc (u (m + 1)) (v m) ∪ Set.Icc (v m) (v (m + 1)) :=
        (Set.Icc_union_Icc_eq_Icc ((hu_anti (Nat.le_succ m)).trans (huv_le m))
          (hv_mono (Nat.le_succ m))).symm
      have hunion2 : Set.Icc (u (m + 1)) (v m) =
          Set.Icc (u (m + 1)) (u m) ∪ Set.Icc (u m) (v m) :=
        (Set.Icc_union_Icc_eq_Icc (hu_anti (Nat.le_succ m)) (huv_le m)).symm
      rw [hunion1, hunion2]
      refine ContinuousOn.union_of_isClosed
        (ContinuousOn.union_of_isClosed
          ((hrL0_cont (σL.symm j)).congr fun t ht ↦ ?_)
          ((hr_cont j).congr fun t ht ↦ hr'_agree j t ht)
          isClosed_Icc isClosed_Icc)
        ((hrR0_cont (σR.symm j)).congr fun t ht ↦ ?_)
        (isClosed_Icc.union isClosed_Icc) isClosed_Icc
      · rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · simp [r', hlt]
        · have hxj : r j (u m) = rL0 (σL.symm j) (u m) := by
            simpa using congrFun hσL (σL.symm j)
          simp [r', huv_le m, hxj]
      · rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · have hxj : r j (v m) = rR0 (σR.symm j) (v m) := by
            simpa using congrFun hσR (σR.symm j)
          simp [r', not_lt.mpr (huv_le m), hxj]
        · have hnotlt : ¬ t < u m := not_lt.mpr ((huv_le m).trans ht.1)
          simp [r', hnotlt, not_le.mpr hlt]
    · by_cases h1 : t < u m
      · simp only [r', h1, ↓reduceIte]
        rw [hrL0_prod t ⟨ht.1, h1.le⟩]
        exact (Equiv.prod_comp σL.symm fun i ↦ X - C (rL0 i t)).symm
      · by_cases h2 : t ≤ v m
        · simp only [r', h1, h2, ↓reduceIte]
          exact hr_prod t ⟨not_lt.mp h1, h2⟩
        · simp only [r', h1, h2, ↓reduceIte]
          rw [hrR0_prod t ⟨le_of_not_ge h2, ht.2⟩]
          exact (Equiv.prod_comp σR.symm fun i ↦ X - C (rR0 i t)).symm
  obtain ⟨z₀, hQt₀_prod⟩ := exists_prod_X_sub_C_of_monic_natDegree_eq
    (hmonic t₀ (hS_sub ht₀)) (hdeg t₀ (hS_sub ht₀))
  let rSeq : ∀ m : ℕ, { r : Fin n → ℝ → ℂ //
      (∀ j : Fin n, ContinuousOn (r j) (Set.Icc (u m) (v m))) ∧
      (∀ t ∈ Set.Icc (u m) (v m), Q t = ∏ j : Fin n, (X - C (r j t))) } :=
    Nat.rec (motive := fun m ↦ { r : Fin n → ℝ → ℂ //
      (∀ j : Fin n, ContinuousOn (r j) (Set.Icc (u m) (v m))) ∧
      (∀ t ∈ Set.Icc (u m) (v m), Q t = ∏ j : Fin n, (X - C (r j t))) })
      ⟨fun j _ ↦ z₀ j, fun _ ↦ continuousOn_const, fun t ht ↦ by
        have htt₀ : t = t₀ := le_antisymm ht.2 ht.1
        subst htt₀
        exact hQt₀_prod⟩ fun m prev ↦
      ⟨(hstep_ext m prev.val prev.property.1 prev.property.2).choose,
        (hstep_ext m prev.val prev.property.1 prev.property.2).choose_spec.1,
        (hstep_ext m prev.val prev.property.1 prev.property.2).choose_spec.2.1⟩
  have hrSeq_agree_succ : ∀ (m : ℕ) (j : Fin n) (t : ℝ), t ∈ Set.Icc (u m) (v m) →
      (rSeq (m + 1)).val j t = (rSeq m).val j t := fun m j t ht ↦
    ((hstep_ext m (rSeq m).val (rSeq m).property.1 (rSeq m).property.2).choose_spec.2.2) j t ht
  have hrSeq_agree : ∀ {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (j : Fin n) (t : ℝ),
      t ∈ Set.Icc (u m₁) (v m₁) → (rSeq m₂).val j t = (rSeq m₁).val j t := by
    intro m₁ m₂ hm j t ht
    induction hm with
    | refl => rfl
    | @step k hk ih_k =>
      have ht_k : t ∈ Set.Icc (u k) (v k) :=
        ⟨(hu_anti hk).trans ht.1, ht.2.trans (hv_mono hk)⟩
      exact (hrSeq_agree_succ k j t ht_k).trans ih_k
  have hex_idx : ∀ t ∈ S, ∃ m : ℕ, t ∈ Set.Icc (u m) (v m) := by
    intro t ht
    obtain ⟨M, hM⟩ := hnhds_S t ht
    exact ⟨M, mem_of_mem_nhdsWithin ht hM⟩
  let idxOf : ℝ → ℕ := fun t ↦ if ht : t ∈ S then Nat.find (hex_idx t ht) else 0
  have hmem_idxOf : ∀ t ∈ S, t ∈ Set.Icc (u (idxOf t)) (v (idxOf t)) := by
    intro t ht
    dsimp only [idxOf]
    split_ifs
    exact Nat.find_spec (hex_idx t ht)
  let rS : Fin n → ℝ → ℂ := fun j t ↦ (rSeq (idxOf t)).val j t
  refine ⟨rS, fun j ↦ ?_, fun t ht ↦ ?_⟩
  · intro t ht
    obtain ⟨M, hM⟩ := hnhds_S t ht
    have heq_on : Set.EqOn (rS j) ((rSeq M).val j) (Set.Icc (u M) (v M)) := by
      intro y hy
      have hyS : y ∈ S := hIcc_sub_S M hy
      have hy_idx : y ∈ Set.Icc (u (idxOf y)) (v (idxOf y)) := hmem_idxOf y hyS
      rcases le_total (idxOf y) M with hle | hle
      · exact (hrSeq_agree hle j y hy_idx).symm
      · exact hrSeq_agree hle j y hy
    have hcont_S : ContinuousWithinAt ((rSeq M).val j) S t :=
      ((rSeq M).property.1 j t (mem_of_mem_nhdsWithin ht hM)).mono_of_mem_nhdsWithin hM
    exact hcont_S.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hM heq_on) (heq_on (mem_of_mem_nhdsWithin ht hM))
  · exact (rSeq (idxOf t)).property.2 t (hmem_idxOf t ht)

end ComponentExhaustion

section MainTheorems

/-- **Kato's continuous root theorem on a closed interval**: any continuous family `P : ℝ → ℂ[X]`
of monic complex polynomials of fixed degree `n` on `Set.Icc a b` admits `n` continuous complex
root functions `r : Fin n → ℝ → ℂ` on `Set.Icc a b` such that
`P t = ∏ j : Fin n, (X - C (r j t))` for every `t ∈ Set.Icc a b`. -/
theorem exists_continuous_roots_Icc {a b : ℝ} {n : ℕ} {P : ℝ → ℂ[X]}
    (hmonic : ∀ t ∈ Set.Icc a b, (P t).Monic)
    (hdeg : ∀ t ∈ Set.Icc a b, (P t).natDegree = n)
    (hcont : ∀ k < n, ContinuousOn (fun t ↦ (P t).coeff k) (Set.Icc a b)) :
    ∃ r : Fin n → ℝ → ℂ,
      (∀ j : Fin n, ContinuousOn (r j) (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, P t = ∏ j : Fin n, (X - C (r j t))) := by
  induction n using Nat.strong_induction_on generalizing P a b with
  | ind n ih =>
    rcases n with _ | _ | n
    · refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun t ht ↦ ?_⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact eq_one_of_monic_natDegree_zero (hmonic t ht) (hdeg t ht)
    · have hdeg1 : ∀ t ∈ Set.Icc a b, (P t).natDegree = 1 := fun t ht ↦ by
        simpa using hdeg t ht
      refine ⟨fun _ t ↦ -(P t).coeff 0, fun _ ↦ (hcont 0 one_pos).neg, fun t ht ↦ ?_⟩
      have hprod : (∏ j : Fin (0 + 1), (X - C (-(P t).coeff 0))) = X + C ((P t).coeff 0) := by
        rw [Fin.prod_univ_one]
        simp [sub_neg_eq_add]
      rw [hprod]
      have h1 : P t = ∑ i ∈ Finset.range 2, C ((P t).coeff i) * X ^ i := by
        have hdeg2 : (P t).natDegree + 1 = 2 := by
          have := hdeg1 t ht
          omega
        conv_lhs => rw [(P t).as_sum_range_C_mul_X_pow, hdeg2]
      rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
      have hp1 : (P t).coeff 1 = 1 := (hdeg1 t ht) ▸ (hmonic t ht).coeff_natDegree
      simp [hp1, add_comm]
    · set m : ℕ := n + 2
      have hm : 2 ≤ m := by omega
      set Q : ℝ → ℂ[X] := fun t ↦ tschirnhausPoly m (P t)
      have hQ_monic : ∀ t ∈ Set.Icc a b, (Q t).Monic := fun t ht ↦
        tschirnhausPoly_monic (hmonic t ht)
      have hQ_deg : ∀ t ∈ Set.Icc a b, (Q t).natDegree = m := fun t ht ↦
        natDegree_tschirnhausPoly (hdeg t ht)
      have hQ_cont : ∀ k < m, ContinuousOn (fun t ↦ (Q t).coeff k) (Set.Icc a b) := fun k _ ↦
        continuousOn_coeff_tschirnhausPoly hm hmonic hdeg hcont k
      have hQ_trace : ∀ t ∈ Set.Icc a b, (Q t).coeff (m - 1) = 0 := fun t ht ↦
        coeff_tschirnhausPoly_pred hm (hmonic t ht) (hdeg t ht)
      suffices hQ_roots : ∃ w : Fin m → ℝ → ℂ,
          (∀ j : Fin m, ContinuousOn (w j) (Set.Icc a b)) ∧
          (∀ t ∈ Set.Icc a b, Q t = ∏ j : Fin m, (X - C (w j t))) by
        obtain ⟨w, hw_cont, hw_prod⟩ := hQ_roots
        have hμ_cont : ContinuousOn (fun t ↦ tschirnhausShift m (P t)) (Set.Icc a b) :=
          ((hcont (m - 1) (by omega)).neg).div_const _
        refine ⟨fun j t ↦ w j t + tschirnhausShift m (P t),
          fun j ↦ (hw_cont j).add hμ_cont,
          fun t ht ↦ eq_prod_of_tschirnhausPoly_eq_prod (hw_prod t ht)⟩
      classical
      let U : Set ℝ := { t ∈ Set.Icc a b | Q t ≠ X ^ m }
      have hU_open_sub : IsOpen { t : ↥(Set.Icc a b) | (t : ℝ) ∈ U } := by
        have hc_sub : Continuous fun t : ↥(Set.Icc a b) ↦ lowerCoeffs m (Q t) :=
          continuous_pi fun i ↦ continuousOn_iff_continuous_domRestrict.mp (hQ_cont i i.isLt)
        have hset : { t : ↥(Set.Icc a b) | (t : ℝ) ∈ U } =
            (fun t : ↥(Set.Icc a b) ↦ lowerCoeffs m (Q t)) ⁻¹' ({0}ᶜ) := by
          ext ⟨t, ht⟩
          simp only [U, Set.mem_ofPred_eq, ht, true_and, Set.mem_preimage, Set.mem_compl_iff,
            Set.mem_singleton_iff, ne_eq, not_iff_not]
          constructor
          · intro hq
            ext i
            simp [lowerCoeffs, hq, coeff_X_pow, i.isLt.ne]
          · intro h0
            rw [eq_monicCoeffPoly_lowerCoeffs (hQ_monic t ht) (hQ_deg t ht), h0]
            simp [monicCoeffPoly_def]
        rw [hset]
        exact isClosed_singleton.isOpen_compl.preimage hc_sub
      rw [isOpen_induced_iff] at hU_open_sub
      obtain ⟨V, hV_open, hV_eq⟩ := hU_open_sub
      have hU_eq_inter : U = Set.Icc a b ∩ V := by
        ext t
        constructor
        · intro ht
          have hmem : (⟨t, ht.1⟩ : ↥(Set.Icc a b)) ∈ Subtype.val ⁻¹' V := by
            rw [hV_eq]
            exact ht
          exact ⟨ht.1, hmem⟩
        · rintro ⟨ht_ab, ht_V⟩
          have hmem : (⟨t, ht_ab⟩ : ↥(Set.Icc a b)) ∈ { x : ↥(Set.Icc a b) | (x : ℝ) ∈ U } := by
            rw [← hV_eq]
            exact ht_V
          exact hmem
      let compOf : ℝ → Set ℝ := fun t ↦ Set.Icc a b ∩ connectedComponentIn V t
      have hcomp_open : ∀ t ∈ U, IsOpen (connectedComponentIn V t) := fun _ _ ↦
        hV_open.connectedComponentIn
      have hcomp_sub_U : ∀ t ∈ U, compOf t ⊆ U := by
        intro t ht x hx
        rw [hU_eq_inter]
        exact ⟨hx.1, connectedComponentIn_subset V t hx.2⟩
      have hcomp_mem : ∀ t ∈ U, t ∈ compOf t := by
        intro t ht
        rw [hU_eq_inter] at ht
        exact ⟨ht.1, mem_connectedComponentIn ht.2⟩
      have hcomp_eq : ∀ {t₁ t₂ : ℝ}, t₂ ∈ compOf t₁ → compOf t₂ = compOf t₁ := by
        intro t₁ t₂ h2
        simp only [compOf, connectedComponentIn_eq h2.2]
      have hcomp_ord : ∀ t, (compOf t).OrdConnected := fun t ↦
        ordConnected_Icc.inter isPreconnected_connectedComponentIn.ordConnected
      have hcomp_roots : ∀ t₀ ∈ U, ∃ r : Fin m → ℝ → ℂ,
          (∀ j : Fin m, ContinuousOn (r j) (compOf t₀)) ∧
          (∀ t ∈ compOf t₀, Q t = ∏ j : Fin m, (X - C (r j t))) := by
        intro t₀ ht₀
        exact exists_continuous_roots_of_component hm ih hQ_monic hQ_deg hQ_cont hQ_trace
          (fun _ hx ↦ hx.1) (fun t ht ↦ (hcomp_sub_U t₀ ht₀ ht).2)
          (hcomp_ord t₀) (hcomp_mem t₀ ht₀)
      let rSet : Set ℝ → Fin m → ℝ → ℂ := fun S ↦
        if hS : ∃ r : Fin m → ℝ → ℂ,
            (∀ j : Fin m, ContinuousOn (r j) S) ∧
            (∀ t ∈ S, Q t = ∏ j : Fin m, (X - C (r j t))) then
          hS.choose
        else
          fun _ _ ↦ 0
      have hrSet_cont : ∀ t₀ ∈ U, ∀ j : Fin m, ContinuousOn (rSet (compOf t₀) j) (compOf t₀) := by
        intro t₀ ht₀ j
        dsimp only [rSet]
        rw [dite_eq_left]
        exact (hcomp_roots t₀ ht₀).choose_spec.1 j
      have hrSet_prod : ∀ t₀ ∈ U, ∀ t ∈ compOf t₀,
          Q t = ∏ j : Fin m, (X - C (rSet (compOf t₀) j t)) := by
        intro t₀ ht₀ t ht
        dsimp only [rSet]
        rw [dite_eq_left]
        exact (hcomp_roots t₀ ht₀).choose_spec.2 t ht
      let w : Fin m → ℝ → ℂ := fun j t ↦ if t ∈ U then rSet (compOf t) j t else 0
      refine ⟨w, fun j t ht_ab ↦ ?_, fun t ht_ab ↦ ?_⟩
      · by_cases htU : t ∈ U
        · have hnhds : compOf t ∈ nhdsWithin t (Set.Icc a b) :=
            inter_mem_nhdsWithin (Set.Icc a b) ((hcomp_open t htU).mem_nhds (hcomp_mem t htU).2)
          have heq_on : Set.EqOn (w j) (rSet (compOf t) j) (compOf t) := by
            intro y hy
            have hyU : y ∈ U := hcomp_sub_U t htU hy
            have hce : compOf y = compOf t := hcomp_eq hy
            simp only [w, hyU, ↓reduceIte, hce]
          have hcont_t : ContinuousWithinAt (rSet (compOf t) j) (compOf t) t :=
            hrSet_cont t htU j t (hcomp_mem t htU)
          have hcont_w_comp : ContinuousWithinAt (w j) (compOf t) t :=
            hcont_t.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq_on)
              (heq_on (hcomp_mem t htU))
          exact hcont_w_comp.mono_of_mem_nhdsWithin hnhds
        · have hQt_pow : Q t = X ^ m := by
            by_contra hne
            exact htU ⟨ht_ab, hne⟩
          have hwt : w j t = 0 := by simp [w, htU]
          rw [ContinuousWithinAt, hwt, tendsto_zero_iff_norm_tendsto_zero]
          let kmax : Fin m := ⟨m - 1, by omega⟩
          have hmod_cont : ContinuousOn
              (fun s ↦ Complex.orderedRootModulus m kmax (lowerCoeffs m (Q s))) (Set.Icc a b) :=
            (Complex.continuous_orderedRootModulus m kmax).comp_continuousOn
              (continuousOn_pi.mpr fun i ↦ hQ_cont i i.isLt)
          have hmod_zero : Complex.orderedRootModulus m kmax (lowerCoeffs m (Q t)) = 0 := by
            have hprod0 : monicCoeffPoly (lowerCoeffs m (Q t)) =
                ∏ _ : Fin m, (X - C (0 : ℂ)) := by
              rw [← eq_monicCoeffPoly_lowerCoeffs (hQ_monic t ht_ab) (hQ_deg t ht_ab), hQt_pow]
              simp
            rw [Complex.orderedRootModulus_eq_sortedFun_of_eq_prod kmax hprod0,
              Tuple.sortedFun_def]
            simp
          have hmod_tendsto : Tendsto
              (fun s ↦ Complex.orderedRootModulus m kmax (lowerCoeffs m (Q s)))
              (nhdsWithin t (Set.Icc a b)) (nhds 0) := by
            rw [← hmod_zero]
            exact hmod_cont t ht_ab
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmod_tendsto
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          by_cases hsU : s ∈ U
          · have hQs_prod : monicCoeffPoly (lowerCoeffs m (Q s)) =
                ∏ i : Fin m, (X - C (w i s)) := by
              rw [← eq_monicCoeffPoly_lowerCoeffs (hQ_monic s hs) (hQ_deg s hs)]
              have hw_pt : ∀ i : Fin m, w i s = rSet (compOf s) i s := fun i ↦ by
                simp [w, hsU]
              simp_rw [hw_pt]
              exact hrSet_prod s hsU s (hcomp_mem s hsU)
            obtain ⟨k, hk⟩ := Tuple.exists_sortedFun_eq (fun i : Fin m ↦ ‖w i s‖) j
            calc ‖w j s‖
                = Tuple.sortedFun (fun i : Fin m ↦ ‖w i s‖) k := hk.symm
              _ = Complex.orderedRootModulus m k (lowerCoeffs m (Q s)) :=
                  (Complex.orderedRootModulus_eq_sortedFun_of_eq_prod k hQs_prod).symm
              _ ≤ Complex.orderedRootModulus m kmax (lowerCoeffs m (Q s)) :=
                  Complex.monotone_orderedRootModulus _ (Fin.le_last k)
          · simp [w, hsU, Complex.orderedRootModulus_nonneg]
      · by_cases htU : t ∈ U
        · have hw_pt : ∀ j : Fin m, w j t = rSet (compOf t) j t := fun j ↦ by simp [w, htU]
          simp_rw [hw_pt]
          exact hrSet_prod t htU t (hcomp_mem t htU)
        · have hQt_pow : Q t = X ^ m := by
            by_contra hne
            exact htU ⟨ht_ab, hne⟩
          simp [w, htU, hQt_pow]

/-- **Kato's continuous root theorem on `unitInterval`**: any continuous family
`P : unitInterval → ℂ[X]` of monic complex polynomials of fixed degree `n` admits `n` continuous
complex root functions `r : Fin n → unitInterval → ℂ` factoring `P t` pointwise. -/
theorem exists_continuous_roots_unitInterval {n : ℕ} {P : unitInterval → ℂ[X]}
    (hmonic : ∀ t : unitInterval, (P t).Monic)
    (hdeg : ∀ t : unitInterval, (P t).natDegree = n)
    (hcont : ∀ k < n, Continuous fun t : unitInterval ↦ (P t).coeff k) :
    ∃ r : Fin n → unitInterval → ℂ,
      (∀ j : Fin n, Continuous (r j)) ∧
      (∀ t : unitInterval, P t = ∏ j : Fin n, (X - C (r j t))) := by
  let proj : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  let P' : ℝ → ℂ[X] := fun t ↦ P (proj t)
  obtain ⟨r', hr'_cont, hr'_prod⟩ := exists_continuous_roots_Icc (a := 0) (b := 1)
    (fun t _ ↦ hmonic (proj t))
    (fun t _ ↦ hdeg (proj t))
    (fun k hk ↦ ((hcont k hk).comp continuous_projIcc).continuousOn)
  refine ⟨fun j t ↦ r' j t.val, fun j ↦ (hr'_cont j).domRestrict, fun t ↦ ?_⟩
  have hproj_t : proj t.val = t := Set.projIcc_val zero_le_one t
  simpa [P', hproj_t] using hr'_prod t.val t.property

end MainTheorems

end Polynomial

namespace Matrix

open Polynomial

section Eigenvalues

/-- **Kato's continuous eigenvalue parameterization on a closed interval**: any continuous family
`A : ℝ → Matrix n n ℂ` of complex square matrices on `Set.Icc a b` admits globally continuous
eigenvalue functions `lam : n → ℝ → ℂ` on `Set.Icc a b` factoring the characteristic polynomial
`(A t).charpoly = ∏ j : n, (X - C (lam j t))` pointwise on `Set.Icc a b`. -/
theorem exists_continuous_eigenvalues_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} {A : ℝ → Matrix n n ℂ} (hA : ContinuousOn A (Set.Icc a b)) :
    ∃ lam : n → ℝ → ℂ,
      (∀ j : n, ContinuousOn (lam j) (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, (A t).charpoly = ∏ j : n, (X - C (lam j t))) := by
  classical
  set N : ℕ := Fintype.card n
  let e : n ≃ Fin N := Fintype.equivFin n
  have hcoeff : ∀ k : ℕ, ContinuousOn (fun t ↦ (A t).charpoly.coeff k) (Set.Icc a b) := by
    intro k
    have hform : ∀ t : ℝ, (A t).charpoly.coeff k =
        ∑ σ : Equiv.Perm n,
          (Equiv.Perm.sign σ : ℂ) * (∏ i : n, charmatrix (A t) (σ i) i).coeff k := by
      intro t
      rw [Matrix.charpoly, Matrix.det_apply, ← lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [lcoeff_apply, Units.smul_def, zsmul_eq_mul, coeff_intCast_mul]
    simp_rw [hform]
    rw [continuousOn_iff_continuous_domRestrict]
    have hterm : ∀ σ : Equiv.Perm n, Continuous fun x : ↥(Set.Icc a b) ↦
        (Equiv.Perm.sign σ : ℂ) * (∏ i : n, charmatrix (A x.val) (σ i) i).coeff k := by
      intro σ
      rw [continuous_iff_continuousAt]
      rintro ⟨t₀, ht₀⟩
      refine ContinuousAt.mul continuousAt_const ?_
      refine Polynomial.continuousAt_coeff_prod (f := fun i (x : ↥(Set.Icc a b)) ↦
        charmatrix (A x.val) (σ i) i) Finset.univ fun i _ j _ ↦ ?_
      have hentry : Continuous fun x : ↥(Set.Icc a b) ↦ A x.val (σ i) i :=
        ((continuous_apply_apply (σ i) i).comp_continuousOn hA).domRestrict
      by_cases hij : σ i = i
      · have hdiag : ∀ x : ↥(Set.Icc a b), (charmatrix (A x.val) (σ i) i).coeff j =
            (if j = 1 then (1 : ℂ) else 0) - (if j = 0 then A x.val (σ i) i else 0) := by
          intro x
          rw [hij, charmatrix_apply_eq, coeff_sub, coeff_X, coeff_C]
        simp_rw [hdiag]
        split_ifs
        · exact continuousAt_const.sub hentry.continuousAt
        · exact continuousAt_const.sub continuousAt_const
        · exact continuousAt_const.sub hentry.continuousAt
        · exact continuousAt_const.sub continuousAt_const
      · have hoff : ∀ x : ↥(Set.Icc a b), (charmatrix (A x.val) (σ i) i).coeff j =
            -(if j = 0 then A x.val (σ i) i else 0) := by
          intro x
          rw [charmatrix_apply_ne _ _ _ hij, coeff_neg, coeff_C]
        simp_rw [hoff]
        split_ifs
        · exact hentry.continuousAt.neg
        · exact continuousAt_const
    have hsum : ∀ s : Finset (Equiv.Perm n), Continuous fun x : ↥(Set.Icc a b) ↦
        ∑ σ ∈ s, (Equiv.Perm.sign σ : ℂ) * (∏ i : n, charmatrix (A x.val) (σ i) i).coeff k := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert σ₀ s hσ₀ ih =>
        have hfn : (fun x : ↥(Set.Icc a b) ↦
              ∑ σ ∈ insert σ₀ s,
                (Equiv.Perm.sign σ : ℂ) * (∏ i : n, charmatrix (A x.val) (σ i) i).coeff k) =
            fun x : ↥(Set.Icc a b) ↦
              (Equiv.Perm.sign σ₀ : ℂ) * (∏ i : n, charmatrix (A x.val) (σ₀ i) i).coeff k +
                ∑ σ ∈ s,
                  (Equiv.Perm.sign σ : ℂ) * (∏ i : n, charmatrix (A x.val) (σ i) i).coeff k := by
          ext x
          exact Finset.sum_insert hσ₀
        rw [hfn]
        exact (hterm σ₀).add ih
    exact hsum Finset.univ
  obtain ⟨r, hr_cont, hr_prod⟩ := Polynomial.exists_continuous_roots_Icc
    (fun t _ ↦ Matrix.charpoly_monic (A t))
    (fun t _ ↦ Matrix.charpoly_natDegree_eq_dim (A t))
    (fun k _ ↦ hcoeff k)
  refine ⟨fun j t ↦ r (e j) t, fun j ↦ hr_cont (e j), fun t ht ↦ ?_⟩
  rw [hr_prod t ht]
  exact (Equiv.prod_comp e fun i ↦ X - C (r i t)).symm

/-- **Kato's continuous eigenvalue parameterization on `unitInterval`**: any continuous family
`A : unitInterval → Matrix n n ℂ` of complex square matrices admits globally continuous eigenvalue
functions `lam : n → unitInterval → ℂ` factoring `(A t).charpoly` pointwise. -/
theorem exists_continuous_eigenvalues_unitInterval {n : Type*} [Fintype n] [DecidableEq n]
    {A : unitInterval → Matrix n n ℂ} (hA : Continuous A) :
    ∃ lam : n → unitInterval → ℂ,
      (∀ j : n, Continuous (lam j)) ∧
      (∀ t : unitInterval, (A t).charpoly = ∏ j : n, (X - C (lam j t))) := by
  let proj : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  let A' : ℝ → Matrix n n ℂ := fun t ↦ A (proj t)
  obtain ⟨lam', hlam'_cont, hlam'_prod⟩ := exists_continuous_eigenvalues_Icc (a := 0) (b := 1)
    ((hA.comp (continuous_projIcc (h := zero_le_one))).continuousOn)
  refine ⟨fun j t ↦ lam' j t.val, fun j ↦ (hlam'_cont j).domRestrict, fun t ↦ ?_⟩
  have hproj_t : proj t.val = t := Set.projIcc_val zero_le_one t
  simpa [A', hproj_t] using hlam'_prod t.val t.property

/-- The canonical $2 \times 2$ eigenvalue-crossing matrix family
`!![0, (t : ℂ); 1, 0]`, whose eigenvalues collide at `t = 0` without analyticity across `0`
while remaining globally continuous on every compact real interval. -/
def katoCrossingMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (t : ℂ); 1, 0]

/-- `Matrix.katoCrossingMatrix` depends continuously on the real parameter `t`. -/
theorem continuous_katoCrossingMatrix : Continuous katoCrossingMatrix := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [katoCrossingMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    fun_prop

/-- The characteristic polynomial of `Matrix.katoCrossingMatrix t` is `X ^ 2 - C (t : ℂ)`. -/
theorem charpoly_katoCrossingMatrix (t : ℝ) :
    (katoCrossingMatrix t).charpoly = X ^ 2 - C (t : ℂ) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [katoCrossingMatrix, charmatrix_apply_eq,
    charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, sub_zero, map_one, neg_mul, mul_neg,
    neg_neg]
  ring

end Eigenvalues

end Matrix
