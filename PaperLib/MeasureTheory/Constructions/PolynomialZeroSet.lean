/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Lebesgue Nullity of Zero Loci of Nonzero Multivariate Polynomials

For any index type `σ` and any multivariate real polynomial `p : MvPolynomial σ ℝ`, the real zero
locus `{x : σ → ℝ | MvPolynomial.eval x p = 0}` is closed in the product topology. When `σ` is
finite and `p ≠ 0`, this zero locus has Lebesgue measure zero; consequently, every nonempty open
coordinate box `∏ i, (a i, b i)` contains a point at which `p` does not vanish. All results are
proved unconditionally under standard Lean axioms.

## Main results

- `MvPolynomial.isClosed_zeroLocus_real`: closedness of `{x : σ → ℝ | MvPolynomial.eval x p = 0}`
  for any index type `σ` and `p : MvPolynomial σ ℝ`.
- `MvPolynomial.volume_zeroLocus_eq_zero`: Lebesgue measure zero of
  `{x : σ → ℝ | MvPolynomial.eval x p = 0}` for any finite type `σ` and nonzero
  `p : MvPolynomial σ ℝ`.
- `MvPolynomial.exists_mem_Ioo_eval_ne_zero`: existence of a non-vanishing point for a nonzero
  multivariate polynomial inside any nonempty open coordinate box `∏ i, (a i, b i)`.

## References

- M. Okamoto, *Distinctness of the Eigenvalues of a Quadratic form in a Multivariate Sample*,
  Annals of Statistics 1 (1973), 763–765, Lemma 1. `doi:10.1214/aos/1176342472`.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, 1996. `doi:10.1007/978-3-642-62010-2`.
* Chikara Nakayama, Tsuyoshi Yoneda, *Explicit construction of recurrent neural networks
  effectively approximating discrete dynamical systems*, arXiv:2409.19278 (2024) (source
  licensed under CC BY 4.0).

## Tags

multivariate polynomial, zero locus, Lebesgue measure
-/

public section

open MeasureTheory Set

namespace MvPolynomial

/-- The real zero locus `{x : σ → ℝ | MvPolynomial.eval x p = 0}` of a multivariate polynomial
over `ℝ` is closed in the product topology. -/
theorem isClosed_zeroLocus_real {σ : Type*} (p : MvPolynomial σ ℝ) :
    IsClosed {x : σ → ℝ | MvPolynomial.eval x p = 0} :=
  isClosed_eq (MvPolynomial.continuous_eval (p := p)) continuous_const

private theorem volume_zeroLocus_fin_eq_zero :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
      have hemp : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hx
        apply hp
        rw [MvPolynomial.eq_C_of_isEmpty p] at hx ⊢
        simpa [MvPolynomial.eval_C] using hx
      rw [hemp, measure_empty]
  | n + 1, p, hp => by
      -- Step 1: View `p` as a univariate polynomial in `X 0` over `MvPolynomial (Fin n) ℝ`
      -- and apply the inductive hypothesis to its nonzero leading coefficient.
      let q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n p
      have hq : q ≠ 0 := by
        intro hq0
        exact hp ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [q] using hq0))
      have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      have hnull_y : volume {y : Fin n → ℝ | MvPolynomial.eval y q.leadingCoeff = 0} = 0 :=
        volume_zeroLocus_fin_eq_zero n q.leadingCoeff hlc
      -- Step 2: Pull back `Z(p)` along the measure-preserving coordinate splitting
      -- `ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ)`.
      let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      have he_eq : ∀ z : ℝ × (Fin n → ℝ), e z = Fin.cons z.1 z.2 := fun z ↦
        funext fun i ↦ Fin.cases (by simp [e]) (fun j ↦ by simp [e]) i
      have hemp_mp : MeasurePreserving e (volume.prod volume) volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      let S : Set (ℝ × (Fin n → ℝ)) := {z | MvPolynomial.eval (e z) p = 0}
      have hS_pre : S = e ⁻¹' {x : Fin (n + 1) → ℝ | MvPolynomial.eval x p = 0} := rfl
      have hS_meas : MeasurableSet S :=
        (isClosed_zeroLocus_real p).measurableSet.preimage e.measurable
      -- Step 3: Apply Tonelli's theorem; for a.e. `y`, the fiber is the finite root set of `q_y`.
      rw [← hemp_mp.measure_preimage (isClosed_zeroLocus_real p).nullMeasurableSet, ← hS_pre,
        Measure.prod_apply_symm hS_meas, lintegral_eq_zero_iff']
      · filter_upwards [compl_mem_ae_iff.mpr hnull_y] with y hy
        have hy_ne : MvPolynomial.eval y q.leadingCoeff ≠ 0 := hy
        let qy : Polynomial ℝ := q.map (MvPolynomial.eval y)
        have hqy : qy ≠ 0 := by
          intro hqy0
          have hcoeff := congrArg (fun f : Polynomial ℝ ↦ f.coeff q.natDegree) hqy0
          simp only [qy, Polynomial.coeff_map, Polynomial.coeff_natDegree,
            Polynomial.coeff_zero] at hcoeff
          exact hy_ne hcoeff
        have hslice : (fun t : ℝ ↦ (t, y)) ⁻¹' S = {t : ℝ | Polynomial.eval t qy = 0} := by
          ext t
          simp only [S, mem_preimage, mem_ofPred_eq, he_eq, qy, q]
          rw [MvPolynomial.eval_eq_eval_mv_eval']
        rw [hslice]
        have hfin : {t : ℝ | Polynomial.eval t qy = 0}.Finite :=
          qy.roots.toFinset.finite_toSet.subset fun t ht ↦ by
            simpa [Polynomial.mem_roots hqy, Polynomial.IsRoot.def] using ht
        exact hfin.measure_zero volume
      · exact (measurable_measure_prodMk_right hS_meas).aemeasurable

/-- If `σ` is a finite index type and `p : MvPolynomial σ ℝ` is a nonzero multivariate polynomial,
then the real zero locus `{x : σ → ℝ | MvPolynomial.eval x p = 0}` has Lebesgue measure zero. -/
theorem volume_zeroLocus_eq_zero {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    volume {x : σ → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let q : MvPolynomial (Fin (Fintype.card σ)) ℝ := MvPolynomial.rename e p
  have hq : q ≠ 0 := by
    intro hq0
    exact hp (MvPolynomial.rename_injective e e.injective (by simpa [q] using hq0))
  let me : (σ → ℝ) ≃ᵐ (Fin (Fintype.card σ) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  have hmp : MeasurePreserving me volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card σ) ↦ (volume : Measure ℝ)) e
  have hpre :
      me ⁻¹' {y : Fin (Fintype.card σ) → ℝ | MvPolynomial.eval y q = 0} =
        {x : σ → ℝ | MvPolynomial.eval x p = 0} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, q, me, MeasurableEquiv.coe_piCongrLeft,
      MvPolynomial.eval_rename]
    have hcomp : (Equiv.piCongrLeft (fun _ : Fin (Fintype.card σ) ↦ ℝ) e x) ∘ e = x := by
      funext i
      simp
    rw [hcomp]
  rw [← hpre, hmp.measure_preimage (isClosed_zeroLocus_real q).nullMeasurableSet]
  exact volume_zeroLocus_fin_eq_zero (Fintype.card σ) q hq

/-- Every nonempty open coordinate box `∏ i, (a i, b i)` in `σ → ℝ` (for finite `σ`) contains a
point at which a given nonzero polynomial `p : MvPolynomial σ ℝ` does not vanish. -/
theorem exists_mem_Ioo_eval_ne_zero {σ : Type*} [Finite σ] {p : MvPolynomial σ ℝ} (hp : p ≠ 0)
    {a b : σ → ℝ} (hab : ∀ i, a i < b i) :
    ∃ x : σ → ℝ, (∀ i, x i ∈ Ioo (a i) (b i)) ∧ MvPolynomial.eval x p ≠ 0 := by
  have : Fintype σ := Fintype.ofFinite σ
  let B : Set (σ → ℝ) := Set.pi univ (fun i ↦ Ioo (a i) (b i))
  let Z : Set (σ → ℝ) := {x : σ → ℝ | MvPolynomial.eval x p = 0}
  have hB_pos : volume B ≠ 0 := by
    rw [MeasureTheory.volume_pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i)))
  have hZ_zero : volume Z = 0 := volume_zeroLocus_eq_zero hp
  have hdiff_ne : B \ Z ≠ ∅ := by
    intro hemp
    have hsub : B ⊆ Z := sdiff_eq_empty.mp hemp
    exact hB_pos (measure_mono_null hsub hZ_zero)
  obtain ⟨x, hxB, hxZ⟩ := ne_empty_iff_nonempty.mp hdiff_ne
  refine ⟨x, fun i ↦ hxB i (mem_univ i), ?_⟩
  simpa [Z] using hxZ

end MvPolynomial
