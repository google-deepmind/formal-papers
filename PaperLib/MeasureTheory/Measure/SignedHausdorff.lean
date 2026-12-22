module

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.MeasureTheory.Measure.BernsteinMoment
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Multivariate and Univariate Signed Hausdorff Moment Theorems

Establishes under standard Lean axioms the multivariate signed Hausdorff moment theorem on the
compact unit hypercube $[0, 1]^n$ (both on `Fin n → unitInterval` and on the ambient box
`Set.Icc (0 : Fin n → ℝ) 1`), the univariate signed Hausdorff moment theorem on `unitInterval` and
`Set.Icc (0 : ℝ) 1`, the exact total-variation norm identities in terms of Bernstein $L^1$ moment
variation sums (`PaperLib.MeasureTheory.Measure.BernsteinMoment`), the multivariate and
univariate Bernstein nonnegativity criteria recovering positive representing measures (bridging
`TauCeti.hausdorffPolyFunctional`, `TauCeti.IsCompletelyMonotoneSeq`, and
`TauCeti.RepresentsHausdorffMoment`), and concrete signed and unbounded non-representability
witnesses.

## Main declarations

- **Polynomial evaluation, Stone–Weierstrass density, and Bernstein bounds**:
  `MeasureTheory.mvPolyToCubeCont`, `MeasureTheory.mvPolyToCubeCont_def`,
  `MeasureTheory.mvPolyToCubeCont_apply`, `MeasureTheory.denseRange_mvPolyToCubeCont`,
  `MeasureTheory.abs_mvRieszFunctional_le_of_mvBernsteinL1Sum_le`,
  `MeasureTheory.mvBernsteinL1Sum_le_of_represents_cube`.
- **Multivariate signed Hausdorff moment theorems**:
  `MeasureTheory.eq_of_forall_integral_monomial_radonSignedMeasure`,
  `MeasureTheory.signed_hausdorff_mv_radonSignedMeasure`,
  `MeasureTheory.norm_radonSignedMeasure_eq_iSup_mvBernsteinL1Sum`,
  `MeasureTheory.signed_hausdorff_mv_cube`, `MeasureTheory.signed_hausdorff_mv_Icc`.
- **Univariate signed Hausdorff moment theorems**:
  `MeasureTheory.eq_of_forall_integral_pow_radonSignedMeasure_unitInterval`,
  `MeasureTheory.signed_hausdorff_radonSignedMeasure_unitInterval`,
  `MeasureTheory.signed_hausdorff_unitInterval`,
  `MeasureTheory.norm_radonSignedMeasure_eq_iSup_bernsteinL1Sum`,
  `MeasureTheory.signed_hausdorff_Icc`.
- **Bernstein nonnegativity criteria, positive Hausdorff bridges, and concrete witnesses**:
  `MeasureTheory.radonSignedMeasure_nonneg_of_mvRieszFunctional_bernstein_nonneg`,
  `MeasureTheory.radonSignedMeasure_nonneg_of_hausdorffPolyFunctional_bernstein_nonneg`,
  `MeasureTheory.hausdorffPolyFunctional_bernstein_nonneg_iff_isCompletelyMonotoneSeq`,
  `MeasureTheory.positive_hausdorff_unitInterval_iff_representsHausdorffMoment`,
  `MeasureTheory.positive_hausdorff_unitInterval`,
  `MeasureTheory.exists_signed_hausdorff_nonpositive_witness`,
  `MeasureTheory.not_signed_hausdorff_geometric_two`.

## References

* Philipp J. di Dio, *Absolutely Continuous Representing Measures of Moment Sequences with an
  Emphasis on the Regularity of the Densities*, arXiv:2411.03145 (2024) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped unitInterval Polynomial

namespace MeasureTheory

/-! ### 1. Multivariate signed Hausdorff moment theorem on $[0, 1]^n$ -/

section MultivariateSignedHausdorff

/-- Continuous-function evaluation of `p : MvPolynomial (Fin n) ℝ` on `Fin n → unitInterval`. -/
def mvPolyToCubeCont {n : ℕ} : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Fin n → unitInterval, ℝ) :=
  MvPolynomial.aeval fun j ↦
    ⟨fun x ↦ (x j : ℝ), continuous_subtypeVal.comp (continuous_apply j)⟩

/-- Definitional unfolding of `MeasureTheory.mvPolyToCubeCont`. -/
theorem mvPolyToCubeCont_def {n : ℕ} :
    mvPolyToCubeCont (n := n) =
      MvPolynomial.aeval fun j ↦
        ⟨fun x ↦ (x j : ℝ), continuous_subtypeVal.comp (continuous_apply j)⟩ := id rfl

/-- Pointwise evaluation of `mvPolyToCubeCont p` on `Fin n → unitInterval`. -/
@[simp, grind =]
theorem mvPolyToCubeCont_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → unitInterval) :
    mvPolyToCubeCont p x = MvPolynomial.eval (fun j ↦ (x j : ℝ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvPolyToCubeCont_def]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.eval_mul, mul_apply, hp, mvPolyToCubeCont_def,
      MvPolynomial.aeval_X, MvPolynomial.eval_X]; rfl

private lemma continuous_cubeMonomial {n : ℕ} (α : Fin n → ℕ) :
    Continuous (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j) := by
  have h := (mvPolyToCubeCont (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ α j)
    |>.continuous)
  have hfn : (⇑(mvPolyToCubeCont
      (∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ α j))) =
      fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j := by
    funext x; simp [mvPolyToCubeCont_apply]
  rwa [hfn] at h

private lemma integrable_cubeMonomial {n : ℕ} (ρ : Measure (Fin n → unitInterval))
    [IsFiniteMeasure ρ] (α : Fin n → ℕ) :
    Integrable (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j) ρ :=
  (continuous_cubeMonomial α).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_unitIntervalPow (ρ : Measure unitInterval) [IsFiniteMeasure ρ] (i : ℕ) :
    Integrable (fun x : unitInterval ↦ (x : ℝ) ^ i) ρ :=
  (continuous_subtypeVal.pow i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Polynomial functions on `Fin n → unitInterval` are uniformly dense in
`C(Fin n → unitInterval, ℝ)`. -/
theorem denseRange_mvPolyToCubeCont (n : ℕ) :
    DenseRange (mvPolyToCubeCont (n := n)) := by
  have hsep : (mvPolyToCubeCont (n := n)).range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    refine ⟨mvPolyToCubeCont (MvPolynomial.X j : MvPolynomial (Fin n) ℝ),
      Set.mem_image_of_mem _ ⟨(MvPolynomial.X j : MvPolynomial (Fin n) ℝ), rfl⟩, ?_⟩
    simpa [mvPolyToCubeCont_apply] using Subtype.coe_ne_coe.mpr hj
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (mvPolyToCubeCont (n := n)).range hsep
  intro f
  have hmem : (f : C(Fin n → unitInterval, ℝ)) ∈
      ((mvPolyToCubeCont (n := n)).range.topologicalClosure : Set C(Fin n → unitInterval, ℝ)) := by
    rw [htop]; trivial
  rwa [Subalgebra.topologicalClosure_coe, AlgHom.coe_range] at hmem

/-- Falling-factorial ratio convergence to the pure power `(k / D)^m` uniformly in `k ≤ D`. -/
private lemma abs_choose_div_choose_sub_div_pow_le {m D k : ℕ} (hmD : m ≤ D) (hkD : k ≤ D) :
    |((k.choose m : ℝ) / (D.choose m : ℝ)) - ((k : ℝ) / (D : ℝ)) ^ m| ≤
      ((m : ℝ) ^ 2) / (D : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmD' : m ≤ D := Nat.le_of_succ_le hmD
    have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos m) hmD)
    have hDsubr : (0 : ℝ) < ((D - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmD)
    have hch_m : (D.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmD').ne'
    have hch_s : (D.choose (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmD).ne'
    have hstep (N : ℕ) :
        (N.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) = (N.choose m : ℝ) * ((N - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N m
    have hratio : ((k.choose (m + 1) : ℝ) / (D.choose (m + 1) : ℝ)) =
        ((k.choose m : ℝ) / (D.choose m : ℝ)) * (((k - m : ℕ) : ℝ) / ((D - m : ℕ) : ℝ)) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcross :
          (k.choose (m + 1) : ℝ) * ((D.choose m : ℝ) * ((D - m : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
            (D.choose (m + 1) : ℝ) * ((k.choose m : ℝ) * ((k - m : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) :=
        calc (k.choose (m + 1) : ℝ) * ((D.choose m : ℝ) * ((D - m : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ)
            = ((k.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
                ((D.choose m : ℝ) * ((D - m : ℕ) : ℝ)) := by ring
          _ = ((k.choose m : ℝ) * ((k - m : ℕ) : ℝ)) *
                ((D.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by rw [hstep k, ← hstep D]
          _ = (D.choose (m + 1) : ℝ) * ((k.choose m : ℝ) * ((k - m : ℕ) : ℝ)) *
                ((m + 1 : ℕ) : ℝ) := by ring
      have hcross' := mul_right_cancel₀ hm1 hcross
      rw [div_mul_div_comm, div_eq_div_iff hch_s (mul_ne_zero hch_m hDsubr.ne')]; linarith
    have hfac_le_one : |((k - m : ℕ) : ℝ) / ((D - m : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hDsubr.le), div_le_one hDsubr]
      exact_mod_cast Nat.sub_le_sub_right hkD m
    have hfactor_diff :
        |(((k - m : ℕ) : ℝ) / ((D - m : ℕ) : ℝ)) - ((k : ℝ) / (D : ℝ))| ≤
          (m : ℝ) / (D : ℝ) := by
      by_cases hmk : m ≤ k
      · have hdiff_eq : (((k - m : ℕ) : ℝ) / ((D - m : ℕ) : ℝ)) - ((k : ℝ) / (D : ℝ)) =
            -((m : ℝ) * ((D : ℝ) - (k : ℝ))) / (((D - m : ℕ) : ℝ) * (D : ℝ)) := by
          rw [div_sub_div _ _ hDsubr.ne' hDr.ne', neg_div, eq_neg_iff_add_eq_zero,
            ← add_div, div_eq_zero_iff]; left
          rw [Nat.cast_sub hmk, Nat.cast_sub hmD']; ring
        rw [hdiff_eq, abs_div, abs_neg,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m)
            (sub_nonneg.mpr (by exact_mod_cast hkD))),
          abs_of_pos (mul_pos hDsubr hDr), div_le_div_iff₀ (mul_pos hDsubr hDr) hDr]
        have hDk_le : (D : ℝ) - (k : ℝ) ≤ ((D - m : ℕ) : ℝ) := by
          rw [Nat.cast_sub hmD']; exact sub_le_sub_left (by exact_mod_cast hmk) (D : ℝ)
        calc (m : ℝ) * ((D : ℝ) - (k : ℝ)) * (D : ℝ)
            ≤ (m : ℝ) * ((D - m : ℕ) : ℝ) * (D : ℝ) := by gcongr
          _ = (m : ℝ) * (((D - m : ℕ) : ℝ) * (D : ℝ)) := by ring
      · have hkm : k < m := Nat.lt_of_not_ge hmk
        rw [Nat.sub_eq_zero_of_le hkm.le, Nat.cast_zero, zero_div, zero_sub, abs_neg,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hDr.le)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hkm.le) hDr.le
    have hsplit : ((k.choose (m + 1) : ℝ) / (D.choose (m + 1) : ℝ)) -
        ((k : ℝ) / (D : ℝ)) ^ (m + 1) =
        (((k.choose m : ℝ) / (D.choose m : ℝ)) - ((k : ℝ) / (D : ℝ)) ^ m) *
          (((k - m : ℕ) : ℝ) / ((D - m : ℕ) : ℝ)) +
        ((k : ℝ) / (D : ℝ)) ^ m *
          ((((k - m : ℕ) : ℝ) / ((D - m : ℕ) : ℝ)) - ((k : ℝ) / (D : ℝ))) := by
      rw [hratio, pow_succ]; ring
    have hkD_pow : |((k : ℝ) / (D : ℝ)) ^ m| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hDr.le)]
      exact pow_le_one₀ (div_nonneg (Nat.cast_nonneg k) hDr.le)
        ((div_le_one hDr).mpr (by exact_mod_cast hkD))
    calc |((k.choose (m + 1) : ℝ) / (D.choose (m + 1) : ℝ)) - ((k : ℝ) / (D : ℝ)) ^ (m + 1)|
        ≤ |((k.choose m : ℝ) / (D.choose m : ℝ)) - ((k : ℝ) / (D : ℝ)) ^ m| *
              |((k - m : ℕ) : ℝ) / ((D - m : ℕ) : ℝ)| +
            |((k : ℝ) / (D : ℝ)) ^ m| *
              |(((k - m : ℕ) : ℝ) / ((D - m : ℕ) : ℝ)) - ((k : ℝ) / (D : ℝ))| := by
            rw [hsplit, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (((m : ℝ) ^ 2) / (D : ℝ)) * 1 + 1 * ((m : ℝ) / (D : ℝ)) := by
            gcongr; exact ih hmD'
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ 2) / (D : ℝ) := by
            rw [mul_one, one_mul, ← add_div]
            refine div_le_div_of_nonneg_right ?_ hDr.le
            push_cast; nlinarith

/-- Product difference bound when factors lie in `[-1, 1]`. -/
private lemma abs_prod_sub_prod_le {n : ℕ} (u v : Fin n → ℝ)
    (hu : ∀ j, |u j| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    |(∏ j : Fin n, u j) - ∏ j : Fin n, v j| ≤ ∑ j : Fin n, |u j - v j| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit : u 0 * (∏ j : Fin n, u j.succ) - v 0 * (∏ j : Fin n, v j.succ) =
        (u 0 - v 0) * (∏ j : Fin n, u j.succ) +
          v 0 * ((∏ j : Fin n, u j.succ) - ∏ j : Fin n, v j.succ) := by ring
    have hprod_u : |∏ j : Fin n, u j.succ| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hu j.succ)
    calc |u 0 * (∏ j : Fin n, u j.succ) - v 0 * (∏ j : Fin n, v j.succ)|
        ≤ |u 0 - v 0| * |∏ j : Fin n, u j.succ| +
            |v 0| * |(∏ j : Fin n, u j.succ) - ∏ j : Fin n, v j.succ| := by
            rw [hsplit, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |u 0 - v 0| * 1 + 1 * ∑ j : Fin n, |u j.succ - v j.succ| := by
            gcongr
            · exact hv 0
            · exact ih (fun j ↦ u j.succ) (fun j ↦ v j.succ)
                (fun j ↦ hu j.succ) (fun j ↦ hv j.succ)
      _ = |u 0 - v 0| + ∑ j : Fin n, |u j.succ - v j.succ| := by ring

/-- Uniform-degree-`D` Bernstein expansion of `p : MvPolynomial (Fin n) ℝ` with explicit `O(1 / D)`
grid-point deviation bound on its Bernstein coefficients. -/
private lemma exists_mvBernsteinPoly_expansion_with_grid_bound {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    ∃ (M : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ D : ℕ, max M 1 ≤ D →
      ∃ b : ((j : Fin n) → Fin (D + 1)) → ℝ,
        p = (∑ i : (j : Fin n) → Fin (D + 1),
          MvPolynomial.C (b i) * mvBernsteinPoly (fun _ ↦ D) i) ∧
        ∀ i : (j : Fin n) → Fin (D + 1),
          |b i - mvPolyToCubeCont p (fun j ↦ bernstein.z (i j))| ≤ K / (D : ℝ) := by
  let M : ℕ := p.support.sup fun α ↦ Finset.univ.sup fun j : Fin n ↦ α j
  have hdeg : ∀ α ∈ p.support, ∀ j : Fin n, α j ≤ M := fun α hα j ↦
    (Finset.le_sup (Finset.mem_univ j)).trans (Finset.le_sup (f := fun β : Fin n →₀ ℕ ↦
      Finset.univ.sup fun i : Fin n ↦ β i) hα)
  let K : ℝ := ∑ α ∈ p.support, |p.coeff α| * ((n : ℝ) * ((M : ℝ) ^ 2))
  refine ⟨M, K, Finset.sum_nonneg fun _ _ ↦ by positivity, fun D hD ↦ ?_⟩
  have hMD : M ≤ D := (le_max_left M 1).trans hD
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr ((le_max_right M 1).trans hD)
  let a : ((j : Fin n) → Fin (D + 1)) → ℝ := fun ν ↦
    p.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ (ν j : ℕ))
  let g : ((j : Fin n) → Fin (D + 1)) → (Fin n →₀ ℕ) :=
    fun ν ↦ Finsupp.equivFunOnFinite.symm fun j ↦ (ν j : ℕ)
  have hsub : p.support ⊆ Finset.univ.image g := fun α hα ↦
    Finset.mem_image.mpr ⟨fun j ↦ ⟨α j, Nat.lt_succ_of_le ((hdeg α hα j).trans hMD)⟩,
      Finset.mem_univ _, by ext j; simp [g]⟩
  have hginj : Set.InjOn g (Finset.univ : Finset ((j : Fin n) → Fin (D + 1))) :=
    fun ν₁ _ ν₂ _ h ↦ by ext j; simpa [g] using congrArg (fun β : Fin n →₀ ℕ ↦ β j) h
  have hp_eq : p = ∑ ν : (j : Fin n) → Fin (D + 1),
      MvPolynomial.C (a ν) * ∏ j : Fin n, MvPolynomial.X j ^ (ν j : ℕ) := by
    conv_lhs => rw [p.as_sum]
    rw [Finset.sum_subset hsub (fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]), Finset.sum_image hginj]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [MvPolynomial.prod_X_pow, MvPolynomial.C_mul_monomial, mul_one]; congr 2
    ext j; simp [g, Finsupp.indicator]
  let b : ((j : Fin n) → Fin (D + 1)) → ℝ := fun i ↦
    ∑ ν ∈ Finset.univ.filter (· ≤ i),
      a ν * ∏ j : Fin n, (((i j : ℕ).choose (ν j : ℕ) : ℝ) / (D.choose (ν j : ℕ) : ℝ))
  refine ⟨b, hp_eq.trans (sum_monomial_eq_sum_mvBernsteinPoly (fun _ ↦ D) a), fun i ↦ ?_⟩
  have hb_unfilter : b i = ∑ ν : (j : Fin n) → Fin (D + 1),
      a ν * ∏ j : Fin n, (((i j : ℕ).choose (ν j : ℕ) : ℝ) / (D.choose (ν j : ℕ) : ℝ)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ν _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.le_def, not_forall, not_le] at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Nat.choose_eq_zero_of_lt hj₀]), mul_zero]
  have heval_i : mvPolyToCubeCont p (fun j ↦ bernstein.z (i j)) =
      ∑ ν : (j : Fin n) → Fin (D + 1),
        a ν * ∏ j : Fin n, ((i j : ℝ) / (D : ℝ)) ^ (ν j : ℕ) := by
    rw [mvPolyToCubeCont_apply]; conv_lhs => rw [hp_eq]
    simp [bernstein.z]
  rw [hb_unfilter, heval_i, ← Finset.sum_sub_distrib]
  have hsum_eq :
      (∑ ν : (j : Fin n) → Fin (D + 1),
        (a ν * (∏ j : Fin n, (((i j : ℕ).choose (ν j : ℕ) : ℝ) / (D.choose (ν j : ℕ) : ℝ))) -
          a ν * ∏ j : Fin n, ((i j : ℝ) / (D : ℝ)) ^ (ν j : ℕ))) =
      ∑ α ∈ p.support, p.coeff α *
        ((∏ j : Fin n, (((i j : ℕ).choose (α j) : ℝ) / (D.choose (α j) : ℝ))) -
          ∏ j : Fin n, ((i j : ℝ) / (D : ℝ)) ^ (α j)) := by
    symm
    rw [Finset.sum_subset hsub (fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]), Finset.sum_image hginj]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hgν : ∀ j : Fin n, g ν j = (ν j : ℕ) := fun j ↦ by simp [g]
    simp_rw [hgν]; exact mul_sub (a ν) _ _
  rw [hsum_eq, show K / (D : ℝ) = ∑ α ∈ p.support,
      (|p.coeff α| * ((n : ℝ) * ((M : ℝ) ^ 2))) / (D : ℝ) from Finset.sum_div ..]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
  rw [abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hαD : ∀ j : Fin n, α j ≤ D := fun j ↦ (hdeg α hα j).trans hMD
  have hiD : ∀ j : Fin n, (i j : ℕ) ≤ D := fun j ↦ Nat.le_of_lt_succ (i j).isLt
  have hu1 : ∀ j : Fin n, |(((i j : ℕ).choose (α j) : ℝ) / (D.choose (α j) : ℝ))| ≤ 1 :=
    fun j ↦ by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        div_le_one (Nat.cast_pos.mpr (Nat.choose_pos (hαD j)))]
      exact_mod_cast Nat.choose_le_choose (α j) (hiD j)
  have hv1 : ∀ j : Fin n, |((i j : ℝ) / (D : ℝ)) ^ (α j)| ≤ 1 := fun j ↦ by
    rw [abs_pow, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hDpos.le)]
    exact pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) hDpos.le)
      ((div_le_one hDpos).mpr (by exact_mod_cast hiD j))
  calc |(∏ j : Fin n, (((i j : ℕ).choose (α j) : ℝ) / (D.choose (α j) : ℝ))) -
          ∏ j : Fin n, ((i j : ℝ) / (D : ℝ)) ^ (α j)|
      ≤ ∑ j : Fin n,
          |(((i j : ℕ).choose (α j) : ℝ) / (D.choose (α j) : ℝ)) -
            ((i j : ℝ) / (D : ℝ)) ^ (α j)| := abs_prod_sub_prod_le _ _ hu1 hv1
    _ ≤ ∑ _j : Fin n, ((M : ℝ) ^ 2) / (D : ℝ) := Finset.sum_le_sum fun j _ ↦
        (abs_choose_div_choose_sub_div_pow_le (hαD j) (hiD j)).trans
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdeg α hα j) 2) hDpos.le)
    _ = ((n : ℝ) * ((M : ℝ) ^ 2)) / (D : ℝ) := by simp [mul_div_assoc]

/-- Key sup-norm bound: if `mvBernsteinL1Sum s d ≤ C` for all `d`, then for every polynomial `p`,
`|mvRieszFunctional s p| ≤ C * ‖mvPolyToCubeCont p‖`. -/
theorem abs_mvRieszFunctional_le_of_mvBernsteinL1Sum_le {n : ℕ} {s : (Fin n → ℕ) → ℝ} {C : ℝ}
    (hB : ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d ≤ C) (p : MvPolynomial (Fin n) ℝ) :
    |mvRieszFunctional s p| ≤ C * ‖mvPolyToCubeCont p‖ := by
  obtain ⟨M, K, hK0, hexp⟩ := exists_mvBernsteinPoly_expansion_with_grid_bound p
  suffices hlim : ∀ D : ℕ, max M 1 ≤ D →
      |mvRieszFunctional s p| ≤ C * (‖mvPolyToCubeCont p‖ + K / (D : ℝ)) by
    have htend : Tendsto (fun D : ℕ ↦ C * (‖mvPolyToCubeCont p‖ + K / (D : ℝ))) atTop
        (𝓝 (C * (‖mvPolyToCubeCont p‖ + 0))) :=
      Filter.Tendsto.const_mul C
        (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat K))
    rw [add_zero] at htend
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨max M 1, hlim⟩)
  intro D hD
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr ((le_max_right M 1).trans hD)
  obtain ⟨b, hp_bern, hgrid⟩ := hexp D hD
  have hb_bound (i : (j : Fin n) → Fin (D + 1)) :
      |b i| ≤ ‖mvPolyToCubeCont p‖ + K / (D : ℝ) := by
    have heval_le : |mvPolyToCubeCont p (fun j ↦ bernstein.z (i j))| ≤ ‖mvPolyToCubeCont p‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (mvPolyToCubeCont p) _
    calc |b i| = |(b i - mvPolyToCubeCont p (fun j ↦ bernstein.z (i j))) +
            mvPolyToCubeCont p (fun j ↦ bernstein.z (i j))| := by ring_nf
      _ ≤ |b i - mvPolyToCubeCont p (fun j ↦ bernstein.z (i j))| +
            |mvPolyToCubeCont p (fun j ↦ bernstein.z (i j))| := abs_add_le _ _
      _ ≤ ‖mvPolyToCubeCont p‖ + K / (D : ℝ) := by linarith [hgrid i]
  have hriesz_bern : mvRieszFunctional s p =
      ∑ i : (j : Fin n) → Fin (D + 1),
        b i * mvRieszFunctional s (mvBernsteinPoly (fun _ ↦ D) i) := by
    conv_lhs => rw [hp_bern]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  calc |mvRieszFunctional s p|
      ≤ ∑ i : (j : Fin n) → Fin (D + 1),
          |b i| * |mvRieszFunctional s (mvBernsteinPoly (fun _ ↦ D) i)| := by
          rw [hriesz_bern]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ (‖mvPolyToCubeCont p‖ + K / (D : ℝ)) * mvBernsteinL1Sum s (fun _ ↦ D) := by
          rw [mvBernsteinL1Sum_def, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hb_bound i) (abs_nonneg _)
    _ ≤ (‖mvPolyToCubeCont p‖ + K / (D : ℝ)) * C :=
          mul_le_mul_of_nonneg_left (hB _)
            (add_nonneg (norm_nonneg _) (div_nonneg hK0 hDpos.le))
    _ = C * (‖mvPolyToCubeCont p‖ + K / (D : ℝ)) := mul_comm _ _

/-- **Multivariate Bernstein $L^1$ bound for signed moments on `[0, 1]^n`**: for any two finite
measures `μ₁, μ₂` on `Fin n → unitInterval` and their signed moment sequence `s`,
`mvBernsteinL1Sum s d ≤ μ₁.real Set.univ + μ₂.real Set.univ` for every multi-degree `d`. -/
theorem mvBernsteinL1Sum_le_of_represents_cube {n : ℕ}
    {μ₁ μ₂ : Measure (Fin n → unitInterval)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {s : (Fin n → ℕ) → ℝ}
    (hs : ∀ α : Fin n → ℕ,
      s α = (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ₁) -
        ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ₂)
    (d : Fin n → ℕ) :
    mvBernsteinL1Sum s d ≤ μ₁.real Set.univ + μ₂.real Set.univ := by
  have hint_bern (ρ : Measure (Fin n → unitInterval)) [IsFiniteMeasure ρ]
      (k : (j : Fin n) → Fin (d j + 1)) :
      Integrable (fun x : Fin n → unitInterval ↦
        Polynomial.mvBernsteinBasis d k (fun j ↦ (x j : ℝ))) ρ := by
    have hcont := (mvPolyToCubeCont (mvBernsteinPoly d k)).continuous
    have hfn : (⇑(mvPolyToCubeCont (mvBernsteinPoly d k))) = fun x : Fin n → unitInterval ↦
        Polynomial.mvBernsteinBasis d k (fun j ↦ (x j : ℝ)) := by
      funext x; rw [mvPolyToCubeCont_apply, eval_mvBernsteinPoly]
    rw [hfn] at hcont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let s₁ : (Fin n → ℕ) → ℝ := fun α ↦ ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ₁
  let s₂ : (Fin n → ℕ) → ℝ := fun α ↦ ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ₂
  rw [show s = s₁ - s₂ from funext hs, mvBernsteinL1Sum_def]
  have hnonneg (x : Fin n → unitInterval) (k : (j : Fin n) → Fin (d j + 1)) :
      0 ≤ Polynomial.mvBernsteinBasis d k (fun j ↦ (x j : ℝ)) :=
    Polynomial.mvBernsteinBasis_nonneg k fun j ↦ ⟨(x j).property.1, (x j).property.2⟩
  have hterm (ρ : Measure (Fin n → unitInterval)) [IsFiniteMeasure ρ] :
      (∑ k : (j : Fin n) → Fin (d j + 1),
        |mvRieszFunctional (fun α ↦ ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂ρ)
          (mvBernsteinPoly d k)|) = ρ.real Set.univ := by
    calc (∑ k : (j : Fin n) → Fin (d j + 1),
            |mvRieszFunctional (fun α ↦ ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂ρ)
              (mvBernsteinPoly d k)|)
        = ∑ k : (j : Fin n) → Fin (d j + 1),
            ∫ x, Polynomial.mvBernsteinBasis d k (fun j ↦ (x j : ℝ)) ∂ρ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mvRieszFunctional_integral_eq (integrable_cubeMonomial ρ) (fun _ ↦ rfl)]
            simp_rw [eval_mvBernsteinPoly]
            exact abs_of_nonneg (integral_nonneg fun x ↦ hnonneg x k)
      _ = ∫ x, (∑ k : (j : Fin n) → Fin (d j + 1),
            Polynomial.mvBernsteinBasis d k (fun j ↦ (x j : ℝ))) ∂ρ :=
            (integral_finsetSum _ fun k _ ↦ hint_bern ρ k).symm
      _ = ρ.real Set.univ := by
            simp_rw [Polynomial.sum_mvBernsteinBasis, integral_const, smul_eq_mul, mul_one]
  calc ∑ k : (j : Fin n) → Fin (d j + 1),
          |mvRieszFunctional (s₁ - s₂) (mvBernsteinPoly d k)|
      ≤ ∑ k : (j : Fin n) → Fin (d j + 1),
          (|mvRieszFunctional s₁ (mvBernsteinPoly d k)| +
            |mvRieszFunctional s₂ (mvBernsteinPoly d k)|) :=
          Finset.sum_le_sum fun k _ ↦ by rw [mvRieszFunctional_sub_seq]; exact abs_sub _ _
    _ = μ₁.real Set.univ + μ₂.real Set.univ := by
          rw [Finset.sum_add_distrib, hterm μ₁, hterm μ₂]

private lemma dual_mvPolyToCubeCont_eq_mvRieszFunctional {n : ℕ}
    (τ : RadonSignedMeasure (Fin n → unitInterval)) {s : (Fin n → ℕ) → ℝ}
    (hτ : ∀ α : Fin n → ℕ, s α =
      (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂τ.toSignedMeasure.toJordanDecomposition.posPart) -
        ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂τ.toSignedMeasure.toJordanDecomposition.negPart)
    (p : MvPolynomial (Fin n) ℝ) :
    signedRieszMarkovEquiv.symm τ (mvPolyToCubeCont p) = mvRieszFunctional s p := by
  let sp : (Fin n → ℕ) → ℝ := fun α ↦
    ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂τ.toSignedMeasure.toJordanDecomposition.posPart
  let sn : (Fin n → ℕ) → ℝ := fun α ↦
    ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂τ.toSignedMeasure.toJordanDecomposition.negPart
  rw [signedRieszMarkovEquiv_symm_apply_apply, show s = sp - sn from funext hτ,
    mvRieszFunctional_sub_seq,
    mvRieszFunctional_integral_eq (integrable_cubeMonomial _) (fun _ ↦ rfl),
    mvRieszFunctional_integral_eq (integrable_cubeMonomial _) (fun _ ↦ rfl)]
  simp_rw [mvPolyToCubeCont_apply]

/-- Uniqueness of a `RadonSignedMeasure` on `Fin n → unitInterval` with prescribed mixed moments. -/
theorem eq_of_forall_integral_monomial_radonSignedMeasure {n : ℕ}
    {μ ν : RadonSignedMeasure (Fin n → unitInterval)}
    (hmom : ∀ α : Fin n → ℕ,
      (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
          ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ.toSignedMeasure.toJordanDecomposition.negPart) =
        (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂ν.toSignedMeasure.toJordanDecomposition.posPart -
          ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂ν.toSignedMeasure.toJordanDecomposition.negPart)) :
    μ = ν := by
  apply (signedRieszMarkovEquiv (K := Fin n → unitInterval)).symm.injective
  let s : (Fin n → ℕ) → ℝ := fun α ↦
    (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ.toSignedMeasure.toJordanDecomposition.posPart) -
      ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ.toSignedMeasure.toJordanDecomposition.negPart
  have heq_poly (p : MvPolynomial (Fin n) ℝ) :
      signedRieszMarkovEquiv.symm μ (mvPolyToCubeCont p) =
        signedRieszMarkovEquiv.symm ν (mvPolyToCubeCont p) := by
    rw [dual_mvPolyToCubeCont_eq_mvRieszFunctional μ (s := s) (fun _ ↦ rfl),
      dual_mvPolyToCubeCont_eq_mvRieszFunctional ν (s := s) (fun α ↦ hmom α)]
  ext f
  exact (denseRange_mvPolyToCubeCont n).equalizer
    (signedRieszMarkovEquiv.symm μ).continuous
    (signedRieszMarkovEquiv.symm ν).continuous
    (funext heq_poly) |> congrFun <| f

/-- **Multivariate Signed Hausdorff Moment Theorem (`RadonSignedMeasure` unique-existence form)**:
a multi-indexed sequence `s : (Fin n → ℕ) → ℝ` is represented by a (necessarily unique)
`RadonSignedMeasure (Fin n → unitInterval)` if and only if its Bernstein $L^1$ variation sums
`mvBernsteinL1Sum s d` are uniformly bounded above by a positive constant `C`. -/
theorem signed_hausdorff_mv_radonSignedMeasure {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    (∃! μ : RadonSignedMeasure (Fin n → unitInterval), ∀ α : Fin n → ℕ,
      s α = ∫ᵛ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d < C) := by
  have hint_sm (τ : SignedMeasure (Fin n → unitInterval)) (α : Fin n → ℕ) :
      τ.Integrable (fun x : Fin n → unitInterval ↦ ∏ j : Fin n, (x j : ℝ) ^ α j) :=
    integrable_cubeMonomial τ.variation α
  constructor
  · rintro ⟨μ, hμ, -⟩
    have hsplit : ∀ α : Fin n → ℕ,
        s α = (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
            ∂μ.toSignedMeasure.toJordanDecomposition.posPart) -
          ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
            ∂μ.toSignedMeasure.toJordanDecomposition.negPart := fun α ↦ by
      rw [hμ α]
      exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
        μ.toSignedMeasure (hint_sm μ.toSignedMeasure α)
    refine ⟨μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
        μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ + 1, ?_, fun d ↦ ?_⟩
    · linarith [measureReal_nonneg (μ := μ.toSignedMeasure.toJordanDecomposition.posPart)
        (s := Set.univ),
        measureReal_nonneg (μ := μ.toSignedMeasure.toJordanDecomposition.negPart) (s := Set.univ)]
    · linarith [mvBernsteinL1Sum_le_of_represents_cube hsplit d]
  · rintro ⟨C, _, hB⟩
    have hnorm : ∀ p : MvPolynomial (Fin n) ℝ,
        ‖mvRieszFunctional s p‖ ≤ C * ‖mvPolyToCubeCont.toLinearMap p‖ := fun p ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mvRieszFunctional_le_of_mvBernsteinL1Sum_le (fun d ↦ (hB d).le) p
    have hdense : DenseRange (mvPolyToCubeCont (n := n)).toLinearMap :=
      denseRange_mvPolyToCubeCont n
    let Λ : StrongDual ℝ C(Fin n → unitInterval, ℝ) :=
      (mvRieszFunctional s).extendOfNorm (mvPolyToCubeCont (n := n)).toLinearMap
    have hΛ_eq (p : MvPolynomial (Fin n) ℝ) :
        Λ (mvPolyToCubeCont p) = mvRieszFunctional s p :=
      LinearMap.extendOfNorm_eq hdense ⟨C, hnorm⟩ p
    let μ : RadonSignedMeasure (Fin n → unitInterval) := signedRieszMarkovEquiv Λ
    have hμ_mom (α : Fin n → ℕ) :
        s α = ∫ᵛ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
      let pα : MvPolynomial (Fin n) ℝ := ∏ j : Fin n, MvPolynomial.X j ^ α j
      have hpα_eval (x : Fin n → unitInterval) :
          mvPolyToCubeCont pα x = ∏ j : Fin n, (x j : ℝ) ^ α j := by
        simp [pα, mvPolyToCubeCont_apply]
      calc s α = mvRieszFunctional s pα := (mvRieszFunctional_prod_X_pow s α).symm
        _ = Λ (mvPolyToCubeCont pα) := (hΛ_eq pα).symm
        _ = (∫ x, mvPolyToCubeCont pα x ∂μ.toSignedMeasure.toJordanDecomposition.posPart) -
              ∫ x, mvPolyToCubeCont pα x ∂μ.toSignedMeasure.toJordanDecomposition.negPart :=
              signedRieszMarkovEquiv_apply_integral Λ (mvPolyToCubeCont pα)
        _ = (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
              ∂μ.toSignedMeasure.toJordanDecomposition.posPart) -
            ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
              ∂μ.toSignedMeasure.toJordanDecomposition.negPart := by simp_rw [hpα_eval]
        _ = ∫ᵛ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
              ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] :=
              (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
                μ.toSignedMeasure (hint_sm μ.toSignedMeasure α)).symm
    refine ⟨μ, hμ_mom, fun ν hν ↦ eq_of_forall_integral_monomial_radonSignedMeasure fun α ↦ ?_⟩
    rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
          ν.toSignedMeasure (hint_sm ν.toSignedMeasure α),
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
          μ.toSignedMeasure (hint_sm μ.toSignedMeasure α),
      ← hν α, ← hμ_mom α]

/-- **Total-variation norm identity (`‖μ‖_TV = ⨆ d, mvBernsteinL1Sum s d`)**: for any
`μ : RadonSignedMeasure (Fin n → unitInterval)` representing `s`, the total-variation norm of `μ`
equals the supremum of its multivariate Bernstein $\ell^1$ variations over all `d : Fin n → ℕ`. -/
theorem norm_radonSignedMeasure_eq_iSup_mvBernsteinL1Sum {n : ℕ}
    {s : (Fin n → ℕ) → ℝ} {μ : RadonSignedMeasure (Fin n → unitInterval)}
    (hμ : ∀ α : Fin n → ℕ, s α = ∫ᵛ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) :
    ‖μ‖ = ⨆ d : Fin n → ℕ, mvBernsteinL1Sum s d := by
  have hsplit : ∀ α : Fin n → ℕ,
      s α = (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
          ∂μ.toSignedMeasure.toJordanDecomposition.posPart) -
        ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
          ∂μ.toSignedMeasure.toJordanDecomposition.negPart := fun α ↦ by
    rw [hμ α]
    exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
      (integrable_cubeMonomial μ.toSignedMeasure.variation α)
  have hnorm_sum : μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
      μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ = ‖μ‖ := by
    rw [← measureReal_add_apply, ← SignedMeasure.totalVariation,
      ← SignedMeasure.radonNorm_def, RadonSignedMeasure.norm_def]
  have hle_norm : ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d ≤ ‖μ‖ := fun d ↦
    hnorm_sum ▸ mvBernsteinL1Sum_le_of_represents_cube hsplit d
  have hbdd : BddAbove (Set.range (mvBernsteinL1Sum s)) :=
    ⟨‖μ‖, by rintro _ ⟨d, rfl⟩; exact hle_norm d⟩
  refine le_antisymm ?_ (ciSup_le hle_norm)
  let M : ℝ := ⨆ d : Fin n → ℕ, mvBernsteinL1Sum s d
  have hM0 : 0 ≤ M := (mvBernsteinL1Sum_nonneg s 0).trans (le_ciSup hbdd 0)
  have hpoly_le : ∀ p : MvPolynomial (Fin n) ℝ,
      ‖signedRieszMarkovEquiv.symm μ (mvPolyToCubeCont p)‖ ≤ M * ‖mvPolyToCubeCont p‖ :=
    fun p ↦ by
      rw [Real.norm_eq_abs, dual_mvPolyToCubeCont_eq_mvRieszFunctional μ hsplit p]
      exact abs_mvRieszFunctional_le_of_mvBernsteinL1Sum_le (fun d ↦ le_ciSup hbdd d) p
  have hcont_le : ∀ f : C(Fin n → unitInterval, ℝ),
      ‖signedRieszMarkovEquiv.symm μ f‖ ≤ M * ‖f‖ :=
    (denseRange_mvPolyToCubeCont n).induction (fun _ ⟨p, hp⟩ ↦ hp ▸ hpoly_le p)
      (isClosed_le (by fun_prop) (by fun_prop))
  rw [← (signedRieszMarkovEquiv (K := Fin n → unitInterval)).symm.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ hM0 hcont_le

/-- **Multivariate Signed Hausdorff Moment Theorem (two-regular-measure form on `[0, 1]^n`)**:
`s : (Fin n → ℕ) → ℝ` is the difference of the mixed moment sequences of two finite regular Borel
measures on `Fin n → unitInterval` if and only if `mvBernsteinL1Sum s d < C` uniformly in `d`. -/
theorem signed_hausdorff_mv_cube {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    (∃ μ₁ μ₂ : Measure (Fin n → unitInterval),
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        ∀ α : Fin n → ℕ, s α = (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ₁) -
          ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ₂) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d < C) := by
  constructor
  · rintro ⟨μ₁, μ₂, hfin₁, hfin₂, -, -, hs⟩
    refine ⟨μ₁.real Set.univ + μ₂.real Set.univ + 1, ?_, fun d ↦ ?_⟩
    · linarith [measureReal_nonneg (μ := μ₁) (s := Set.univ),
        measureReal_nonneg (μ := μ₂) (s := Set.univ)]
    · linarith [mvBernsteinL1Sum_le_of_represents_cube hs d]
  · intro hB
    obtain ⟨μ, hμ, -⟩ := (signed_hausdorff_mv_radonSignedMeasure s).mpr hB
    refine ⟨μ.toSignedMeasure.toJordanDecomposition.posPart,
      μ.toSignedMeasure.toJordanDecomposition.negPart,
      inferInstance, inferInstance, inferInstance, inferInstance, fun α ↦ ?_⟩
    rw [hμ α]
    exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
      (integrable_cubeMonomial μ.toSignedMeasure.variation α)

/-- Canonical topological embedding `(Fin n → unitInterval) → (Fin n → ℝ)` onto
`Set.Icc (0 : Fin n → ℝ) 1`. -/
private lemma isClosedEmbedding_cubeToAmbient (n : ℕ) :
    Topology.IsClosedEmbedding (fun (x : Fin n → unitInterval) (j : Fin n) ↦ (x j : ℝ)) := by
  let emb : (Fin n → unitInterval) ≃ₜ Set.Icc (0 : Fin n → ℝ) 1 :=
    { toFun := fun x ↦ ⟨fun j ↦ (x j : ℝ), ⟨fun j ↦ (x j).property.1, fun j ↦ (x j).property.2⟩⟩
      invFun := fun y j ↦ ⟨y.val j, y.property.1 j, y.property.2 j⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun j ↦ continuous_subtypeVal.comp (continuous_apply j)) _
      continuous_invFun := continuous_pi fun j ↦ Continuous.subtype_mk
        ((continuous_apply j).comp continuous_subtypeVal) _ }
  exact isClosed_Icc.isClosedEmbedding_subtypeVal.comp emb.isClosedEmbedding

private lemma exists_regular_supported_iff_of_isClosedEmbedding
    {K Y ι_idx : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ι : K → Y} {S : Set Y}
    (hce : Topology.IsClosedEmbedding ι) (hrange : Set.range ι = S) (hSc : IsClosed S)
    (g : ι_idx → Y → ℝ) (s : ι_idx → ℝ) :
    (∃ μ₁ μ₂ : Measure Y, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        μ₁ Sᶜ = 0 ∧ μ₂ Sᶜ = 0 ∧
        ∀ a : ι_idx, s a = (∫ y in S, g a y ∂μ₁) - ∫ y in S, g a y ∂μ₂) ↔
      (∃ ν₁ ν₂ : Measure K, IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧ ν₁.Regular ∧ ν₂.Regular ∧
        ∀ a : ι_idx, s a = (∫ x : K, g a (ι x) ∂ν₁) - ∫ x : K, g a (ι x) ∂ν₂) := by
  have hme : MeasurableEmbedding ι := hce.measurableEmbedding
  constructor
  · rintro ⟨μ₁, μ₂, hfin₁, hfin₂, -, -, -, -, hs⟩
    have hνfin (ρ : Measure Y) [IsFiniteMeasure ρ] : IsFiniteMeasure (Measure.comap ι ρ) :=
      ⟨by rw [hme.comap_apply, Set.image_univ, hrange]; exact measure_lt_top ρ _⟩
    have := hνfin μ₁; have := hνfin μ₂
    refine ⟨Measure.comap ι μ₁, Measure.comap ι μ₂,
      inferInstance, inferInstance, inferInstance, inferInstance, fun a ↦ ?_⟩
    rw [hs a, ← hrange, ← hme.map_comap, ← hme.map_comap, hme.integral_map, hme.integral_map]
  · rintro ⟨ν₁, ν₂, hfin₁, hfin₂, -, -, hs⟩
    have hreg (ν : Measure K) [IsFiniteMeasure ν] : (Measure.map ι ν).Regular := by
      have := Measure.InnerRegularCompactLTTop.map_of_continuous (μ := ν) hce.continuous
      infer_instance
    have hsupp (ν : Measure K) : Measure.map ι ν Sᶜ = 0 := by
      rw [Measure.map_apply hce.continuous.measurable hSc.measurableSet.compl,
        ← hrange, Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty]
    refine ⟨Measure.map ι ν₁, Measure.map ι ν₂, inferInstance, inferInstance,
      hreg ν₁, hreg ν₂, hsupp ν₁, hsupp ν₂, fun a ↦ ?_⟩
    rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hsupp ν₁)),
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hsupp ν₂)),
      hme.integral_map, hme.integral_map, hs a]

/-- **Multivariate Signed Hausdorff Moment Theorem (ambient `[0, 1]^n ⊆ ℝ^n` form)**:
`s : (Fin n → ℕ) → ℝ` is represented on `Set.Icc (0 : Fin n → ℝ) 1` by two finite regular Borel
measures supported on `Set.Icc (0 : Fin n → ℝ) 1` if and only if `mvBernsteinL1Sum s d < C`
uniformly in `d`. -/
theorem signed_hausdorff_mv_Icc {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    (∃ μ₁ μ₂ : Measure (Fin n → ℝ),
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        μ₁ (Set.Icc (0 : Fin n → ℝ) 1)ᶜ = 0 ∧ μ₂ (Set.Icc (0 : Fin n → ℝ) 1)ᶜ = 0 ∧
        ∀ α : Fin n → ℕ,
          s α = (∫ x in Set.Icc (0 : Fin n → ℝ) 1, (∏ j : Fin n, x j ^ α j) ∂μ₁) -
            ∫ x in Set.Icc (0 : Fin n → ℝ) 1, (∏ j : Fin n, x j ^ α j) ∂μ₂) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ, mvBernsteinL1Sum s d < C) := by
  have hrange : Set.range (fun (x : Fin n → unitInterval) (j : Fin n) ↦ (x j : ℝ)) =
      Set.Icc (0 : Fin n → ℝ) 1 := by
    ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨fun j ↦ (x j).property.1, fun j ↦ (x j).property.2⟩,
      fun hy ↦ ⟨fun j ↦ ⟨y j, hy.1 j, hy.2 j⟩, rfl⟩⟩
  exact (exists_regular_supported_iff_of_isClosedEmbedding (isClosedEmbedding_cubeToAmbient n)
    hrange isClosed_Icc (fun α x ↦ ∏ j : Fin n, x j ^ α j) s).trans (signed_hausdorff_mv_cube s)

end MultivariateSignedHausdorff

/-! ### 2. Univariate signed Hausdorff moment theorem on `[0, 1]` -/

section UnivariateSignedHausdorff

private def pullUnitIntervalToFin1 (ν : RadonSignedMeasure unitInterval) :
    RadonSignedMeasure (Fin 1 → unitInterval) :=
  let e := Homeomorph.funUnique (Fin 1) unitInterval
  RadonSignedMeasure.ofMeasure
      (Measure.map e.symm ν.toSignedMeasure.toJordanDecomposition.posPart) -
    RadonSignedMeasure.ofMeasure
      (Measure.map e.symm ν.toSignedMeasure.toJordanDecomposition.negPart)

private def pushFin1ToUnitInterval (μ : RadonSignedMeasure (Fin 1 → unitInterval)) :
    RadonSignedMeasure unitInterval :=
  let e := Homeomorph.funUnique (Fin 1) unitInterval
  RadonSignedMeasure.ofMeasure (Measure.map e μ.toSignedMeasure.toJordanDecomposition.posPart) -
    RadonSignedMeasure.ofMeasure (Measure.map e μ.toSignedMeasure.toJordanDecomposition.negPart)

private lemma pullUnitIntervalToFin1_integral (ν : RadonSignedMeasure unitInterval)
    (α : Fin 1 → ℕ) :
    ∫ᵛ y, (∏ j : Fin 1, (y j : ℝ) ^ α j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; (pullUnitIntervalToFin1 ν).toSignedMeasure] =
      ∫ᵛ x, (x : ℝ) ^ (α 0) ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] := by
  let e := Homeomorph.funUnique (Fin 1) unitInterval
  have hme_symm : MeasurableEmbedding e.symm := e.symm.measurableEmbedding
  change ∫ᵛ y, (∏ j : Fin 1, (y j : ℝ) ^ α j) ∂[ContinuousLinearMap.mul ℝ ℝ;
      (Measure.map e.symm ν.toSignedMeasure.toJordanDecomposition.posPart).toSignedMeasure -
        (Measure.map e.symm ν.toSignedMeasure.toJordanDecomposition.negPart).toSignedMeasure] = _
  rw [VectorMeasure.integral_mul_toSignedMeasure_sub
      (integrable_cubeMonomial _ α) (integrable_cubeMonomial _ α),
    hme_symm.integral_map, hme_symm.integral_map,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
      ν.toSignedMeasure (integrable_unitIntervalPow ν.toSignedMeasure.variation (α 0))]
  simp [e]

private lemma pushFin1ToUnitInterval_integral (μ : RadonSignedMeasure (Fin 1 → unitInterval))
    (i : ℕ) :
    ∫ᵛ x, (x : ℝ) ^ i
        ∂[ContinuousLinearMap.mul ℝ ℝ; (pushFin1ToUnitInterval μ).toSignedMeasure] =
      ∫ᵛ y, (∏ j : Fin 1, (y j : ℝ) ^ (fun _ : Fin 1 ↦ i) j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  let e := Homeomorph.funUnique (Fin 1) unitInterval
  have hme : MeasurableEmbedding e := e.measurableEmbedding
  change ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ;
      (Measure.map e μ.toSignedMeasure.toJordanDecomposition.posPart).toSignedMeasure -
        (Measure.map e μ.toSignedMeasure.toJordanDecomposition.negPart).toSignedMeasure] = _
  rw [VectorMeasure.integral_mul_toSignedMeasure_sub
      (integrable_unitIntervalPow _ i) (integrable_unitIntervalPow _ i),
    hme.integral_map, hme.integral_map,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
      μ.toSignedMeasure (integrable_cubeMonomial μ.toSignedMeasure.variation _)]
  simp [e]

private lemma pullUnitIntervalToFin1_apply_preimage (ν : RadonSignedMeasure unitInterval)
    {A : Set unitInterval} (hA : MeasurableSet A) :
    pullUnitIntervalToFin1 ν (Homeomorph.funUnique (Fin 1) unitInterval ⁻¹' A) = ν A := by
  let e : (Fin 1 → unitInterval) ≃ₜ unitInterval := Homeomorph.funUnique (Fin 1) unitInterval
  have hmB : MeasurableSet (e ⁻¹' A) := e.continuous.measurable hA
  have hpre : e.symm ⁻¹' (e ⁻¹' A) = A := by ext x; simp [e]
  rw [pullUnitIntervalToFin1, RadonSignedMeasure.sub_apply,
    RadonSignedMeasure.ofMeasure_apply hmB, RadonSignedMeasure.ofMeasure_apply hmB,
    measureReal_def, measureReal_def,
    Measure.map_apply e.symm.continuous.measurable hmB,
    Measure.map_apply e.symm.continuous.measurable hmB,
    hpre, ← measureReal_def, ← measureReal_def,
    ← RadonSignedMeasure.coe_toSignedMeasure,
    ← ν.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hA]

/-- Uniqueness of a `RadonSignedMeasure unitInterval` with prescribed power moments. -/
theorem eq_of_forall_integral_pow_radonSignedMeasure_unitInterval
    {ν₁ ν₂ : RadonSignedMeasure unitInterval}
    (h : ∀ i : ℕ, ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; ν₁.toSignedMeasure] =
      ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; ν₂.toSignedMeasure]) : ν₁ = ν₂ := by
  have hpull_eq : pullUnitIntervalToFin1 ν₁ = pullUnitIntervalToFin1 ν₂ :=
    eq_of_forall_integral_monomial_radonSignedMeasure fun α ↦ by
      rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
            (pullUnitIntervalToFin1 ν₁).toSignedMeasure (integrable_cubeMonomial _ α),
        ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
            (pullUnitIntervalToFin1 ν₂).toSignedMeasure (integrable_cubeMonomial _ α),
        pullUnitIntervalToFin1_integral, pullUnitIntervalToFin1_integral, h (α 0)]
  ext A hA
  have hpull_A := congrArg (fun τ : RadonSignedMeasure (Fin 1 → unitInterval) ↦
    τ (Homeomorph.funUnique (Fin 1) unitInterval ⁻¹' A)) hpull_eq
  rwa [pullUnitIntervalToFin1_apply_preimage ν₁ hA,
    pullUnitIntervalToFin1_apply_preimage ν₂ hA] at hpull_A

/-- **Univariate Signed Hausdorff Moment Theorem (`RadonSignedMeasure unitInterval` form)**:
`s : ℕ → ℝ` is uniquely represented by a `RadonSignedMeasure unitInterval` if and only if
`bernsteinL1Sum s d < C` uniformly in `d : ℕ`. -/
theorem signed_hausdorff_radonSignedMeasure_unitInterval (s : ℕ → ℝ) :
    (∃! μ : RadonSignedMeasure unitInterval, ∀ i : ℕ,
      s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C) := by
  let s₁ : (Fin 1 → ℕ) → ℝ := fun α ↦ s (α 0)
  have hcond : (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : Fin 1 → ℕ, mvBernsteinL1Sum s₁ d < C) :=
    ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun d ↦
        (mvBernsteinL1Sum_fin1_eq_bernsteinL1Sum s₁ d).trans_lt (h (d 0))⟩,
      fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun d ↦
        (bernsteinL1Sum_eq_mvBernsteinL1Sum_fin1 s d).trans_lt (h _)⟩⟩
  rw [hcond, ← signed_hausdorff_mv_radonSignedMeasure]
  constructor
  · rintro ⟨ν, hν, -⟩
    refine ⟨pullUnitIntervalToFin1 ν, fun α ↦ by rw [pullUnitIntervalToFin1_integral, ← hν (α 0)],
      fun μ hμ ↦ eq_of_forall_integral_monomial_radonSignedMeasure fun α ↦ ?_⟩
    rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
          μ.toSignedMeasure (integrable_cubeMonomial _ α),
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
          (pullUnitIntervalToFin1 ν).toSignedMeasure (integrable_cubeMonomial _ α),
      pullUnitIntervalToFin1_integral, ← hμ α, ← hν (α 0)]
  · rintro ⟨μ, hμ, -⟩
    refine ⟨pushFin1ToUnitInterval μ, fun i ↦ by rw [pushFin1ToUnitInterval_integral, ← hμ],
      fun ν hν ↦ eq_of_forall_integral_pow_radonSignedMeasure_unitInterval fun i ↦ by
        rw [← hν i, pushFin1ToUnitInterval_integral, ← hμ]⟩

/-- **Univariate Signed Hausdorff Moment Theorem (two-regular-measure form on `unitInterval`)**:
`s : ℕ → ℝ` is represented by two finite regular Borel measures on `unitInterval` if and only if
`bernsteinL1Sum s d < C` uniformly in `d : ℕ`. -/
theorem signed_hausdorff_unitInterval (s : ℕ → ℝ) :
    (∃ μ₁ μ₂ : Measure unitInterval,
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        ∀ i : ℕ, s i = (∫ x : unitInterval, (x : ℝ) ^ i ∂μ₁) -
          ∫ x : unitInterval, (x : ℝ) ^ i ∂μ₂) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C) := by
  rw [← signed_hausdorff_radonSignedMeasure_unitInterval]
  constructor
  · rintro ⟨μ₁, μ₂, hfin₁, hfin₂, -, -, hs⟩
    let μ : RadonSignedMeasure unitInterval :=
      RadonSignedMeasure.ofMeasure μ₁ - RadonSignedMeasure.ofMeasure μ₂
    have hμ_mom (i : ℕ) :
        s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
      change s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ;
          μ₁.toSignedMeasure - μ₂.toSignedMeasure]
      rw [VectorMeasure.integral_mul_toSignedMeasure_sub
          (integrable_unitIntervalPow μ₁ i) (integrable_unitIntervalPow μ₂ i), hs i]
    exact ⟨μ, hμ_mom, fun ν hν ↦
      eq_of_forall_integral_pow_radonSignedMeasure_unitInterval fun i ↦ by rw [← hν i, ← hμ_mom i]⟩
  · rintro ⟨μ, hμ, -⟩
    refine ⟨μ.toSignedMeasure.toJordanDecomposition.posPart,
      μ.toSignedMeasure.toJordanDecomposition.negPart,
      inferInstance, inferInstance, inferInstance, inferInstance, fun i ↦ ?_⟩
    rw [hμ i]
    exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
      μ.toSignedMeasure (integrable_unitIntervalPow μ.toSignedMeasure.variation i)

/-- **Univariate total-variation norm identity (`‖μ‖_TV = ⨆ d : ℕ, bernsteinL1Sum s d`)**. -/
theorem norm_radonSignedMeasure_eq_iSup_bernsteinL1Sum
    {s : ℕ → ℝ} {μ : RadonSignedMeasure unitInterval}
    (hμ : ∀ i : ℕ, s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) :
    ‖μ‖ = ⨆ d : ℕ, bernsteinL1Sum s d := by
  let s₁ : (Fin 1 → ℕ) → ℝ := fun α ↦ s (α 0)
  have hpull_mom : ∀ α : Fin 1 → ℕ, s₁ α = ∫ᵛ y, (∏ j : Fin 1, (y j : ℝ) ^ α j)
      ∂[ContinuousLinearMap.mul ℝ ℝ; (pullUnitIntervalToFin1 μ).toSignedMeasure] :=
    fun α ↦ by rw [pullUnitIntervalToFin1_integral, ← hμ (α 0)]
  have hnorm_eq : ‖pullUnitIntervalToFin1 μ‖ = ‖μ‖ := by
    let e : (Fin 1 → unitInterval) ≃ₜ unitInterval := Homeomorph.funUnique (Fin 1) unitInterval
    let E : C(unitInterval, ℝ) ≃ₗᵢ[ℝ] C(Fin 1 → unitInterval, ℝ) :=
      { toFun := fun f ↦ f.comp ⟨e, e.continuous⟩
        invFun := fun g ↦ g.comp ⟨e.symm, e.symm.continuous⟩
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun g ↦ by ext y; simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun f ↦ le_antisymm
          (ContinuousMap.norm_le _ (norm_nonneg f) |>.mpr fun y ↦ f.norm_coe_le_norm (e y))
          (ContinuousMap.norm_le _ (norm_nonneg _) |>.mpr fun x ↦ by
            simpa using (f.comp ⟨e, e.continuous⟩).norm_coe_le_norm (e.symm x)) }
    have hcomp : signedRieszMarkovEquiv.symm μ =
        (signedRieszMarkovEquiv.symm (pullUnitIntervalToFin1 μ)).comp
          E.toLinearIsometry.toContinuousLinearMap := by
      ext f
      have hint_e (ρ : Measure (Fin 1 → unitInterval)) [IsFiniteMeasure ρ] :
          Integrable (fun y ↦ f (e y)) ρ :=
        (f.continuous.comp e.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [ContinuousLinearMap.comp_apply, signedRieszMarkovEquiv_symm_apply_apply,
        signedRieszMarkovEquiv_symm_apply_apply]
      let jd := (pullUnitIntervalToFin1 μ).toSignedMeasure.toJordanDecomposition
      change _ = (∫ y, f (e y) ∂jd.posPart) - ∫ y, f (e y) ∂jd.negPart
      rw [← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ (hint_e _)]
      change _ = ∫ᵛ y, f (e y) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (Measure.map e.symm μ.toSignedMeasure.toJordanDecomposition.posPart).toSignedMeasure -
          (Measure.map e.symm μ.toSignedMeasure.toJordanDecomposition.negPart).toSignedMeasure]
      rw [VectorMeasure.integral_mul_toSignedMeasure_sub (hint_e _) (hint_e _),
        e.symm.measurableEmbedding.integral_map, e.symm.measurableEmbedding.integral_map]
      simp
    rw [← (signedRieszMarkovEquiv (K := Fin 1 → unitInterval)).symm.norm_map,
      ← (signedRieszMarkovEquiv (K := unitInterval)).symm.norm_map, hcomp]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
        simpa [E.norm_map] using
          (signedRieszMarkovEquiv.symm (pullUnitIntervalToFin1 μ)).le_opNorm (E f))
    have hbd := ((signedRieszMarkovEquiv.symm (pullUnitIntervalToFin1 μ)).comp
      E.toLinearIsometry.toContinuousLinearMap).le_opNorm (E.symm g)
    simpa [ContinuousLinearMap.comp_apply, E.apply_symm_apply, E.symm.norm_map] using hbd
  rw [← hnorm_eq, norm_radonSignedMeasure_eq_iSup_mvBernsteinL1Sum hpull_mom]
  have hrange : Set.range (mvBernsteinL1Sum s₁) = Set.range (bernsteinL1Sum s) := by
    ext r; exact ⟨fun ⟨d, hd⟩ ↦ ⟨d 0, hd ▸ (mvBernsteinL1Sum_fin1_eq_bernsteinL1Sum s₁ d).symm⟩,
      fun ⟨d, hd⟩ ↦ ⟨fun _ ↦ d, hd ▸ (bernsteinL1Sum_eq_mvBernsteinL1Sum_fin1 s d).symm⟩⟩
  rw [iSup, iSup, hrange]

/-- **Univariate Signed Hausdorff Moment Theorem (ambient `[0, 1] ⊆ ℝ` form)**:
`s : ℕ → ℝ` is represented on `Set.Icc (0 : ℝ) 1` by two finite regular Borel measures on `ℝ`
supported on `Set.Icc (0 : ℝ) 1` if and only if `bernsteinL1Sum s d < C` uniformly in `d : ℕ`. -/
theorem signed_hausdorff_Icc (s : ℕ → ℝ) :
    (∃ μ₁ μ₂ : Measure ℝ,
      IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧
        μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ i : ℕ, s i = (∫ x in Set.Icc (0 : ℝ) 1, x ^ i ∂μ₁) -
          ∫ x in Set.Icc (0 : ℝ) 1, x ^ i ∂μ₂) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C) :=
  (exists_regular_supported_iff_of_isClosedEmbedding
    (ι := (Subtype.val : unitInterval → ℝ)) isClosed_Icc.isClosedEmbedding_subtypeVal
    Subtype.range_coe_subtype isClosed_Icc (fun i x ↦ x ^ i) s).trans
    (signed_hausdorff_unitInterval s)

end UnivariateSignedHausdorff

/-! ### 3. Bernstein nonnegativity criterion and positive/negative witnesses -/

section NonnegativityAndWitnesses

/-- **Multivariate Bernstein Nonnegativity Criterion**: if `μ : RadonSignedMeasure (Fin n → I)`
represents `s : (Fin n → ℕ) → ℝ` and `mvRieszFunctional s` is nonnegative on all Bernstein products
`∏ j, X j ^ k j * (1 - X j) ^ l j`, then `0 ≤ μ`. -/
theorem radonSignedMeasure_nonneg_of_mvRieszFunctional_bernstein_nonneg {n : ℕ}
    {s : (Fin n → ℕ) → ℝ} {μ : RadonSignedMeasure (Fin n → unitInterval)}
    (hμ : ∀ α : Fin n → ℕ, s α = ∫ᵛ x, (∏ j : Fin n, (x j : ℝ) ^ α j)
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
    (hpos : ∀ k l : Fin n → ℕ, 0 ≤ mvRieszFunctional s
      (∏ j : Fin n, MvPolynomial.X j ^ k j * (1 - MvPolynomial.X j) ^ l j)) :
    0 ≤ μ := by
  rw [signedRieszMarkovEquiv_symm_nonneg_iff]
  intro f hf
  let φ : StrongDual ℝ C(Fin n → unitInterval, ℝ) := signedRieszMarkovEquiv.symm μ
  have hsplit : ∀ α : Fin n → ℕ, s α =
      (∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ.toSignedMeasure.toJordanDecomposition.posPart) -
        ∫ x, (∏ j : Fin n, (x j : ℝ) ^ α j) ∂μ.toSignedMeasure.toJordanDecomposition.negPart :=
    fun α ↦ by
      rw [hμ α]
      exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
        (integrable_cubeMonomial μ.toSignedMeasure.variation α)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (2 * (‖φ‖ + 1))
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨_, ⟨p, rfl⟩, hp_dist⟩ := Metric.mem_closure_iff.mp
    (denseRange_mvPolyToCubeCont n (f + .const _ ε)) (ε / 2) (half_pos hε)
  rw [dist_comm, dist_eq_norm] at hp_dist
  have hp_low (x : Fin n → unitInterval) : ε / 2 < mvPolyToCubeCont p x := by
    have hx := (ContinuousMap.norm_lt_iff _ (half_pos hε)).mp hp_dist x
    rw [Real.norm_eq_abs, sub_apply, add_apply,
      ContinuousMap.const_apply] at hx
    have hfx : 0 ≤ f x := hf x
    linarith [(abs_lt.mp hx).1]
  have hp_close : ‖f - mvPolyToCubeCont p‖ ≤ 3 * ε / 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hx := (ContinuousMap.norm_lt_iff _ (half_pos hε)).mp hp_dist x
    rw [Real.norm_eq_abs, sub_apply, add_apply,
      ContinuousMap.const_apply] at hx
    rw [Real.norm_eq_abs, sub_apply, abs_le]
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    exact ⟨by linarith, by linarith⟩
  obtain ⟨M, K, _, hexp⟩ := exists_mvBernsteinPoly_expansion_with_grid_bound p
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (tendsto_const_div_atTop_nhds_zero_nat K)) (ε / 4) (by positivity)
  obtain ⟨b, hp_bern, hgrid⟩ := hexp (max (max M 1) N₀) (le_max_left _ _)
  have hφp : 0 ≤ φ (mvPolyToCubeCont p) := by
    rw [dual_mvPolyToCubeCont_eq_mvRieszFunctional μ hsplit p]
    conv_rhs => rw [hp_bern]
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
      mvBernsteinPoly_eq_C_prod_choose_mul, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    have hK_lt : K / ((max (max M 1) N₀ : ℕ) : ℝ) < ε / 4 := by
      have h := hN₀ (max (max M 1) N₀) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hbi : 0 ≤ b i := by
      linarith [(abs_le.mp (hgrid i)).1, hp_low (fun j ↦ bernstein.z (i j))]
    exact mul_nonneg hbi (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (hpos (fun j ↦ (i j : ℕ)) (fun j ↦ max (max M 1) N₀ - (i j : ℕ))))
  have hφ_diff : |φ (f - mvPolyToCubeCont p)| ≤ ‖φ‖ * (3 * ε / 2) := by
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp_close (norm_nonneg φ))
  have hbound : ‖φ‖ * (3 * ε / 2) ≤ δ := by
    have hφ0 : 0 ≤ ‖φ‖ := norm_nonneg φ
    calc ‖φ‖ * (3 * ε / 2) ≤ (‖φ‖ + 1) * (2 * ε) := by nlinarith
      _ = δ := by dsimp [ε]; field_simp [show 2 * (‖φ‖ + 1) ≠ 0 by positivity]
  have hφ_decomp : φ f = φ (mvPolyToCubeCont p) + φ (f - mvPolyToCubeCont p) := by
    rw [← map_add]; congr 1; abel
  linarith [(abs_le.mp hφ_diff).1]

/-- **Univariate Bernstein Nonnegativity Criterion**: if `μ : RadonSignedMeasure unitInterval`
represents `s : ℕ → ℝ` and
`TauCeti.hausdorffPolyFunctional s (X ^ k * (1 - X) ^ l) ≥ 0` for all `k, l : ℕ`,
then `0 ≤ μ`. -/
theorem radonSignedMeasure_nonneg_of_hausdorffPolyFunctional_bernstein_nonneg
    {s : ℕ → ℝ} {μ : RadonSignedMeasure unitInterval}
    (hμ : ∀ i : ℕ, s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
    (hpos : ∀ k l : ℕ,
      0 ≤ TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ l)) :
    0 ≤ μ := by
  have hpull_nn : 0 ≤ pullUnitIntervalToFin1 μ := by
    refine radonSignedMeasure_nonneg_of_mvRieszFunctional_bernstein_nonneg
      (s := fun α ↦ s (α 0))
      (fun α ↦ by rw [pullUnitIntervalToFin1_integral, ← hμ (α 0)]) fun k l ↦ ?_
    have hpoly : (∏ j : Fin 1, MvPolynomial.X j ^ k j * (1 - MvPolynomial.X j) ^ l j) =
        (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm
          (Polynomial.X ^ k 0 * (1 - Polynomial.X) ^ l 0) := by
      simp only [Fin.prod_univ_one, map_mul, map_pow, map_sub, map_one]
      have hX : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).symm Polynomial.X = MvPolynomial.X 0 := by
        simp [MvPolynomial.uniqueAlgEquiv_symm_apply]
      rw [hX]
    rw [hpoly, ← hausdorffPolyFunctional_eq_mvRieszFunctional_fin1]
    exact hpos (k 0) (l 0)
  exact RadonSignedMeasure.nonneg_iff.mpr fun A hA ↦
    pullUnitIntervalToFin1_apply_preimage μ hA ▸
      RadonSignedMeasure.nonneg_iff.mp hpull_nn _
        ((Homeomorph.funUnique (Fin 1) unitInterval).continuous.measurable hA)

/-- Bernstein nonnegativity of `TauCeti.hausdorffPolyFunctional s` is equivalent to complete
monotonicity `TauCeti.IsCompletelyMonotoneSeq s`. -/
theorem hausdorffPolyFunctional_bernstein_nonneg_iff_isCompletelyMonotoneSeq (s : ℕ → ℝ) :
    (∀ k l : ℕ,
      0 ≤ TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ l)) ↔
      TauCeti.IsCompletelyMonotoneSeq s := by
  constructor
  · intro hpos
    rw [TauCeti.isCompletelyMonotoneSeq_iff]
    intro k n
    have hpoly : bernsteinPolynomial ℝ (n + k) n =
        ((n + k).choose n : ℝ) •
          (Polynomial.X ^ n * (1 - Polynomial.X) ^ ((n + k) - n)) := by
      rw [bernsteinPolynomial, Polynomial.smul_eq_C_mul, map_natCast, mul_assoc]
    have hbern_nn : 0 ≤ TauCeti.hausdorffPolyFunctional s (bernsteinPolynomial ℝ (n + k) n) := by
      rw [hpoly, map_smul, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (hpos n ((n + k) - n))
    rw [TauCeti.hausdorffPolyFunctional_bernsteinPolynomial, Nat.add_sub_cancel_left] at hbern_nn
    have hch_pos : (0 : ℝ) < ((n + k).choose n : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n k))
    rw [mul_assoc] at hbern_nn
    exact nonneg_of_mul_nonneg_right hbern_nn hch_pos
  · intro ha k l
    have hpoly : bernsteinPolynomial ℝ (k + l) k =
        ((k + l).choose k : ℝ) • (Polynomial.X ^ k * (1 - Polynomial.X) ^ l) := by
      rw [bernsteinPolynomial, Polynomial.smul_eq_C_mul, map_natCast, Nat.add_sub_cancel_left,
        mul_assoc]
    have hbern_nn := TauCeti.hausdorffPolyFunctional_bernsteinPolynomial_nonneg ha (k + l) k
    rw [hpoly, map_smul, smul_eq_mul] at hbern_nn
    have hch_pos : (0 : ℝ) < ((k + l).choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right k l))
    exact nonneg_of_mul_nonneg_right hbern_nn hch_pos

/-- **Positive Hausdorff Moment Representation Equivalence (`RepresentsHausdorffMoment` form)**:
for `s : ℕ → ℝ`, `TauCeti.hausdorffPolyFunctional s (X ^ k * (1 - X) ^ l) ≥ 0` for all `k, l : ℕ`
if and only if `s` is represented by a `Measure unitInterval` satisfying
`TauCeti.RepresentsHausdorffMoment ρ s` (which is automatically finite and regular). -/
theorem positive_hausdorff_unitInterval_iff_representsHausdorffMoment (s : ℕ → ℝ) :
    (∀ k l : ℕ,
      0 ≤ TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ l)) ↔
      (∃ ρ : Measure unitInterval, TauCeti.RepresentsHausdorffMoment ρ s) :=
  (hausdorffPolyFunctional_bernstein_nonneg_iff_isCompletelyMonotoneSeq s).trans
    (TauCeti.hausdorff_moment s)

/-- **Positive Hausdorff Moment Representation Equivalence on `[0, 1]`**: for `s : ℕ → ℝ`,
`TauCeti.hausdorffPolyFunctional s (X ^ k * (1 - X) ^ l) ≥ 0` for all `k, l : ℕ` if and only if
`s` is the moment sequence of a finite regular Borel measure on `unitInterval`. -/
theorem positive_hausdorff_unitInterval (s : ℕ → ℝ) :
    (∀ k l : ℕ,
      0 ≤ TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ l)) ↔
      (∃ ρ : Measure unitInterval, IsFiniteMeasure ρ ∧ ρ.Regular ∧
        ∀ i : ℕ, s i = ∫ x : unitInterval, (x : ℝ) ^ i ∂ρ) := by
  rw [positive_hausdorff_unitInterval_iff_representsHausdorffMoment]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ, hρ.isFiniteMeasure, hρ.regular, fun i ↦ (hρ.integral_pow_eq i).symm⟩
  · rintro ⟨ρ, hfin, -, hs⟩
    exact ⟨ρ, TauCeti.representsHausdorffMoment_iff.mpr ⟨hfin, fun i ↦ (hs i).symm⟩⟩

/-- **Concrete signed moment witness (`δ_0 - δ_1` on `[0, 1]`)**: the sequence `s_0 = 0`,
`s_{i + 1} = -1` satisfies `bernsteinL1Sum s d ≤ 2` for every `d : ℕ`, is uniquely represented by
`μ = RadonSignedMeasure.dirac 0 - RadonSignedMeasure.dirac 1`, and is genuinely signed
(`¬ 0 ≤ μ`). -/
theorem exists_signed_hausdorff_nonpositive_witness :
    let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else -1
    let μ : RadonSignedMeasure unitInterval :=
      RadonSignedMeasure.dirac (0 : unitInterval) - RadonSignedMeasure.dirac (1 : unitInterval)
    (∀ d : ℕ, bernsteinL1Sum s d ≤ 2) ∧
      (∀ i : ℕ, s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) ∧
      (∀ ν : RadonSignedMeasure unitInterval,
        (∀ i : ℕ, s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure]) →
          ν = μ) ∧
      ¬ (0 ≤ μ) := by
  intro s μ
  have hs_diff (i : ℕ) :
      s i = (∫ x : unitInterval, (x : ℝ) ^ i ∂Measure.dirac (0 : unitInterval)) -
        ∫ x : unitInterval, (x : ℝ) ^ i ∂Measure.dirac (1 : unitInterval) := by
    rw [integral_dirac, integral_dirac]; rcases i with _ | i <;> simp [s]
  have hμ_mom (i : ℕ) :
      s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
    change s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ;
      (Measure.dirac (0 : unitInterval)).toSignedMeasure -
        (Measure.dirac (1 : unitInterval)).toSignedMeasure]
    rw [VectorMeasure.integral_mul_toSignedMeasure_sub
        (integrable_unitIntervalPow _ i) (integrable_unitIntervalPow _ i), hs_diff i]
  have hL1 (d : ℕ) : bernsteinL1Sum s d ≤ 2 := by
    have hbdd : BddAbove (Set.range (bernsteinL1Sum s)) := by
      obtain ⟨C, _, hC⟩ := (signed_hausdorff_unitInterval s).mp
        ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance,
          inferInstance, inferInstance, hs_diff⟩
      exact ⟨C, by rintro _ ⟨k, rfl⟩; exact (hC k).le⟩
    have hle_norm : bernsteinL1Sum s d ≤ ‖μ‖ := by
      rw [norm_radonSignedMeasure_eq_iSup_bernsteinL1Sum hμ_mom]
      exact le_ciSup hbdd d
    calc bernsteinL1Sum s d ≤ ‖μ‖ := hle_norm
      _ ≤ ‖RadonSignedMeasure.dirac (0 : unitInterval)‖ +
            ‖RadonSignedMeasure.dirac (1 : unitInterval)‖ := norm_sub_le _ _
      _ = 2 := by rw [RadonSignedMeasure.norm_dirac, RadonSignedMeasure.norm_dirac]; norm_num
  refine ⟨hL1, hμ_mom, fun ν hν ↦
    eq_of_forall_integral_pow_radonSignedMeasure_unitInterval fun i ↦ by rw [← hν i, ← hμ_mom i],
    not_surjective_inclusionInDoubleDual_radonSignedMeasure_unitInterval.2.2⟩

/-- **Concrete unbounded non-example (`s_i = 2^i`)**: the geometric sequence `s_i = 2^i` has
`bernsteinL1Sum (fun i ↦ (2 : ℝ) ^ i) d ≥ 2 ^ d`, so it admits no uniform Bernstein $L^1$ bound
and no signed representing measure on `[0, 1]`. -/
theorem not_signed_hausdorff_geometric_two :
    (∀ d : ℕ, (2 : ℝ) ^ d ≤ bernsteinL1Sum (fun i ↦ (2 : ℝ) ^ i) d) ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum (fun i ↦ (2 : ℝ) ^ i) d < C) ∧
      ¬ (∃ μ : RadonSignedMeasure unitInterval, ∀ i : ℕ,
        (2 : ℝ) ^ i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) := by
  let s : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ i
  have hlower (d : ℕ) : (2 : ℝ) ^ d ≤ bernsteinL1Sum s d := by
    rw [bernsteinL1Sum_def]
    have hle := Finset.single_le_sum
      (f := fun k ↦ (d.choose k : ℝ) *
        |TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k))|)
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self d))
    simpa [s, Nat.choose_self, Nat.sub_self, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) d)]
      using hle
  have h2d (d : ℕ) : (d : ℝ) < (2 : ℝ) ^ d := by
    induction d with
    | zero => norm_num
    | succ m ih =>
      push_cast
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
  have hnot_bdd : ¬ (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum s d < C) := by
    rintro ⟨C, -, hC⟩
    obtain ⟨d, hd⟩ := exists_lt_nsmul zero_lt_one C
    have hd' : C < (d : ℝ) := by simpa using hd
    linarith [hd'.trans (h2d d), hlower d, hC d]
  have hnot_rep : ¬ (∃ μ : RadonSignedMeasure unitInterval, ∀ i : ℕ,
      s i = ∫ᵛ x, (x : ℝ) ^ i ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) := by
    rintro ⟨μ, hμ⟩
    exact hnot_bdd ((signed_hausdorff_radonSignedMeasure_unitInterval s).mp
      ⟨μ, hμ, fun ν hν ↦
        eq_of_forall_integral_pow_radonSignedMeasure_unitInterval fun i ↦ by
          rw [← hν i, ← hμ i]⟩)
  exact ⟨hlower, hnot_bdd, hnot_rep⟩

end NonnegativityAndWitnesses

end MeasureTheory
