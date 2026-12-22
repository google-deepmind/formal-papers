module

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Weissler's Hypercontractive Inequality and Polytorus Multi-Index Combinatorics

This module develops normalized Haar probability integration on `Circle` and `Fin n → Circle`,
defines the six canonical symmetric and analytic multi-index spheres and balls in `Fin n → ℤ`
with their exact combinatorial cardinalities, and proves Weissler's hypercontractive inequality
on `Circle` and `Fin n → Circle` with explicit two-sided $L^1$ bounds for analytic spectra.

## Main declarations

- `Circle.integral_zpow_haarProb`, `Circle.haarProb_pi_eq`, `Circle.integral_haarProb_pi_fin_succ`,
  `Circle.integral_haarProb_pi_prod`, `Circle.integral_haarProb_pi_prod_eq`,
  `Circle.integral_pi_zpow_haarProb`, `Circle.integral_norm_sq_trigPoly_pi`,
  `Circle.integral_norm_dirichlet_le_sqrt_card`: Haar character and product integration.
- `torusSymLInfBall`, `torusAnalyticLInfBall`, `torusSymL1Ball`, `torusSymL1Sphere`,
  `torusAnalyticL1Ball`, `torusAnalyticL1Sphere`, `card_torusSymLInfBall`,
  `card_torusAnalyticLInfBall`, `card_torusAnalyticL1Sphere`, `card_torusAnalyticL1Ball`,
  `choose_torusAnalyticL1Sphere_le_exp_mul_pow`, `card_torusSymL1Sphere_zero`,
  `card_torusSymL1Ball_eq_sum`, `card_torusSymL1Sphere`: multi-index balls, spheres, and counts.
- `Circle.weissler_one_dim`, `Circle.not_forall_weissler_gt_inv_two`, `Circle.weissler_pi`,
  `Circle.weissler_pi_zpow`, `Circle.analytic_l1_subset_bounds`,
  `Circle.torusAnalyticL1Sphere_norm_bounds`, `Circle.torusAnalyticL1Ball_norm_bounds`:
  univariate/multivariate Weissler inequalities, sharpness, and analytic $L^1$ bounds.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Haar Probability Integration on `Circle` and `Fin n → Circle` -/

namespace Circle

private lemma integrable_of_continuous_haarProb {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Group X] [IsTopologicalGroup X]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) :
    Integrable f (TauCeti.haarProb X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_coe : Continuous fun z : Circle ↦ (z : ℂ) :=
  continuous_subtypeVal.comp (continuous_id (X := Circle))

private lemma continuous_coe_zpow (k : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k := funext fun z ↦ (coe_zpow z k).symm
  rw [h]; exact continuous_coe.comp (continuous_zpow k)

private lemma continuous_pi_zpow {n : ℕ} (α : Fin n → ℤ) :
    Continuous fun z : Fin n → Circle ↦ ∏ j : Fin n, (z j : ℂ) ^ (α j) :=
  continuous_finsetProd _ fun j _ ↦ (continuous_coe_zpow (α j)).comp (continuous_apply j)

private lemma star_coe_circle (z : Circle) : star (z : ℂ) = (z : ℂ)⁻¹ := by
  rw [Complex.star_def, ← coe_inv_eq_conj, coe_inv]

/-- Haar integral of an integer power `(z : ℂ) ^ k` on `Circle`. -/
@[simp]
theorem integral_zpow_haarProb (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k ∂TauCeti.haarProb Circle = if k = 0 then 1 else 0 := by
  classical
  have h := PontryaginDual.integral_eq_ite (G := Circle) (PontryaginDual.zpowHom k)
  have heq : (PontryaginDual.zpowHom k = 1) ↔ k = 0 :=
    ⟨fun hk ↦ PontryaginDual.zpowHom_injective (hk.trans PontryaginDual.zpowHom_zero.symm),
     fun hk ↦ hk ▸ PontryaginDual.zpowHom_zero⟩
  simpa only [PontryaginDual.zpowHom_apply, coe_zpow, heq] using h

/-- On `Fin n → Circle`, `TauCeti.haarProb` coincides with the product measure `Measure.pi`. -/
theorem haarProb_pi_eq (n : ℕ) :
    TauCeti.haarProb (Fin n → Circle) = Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle) :=
  (isMulLeftInvariant_eq_of_measure_univ_eq (Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle))
    (TauCeti.haarProb (Fin n → Circle)) (by rw [measure_univ, measure_univ])).symm

/-- Fubini `Fin.cons` decomposition for `TauCeti.haarProb (Fin (n + 1) → Circle)`. -/
theorem integral_haarProb_pi_fin_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {F : (Fin (n + 1) → Circle) → E}
    (hF : Integrable F (TauCeti.haarProb (Fin (n + 1) → Circle))) :
    ∫ z : Fin (n + 1) → Circle, F z ∂TauCeti.haarProb (Fin (n + 1) → Circle) =
      ∫ w : Circle, (∫ z' : Fin n → Circle, F (Fin.cons w z') ∂TauCeti.haarProb (Fin n → Circle))
        ∂TauCeti.haarProb Circle := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Circle) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ TauCeti.haarProb Circle) 0
  rw [haarProb_pi_eq (n + 1)] at hF; rw [haarProb_pi_eq (n + 1), haarProb_pi_eq n]
  have hsymm : ∀ p : Circle × (Fin n → Circle), e.symm p = Fin.cons p.1 p.2 := fun ⟨w, z'⟩ ↦ by
    ext j; cases j using Fin.cases <;> simp [e]
  calc ∫ z, F z ∂Measure.pi (fun _ : Fin (n + 1) ↦ TauCeti.haarProb Circle)
      = ∫ p, (F ∘ e.symm) p ∂(TauCeti.haarProb Circle).prod
          (Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle)) :=
        (hmp.symm.integral_comp e.symm.measurableEmbedding F).symm
    _ = ∫ w : Circle, (∫ z' : Fin n → Circle, F (e.symm (w, z'))
          ∂Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle)) ∂TauCeti.haarProb Circle :=
        integral_prod (F ∘ e.symm) ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF)
    _ = ∫ w : Circle, (∫ z' : Fin n → Circle, F (Fin.cons w z')
          ∂Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle)) ∂TauCeti.haarProb Circle := by
        simp_rw [hsymm]

/-- Product-factorized Haar integration on `Fin n → Circle` for integrable coordinate functions. -/
theorem integral_haarProb_pi_prod {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (f : Fin n → Circle → 𝕜) (hf : ∀ j, Integrable (f j) (TauCeti.haarProb Circle)) :
    Integrable (fun z : Fin n → Circle ↦ ∏ j : Fin n, f j (z j))
      (TauCeti.haarProb (Fin n → Circle)) ∧
    ∫ z : Fin n → Circle, (∏ j : Fin n, f j (z j)) ∂TauCeti.haarProb (Fin n → Circle) =
      ∏ j : Fin n, ∫ w : Circle, f j w ∂TauCeti.haarProb Circle := by
  induction n with
  | zero => exact ⟨integrable_const 1, by simp⟩
  | succ n ih =>
    obtain ⟨hint_tail, hval_tail⟩ := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Circle) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ TauCeti.haarProb Circle) 0
    have hprod_int := (hf 0).mul_prod hint_tail; rw [haarProb_pi_eq n] at hprod_int
    have hcomp_eq : (fun p : Circle × (Fin n → Circle) ↦
          f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) ∘ e =
        fun z : Fin (n + 1) → Circle ↦ ∏ j : Fin (n + 1), f j (z j) := by
      funext z; rw [Function.comp_apply, Fin.prod_univ_succ]; simp [e, Fin.tail]
    have hint_full : Integrable (fun z : Fin (n + 1) → Circle ↦ ∏ j : Fin (n + 1), f j (z j))
        (TauCeti.haarProb (Fin (n + 1) → Circle)) := by
      rw [haarProb_pi_eq (n + 1), ← hcomp_eq]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).2 hprod_int
    refine ⟨hint_full, ?_⟩; rw [integral_haarProb_pi_fin_succ hint_full]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, integral_const_mul, hval_tail,
      integral_mul_const]

/-- Product-factorized Haar integral formula on `Fin n → Circle`. -/
theorem integral_haarProb_pi_prod_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (f : Fin n → Circle → 𝕜) (hf : ∀ j, Integrable (f j) (TauCeti.haarProb Circle)) :
    ∫ z : Fin n → Circle, (∏ j : Fin n, f j (z j)) ∂TauCeti.haarProb (Fin n → Circle) =
      ∏ j : Fin n, ∫ w : Circle, f j w ∂TauCeti.haarProb Circle :=
  (integral_haarProb_pi_prod f hf).2

/-- Monomial character integral on `Fin n → Circle`. -/
@[simp]
theorem integral_pi_zpow_haarProb {n : ℕ} (α : Fin n → ℤ) :
    ∫ z : Fin n → Circle, (∏ j : Fin n, (z j : ℂ) ^ (α j))
      ∂TauCeti.haarProb (Fin n → Circle) = if α = 0 then 1 else 0 := by
  rw [integral_haarProb_pi_prod_eq (fun j (w : Circle) ↦ (w : ℂ) ^ (α j)) fun j ↦
    integrable_of_continuous_haarProb (continuous_coe_zpow (α j))]
  simp_rw [integral_zpow_haarProb]
  by_cases hα : α = 0
  · subst hα; simp
  · simp only [hα, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, α j ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- $L^2$ Parseval identity for finite trigonometric polynomials on `Fin n → Circle`. -/
theorem integral_norm_sq_trigPoly_pi {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) :
    ∫ z : Fin n → Circle, ‖∑ α ∈ S, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j)‖ ^ 2
      ∂TauCeti.haarProb (Fin n → Circle) = ∑ α ∈ S, ‖c α‖ ^ 2 := by
  have hexp : ∀ z : Fin n → Circle,
      ((‖∑ α ∈ S, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j)‖ ^ 2 : ℝ) : ℂ) =
        ∑ β ∈ S, ∑ α ∈ S, (star (c α) * c β) * ∏ j : Fin n, (z j : ℂ) ^ (β j - α j) := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [star_mul', star_prod]
    have hst : (∏ j : Fin n, star ((z j : ℂ) ^ (α j))) = ∏ j : Fin n, (z j : ℂ) ^ (-α j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [← coe_zpow, star_coe_circle, ← coe_inv, ← zpow_neg, coe_zpow]
    have hpr : (∏ j : Fin n, (z j : ℂ) ^ (β j)) * (∏ j : Fin n, (z j : ℂ) ^ (-α j)) =
        ∏ j : Fin n, (z j : ℂ) ^ (β j - α j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [← zpow_add₀ (coe_ne_zero (z j)), sub_eq_add_neg]
    calc (c β * ∏ j : Fin n, (z j : ℂ) ^ (β j)) *
            (star (c α) * ∏ j : Fin n, star ((z j : ℂ) ^ (α j)))
        = (star (c α) * c β) *
            ((∏ j : Fin n, (z j : ℂ) ^ (β j)) * (∏ j : Fin n, (z j : ℂ) ^ (-α j))) := by
          rw [hst]; ring
      _ = (star (c α) * c β) * ∏ j : Fin n, (z j : ℂ) ^ (β j - α j) := by rw [hpr]
  apply Complex.ofReal_injective
  trans (∫ z : Fin n → Circle,
      ((‖∑ α ∈ S, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j)‖ ^ 2 : ℝ) : ℂ)
      ∂TauCeti.haarProb (Fin n → Circle))
  · exact integral_ofReal.symm
  simp_rw [hexp]
  rw [integral_finsetSum (f := fun β (z : Fin n → Circle) ↦
        ∑ α ∈ S, (star (c α) * c β) * ∏ j : Fin n, (z j : ℂ) ^ (β j - α j)) S
      fun β _ ↦ integrable_of_continuous_haarProb (continuous_finsetSum S fun α _ ↦
        continuous_const.mul (continuous_pi_zpow (fun j ↦ β j - α j))),
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [integral_finsetSum (f := fun α (z : Fin n → Circle) ↦
      (star (c α) * c β) * ∏ j : Fin n, (z j : ℂ) ^ (β j - α j)) S
    fun α _ ↦ integrable_of_continuous_haarProb
      (continuous_const.mul (continuous_pi_zpow (fun j ↦ β j - α j)))]
  simp_rw [integral_const_mul, integral_pi_zpow_haarProb]; rw [Finset.sum_eq_single β]
  · rw [show (fun j : Fin n ↦ β j - β j) = 0 from funext fun _ ↦ sub_self _]
    simp [Complex.conj_mul']
  · intro α _ hne
    simp [show (fun j ↦ β j - α j) ≠ 0 from fun h0 ↦
      hne (funext fun j ↦ (sub_eq_zero.mp (congrFun h0 j)).symm)]
  · exact fun habs ↦ absurd hβ habs

/-- Universal Cauchy–Schwarz $L^2$ upper bound for a Dirichlet character sum on `Fin n → Circle`. -/
theorem integral_norm_dirichlet_le_sqrt_card {n : ℕ} (S : Finset (Fin n → ℤ)) :
    ∫ z : Fin n → Circle, ‖∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
      ∂TauCeti.haarProb (Fin n → Circle) ≤ Real.sqrt S.card := by
  let g : (Fin n → Circle) → ℝ := fun z ↦ ‖∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
  have hg_cont : Continuous g := (continuous_finsetSum S fun α _ ↦ continuous_pi_zpow α).norm
  have hg_int : Integrable g (TauCeti.haarProb (Fin n → Circle)) :=
    integrable_of_continuous_haarProb hg_cont
  have hg2_int : Integrable (fun z ↦ g z ^ 2) (TauCeti.haarProb (Fin n → Circle)) :=
    integrable_of_continuous_haarProb (hg_cont.pow 2)
  set I := ∫ z, g z ∂TauCeti.haarProb (Fin n → Circle)
  have h2g : Integrable (fun z ↦ 2 * I * g z) (TauCeti.haarProb (Fin n → Circle)) :=
    hg_int.const_mul (2 * I)
  have hsub : Integrable (fun z ↦ 2 * I * g z - I ^ 2) (TauCeti.haarProb (Fin n → Circle)) :=
    h2g.sub (integrable_const _)
  have hsq : I ^ 2 ≤ ∫ z, g z ^ 2 ∂TauCeti.haarProb (Fin n → Circle) := by
    have h0 : 0 ≤ ∫ z, (g z - I) ^ 2 ∂TauCeti.haarProb (Fin n → Circle) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun z ↦ (g z - I) ^ 2) = fun z ↦ g z ^ 2 - (2 * I * g z - I ^ 2) := by
      funext z; ring
    rw [hexp, integral_sub hg2_int hsub, integral_sub h2g (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at h0
    linarith
  have hl2 : ∫ z, g z ^ 2 ∂TauCeti.haarProb (Fin n → Circle) = S.card := by
    simpa [g] using integral_norm_sq_trigPoly_pi S (fun _ ↦ 1)
  exact Real.le_sqrt_of_sq_le (hl2 ▸ hsq)

end Circle

/-! ### 2. Multi-Index Spheres and Balls in `Fin n → ℤ` and Exact Cardinalities -/

/-- Symmetric $\ell_\infty$-ball $J_\infty(\le m, n) = \{-m, \dots, m\}^n$ in `Fin n → ℤ`. -/
def torusSymLInfBall (m n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- Defining formula for `torusSymLInfBall`. -/
theorem torusSymLInfBall_def (m n : ℕ) :
    torusSymLInfBall m n = Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(m : ℤ)) (m : ℤ) := by rfl

/-- Membership characterization for `torusSymLInfBall`. -/
@[simp, grind =]
theorem mem_torusSymLInfBall {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusSymLInfBall m n ↔ ∀ j : Fin n, |α j| ≤ (m : ℤ) := by
  simp [torusSymLInfBall_def, abs_le]

/-- `natAbs` membership characterization for `torusSymLInfBall`. -/
theorem mem_torusSymLInfBall_iff_natAbs {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusSymLInfBall m n ↔ ∀ j : Fin n, (α j).natAbs ≤ m :=
  mem_torusSymLInfBall.trans <| forall_congr' fun _ ↦ by rw [← Int.ofNat_le, Int.natCast_natAbs]

/-- Analytic $\ell_\infty$-ball $\Lambda_\infty(\le m, n)$ in `Fin n → ℤ`. -/
def torusAnalyticLInfBall (m n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (0 : ℤ) (m : ℤ)

/-- Defining formula for `torusAnalyticLInfBall`. -/
theorem torusAnalyticLInfBall_def (m n : ℕ) :
    torusAnalyticLInfBall m n =
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (0 : ℤ) (m : ℤ) := by rfl

/-- Membership characterization for `torusAnalyticLInfBall`. -/
@[simp, grind =]
theorem mem_torusAnalyticLInfBall {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusAnalyticLInfBall m n ↔ ∀ j : Fin n, 0 ≤ α j ∧ α j ≤ (m : ℤ) := by
  simp [torusAnalyticLInfBall_def]

/-- `torusAnalyticLInfBall m n` is a subset of `torusSymLInfBall m n`. -/
theorem torusAnalyticLInfBall_subset_torusSymLInfBall (m n : ℕ) :
    torusAnalyticLInfBall m n ⊆ torusSymLInfBall m n := fun _ hα ↦
  mem_torusSymLInfBall.mpr fun j ↦ (abs_of_nonneg (mem_torusAnalyticLInfBall.mp hα j).1).trans_le
    (mem_torusAnalyticLInfBall.mp hα j).2

/-- Symmetric $\ell_1$-ball $J_1(\le m, n)$ in `Fin n → ℤ`. -/
def torusSymL1Ball (m n : ℕ) : Finset (Fin n → ℤ) :=
  {α ∈ torusSymLInfBall m n | ∑ j : Fin n, (α j).natAbs ≤ m}

/-- Defining formula for `torusSymL1Ball`. -/
theorem torusSymL1Ball_def (m n : ℕ) :
    torusSymL1Ball m n = {α ∈ torusSymLInfBall m n | ∑ j : Fin n, (α j).natAbs ≤ m} := by rfl

/-- Membership characterization for `torusSymL1Ball`. -/
@[simp, grind =]
theorem mem_torusSymL1Ball {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusSymL1Ball m n ↔ ∑ j : Fin n, (α j).natAbs ≤ m := by
  rw [torusSymL1Ball_def, Finset.mem_filter, mem_torusSymLInfBall_iff_natAbs]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans h, h⟩⟩

/-- `torusSymL1Ball m n` is a subset of `torusSymLInfBall m n`. -/
theorem torusSymL1Ball_subset_torusSymLInfBall (m n : ℕ) :
    torusSymL1Ball m n ⊆ torusSymLInfBall m n := Finset.filter_subset _ _

/-- Symmetric $\ell_1$-sphere $J_1(m, n)$ in `Fin n → ℤ`. -/
def torusSymL1Sphere (m n : ℕ) : Finset (Fin n → ℤ) :=
  {α ∈ torusSymLInfBall m n | ∑ j : Fin n, (α j).natAbs = m}

/-- Defining formula for `torusSymL1Sphere`. -/
theorem torusSymL1Sphere_def (m n : ℕ) :
    torusSymL1Sphere m n = {α ∈ torusSymLInfBall m n | ∑ j : Fin n, (α j).natAbs = m} := by rfl

/-- Membership characterization for `torusSymL1Sphere`. -/
@[simp, grind =]
theorem mem_torusSymL1Sphere {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusSymL1Sphere m n ↔ ∑ j : Fin n, (α j).natAbs = m := by
  rw [torusSymL1Sphere_def, Finset.mem_filter, mem_torusSymLInfBall_iff_natAbs]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans h.le, h⟩⟩

/-- `torusSymL1Sphere m n` is a subset of `torusSymL1Ball m n`. -/
theorem torusSymL1Sphere_subset_torusSymL1Ball (m n : ℕ) :
    torusSymL1Sphere m n ⊆ torusSymL1Ball m n := fun _ h ↦
  mem_torusSymL1Ball.mpr (mem_torusSymL1Sphere.mp h).le

/-- Analytic $\ell_1$-ball $\Lambda_1(\le m, n)$ in `Fin n → ℤ`. -/
def torusAnalyticL1Ball (m n : ℕ) : Finset (Fin n → ℤ) :=
  {α ∈ torusAnalyticLInfBall m n | ∑ j : Fin n, (α j).natAbs ≤ m}

/-- Defining formula for `torusAnalyticL1Ball`. -/
theorem torusAnalyticL1Ball_def (m n : ℕ) :
    torusAnalyticL1Ball m n =
      {α ∈ torusAnalyticLInfBall m n | ∑ j : Fin n, (α j).natAbs ≤ m} := by rfl

/-- `natAbs` membership characterization for `torusAnalyticL1Ball`. -/
theorem mem_torusAnalyticL1Ball_iff_natAbs {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusAnalyticL1Ball m n ↔ (∀ j : Fin n, 0 ≤ α j) ∧ ∑ j : Fin n, (α j).natAbs ≤ m := by
  rw [torusAnalyticL1Ball_def, Finset.mem_filter, mem_torusAnalyticLInfBall]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ (h1 j).1, h2⟩, fun ⟨hpos, h2⟩ ↦ ⟨fun j ↦ ⟨hpos j, ?_⟩, h2⟩⟩
  have hj := Int.ofNat_le.mpr ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans h2)
  rwa [Int.natAbs_of_nonneg (hpos j)] at hj

/-- Membership characterization for `torusAnalyticL1Ball`. -/
@[simp, grind =]
theorem mem_torusAnalyticL1Ball {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusAnalyticL1Ball m n ↔ (∀ j : Fin n, 0 ≤ α j) ∧ ∑ j : Fin n, α j ≤ (m : ℤ) := by
  rw [mem_torusAnalyticL1Ball_iff_natAbs]
  exact and_congr_right fun hpos ↦ by
    rw [← Int.ofNat_le, Nat.cast_sum, Finset.sum_congr rfl fun j _ ↦ Int.natAbs_of_nonneg (hpos j)]

/-- `torusAnalyticL1Ball m n` is a subset of `torusSymL1Ball m n`. -/
theorem torusAnalyticL1Ball_subset_torusSymL1Ball (m n : ℕ) :
    torusAnalyticL1Ball m n ⊆ torusSymL1Ball m n := fun _ h ↦
  mem_torusSymL1Ball.mpr (mem_torusAnalyticL1Ball_iff_natAbs.mp h).2

/-- Analytic $\ell_1$-sphere $\Lambda_1(m, n)$ in `Fin n → ℤ`. -/
def torusAnalyticL1Sphere (m n : ℕ) : Finset (Fin n → ℤ) :=
  {α ∈ torusAnalyticLInfBall m n | ∑ j : Fin n, (α j).natAbs = m}

/-- Defining formula for `torusAnalyticL1Sphere`. -/
theorem torusAnalyticL1Sphere_def (m n : ℕ) :
    torusAnalyticL1Sphere m n =
      {α ∈ torusAnalyticLInfBall m n | ∑ j : Fin n, (α j).natAbs = m} := by rfl

/-- `natAbs` membership characterization for `torusAnalyticL1Sphere`. -/
theorem mem_torusAnalyticL1Sphere_iff_natAbs {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusAnalyticL1Sphere m n ↔ (∀ j : Fin n, 0 ≤ α j) ∧ ∑ j : Fin n, (α j).natAbs = m := by
  rw [torusAnalyticL1Sphere_def, Finset.mem_filter, mem_torusAnalyticLInfBall]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ (h1 j).1, h2⟩, fun ⟨hpos, h2⟩ ↦ ⟨fun j ↦ ⟨hpos j, ?_⟩, h2⟩⟩
  have hj := Int.ofNat_le.mpr ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans h2.le)
  rwa [Int.natAbs_of_nonneg (hpos j)] at hj

/-- Membership characterization for `torusAnalyticL1Sphere`. -/
@[simp, grind =]
theorem mem_torusAnalyticL1Sphere {m n : ℕ} {α : Fin n → ℤ} :
    α ∈ torusAnalyticL1Sphere m n ↔ (∀ j : Fin n, 0 ≤ α j) ∧ ∑ j : Fin n, α j = (m : ℤ) := by
  rw [mem_torusAnalyticL1Sphere_iff_natAbs]
  exact and_congr_right fun hpos ↦ by
    rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum,
      Finset.sum_congr rfl fun j _ ↦ Int.natAbs_of_nonneg (hpos j)]

/-- `torusAnalyticL1Sphere m n` is a subset of `torusAnalyticL1Ball m n`. -/
theorem torusAnalyticL1Sphere_subset_torusAnalyticL1Ball (m n : ℕ) :
    torusAnalyticL1Sphere m n ⊆ torusAnalyticL1Ball m n := fun _ h ↦
  mem_torusAnalyticL1Ball.mpr ⟨(mem_torusAnalyticL1Sphere.mp h).1,
    (mem_torusAnalyticL1Sphere.mp h).2.le⟩

/-- `torusAnalyticL1Sphere m n` is a subset of `torusSymL1Sphere m n`. -/
theorem torusAnalyticL1Sphere_subset_torusSymL1Sphere (m n : ℕ) :
    torusAnalyticL1Sphere m n ⊆ torusSymL1Sphere m n := fun _ h ↦
  mem_torusSymL1Sphere.mpr (mem_torusAnalyticL1Sphere_iff_natAbs.mp h).2

/-- Exact cardinality of `torusSymLInfBall m n`: $|J_\infty(\le m, n)| = (2m + 1)^n$. -/
@[simp, grind =]
theorem card_torusSymLInfBall (m n : ℕ) : (torusSymLInfBall m n).card = (2 * m + 1) ^ n := by
  rw [torusSymLInfBall_def, Fintype.card_piFinset_const, Int.card_Icc,
    show (m : ℤ) + 1 - -(m : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

/-- Exact cardinality of `torusAnalyticLInfBall m n`: $|\Lambda_\infty(\le m, n)| = (m + 1)^n$. -/
@[simp, grind =]
theorem card_torusAnalyticLInfBall (m n : ℕ) : (torusAnalyticLInfBall m n).card = (m + 1) ^ n := by
  rw [torusAnalyticLInfBall_def, Fintype.card_piFinset_const, Int.card_Icc,
    show (m : ℤ) + 1 - 0 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

private lemma sum_range_choose_add_eq (m k : ℕ) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose (k + i) i = Nat.choose (k + 1 + m) m := by
  have h1 : (∑ i ∈ Finset.range (m + 1), Nat.choose (k + i) i) =
      ∑ i ∈ Finset.range (m + 1), Nat.choose (i + k) k :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm k i, ← Nat.choose_symm_add]
  rw [h1, Nat.sum_range_add_choose m k, show m + k + 1 = m + (k + 1) by omega,
    ← Nat.choose_symm_add, show m + (k + 1) = k + 1 + m by omega]

private lemma card_natAntidiagonalTuple :
    ∀ k m : ℕ, (Finset.Nat.antidiagonalTuple (k + 1) m).card = Nat.choose (k + m) m
  | 0, m => by simp
  | k + 1, m => by
    have hcard : (Finset.Nat.antidiagonalTuple (k + 2) m).card =
        (List.Nat.antidiagonalTuple (k + 2) m).length := rfl
    have hrec : ∀ p : ℕ × ℕ,
        (List.Nat.antidiagonalTuple (k + 1) p.2).length = Nat.choose (k + p.2) p.2 := fun p ↦
      card_natAntidiagonalTuple k p.2
    rw [hcard, List.Nat.antidiagonalTuple, List.length_flatMap]
    simp_rw [List.length_map, hrec]
    have hsum : ((List.Nat.antidiagonal m).map fun ni : ℕ × ℕ ↦ Nat.choose (k + ni.2) ni.2).sum =
        ∑ p ∈ Finset.antidiagonal m, Nat.choose (k + p.2) p.2 := rfl
    rw [hsum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j ↦ Nat.choose (k + j) j)]
    have href : (∑ i ∈ Finset.range (m + 1), Nat.choose (k + (m - i)) (m - i)) =
        ∑ i ∈ Finset.range (m + 1), Nat.choose (k + i) i := by
      simpa using Finset.sum_range_reflect (fun i ↦ Nat.choose (k + i) i) (m + 1)
    rw [Nat.succ_eq_add_one, href, sum_range_choose_add_eq]

/-- Exact cardinality of `torusAnalyticL1Sphere m n` (`1 ≤ n`):
$|\Lambda_1(m, n)| = \binom{n + m - 1}{m}$. -/
theorem card_torusAnalyticL1Sphere (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (torusAnalyticL1Sphere m n).card = Nat.choose (n + m - 1) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 1 + m - 1 = k + m by omega, ← card_natAntidiagonalTuple k m]
  refine Finset.card_bij (fun α _ j ↦ (α j).natAbs)
    (fun α hα ↦ Finset.Nat.mem_antidiagonalTuple.mpr (mem_torusAnalyticL1Sphere_iff_natAbs.mp hα).2)
    (fun α₁ h₁ α₂ h₂ heq ↦ funext fun j ↦ by
      rw [← Int.natAbs_of_nonneg ((mem_torusAnalyticL1Sphere_iff_natAbs.mp h₁).1 j),
        ← Int.natAbs_of_nonneg ((mem_torusAnalyticL1Sphere_iff_natAbs.mp h₂).1 j), congrFun heq j])
    fun u hu ↦ ⟨fun j ↦ (u j : ℤ), mem_torusAnalyticL1Sphere_iff_natAbs.mpr
      ⟨fun _ ↦ Int.natCast_nonneg _, by simpa using Finset.Nat.mem_antidiagonalTuple.mp hu⟩,
      funext fun j ↦ Int.natAbs_natCast (u j)⟩

/-- Exact cardinality of `torusAnalyticL1Ball m n`: $|\Lambda_1(\le m, n)| = \binom{n + m}{m}$. -/
@[simp, grind =]
theorem card_torusAnalyticL1Ball (m n : ℕ) :
    (torusAnalyticL1Ball m n).card = Nat.choose (n + m) m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : torusAnalyticL1Ball m 0 = {0} := by ext α; simp [Subsingleton.elim α 0]
    simp [heq]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hbi : torusAnalyticL1Ball m (k + 1) =
        (Finset.range (m + 1)).biUnion fun r ↦ torusAnalyticL1Sphere r (k + 1) := by
      ext α; simp only [mem_torusAnalyticL1Ball_iff_natAbs, Finset.mem_biUnion, Finset.mem_range,
        mem_torusAnalyticL1Sphere_iff_natAbs]
      exact ⟨fun ⟨hp, hs⟩ ↦ ⟨∑ j, (α j).natAbs, Nat.lt_succ_of_le hs, hp, rfl⟩,
        fun ⟨r, hr, hp, hs⟩ ↦ ⟨hp, hs.trans_le (Nat.lt_succ_iff.mp hr)⟩⟩
    rw [hbi, Finset.card_biUnion]
    · simp_rw [card_torusAnalyticL1Sphere _ (Nat.succ_pos k)]
      rw [Finset.sum_congr rfl fun r _ ↦ by rw [show k + 1 + r - 1 = k + r by omega],
        sum_range_choose_add_eq]
    · exact fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun α h₁ h₂ ↦
        hne ((mem_torusAnalyticL1Sphere_iff_natAbs.mp h₁).2.symm.trans
          (mem_torusAnalyticL1Sphere_iff_natAbs.mp h₂).2)

/-- Elementary exponential-power upper bound for $|\Lambda_1(m, n)| = \binom{n + m - 1}{m}$:
for `1 ≤ m` and `1 ≤ n`, `(Nat.choose (n + m - 1) m : ℝ) ≤ Real.exp m * (1 + n / m) ^ m`. -/
theorem choose_torusAnalyticL1Sphere_le_exp_mul_pow {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Nat.choose (n + m - 1) m : ℝ) ≤ Real.exp m * (1 + (n : ℝ) / m) ^ m := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hdesc : Nat.choose (n + m - 1) m * m.factorial ≤ (n + m) ^ m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) m)
  have hreal : (Nat.choose (n + m - 1) m : ℝ) ≤ ((n + m : ℝ) ^ m) / m.factorial := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr m.factorial_pos)]; exact_mod_cast hdesc
  have hrew : ((n + m : ℝ) ^ m) / m.factorial =
      ((m : ℝ) ^ m / m.factorial) * (1 + (n : ℝ) / m) ^ m := by
    rw [show 1 + (n : ℝ) / m = (n + m : ℝ) / m by field_simp; ring, div_pow]
    field_simp [pow_ne_zero m hm_pos.ne']
  exact hreal.trans (hrew.trans_le (mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m) (pow_nonneg (by positivity) m)))

/-- Cardinality of the radius-`0` symmetric $\ell_1$-sphere: $|J_1(0, n)| = 1$. -/
@[simp, grind =]
theorem card_torusSymL1Sphere_zero (n : ℕ) : (torusSymL1Sphere 0 n).card = 1 := by
  have heq : torusSymL1Sphere 0 n = {0} := by
    ext α; rw [mem_torusSymL1Sphere, Finset.mem_singleton]
    refine ⟨fun h0 ↦ funext fun j ↦ Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h0.le)), ?_⟩
    rintro rfl; simp
  rw [heq, Finset.card_singleton]

/-- Cardinality of `torusSymL1Ball m n` as the disjoint sum of sphere cardinalities. -/
theorem card_torusSymL1Ball_eq_sum (m n : ℕ) :
    (torusSymL1Ball m n).card = ∑ r ∈ Finset.range (m + 1), (torusSymL1Sphere r n).card := by
  have hbi : torusSymL1Ball m n =
      (Finset.range (m + 1)).biUnion fun r ↦ torusSymL1Sphere r n := by
    ext α; simp only [mem_torusSymL1Ball, Finset.mem_biUnion, Finset.mem_range,
      mem_torusSymL1Sphere]
    exact ⟨fun h ↦ ⟨∑ j, (α j).natAbs, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨r, hr, heq⟩ ↦ heq.trans_le (Nat.lt_succ_iff.mp hr)⟩
  rw [hbi, Finset.card_biUnion]; exact fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun α h₁ h₂ ↦
    hne ((mem_torusSymL1Sphere.mp h₁).symm.trans (mem_torusSymL1Sphere.mp h₂))

/-- Exact combinatorial cardinality of `torusSymL1Sphere m n` for `1 ≤ m`:
$|J_1(m, n)| = \sum_{k=1}^{\min(n, m)} 2^k \binom{n}{k} \binom{m - 1}{k - 1}$. -/
theorem card_torusSymL1Sphere {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (torusSymL1Sphere m n).card =
      ∑ k ∈ Finset.Icc 1 (min n m), 2 ^ k * Nat.choose n k * Nat.choose (m - 1) (k - 1) := by
  classical
  let suppOf : (Fin n → ℤ) → Finset (Fin n) := fun α ↦ Finset.univ.filter (fun j ↦ α j ≠ 0)
  let slice : Finset (Fin n) → Finset (Fin n → ℤ) := fun S ↦
    (torusSymL1Sphere m n).filter (fun α ↦ suppOf α = S)
  have hsum_supp_nat : ∀ α : Fin n → ℤ,
      ∑ j ∈ suppOf α, (α j).natAbs = ∑ j : Fin n, (α j).natAbs := fun α ↦
    Finset.sum_subset (Finset.subset_univ (suppOf α)) fun j _ hj ↦ by
      simp only [suppOf, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]
  have hsupp_card : ∀ α ∈ torusSymL1Sphere m n,
      (suppOf α).card ∈ Finset.Icc 1 (min n m) := fun α hα ↦ by
    have hsum_supp : ∑ j ∈ suppOf α, (α j).natAbs = m :=
      (hsum_supp_nat α).trans (mem_torusSymL1Sphere.mp hα)
    have hge1 : 1 ≤ (suppOf α).card := by
      by_contra h0; have hemp : suppOf α = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.sum_empty] at hsum_supp; omega
    have hlem : (suppOf α).card ≤ m :=
      calc (suppOf α).card = ∑ _ ∈ suppOf α, (1 : ℕ) := by simp
        _ ≤ ∑ j ∈ suppOf α, (α j).natAbs := Finset.sum_le_sum fun j hj ↦
            Int.natAbs_pos.mpr (Finset.mem_filter.mp hj).2
        _ = m := hsum_supp
    exact Finset.mem_Icc.mpr ⟨hge1, le_min ((Finset.card_le_univ _).trans (by simp)) hlem⟩
  let validSets : ℕ → Finset (Finset (Fin n)) := fun k ↦ Finset.powersetCard k Finset.univ
  have hpart : torusSymL1Sphere m n =
      (Finset.Icc 1 (min n m)).biUnion fun k ↦ (validSets k).biUnion slice := by
    ext α; simp only [Finset.mem_biUnion, slice, Finset.mem_filter, validSets,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun hα ↦ ⟨(suppOf α).card, hsupp_card α hα, suppOf α, rfl, hα, rfl⟩,
      fun ⟨_, _, _, _, hα, _⟩ ↦ hα⟩
  have hslice_card : ∀ {k : ℕ}, k ∈ Finset.Icc 1 (min n m) →
      ∀ S ∈ validSets k, (slice S).card = 2 ^ k * Nat.choose (m - 1) (k - 1) := by
    intro k hk S hS; obtain ⟨hk1, hk_min⟩ := Finset.mem_Icc.mp hk
    have hkm : k ≤ m := hk_min.trans (min_le_right n m)
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let target : Finset ((Fin k → Bool) × (Fin k → ℤ)) :=
      Finset.univ ×ˢ torusAnalyticL1Sphere (m - k) k
    have hbij : (slice S).card = target.card := by
      refine Finset.card_bij
        (fun α _ ↦ (fun i ↦ decide (0 < α (e i)), fun i ↦ |(α (e i))| - 1)) ?_ ?_ ?_
      · intro α hα; obtain ⟨hα_sph, hsupp⟩ := Finset.mem_filter.mp hα
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_torusAnalyticL1Sphere.mpr ⟨?_, ?_⟩⟩
        · intro i; have hei : (e i : Fin n) ∈ suppOf α := hsupp ▸ (e i).property
          linarith [Int.one_le_abs (Finset.mem_filter.mp hei).2]
        · have hsum_S : ∑ j ∈ S, |α j| = (m : ℤ) := by
            have hcast : ∑ j ∈ suppOf α, |α j| = ((∑ j ∈ suppOf α, (α j).natAbs : ℕ) : ℤ) := by
              rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ (Int.natCast_natAbs _).symm
            rw [← hsupp, hcast, hsum_supp_nat α, mem_torusSymL1Sphere.mp hα_sph]
          have hsum_e : (∑ i : Fin k, |α (e i)|) = ∑ j ∈ S, |α j| := by
            rw [← Finset.sum_coe_sort S]; exact Equiv.sum_comp e fun x : S ↦ |α x|
          simp only [Finset.sum_sub_distrib, hsum_e, hsum_S, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hkm]
      · intro α₁ h₁ α₂ h₂ heq
        obtain ⟨_, hsupp₁⟩ := Finset.mem_filter.mp h₁
        obtain ⟨_, hsupp₂⟩ := Finset.mem_filter.mp h₂
        ext j; by_cases hj : j ∈ S
        · let i := e.symm ⟨j, hj⟩
          have hij : (e i : Fin n) = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
          have hne₁ : α₁ j ≠ 0 :=
            (Finset.mem_filter.mp (show j ∈ suppOf α₁ from hsupp₁.symm ▸ hj)).2
          have hm_i : |α₁ j| = |α₂ j| := by
            have h := congrFun (Prod.mk.inj heq).2 i; simp only [hij] at h; linarith
          have hs_i : (0 < α₁ j) ↔ (0 < α₂ j) := by
            simpa [hij] using decide_eq_decide.mp (congrFun (Prod.mk.inj heq).1 i)
          rcases lt_trichotomy (α₁ j) 0 with hlt₁ | h0₁ | hgt₁
          · have hlt₂ : α₂ j < 0 := by
              have hnp : ¬ 0 < α₂ j := fun hp ↦ (not_lt_of_gt hlt₁) (hs_i.mpr hp)
              have hne₂ : α₂ j ≠ 0 :=
                (Finset.mem_filter.mp (show j ∈ suppOf α₂ from hsupp₂.symm ▸ hj)).2
              omega
            rw [abs_of_neg hlt₁, abs_of_neg hlt₂] at hm_i; linarith
          · exact absurd h0₁ hne₁
          · rw [abs_of_pos hgt₁, abs_of_pos (hs_i.mp hgt₁)] at hm_i; exact hm_i
        · have h10 : α₁ j = 0 := by
            by_contra hc; exact hj (hsupp₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
          have h20 : α₂ j = 0 := by
            by_contra hc; exact hj (hsupp₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
          exact h10.trans h20.symm
      · intro ⟨ε, β⟩ hεβ
        obtain ⟨_, hβ⟩ := Finset.mem_product.mp hεβ
        obtain ⟨hβ_pos, _⟩ := mem_torusAnalyticL1Sphere.mp hβ
        let α : Fin n → ℤ := fun j ↦
          if hj : j ∈ S then (if ε (e.symm ⟨j, hj⟩) then 1 else -1) * (β (e.symm ⟨j, hj⟩) + 1)
          else 0
        have hα_on : ∀ i : Fin k, α (e i) = (if ε i then 1 else -1) * (β i + 1) := fun i ↦ by
          have hj : (e i : Fin n) ∈ S := (e i).property
          simp only [α, hj, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        have hα_supp : suppOf α = S := by
          ext j; simp only [suppOf, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hj : j ∈ S
          · simp only [hj, iff_true, α, ↓reduceDIte]
            have hb : 0 ≤ β (e.symm ⟨j, hj⟩) := hβ_pos (e.symm ⟨j, hj⟩)
            cases ε (e.symm ⟨j, hj⟩) <;> simp <;> linarith
          · simp [α, hj]
        have hα_sph : α ∈ torusSymL1Sphere m n := by
          rw [mem_torusSymL1Sphere, ← hsum_supp_nat α, hα_supp, ← Finset.sum_coe_sort S,
            ← Equiv.sum_comp e (fun x : S ↦ (α x).natAbs)]
          have hterm : ∀ i : Fin k, (α (e i)).natAbs = (β i).natAbs + 1 := fun i ↦ by
            rw [hα_on i, ← Int.ofNat_inj, Int.natCast_natAbs, abs_mul]
            have hb : 0 ≤ β i := hβ_pos i
            have h1 : |(if ε i then (1 : ℤ) else -1)| = 1 := by cases ε i <;> simp
            rw [h1, one_mul, abs_of_nonneg (by linarith), Nat.cast_add,
              Int.natAbs_of_nonneg hb, Nat.cast_one]
          simp_rw [hterm]
          simp [Finset.sum_add_distrib, (mem_torusAnalyticL1Sphere_iff_natAbs.mp hβ).2, hkm]
        refine ⟨α, Finset.mem_filter.mpr ⟨hα_sph, hα_supp⟩, ?_⟩; ext i
        · simp only [hα_on i]; have hb : 0 ≤ β i := hβ_pos i; cases ε i <;> simp <;> linarith
        · simp only [hα_on i, abs_mul]
          have h1 : |(if ε i then (1 : ℤ) else -1)| = 1 := by cases ε i <;> simp
          rw [h1, one_mul, abs_of_nonneg (by linarith [hβ_pos i]), add_sub_cancel_right]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, card_torusAnalyticL1Sphere (m - k) hk1,
      show k + (m - k) - 1 = m - 1 by omega, ← Nat.choose_symm (by omega : m - k ≤ m - 1),
      show m - 1 - (m - k) = k - 1 by omega]
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun S hS ↦ hslice_card hk S hS, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; ring
    · exact fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun α h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ ?_
    simp only [Finset.mem_biUnion, validSets, Finset.mem_powersetCard, slice, Finset.mem_filter]
      at h₁ h₂
    obtain ⟨S₁, ⟨_, hk₁⟩, _, hs₁⟩ := h₁; obtain ⟨S₂, ⟨_, hk₂⟩, _, hs₂⟩ := h₂
    exact hne (hk₁.symm.trans ((congrArg Finset.card (hs₁.symm.trans hs₂)).trans hk₂))

/-! ### 3. Univariate Weissler Hypercontractive Inequality on `Circle` -/

namespace Circle

private lemma normSq_one_sub_conj_mul_sub (u w : ℂ) :
    Complex.normSq (1 - star w * u) - Complex.normSq (u - w) =
      (1 - Complex.normSq w) * (1 - Complex.normSq u) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im]; ring

private lemma norm_sub_le_norm_one_sub_conj_mul {u w : ℂ} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖u - w‖ ≤ ‖1 - star w * u‖ := by
  have hu2 : Complex.normSq u ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  have hw2 : Complex.normSq w ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hdiff : Complex.normSq (u - w) ≤ Complex.normSq (1 - star w * u) := by
    linarith [normSq_one_sub_conj_mul_sub u w, mul_nonneg (sub_nonneg.mpr hw2) (sub_nonneg.mpr hu2)]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hdiff
  exact (abs_le_of_sq_le_sq' hdiff (norm_nonneg (1 - star w * u))).2

private lemma norm_one_sub_conj_mul_circle (z : Circle) (w : ℂ) :
    ‖1 - star w * (z : ℂ)‖ = ‖(z : ℂ) - w‖ := by
  have hz : (z : ℂ) * star (z : ℂ) = 1 := by rw [star_coe_circle, mul_inv_cancel₀ (coe_ne_zero z)]
  have hfac : 1 - star w * (z : ℂ) = (z : ℂ) * star ((z : ℂ) - w) := by
    rw [star_sub, mul_sub, hz, mul_comm (star w) (z : ℂ)]
  rw [hfac, norm_mul, norm_coe, one_mul, norm_star]

private lemma integral_norm_sq_poly_scale (P : Polynomial ℂ) (r : ℝ) :
    ∫ z : Circle, ‖P.eval ((r : ℂ) * (z : ℂ))‖ ^ 2 ∂TauCeti.haarProb Circle =
      ∑ k ∈ Finset.range (P.natDegree + 1), (r ^ 2) ^ k * ‖P.coeff k‖ ^ 2 := by
  let emb : ℕ → Fin 1 → ℤ := fun k _ ↦ (k : ℤ)
  let S : Finset (Fin 1 → ℤ) := (Finset.range (P.natDegree + 1)).image emb
  let c : (Fin 1 → ℤ) → ℂ := fun α ↦
    if 0 ≤ α 0 ∧ (α 0).toNat ≤ P.natDegree then (r : ℂ) ^ (α 0).toNat * P.coeff (α 0).toNat else 0
  have hinj : Set.InjOn emb (Finset.range (P.natDegree + 1)) :=
    fun a _ b _ h ↦ Int.ofNat.inj (congrFun h 0)
  have heval : ∀ z : Fin 1 → Circle,
      P.eval ((r : ℂ) * (z 0 : ℂ)) = ∑ α ∈ S, c α * ∏ j : Fin 1, (z j : ℂ) ^ (α j) := fun z ↦ by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [emb, c, Int.natCast_nonneg, Int.toNat_natCast, hk_le, and_self, ↓reduceIte,
      Fin.prod_univ_one, zpow_natCast, mul_pow]; ring
  have hpi : ∫ z : Circle, ‖P.eval ((r : ℂ) * (z : ℂ))‖ ^ 2 ∂TauCeti.haarProb Circle =
      ∫ z : Fin 1 → Circle, ‖P.eval ((r : ℂ) * (z 0 : ℂ))‖ ^ 2
        ∂TauCeti.haarProb (Fin 1 → Circle) := by
    have hcont : Continuous (fun z : Fin 1 → Circle ↦ ‖P.eval ((r : ℂ) * (z 0 : ℂ))‖ ^ 2) :=
      ((P.continuous.comp (continuous_const.mul (continuous_coe.comp
        (continuous_apply 0)))).norm.pow 2)
    rw [integral_haarProb_pi_fin_succ (integrable_of_continuous_haarProb hcont)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
  rw [hpi]; simp_rw [heval]; rw [integral_norm_sq_trigPoly_pi S c, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [emb, c, Int.natCast_nonneg, Int.toNat_natCast, hk_le, and_self, ↓reduceIte, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [← pow_mul, mul_comm k 2, pow_mul, sq_abs]

private lemma exists_reflected_factorization {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ (c₀ : ℂ) (M : List ℂ), c₀ ≠ 0 ∧ (∀ β ∈ M, ‖β‖ ≤ 1) ∧
      (∀ z : Circle, ‖(Polynomial.C c₀ *
        (M.map (fun β ↦ 1 - Polynomial.C β * Polynomial.X)).prod).eval (z : ℂ)‖ =
          ‖P.eval (z : ℂ)‖) ∧
      (∀ u : ℂ, ‖u‖ ≤ 1 → ‖P.eval u‖ ≤ ‖(Polynomial.C c₀ *
        (M.map (fun β ↦ 1 - Polynomial.C β * Polynomial.X)).prod).eval u‖) := by
  have hsplit := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits P)
  obtain ⟨L, hL⟩ := Quotient.exists_rep P.roots
  have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hP_eq : P = Polynomial.C P.leadingCoeff *
      (L.map (fun w ↦ Polynomial.X - Polynomial.C w)).prod := by
    conv_lhs => rw [hsplit]
    congr 1; rw [← hL]; rfl
  suffices hlist : ∀ L : List ℂ, ∃ (c₁ : ℂ) (M : List ℂ), c₁ ≠ 0 ∧ (∀ β ∈ M, ‖β‖ ≤ 1) ∧
      (∀ z : Circle, ‖(Polynomial.C c₁ *
        (M.map (fun β ↦ 1 - Polynomial.C β * Polynomial.X)).prod).eval (z : ℂ)‖ =
          ‖((L.map (fun w ↦ Polynomial.X - Polynomial.C w)).prod).eval (z : ℂ)‖) ∧
      (∀ u : ℂ, ‖u‖ ≤ 1 → ‖((L.map (fun w ↦ Polynomial.X - Polynomial.C w)).prod).eval u‖ ≤
        ‖(Polynomial.C c₁ *
          (M.map (fun β ↦ 1 - Polynomial.C β * Polynomial.X)).prod).eval u‖) by
    obtain ⟨c₁, M, hc₁, hM, hmod, hdom⟩ := hlist L
    refine ⟨P.leadingCoeff * c₁, M, mul_ne_zero hlead hc₁, hM, fun z ↦ ?_, fun u hu ↦ ?_⟩
    · conv_rhs => rw [hP_eq]
      rw [Polynomial.C_mul, mul_assoc, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hmod z,
        Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
    · conv_lhs => rw [hP_eq]
      rw [Polynomial.C_mul, mul_assoc, Polynomial.eval_mul, Polynomial.eval_C, norm_mul,
        Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
      exact mul_le_mul_of_nonneg_left (hdom u hu) (norm_nonneg _)
  intro L; induction L with
  | nil => exact ⟨1, [], one_ne_zero, by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  | cons w tail ih =>
    obtain ⟨c₁, M, hc₁, hM, hmod, hdom⟩ := ih
    let Ptail := (M.map (fun β ↦ 1 - Polynomial.C β * Polynomial.X)).prod
    let Ltail := (tail.map (fun w ↦ Polynomial.X - Polynomial.C w)).prod
    by_cases hw : ‖w‖ < 1
    · refine ⟨c₁, star w :: M, hc₁, ?_, fun z ↦ ?_, fun u hu ↦ ?_⟩
      · intro β hβ; rcases List.mem_cons.mp hβ with rfl | hβM
        · exact (norm_star w).trans_le hw.le
        · exact hM β hβM
      · change ‖(Polynomial.C c₁ * ((1 - Polynomial.C (star w) * Polynomial.X) * Ptail)).eval
          (z : ℂ)‖ = ‖((Polynomial.X - Polynomial.C w) * Ltail).eval (z : ℂ)‖
        rw [show Polynomial.C c₁ * ((1 - Polynomial.C (star w) * Polynomial.X) * Ptail) =
            (1 - Polynomial.C (star w) * Polynomial.X) * (Polynomial.C c₁ * Ptail) by ring,
          Polynomial.eval_mul, norm_mul, hmod z, Polynomial.eval_mul, norm_mul]
        congr 1; simpa [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] using
          norm_one_sub_conj_mul_circle z w
      · change ‖((Polynomial.X - Polynomial.C w) * Ltail).eval u‖ ≤
          ‖(Polynomial.C c₁ * ((1 - Polynomial.C (star w) * Polynomial.X) * Ptail)).eval u‖
        rw [show Polynomial.C c₁ * ((1 - Polynomial.C (star w) * Polynomial.X) * Ptail) =
            (1 - Polynomial.C (star w) * Polynomial.X) * (Polynomial.C c₁ * Ptail) by ring,
          Polynomial.eval_mul, norm_mul, Polynomial.eval_mul, norm_mul]
        have hf1 : ‖(Polynomial.X - Polynomial.C w).eval u‖ ≤
            ‖(1 - Polynomial.C (star w) * Polynomial.X).eval u‖ := by
          simpa [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X] using
            norm_sub_le_norm_one_sub_conj_mul hu hw.le
        exact mul_le_mul hf1 (hdom u hu) (norm_nonneg _) (norm_nonneg _)
    · push Not at hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
      refine ⟨-w * c₁, w⁻¹ :: M, mul_ne_zero (neg_ne_zero.mpr hw0) hc₁,
        ?_, fun z ↦ ?_, fun u hu ↦ ?_⟩
      · intro β hβ; rcases List.mem_cons.mp hβ with rfl | hβM
        · rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
        · exact hM β hβM
      · have hev : (Polynomial.C (-w) * (1 - Polynomial.C w⁻¹ * Polynomial.X)).eval (z : ℂ) =
            (Polynomial.X - Polynomial.C w).eval (z : ℂ) := by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_one, Polynomial.eval_X]; field_simp [hw0]; ring
        change ‖(Polynomial.C (-w * c₁) *
          ((1 - Polynomial.C w⁻¹ * Polynomial.X) * Ptail)).eval (z : ℂ)‖ =
          ‖((Polynomial.X - Polynomial.C w) * Ltail).eval (z : ℂ)‖
        rw [show Polynomial.C (-w * c₁) * ((1 - Polynomial.C w⁻¹ * Polynomial.X) * Ptail) =
            (Polynomial.C (-w) * (1 - Polynomial.C w⁻¹ * Polynomial.X)) *
              (Polynomial.C c₁ * Ptail) by rw [Polynomial.C_mul]; ring,
          Polynomial.eval_mul, norm_mul, hev, hmod z, Polynomial.eval_mul, norm_mul]
      · have hev : (Polynomial.C (-w) * (1 - Polynomial.C w⁻¹ * Polynomial.X)).eval u =
            (Polynomial.X - Polynomial.C w).eval u := by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_one, Polynomial.eval_X]; field_simp [hw0]; ring
        change ‖((Polynomial.X - Polynomial.C w) * Ltail).eval u‖ ≤
          ‖(Polynomial.C (-w * c₁) * ((1 - Polynomial.C w⁻¹ * Polynomial.X) * Ptail)).eval u‖
        rw [show Polynomial.C (-w * c₁) * ((1 - Polynomial.C w⁻¹ * Polynomial.X) * Ptail) =
            (Polynomial.C (-w) * (1 - Polynomial.C w⁻¹ * Polynomial.X)) *
              (Polynomial.C c₁ * Ptail) by rw [Polynomial.C_mul]; ring,
          Polynomial.eval_mul, norm_mul, Polynomial.eval_mul, norm_mul, hev]
        exact mul_le_mul_of_nonneg_left (hdom u hu) (norm_nonneg _)

private lemma cauchy_prod_powerSeries {a b : ℕ → ℂ} {u : ℂ} (hu : ‖u‖ ≤ 1)
    (ha : Summable fun k ↦ ‖a k‖) (hb : Summable fun k ↦ ‖b k‖)
    {va vb : ℂ} (hsa : HasSum (fun k ↦ a k * u ^ k) va)
    (hsb : HasSum (fun k ↦ b k * u ^ k) vb) :
    (Summable fun n ↦ ‖∑ i ∈ Finset.range (n + 1), a i * b (n - i)‖) ∧
      HasSum (fun n ↦ (∑ i ∈ Finset.range (n + 1), a i * b (n - i)) * u ^ n) (va * vb) := by
  let c : ℕ → ℂ := fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
  have hc_sum : Summable fun n ↦ ‖c n‖ := summable_norm_sum_mul_range_of_summable_norm ha hb
  have hbd : ∀ {g : ℕ → ℂ}, (Summable fun k ↦ ‖g k‖) → Summable fun k ↦ ‖g k * u ^ k‖ :=
    fun hg ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg u) hu)) hg
  have hprod := hasSum_sum_range_mul_of_summable_norm (hbd ha) (hbd hb)
  rw [hsa.tsum_eq, hsb.tsum_eq] at hprod
  refine ⟨hc_sum, hprod.congr_fun fun n ↦ ?_⟩
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show u ^ n = u ^ (i + (n - i)) by
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))], pow_add]; ring

private lemma exists_sqrt_powerSeries (c₀ : ℂ) (Γ : List ℂ) (hΓ : ∀ γ ∈ Γ, ‖γ‖ < 1) :
    ∃ a : ℕ → ℂ, (Summable fun k ↦ ‖a k‖) ∧
      ∀ z : Circle, ∃ w : ℂ, HasSum (fun k ↦ a k * (z : ℂ) ^ k) w ∧
        w ^ 2 = c₀ * (Γ.map (fun γ ↦ 1 - γ * (z : ℂ))).prod := by
  induction Γ with
  | nil =>
    let s₀ : ℂ := if c₀ = 0 then 0 else c₀ ^ (1 / 2 : ℂ)
    have hs₀ : s₀ ^ 2 = c₀ := by
      by_cases hc : c₀ = 0
      · simp [s₀, hc]
      · simp only [s₀, hc, ↓reduceIte, sq, Complex.cpow_def_of_ne_zero hc, ← Complex.exp_add]
        rw [show Complex.log c₀ * (1 / 2 : ℂ) + Complex.log c₀ * (1 / 2 : ℂ) =
          Complex.log c₀ by ring, Complex.exp_log hc]
    refine ⟨fun k ↦ if k = 0 then s₀ else 0, summable_of_ne_finset_zero (s := {0}) fun k hk ↦
      by simp [Finset.notMem_singleton.mp hk], fun z ↦ ⟨s₀, ?_, by simp [hs₀]⟩⟩
    refine (hasSum_ite_eq (0 : ℕ) s₀).congr_fun fun k ↦ ?_; split_ifs with hk <;> simp [hk]
  | cons γ tail ih =>
    have hγ : ‖γ‖ < 1 := hΓ γ List.mem_cons_self
    obtain ⟨b, hb_sum, hb_eval⟩ := ih fun δ hδ ↦ hΓ δ (List.mem_cons_of_mem γ hδ)
    have hp := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))
    have hbin_eval (k : ℕ) (x : ℂ) :
        binomialSeries ℂ (1 / 2 : ℂ) k (fun _ ↦ x) = Ring.choose (1 / 2 : ℂ) k * x ^ k := by
      rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    let f : ℕ → ℂ := fun k ↦ Ring.choose (1 / 2 : ℂ) k * (-γ) ^ k
    have hmem_neg : (-γ : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hγ
    have hf_sum : Summable fun k ↦ ‖f k‖ := ((binomialSeries ℂ (1 / 2 : ℂ)).summable_norm_apply
      (Metric.eball_subset_eball hp.r_le hmem_neg)).congr fun k ↦ congrArg norm (hbin_eval k (-γ))
    let a : ℕ → ℂ := fun n ↦ ∑ i ∈ Finset.range (n + 1), f i * b (n - i)
    obtain ⟨wb₁, hsb₁, _⟩ := hb_eval 1
    have hsf_1 : HasSum (fun k ↦ f k * (1 : ℂ) ^ k) ((1 + (0 + -γ)) ^ (1 / 2 : ℂ)) :=
      (hp.hasSum hmem_neg).congr_fun fun k ↦ by rw [hbin_eval k (-γ), one_pow, mul_one]
    have ha_sum : Summable fun n ↦ ‖a n‖ :=
      (cauchy_prod_powerSeries (u := 1) (by simp) hf_sum hb_sum hsf_1 hsb₁).1
    refine ⟨a, ha_sum, fun z ↦ ?_⟩
    obtain ⟨wb, hsb, hwb_sq⟩ := hb_eval z
    have hmem_z : -(γ * (z : ℂ)) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg, norm_mul, norm_coe, mul_one,
        ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hγ
    have hsf_z : HasSum (fun k ↦ f k * (z : ℂ) ^ k) ((1 - γ * (z : ℂ)) ^ (1 / 2 : ℂ)) := by
      rw [sub_eq_add_neg, ← zero_add (-(γ * (z : ℂ)))]
      exact (hp.hasSum hmem_z).congr_fun fun k ↦ by
        rw [hbin_eval k (-(γ * (z : ℂ))), show -(γ * (z : ℂ)) = (-γ) * (z : ℂ) by ring,
          mul_pow, ← mul_assoc]
    refine ⟨(1 - γ * (z : ℂ)) ^ (1 / 2 : ℂ) * wb,
      (cauchy_prod_powerSeries (u := (z : ℂ)) (norm_coe z).le hf_sum hb_sum hsf_z hsb).2, ?_⟩
    have hne : 1 - γ * (z : ℂ) ≠ 0 := fun h0 ↦ by
      have hn1 : ‖γ * (z : ℂ)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, norm_coe, mul_one] at hn1; exact hγ.ne hn1
    have hsq_factor : ((1 - γ * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = 1 - γ * (z : ℂ) := by
      rw [sq, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_add,
        show Complex.log (1 - γ * (z : ℂ)) * (1 / 2 : ℂ) +
          Complex.log (1 - γ * (z : ℂ)) * (1 / 2 : ℂ) = Complex.log (1 - γ * (z : ℂ)) by ring,
        Complex.exp_log hne]
    rw [mul_pow, hsq_factor, hwb_sq, List.map_cons, List.prod_cons, mul_left_comm]

/-- **Weissler's univariate hypercontractive inequality on `Circle`**:
$(\sum_{k=0}^d 2^{-k} \|c_k\|^2)^{1/2} \le \int_{\mathbb{T}} \|\sum_{k=0}^d c_k z^k\|\,d\mu$. -/
theorem weissler_one_dim (d : ℕ) (c : ℕ → ℂ) :
    Real.sqrt (∑ k ∈ Finset.range (d + 1), (2 : ℝ)⁻¹ ^ k * ‖c k‖ ^ 2) ≤
      ∫ z : Circle, ‖∑ k ∈ Finset.range (d + 1), c k * (z : ℂ) ^ k‖
        ∂TauCeti.haarProb Circle := by
  let P : Polynomial ℂ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k
  have hP_eval (u : ℂ) : P.eval u = ∑ k ∈ Finset.range (d + 1), c k * u ^ k := by
    simp [P, Polynomial.eval_finsetSum]
  have hP_coeff (k : ℕ) (hk : k ∈ Finset.range (d + 1)) : P.coeff k = c k := by simp [P, hk]
  have hP_deg : P.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_X_pow_le (c k) k).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  simp_rw [← hP_eval]
  by_cases hP0 : P = 0
  · have hc0 (k : ℕ) (hk : k ∈ Finset.range (d + 1)) : c k = 0 := by
      rw [← hP_coeff k hk, hP0, Polynomial.coeff_zero]
    rw [Finset.sum_eq_zero fun k hk ↦ by simp [hc0 k hk], Real.sqrt_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨c₀, M, _, hM, hQ_mod, hQ_dom⟩ := exists_reflected_factorization hP0
  let Q : Polynomial ℂ :=
    Polynomial.C c₀ * (M.map (fun β ↦ 1 - Polynomial.C β * Polynomial.X)).prod
  have hLHS_le : ∑ k ∈ Finset.range (d + 1), (2 : ℝ)⁻¹ ^ k * ‖c k‖ ^ 2 ≤
      ∑ k ∈ Finset.range (Q.natDegree + 1), (2 : ℝ)⁻¹ ^ k * ‖Q.coeff k‖ ^ 2 := by
    let r : ℝ := (Real.sqrt 2)⁻¹
    have hr_sq : r ^ 2 = (2 : ℝ)⁻¹ := by dsimp [r]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hr_le : ‖(r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by norm_num))
    have hsumP : ∑ k ∈ Finset.range (d + 1), (2 : ℝ)⁻¹ ^ k * ‖c k‖ ^ 2 =
        ∫ z : Circle, ‖P.eval ((r : ℂ) * (z : ℂ))‖ ^ 2 ∂TauCeti.haarProb Circle := by
      rw [integral_norm_sq_poly_scale P r, hr_sq]
      calc ∑ k ∈ Finset.range (d + 1), (2 : ℝ)⁻¹ ^ k * ‖c k‖ ^ 2
          = ∑ k ∈ Finset.range (d + 1), (2 : ℝ)⁻¹ ^ k * ‖P.coeff k‖ ^ 2 :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hP_coeff k hk]
        _ = ∑ k ∈ Finset.range (P.natDegree + 1), (2 : ℝ)⁻¹ ^ k * ‖P.coeff k‖ ^ 2 :=
            (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hP_deg)) fun k _ hk_not ↦
              by simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk_not; omega)]).symm
    rw [hsumP, ← hr_sq, ← integral_norm_sq_poly_scale Q r]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_of_continuous_haarProb
        ((Q.continuous.comp (continuous_const.mul continuous_coe)).norm.pow 2))
      (Eventually.of_forall fun z ↦ pow_le_pow_left₀ (norm_nonneg _)
        (hQ_dom _ (by rw [norm_mul, norm_coe, mul_one]; exact hr_le)) 2)
  have hQ_rho : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∑ k ∈ Finset.range (Q.natDegree + 1),
          (2 : ℝ)⁻¹ ^ k * (ρ ^ 2) ^ k * ‖Q.coeff k‖ ^ 2 ≤
        (∫ z : Circle, ‖Q.eval ((ρ : ℂ) * (z : ℂ))‖ ∂TauCeti.haarProb Circle) ^ 2 := by
    intro ρ hρ0 hρ1
    let Γ : List ℂ := M.map (fun β ↦ (ρ : ℂ) * β)
    have hΓ : ∀ γ ∈ Γ, ‖γ‖ < 1 := fun γ hγ ↦ by
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hγ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le (hM β hβ)).trans_lt hρ1
    obtain ⟨a, ha_sum, ha_eval⟩ := exists_sqrt_powerSeries c₀ Γ hΓ
    have hlist_eval : ∀ (L : List ℂ) (z : Circle),
        ((L.map (fun β ↦ 1 - Polynomial.C β * Polynomial.X)).prod).eval ((ρ : ℂ) * (z : ℂ)) =
          (L.map (fun β ↦ 1 - ((ρ : ℂ) * β) * (z : ℂ))).prod := fun L z ↦ by
      induction L with
      | nil => simp
      | cons β tail ih =>
        simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, ih]; ring
    have hQ_fac : ∀ z : Circle,
        Q.eval ((ρ : ℂ) * (z : ℂ)) = c₀ * (Γ.map (fun γ ↦ 1 - γ * (z : ℂ))).prod := fun z ↦ by
      simp only [Q, Γ, Polynomial.eval_mul, Polynomial.eval_C, List.map_map, Function.comp_def,
        hlist_eval M z]
    have ha_z_sum : ∀ z : Circle, Summable fun k ↦ a k * (z : ℂ) ^ k := fun z ↦
      .of_norm <| by simpa [norm_coe] using ha_sum
    let F : C(Circle, ℂ) := ⟨fun z ↦ ∑' k : ℕ, a k * (z : ℂ) ^ k,
      continuous_tsum (fun k ↦ continuous_const.mul (continuous_coe.pow k)) ha_sum
        fun k z ↦ by simp [norm_coe]⟩
    have hF_sq : ∀ z : Circle, (F z) ^ 2 = Q.eval ((ρ : ℂ) * (z : ℂ)) := fun z ↦ by
      obtain ⟨w, hsw, hw2⟩ := ha_eval z
      change (∑' k : ℕ, a k * (z : ℂ) ^ k) ^ 2 = _; rw [hsw.tsum_eq, hw2, hQ_fac z]
    have hF_coeff : ∀ m : ℤ, PontryaginDual.fourierCoeff F (PontryaginDual.zpowHom m) =
        if 0 ≤ m then a m.toNat else 0 := fun m ↦ by
      rw [PontryaginDual.fourierCoeff_def]
      have hterm_sum : ∀ z : Circle,
          HasSum (fun k : ℕ ↦ a k * (z : ℂ) ^ ((k : ℤ) - m))
            (star ((PontryaginDual.zpowHom m z : Circle) : ℂ) * F z) := fun z ↦ by
        have h1 : star ((PontryaginDual.zpowHom m z : Circle) : ℂ) = (z : ℂ) ^ (-m) := by
          rw [PontryaginDual.zpowHom_apply, star_coe_circle, ← coe_inv, ← zpow_neg, coe_zpow]
        rw [h1]
        exact ((ha_z_sum z).hasSum.mul_left ((z : ℂ) ^ (-m))).congr_fun fun k ↦ by
          rw [← mul_assoc, mul_comm ((z : ℂ) ^ (-m)), mul_assoc, ← zpow_natCast,
            ← zpow_add₀ (coe_ne_zero z), add_comm, sub_eq_add_neg]
      have hint_sum := hasSum_integral_of_dominated_convergence (μ := TauCeti.haarProb Circle)
        (F := fun k (z : Circle) ↦ a k * (z : ℂ) ^ ((k : ℤ) - m)) (fun k (_ : Circle) ↦ ‖a k‖)
        (fun k ↦ (continuous_const.mul (continuous_coe_zpow ((k : ℤ) - m))).aestronglyMeasurable)
        (fun k ↦ Eventually.of_forall fun z ↦ by
          rw [norm_mul, norm_zpow, norm_coe, one_zpow, mul_one])
        (Eventually.of_forall fun _ ↦ ha_sum) (integrable_const _) (Eventually.of_forall hterm_sum)
      rw [← hint_sum.tsum_eq]
      have hterm_int : ∀ k : ℕ,
          (∫ z : Circle, a k * (z : ℂ) ^ ((k : ℤ) - m) ∂TauCeti.haarProb Circle) =
            if (k : ℤ) = m then a k else 0 := fun k ↦ by
        rw [integral_const_mul, integral_zpow_haarProb]
        by_cases hkm : (k : ℤ) = m <;> simp [hkm, sub_eq_zero]
      simp_rw [hterm_int]
      by_cases hm : 0 ≤ m
      · simp only [hm, ↓reduceIte]; rw [tsum_eq_single m.toNat]
        · simp [Int.toNat_of_nonneg hm]
        · intro k hk; have hne : (k : ℤ) ≠ m := fun heq ↦ hk (by omega); simp [hne]
      · simp only [hm, ↓reduceIte]
        have h0 : ∀ k : ℕ, (if (k : ℤ) = m then a k else 0) = 0 := fun k ↦ by
          have : (k : ℤ) ≠ m := by omega
          simp [this]
        simp_rw [h0, tsum_zero]
    have hp_nat : HasSum (fun k : ℕ ↦ ‖a k‖ ^ 2)
        (∫ z : Circle, ‖F z‖ ^ 2 ∂TauCeti.haarProb Circle) := by
      have hp_int : HasSum (fun m : ℤ ↦ ‖PontryaginDual.fourierCoeff F
          (PontryaginDual.zpowHom m)‖ ^ 2) (∫ z : Circle, ‖F z‖ ^ 2 ∂TauCeti.haarProb Circle) := by
        let eZ : ℤ ≃ PontryaginDual Circle :=
          { toFun := fun m ↦ PontryaginDual.zpowEquiv (Multiplicative.ofAdd m)
            invFun := fun χ ↦ Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm χ)
            left_inv := fun m ↦ by simp
            right_inv := fun χ ↦ by simp }
        refine ((Equiv.hasSum_iff eZ).mpr
          (PontryaginDual.hasSum_norm_sq_fourierCoeff F)).congr_fun fun m ↦ ?_
        have heq_hom : eZ m = PontryaginDual.zpowHom m := PontryaginDual.ext fun z ↦ by
          change PontryaginDual.zpowEquiv (Multiplicative.ofAdd m) z = _
          rw [PontryaginDual.zpowEquiv_apply, PontryaginDual.zpowHom_apply]; rfl
        dsimp only [Function.comp_apply]; rw [heq_hom]
      simp_rw [hF_coeff] at hp_int
      have hp_nat' := ((Nat.cast_injective (R := ℤ)).hasSum_iff (fun m hm ↦ by
        have hneg : ¬ 0 ≤ m := fun h0 ↦ hm ⟨m.toNat, Int.toNat_of_nonneg h0⟩
        simp [hneg])).mpr hp_int
      exact hp_nat'.congr_fun fun k ↦ by simp [Function.comp_apply]
    have ha2_sum : Summable fun k : ℕ ↦ ‖a k‖ ^ 2 := hp_nat.summable
    have hparseval_F : ∑' k : ℕ, ‖a k‖ ^ 2 =
        ∫ z : Circle, ‖Q.eval ((ρ : ℂ) * (z : ℂ))‖ ∂TauCeti.haarProb Circle := by
      rw [hp_nat.tsum_eq]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        change ‖F z‖ ^ 2 = ‖Q.eval ((ρ : ℂ) * (z : ℂ))‖; rw [← norm_pow, hF_sq z])
    have hQ_coeff : ∀ k : ℕ,
        (ρ : ℂ) ^ k * Q.coeff k = ∑ i ∈ Finset.range (k + 1), a i * a (k - i) := fun k ↦ by
      let b : ℕ → ℂ := fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * a (n - i)
      have hb_int : ∀ n : ℕ,
          (∫ z : Circle, (z : ℂ) ^ (-(k : ℤ)) * (b n * (z : ℂ) ^ n) ∂TauCeti.haarProb Circle) =
            if n = k then b n else 0 := fun n ↦ by
        have hz : ∀ z : Circle, (z : ℂ) ^ (-(k : ℤ)) * (b n * (z : ℂ) ^ n) =
            b n * (z : ℂ) ^ ((n : ℤ) - k) := fun z ↦ by
          rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (coe_ne_zero z), neg_add_eq_sub]
        simp_rw [hz, integral_const_mul, integral_zpow_haarProb]
        by_cases hnk : n = k <;> simp [hnk, sub_eq_zero]
      have hb_sum : Summable fun n : ℕ ↦ ‖b n‖ :=
        (cauchy_prod_powerSeries (u := 1) (by simp) ha_sum ha_sum
          (by simpa using (ha_z_sum 1).hasSum) (by simpa using (ha_z_sum 1).hasSum)).1
      have hdom := hasSum_integral_of_dominated_convergence (μ := TauCeti.haarProb Circle)
        (F := fun n (z : Circle) ↦ (z : ℂ) ^ (-(k : ℤ)) * (b n * (z : ℂ) ^ n))
        (fun n (_ : Circle) ↦ ‖b n‖)
        (fun n ↦ ((continuous_coe_zpow (-(k : ℤ))).mul
          (continuous_const.mul (continuous_coe.pow n))).aestronglyMeasurable)
        (fun n ↦ Eventually.of_forall fun z ↦ by
          rw [norm_mul, norm_zpow, norm_coe, one_zpow, one_mul, norm_mul, norm_pow, norm_coe,
            one_pow, mul_one])
        (Eventually.of_forall fun _ ↦ hb_sum) (integrable_const _)
        (Eventually.of_forall fun z ↦ by
          have hc := (cauchy_prod_powerSeries (u := (z : ℂ)) (norm_coe z).le
            ha_sum ha_sum (ha_z_sum z).hasSum (ha_z_sum z).hasSum).2
          have hFF : (∑' m : ℕ, a m * (z : ℂ) ^ m) * (∑' m : ℕ, a m * (z : ℂ) ^ m) =
              Q.eval ((ρ : ℂ) * (z : ℂ)) := by rw [← sq]; exact hF_sq z
          rw [hFF] at hc; exact hc.mul_left ((z : ℂ) ^ (-(k : ℤ))))
      have rhs_eq : (∫ z : Circle, (z : ℂ) ^ (-(k : ℤ)) * Q.eval ((ρ : ℂ) * (z : ℂ))
          ∂TauCeti.haarProb Circle) = b k := by
        rw [← hdom.tsum_eq]; simp_rw [hb_int]; exact tsum_ite_eq k b
      have lhs_eq : (∫ z : Circle, (z : ℂ) ^ (-(k : ℤ)) * Q.eval ((ρ : ℂ) * (z : ℂ))
          ∂TauCeti.haarProb Circle) = (ρ : ℂ) ^ k * Q.coeff k := by
        simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        rw [integral_finsetSum (f := fun j (z : Circle) ↦
            (z : ℂ) ^ (-(k : ℤ)) * (Q.coeff j * ((ρ : ℂ) * (z : ℂ)) ^ j)) _
          fun j _ ↦ integrable_of_continuous_haarProb
            ((continuous_coe_zpow (-(k : ℤ))).mul
              (continuous_const.mul ((continuous_const.mul continuous_coe).pow j)))]
        have hj_eq : ∀ j : ℕ, (∫ z : Circle,
            (z : ℂ) ^ (-(k : ℤ)) * (Q.coeff j * ((ρ : ℂ) * (z : ℂ)) ^ j)
            ∂TauCeti.haarProb Circle) = if j = k then (ρ : ℂ) ^ k * Q.coeff k else 0 := fun j ↦ by
          have hz : ∀ z : Circle, (z : ℂ) ^ (-(k : ℤ)) * (Q.coeff j * ((ρ : ℂ) * (z : ℂ)) ^ j) =
              ((ρ : ℂ) ^ j * Q.coeff j) * (z : ℂ) ^ ((j : ℤ) - k) := fun z ↦
            calc (z : ℂ) ^ (-(k : ℤ)) * (Q.coeff j * ((ρ : ℂ) * (z : ℂ)) ^ j)
                = ((ρ : ℂ) ^ j * Q.coeff j) * ((z : ℂ) ^ (-(k : ℤ)) * (z : ℂ) ^ (j : ℤ)) := by
                  rw [mul_pow, zpow_natCast]; ring
              _ = ((ρ : ℂ) ^ j * Q.coeff j) * (z : ℂ) ^ ((j : ℤ) - k) := by
                  rw [← zpow_add₀ (coe_ne_zero z), neg_add_eq_sub]
          simp_rw [hz, integral_const_mul, integral_zpow_haarProb]
          by_cases hjk : j = k <;> simp [hjk, sub_eq_zero]
        simp_rw [hj_eq, Finset.sum_ite_eq']
        by_cases hk_lt : k ∈ Finset.range (Q.natDegree + 1)
        · simp [hk_lt]
        · simp [hk_lt, Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk_lt; omega)]
      exact lhs_eq.symm.trans rhs_eq
    have h2k : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ihm => have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [pow_succ]; omega
    have hterm_le : ∀ k : ℕ,
        (2 : ℝ)⁻¹ ^ k * (ρ ^ 2) ^ k * ‖Q.coeff k‖ ^ 2 ≤
          ∑ i ∈ Finset.range (k + 1), ‖a i‖ ^ 2 * ‖a (k - i)‖ ^ 2 := fun k ↦ by
      have hk_pow : (2 : ℝ)⁻¹ ^ k * (k + 1 : ℝ) ≤ 1 := by
        rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]; exact_mod_cast h2k k
      have hnorm_eq : (ρ ^ 2) ^ k * ‖Q.coeff k‖ ^ 2 = ‖(ρ : ℂ) ^ k * Q.coeff k‖ ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_pow, ← pow_mul,
          mul_comm 2 k, pow_mul]
      rw [mul_assoc, hnorm_eq, hQ_coeff k]
      have hcs : ‖∑ i ∈ Finset.range (k + 1), a i * a (k - i)‖ ^ 2 ≤
          (k + 1 : ℝ) * ∑ i ∈ Finset.range (k + 1), ‖a i‖ ^ 2 * ‖a (k - i)‖ ^ 2 := by
        have hle := (norm_sum_le _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ by rw [← one_mul ‖a i * a (k - i)‖, norm_mul]).trans <|
            Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (k + 1)) (fun _ ↦ (1 : ℝ))
              (fun i ↦ ‖a i‖ * ‖a (k - i)‖)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
        simpa [Finset.card_range, mul_pow] using hsq
      calc (2 : ℝ)⁻¹ ^ k * ‖∑ i ∈ Finset.range (k + 1), a i * a (k - i)‖ ^ 2
          ≤ ((2 : ℝ)⁻¹ ^ k * (k + 1 : ℝ)) *
              ∑ i ∈ Finset.range (k + 1), ‖a i‖ ^ 2 * ‖a (k - i)‖ ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ 1 * ∑ i ∈ Finset.range (k + 1), ‖a i‖ ^ 2 * ‖a (k - i)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hk_pow
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = ∑ i ∈ Finset.range (k + 1), ‖a i‖ ^ 2 * ‖a (k - i)‖ ^ 2 := one_mul _
    have ha2_norm : Summable fun k : ℕ ↦ ‖‖a k‖ ^ 2‖ :=
      ha2_sum.congr fun k ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
    have hhs := hasSum_sum_range_mul_of_summable_norm ha2_norm ha2_norm
    calc ∑ k ∈ Finset.range (Q.natDegree + 1), (2 : ℝ)⁻¹ ^ k * (ρ ^ 2) ^ k * ‖Q.coeff k‖ ^ 2
        ≤ ∑ k ∈ Finset.range (Q.natDegree + 1),
            ∑ i ∈ Finset.range (k + 1), ‖a i‖ ^ 2 * ‖a (k - i)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ ≤ ∑' k : ℕ, ∑ i ∈ Finset.range (k + 1), ‖a i‖ ^ 2 * ‖a (k - i)‖ ^ 2 :=
          hhs.summable.sum_le_tsum _ fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = (∑' k : ℕ, ‖a k‖ ^ 2) * (∑' k : ℕ, ‖a k‖ ^ 2) := hhs.tsum_eq
      _ = (∫ z : Circle, ‖Q.eval ((ρ : ℂ) * (z : ℂ))‖ ∂TauCeti.haarProb Circle) ^ 2 := by
          rw [hparseval_F, sq]
  let ρseq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m + 1 : ℕ) + 1 : ℝ)
  have hρ_tendsto : Tendsto ρseq atTop (𝓝 1) := by
    simpa [ρseq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  have hρ_pos : ∀ m : ℕ, 0 < ρseq m := fun m ↦ by
    have h1 : 1 < ((m + 1 : ℕ) + 1 : ℝ) := by exact_mod_cast (by omega : 1 < (m + 1) + 1)
    dsimp [ρseq]; linarith [(div_lt_one (by linarith)).mpr h1]
  have hρ_lt1 : ∀ m : ℕ, ρseq m < 1 := fun m ↦ by
    dsimp [ρseq]; linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) + 1 : ℝ) by positivity]
  have hLHS_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
      (2 : ℝ)⁻¹ ^ k * (ρseq m ^ 2) ^ k * ‖Q.coeff k‖ ^ 2) atTop
      (𝓝 (∑ k ∈ Finset.range (Q.natDegree + 1), (2 : ℝ)⁻¹ ^ k * ‖Q.coeff k‖ ^ 2)) :=
    tendsto_finsetSum _ fun k _ ↦ by
      simpa using (((hρ_tendsto.pow 2).pow k).const_mul ((2 : ℝ)⁻¹ ^ k)).mul_const (‖Q.coeff k‖ ^ 2)
  have hRHS_lim : Tendsto (fun m : ℕ ↦
      (∫ z : Circle, ‖Q.eval ((ρseq m : ℂ) * (z : ℂ))‖ ∂TauCeti.haarProb Circle) ^ 2) atTop
      (𝓝 ((∫ z : Circle, ‖Q.eval (z : ℂ)‖ ∂TauCeti.haarProb Circle) ^ 2)) := by
    refine (tendsto_integral_of_dominated_convergence
      (F := fun m (z : Circle) ↦ ‖Q.eval ((ρseq m : ℂ) * (z : ℂ))‖)
      (bound := fun (_ : Circle) ↦ ∑ k ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff k‖)
      (fun _ ↦ ((Q.continuous.comp
        (continuous_const.mul continuous_coe)).norm).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)).pow 2
    · rw [Real.norm_of_nonneg (norm_nonneg _), Polynomial.eval_eq_sum_range]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_pow, norm_mul, norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hρ_pos m).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hρ_pos m).le (hρ_lt1 m).le)
    · have hc : Continuous fun r : ℝ ↦ ‖Q.eval ((r : ℂ) * (z : ℂ))‖ :=
        (Q.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).norm
      simpa only [Function.comp_def, show ((1 : ℝ) : ℂ) * (z : ℂ) = (z : ℂ) by simp] using
        hc.continuousAt.tendsto.comp hρ_tendsto
  have hQ_bound : ∑ k ∈ Finset.range (Q.natDegree + 1), (2 : ℝ)⁻¹ ^ k * ‖Q.coeff k‖ ^ 2 ≤
      (∫ z : Circle, ‖P.eval (z : ℂ)‖ ∂TauCeti.haarProb Circle) ^ 2 := by
    rw [← integral_congr_ae (Eventually.of_forall hQ_mod)]
    exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
      (Eventually.of_forall fun m ↦ hQ_rho (ρseq m) (hρ_pos m) (hρ_lt1 m))
  exact Real.sqrt_le_iff.mpr ⟨integral_nonneg fun _ ↦ norm_nonneg _, hLHS_le.trans hQ_bound⟩

/-- **Sharpness of the base $2^{-1}$ in Weissler's inequality**: no constant $c > 2^{-1}$
satisfies $\sqrt{1 + c \varepsilon^2} \le \int_{\mathrm{Circle}} \|1 + \varepsilon z\|\,d\mu$ for
all $\varepsilon > 0$. -/
theorem not_forall_weissler_gt_inv_two {c : ℝ} (hc : (2 : ℝ)⁻¹ < c) :
    ¬ ∀ ε : ℝ, 0 < ε → Real.sqrt (1 + c * ε ^ 2) ≤
      ∫ z : Circle, ‖1 + (ε : ℂ) * (z : ℂ)‖ ∂TauCeti.haarProb Circle := by
  intro hall
  have hsqrt_le : ∀ u : ℝ, |u| ≤ 1 →
      Real.sqrt (1 + u) ≤ 1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16 := fun u hu ↦ by
    obtain ⟨hu1, hu2⟩ := abs_le.mp hu; refine Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
    linarith [show (1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16) ^ 2 - (1 + u) =
        u ^ 4 * ((u - 2) ^ 2 + 16) / 256 by ring,
      show 0 ≤ u ^ 4 * ((u - 2) ^ 2 + 16) / 256 by positivity]
  let rx : Circle → ℝ := fun z ↦ (z : ℂ).re
  have hrx_int : Integrable rx (TauCeti.haarProb Circle) :=
    integrable_of_continuous_haarProb (Complex.continuous_re.comp continuous_coe)
  have hrx2_int : Integrable (fun z ↦ rx z ^ 2) (TauCeti.haarProb Circle) :=
    integrable_of_continuous_haarProb ((Complex.continuous_re.comp continuous_coe).pow 2)
  have hint_zpow_re : ∀ k : ℤ, k ≠ 0 →
      ∫ z : Circle, ((z : ℂ) ^ k).re ∂TauCeti.haarProb Circle = 0 := fun k hk ↦ by
    have hi := integrable_of_continuous_haarProb (continuous_coe_zpow k)
    have hcomm := Complex.reCLM.integral_comp_comm hi
    change (∫ z : Circle, ((z : ℂ) ^ k).re ∂TauCeti.haarProb Circle) =
      (∫ z : Circle, (z : ℂ) ^ k ∂TauCeti.haarProb Circle).re at hcomm
    rw [hcomm, integral_zpow_haarProb]; simp [hk]
  have hint_re : ∫ z : Circle, rx z ∂TauCeti.haarProb Circle = 0 := by
    let p₁ : Circle → ℝ := fun z ↦ ((z : ℂ) ^ (1 : ℤ)).re
    let m₁ : Circle → ℝ := fun z ↦ ((z : ℂ) ^ (-1 : ℤ)).re
    have hp₁ : Integrable p₁ (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haarProb (Complex.continuous_re.comp (continuous_coe_zpow 1))
    have hm₁ : Integrable m₁ (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haarProb (Complex.continuous_re.comp (continuous_coe_zpow (-1)))
    have h1 : ∀ z : Circle, rx z = (p₁ z + m₁ z) / 2 := fun z ↦ by
      dsimp [rx, p₁, m₁]
      rw [zpow_one, zpow_neg_one, ← star_coe_circle, Complex.star_def, Complex.conj_re]; ring
    simp_rw [h1]
    rw [integral_div, integral_add hp₁ hm₁, hint_zpow_re 1 one_ne_zero,
      hint_zpow_re (-1) (by omega)]; simp
  have hint_re_sq : ∫ z : Circle, rx z ^ 2 ∂TauCeti.haarProb Circle = 1 / 2 := by
    let p₂ : Circle → ℝ := fun z ↦ ((z : ℂ) ^ (2 : ℤ)).re
    let m₂ : Circle → ℝ := fun z ↦ ((z : ℂ) ^ (-2 : ℤ)).re
    have hp₂ : Integrable p₂ (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haarProb (Complex.continuous_re.comp (continuous_coe_zpow 2))
    have hm₂ : Integrable m₂ (TauCeti.haarProb Circle) :=
      integrable_of_continuous_haarProb (Complex.continuous_re.comp (continuous_coe_zpow (-2)))
    have h1 : ∀ z : Circle, rx z ^ 2 = (p₂ z + 2 + m₂ z) / 4 := fun z ↦ by
      have hmul : (z : ℂ) * star (z : ℂ) = 1 := by
        rw [star_coe_circle, mul_inv_cancel₀ (coe_ne_zero z)]
      have hz2 : (z : ℂ) ^ (2 : ℤ) + 2 + (z : ℂ) ^ (-2 : ℤ) = ((2 * rx z : ℝ) : ℂ) ^ 2 := by
        have hn2 : (z : ℂ) ^ (-2 : ℤ) = (star (z : ℂ)) ^ 2 := by
          rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, zpow_mul, zpow_neg_one, ← star_coe_circle,
            zpow_ofNat]
        have hsum : (z : ℂ) + star (z : ℂ) = ((2 * rx z : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [rx]; ring
        rw [zpow_ofNat, hn2, ← hsum]; linear_combination -2 * hmul
      have hre := congrArg Complex.re hz2
      simp only [Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_pow] at hre
      dsimp [p₂, m₂]; linarith [show ((2 : ℂ)).re = 2 from rfl]
    have hp₂c : Integrable (fun z ↦ p₂ z + 2) (TauCeti.haarProb Circle) :=
      hp₂.add (integrable_const 2)
    simp_rw [h1]
    rw [integral_div, integral_add hp₂c hm₂, integral_add hp₂ (integrable_const 2),
      hint_zpow_re 2 (by omega), hint_zpow_re (-2) (by omega), integral_const, probReal_univ,
      one_smul]
    norm_num
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ∫ z : Circle, ‖1 + (ε : ℂ) * (z : ℂ)‖ ∂TauCeti.haarProb Circle ≤
        1 + ε ^ 2 / 4 + 3 * ε ^ 3 := fun ε hε0 hε4 ↦ by
    have hpt : ∀ z : Circle, ‖1 + (ε : ℂ) * (z : ℂ)‖ ≤
        1 + ε * rx z + (1 / 2 - rx z ^ 2 / 2) * ε ^ 2 + 3 * ε ^ 3 := fun z ↦ by
      have hx : |rx z| ≤ 1 := (Complex.abs_re_le_norm (z : ℂ)).trans_eq (norm_coe z)
      obtain ⟨hx1, hx2⟩ := abs_le.mp hx
      have hxy : rx z ^ 2 + ((z : ℂ).im) ^ 2 = 1 := by
        have hns : Complex.normSq (z : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, norm_coe, one_pow]
        simpa [Complex.normSq_apply, sq, rx] using hns
      have hsq : ‖1 + (ε : ℂ) * (z : ℂ)‖ ^ 2 = 1 + (2 * ε * rx z + ε ^ 2) := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
        dsimp [rx]; nlinarith
      set u := 2 * ε * rx z + ε ^ 2
      have hu_abs : |u| ≤ 3 * ε := by
        have h1 : |2 * ε * rx z| ≤ 2 * ε := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hε0]; nlinarith
        have h2 : |ε ^ 2| ≤ ε := by rw [abs_of_pos (pow_pos hε0 2)]; nlinarith
        exact (abs_add_le _ _).trans (by linarith)
      rw [← Real.sqrt_sq (norm_nonneg (1 + (ε : ℂ) * (z : ℂ))), hsq]
      refine (hsqrt_le u (hu_abs.trans (by linarith))).trans ?_
      have hu3 : u ^ 3 ≤ 27 * ε ^ 3 := by
        by_cases hu0 : 0 ≤ u
        · exact (pow_le_pow_left₀ hu0 ((le_abs_self u).trans hu_abs) 3).trans_eq (by ring)
        · have hneg : u ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (le_of_lt (not_le.mp hu0))
          linarith [pow_pos hε0 3]
      have hx_e3 : -(ε ^ 3) ≤ ε ^ 3 * rx z := by
        have := mul_le_mul_of_nonneg_left hx1 (pow_pos hε0 3).le; linarith
      have hexp_u2 : u ^ 2 = 4 * ε ^ 2 * rx z ^ 2 + 4 * (ε ^ 3 * rx z) + ε ^ 4 := by dsimp [u]; ring
      have he4 : 0 ≤ ε ^ 4 := by positivity
      have he3 : 0 < ε ^ 3 := pow_pos hε0 3
      dsimp [u] at hu3 ⊢; linarith
    have hi1 : Integrable (fun z ↦ 1 + ε * rx z) (TauCeti.haarProb Circle) :=
      (integrable_const 1).add (hrx_int.const_mul ε)
    have hi2 : Integrable (fun z ↦ 1 / 2 - rx z ^ 2 / 2) (TauCeti.haarProb Circle) :=
      (integrable_const (1 / 2)).sub (hrx2_int.div_const 2)
    have hi12 : Integrable (fun z ↦ (1 + ε * rx z) + (1 / 2 - rx z ^ 2 / 2) * ε ^ 2)
        (TauCeti.haarProb Circle) := hi1.add (hi2.mul_const (ε ^ 2))
    calc ∫ z : Circle, ‖1 + (ε : ℂ) * (z : ℂ)‖ ∂TauCeti.haarProb Circle
        ≤ ∫ z : Circle, (1 + ε * rx z + (1 / 2 - rx z ^ 2 / 2) * ε ^ 2 + 3 * ε ^ 3)
            ∂TauCeti.haarProb Circle :=
          integral_mono (integrable_of_continuous_haarProb
            ((continuous_const.add (continuous_const.mul continuous_coe)).norm))
            (hi12.add (integrable_const _)) hpt
      _ = 1 + ε ^ 2 / 4 + 3 * ε ^ 3 := by
          rw [integral_add hi12 (integrable_const _), integral_add hi1 (hi2.mul_const (ε ^ 2)),
            integral_add (integrable_const 1) (hrx_int.const_mul ε), integral_const_mul,
            integral_mul_const, integral_sub (integrable_const (1 / 2)) (hrx2_int.div_const 2),
            integral_div, integral_div, hint_re, hint_re_sq]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  set δ := c - (2 : ℝ)⁻¹
  have hδ : 0 < δ := sub_pos.mpr hc
  set ε := min (1 / 4 : ℝ) (δ / 16)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hε_δ : ε ≤ δ / 16 := min_le_right _ _
  have hsq_le : 1 + c * ε ^ 2 ≤ (1 + ε ^ 2 / 4 + 3 * ε ^ 3) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hall ε hε_pos).trans (hbound ε hε_pos hε4)) 2
    rwa [Real.sq_sqrt (by nlinarith [pow_pos hε_pos 2])] at this
  have hexp : (1 + ε ^ 2 / 4 + 3 * ε ^ 3) ^ 2 =
      1 + (2 : ℝ)⁻¹ * ε ^ 2 + ε ^ 3 * (6 + ε / 16 + 3 * ε ^ 2 / 2 + 9 * ε ^ 3) := by ring
  have hsmall : 6 + ε / 16 + 3 * ε ^ 2 / 2 + 9 * ε ^ 3 < 16 := by
    have : ε ^ 2 ≤ 1 / 16 := by nlinarith
    linarith [show ε ^ 3 ≤ 1 / 64 by nlinarith]
  have hprod : ε ^ 3 * (6 + ε / 16 + 3 * ε ^ 2 / 2 + 9 * ε ^ 3) < δ * ε ^ 2 :=
    calc ε ^ 3 * (6 + ε / 16 + 3 * ε ^ 2 / 2 + 9 * ε ^ 3)
        < ε ^ 3 * 16 := mul_lt_mul_of_pos_left hsmall (pow_pos hε_pos 3)
      _ ≤ δ * ε ^ 2 := by rw [show ε ^ 3 * 16 = (16 * ε) * ε ^ 2 by ring]; exact
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hε_pos.le 2)
  linarith [show c * ε ^ 2 = (2 : ℝ)⁻¹ * ε ^ 2 + δ * ε ^ 2 by dsimp [δ]; ring]

/-! ### 4. Multivariate Weissler Inequality on `Fin n → Circle` and Analytic Bounds -/

private lemma minkowski_l2_circle {ι : Type*} (T : Finset ι) (h : ι → Circle → ℝ)
    (hh_cont : ∀ i ∈ T, Continuous (h i)) :
    Real.sqrt (∑ i ∈ T, (∫ w : Circle, h i w ∂TauCeti.haarProb Circle) ^ 2) ≤
      ∫ w : Circle, Real.sqrt (∑ i ∈ T, (h i w) ^ 2) ∂TauCeti.haarProb Circle := by
  let v : ι → ℝ := fun i ↦ ∫ w : Circle, h i w ∂TauCeti.haarProb Circle
  set V := Real.sqrt (∑ i ∈ T, (v i) ^ 2)
  by_cases hV0 : V = 0
  · rw [hV0]; exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hV_pos : 0 < V := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hV0)
  have hV_sq : V ^ 2 = ∫ w : Circle, (∑ i ∈ T, v i * h i w) ∂TauCeti.haarProb Circle :=
    calc V ^ 2 = ∑ i ∈ T, (v i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ i ∈ T, ∫ w : Circle, v i * h i w ∂TauCeti.haarProb Circle :=
          Finset.sum_congr rfl fun i _ ↦ (sq (v i)).trans (integral_const_mul (v i) (h i)).symm
      _ = ∫ w : Circle, (∑ i ∈ T, v i * h i w) ∂TauCeti.haarProb Circle :=
          (integral_finsetSum T fun i hi ↦
            integrable_of_continuous_haarProb ((hh_cont i hi).const_mul (v i))).symm
  have hle : V * V ≤ V *
      ∫ w : Circle, Real.sqrt (∑ i ∈ T, (h i w) ^ 2) ∂TauCeti.haarProb Circle := by
    rw [← sq, hV_sq, ← integral_const_mul]
    exact integral_mono (integrable_of_continuous_haarProb
        (continuous_finsetSum T fun i hi ↦ continuous_const.mul (hh_cont i hi)))
      (integrable_of_continuous_haarProb
        (continuous_const.mul ((continuous_finsetSum T fun i hi ↦ (hh_cont i hi).pow 2).sqrt)))
      fun w ↦ Real.sum_mul_le_sqrt_mul_sqrt T v (fun i ↦ h i w)
  exact le_of_mul_le_mul_left hle hV_pos

/-- **Weissler's multivariate hypercontractive inequality on `Fin n → Circle`**: for
$S \subseteq \mathbb{N}_0^n$, $(\sum_{\alpha \in S} 2^{-|\alpha|} \|c_\alpha\|^2)^{1/2} \le
\int_{\mathbb{T}^n} \|\sum_{\alpha \in S} c_\alpha z^\alpha\|\,d\mu_{\mathbb{T}^n}$. -/
theorem weissler_pi {n : ℕ} (S : Finset (Fin n → ℤ)) (hS : ∀ α ∈ S, ∀ j : Fin n, 0 ≤ α j)
    (c : (Fin n → ℤ) → ℂ) :
    Real.sqrt (∑ α ∈ S, (2 : ℝ)⁻¹ ^ (∑ j : Fin n, (α j).natAbs) * ‖c α‖ ^ 2) ≤
      ∫ z : Fin n → Circle, ‖∑ α ∈ S, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle) := by
  classical
  induction n with
  | zero =>
    by_cases hemp : S = ∅
    · subst hemp; simp
    · obtain ⟨α₀, hα₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
      have hS_eq : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Subsingleton.elim α₀ 0 ▸ hα₀, fun α _ ↦ Subsingleton.elim α 0⟩
      rw [hS_eq]; simp
  | succ n ih =>
    by_cases hemp : S = ∅
    · subst hemp; simp
    let consZ (x : ℤ) (y : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.cons x y
    let consC (w : Circle) (z : Fin n → Circle) : Fin (n + 1) → Circle := Fin.cons w z
    let d : ℕ := (S.image fun α ↦ (α 0).natAbs).sup id
    let T : Finset (Fin n → ℤ) := S.image Fin.tail
    have hT_nonneg : ∀ β ∈ T, ∀ i : Fin n, 0 ≤ β i := fun β hβ i ↦ by
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ; exact hS α hα i.succ
    let cExt : ℕ → (Fin n → ℤ) → ℂ := fun k β ↦
      if consZ (k : ℤ) β ∈ S then c (consZ (k : ℤ) β) else 0
    let box : Finset (ℕ × (Fin n → ℤ)) := Finset.range (d + 1) ×ˢ T
    have hprod_S : S ⊆ box.image (fun p ↦ consZ (p.1 : ℤ) p.2) := fun α hα ↦
      Finset.mem_image.mpr ⟨((α 0).natAbs, Fin.tail α), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id)
          (Finset.mem_image_of_mem (fun γ ↦ (γ 0).natAbs) hα))),
         Finset.mem_image_of_mem Fin.tail hα⟩, by
        ext j; cases j using Fin.cases with
        | zero => simp [consZ, Int.natAbs_of_nonneg (hS α hα 0)]
        | succ i => simp [consZ, Fin.tail]⟩
    have hinj : Set.InjOn (fun p : ℕ × (Fin n → ℤ) ↦ consZ (p.1 : ℤ) p.2) box := by
      rintro ⟨k₁, β₁⟩ _ ⟨k₂, β₂⟩ _ heq
      exact Prod.ext (Int.ofNat.inj (by simpa [consZ] using congrFun heq 0))
        (funext fun i ↦ by simpa [consZ] using congrFun heq i.succ)
    have hS_bij : ∀ (f : (Fin (n + 1) → ℤ) → ℝ),
        ∑ α ∈ S, f α = ∑ β ∈ T, ∑ k ∈ Finset.range (d + 1),
          if consZ (k : ℤ) β ∈ S then f (consZ (k : ℤ) β) else 0 := fun f ↦ by
      conv_lhs =>
        rw [← Finset.inter_eq_right.mpr hprod_S, ← Finset.sum_ite_mem, Finset.sum_image hinj,
          Finset.sum_product, Finset.sum_comm]
    have hpoly_cons : ∀ (w : Circle) (z' : Fin n → Circle),
        (∑ α ∈ S, c α * ∏ j : Fin (n + 1), (consC w z' j : ℂ) ^ (α j)) =
          ∑ β ∈ T, (∑ k ∈ Finset.range (d + 1), cExt k β * (w : ℂ) ^ k) *
            ∏ i : Fin n, (z' i : ℂ) ^ (β i) := fun w z' ↦ by
      conv_lhs =>
        rw [← Finset.inter_eq_right.mpr hprod_S, ← Finset.sum_ite_mem, Finset.sum_image hinj]
      have hterm : ∀ p : ℕ × (Fin n → ℤ),
          (if consZ (p.1 : ℤ) p.2 ∈ S then c (consZ (p.1 : ℤ) p.2) *
            ∏ j : Fin (n + 1), (consC w z' j : ℂ) ^ (consZ (p.1 : ℤ) p.2 j)
           else 0) = cExt p.1 p.2 * ((w : ℂ) ^ p.1 * ∏ i : Fin n, (z' i : ℂ) ^ (p.2 i)) := by
        rintro ⟨k, β⟩; dsimp [cExt]
        split_ifs with hmem
        · rw [Fin.prod_univ_succ]
          have h0 : consZ (k : ℤ) β 0 = (k : ℤ) := rfl
          have hw0 : consC w z' 0 = w := rfl
          rw [h0, hw0, zpow_natCast]; congr 2
        · simp
      simp_rw [hterm]; rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hF_cont : Continuous (fun z : Fin (n + 1) → Circle ↦
        ‖∑ α ∈ S, c α * ∏ j : Fin (n + 1), (z j : ℂ) ^ (α j)‖) :=
      (continuous_finsetSum S fun α _ ↦ continuous_const.mul (continuous_pi_zpow α)).norm
    rw [integral_haarProb_pi_fin_succ (integrable_of_continuous_haarProb hF_cont)]
    let hβ : (Fin n → ℤ) → Circle → ℝ := fun β w ↦
      Real.sqrt ((2 : ℝ)⁻¹ ^ (∑ i : Fin n, (β i).natAbs)) *
        ‖∑ k ∈ Finset.range (d + 1), cExt k β * (w : ℂ) ^ k‖
    have hhβ_cont : ∀ β ∈ T, Continuous (hβ β) := fun β _ ↦
      continuous_const.mul ((continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_coe.pow k)).norm)
    have hinner_ge : ∀ w : Circle, Real.sqrt (∑ β ∈ T, (hβ β w) ^ 2) ≤
        ∫ z' : Fin n → Circle, ‖∑ α ∈ S, c α * ∏ j : Fin (n + 1), (consC w z' j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin n → Circle) := fun w ↦ by
      simp_rw [hpoly_cons w]
      refine (le_of_eq ?_).trans (ih T hT_nonneg
        (fun β ↦ ∑ k ∈ Finset.range (d + 1), cExt k β * (w : ℂ) ^ k))
      congr 1
      exact Finset.sum_congr rfl fun β _ ↦ by dsimp [hβ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hint_inner : Integrable (fun w : Circle ↦ ∫ z' : Fin n → Circle,
        ‖∑ α ∈ S, c α * ∏ j : Fin (n + 1), (consC w z' j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) (TauCeti.haarProb Circle) := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Circle) 0
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ TauCeti.haarProb Circle) 0
      have hint_prod := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 <| by
        rw [← haarProb_pi_eq (n + 1)]; exact integrable_of_continuous_haarProb hF_cont
      have hsymm : ∀ p : Circle × (Fin n → Circle), e.symm p = consC p.1 p.2 := fun ⟨w, z'⟩ ↦ by
        ext j; cases j using Fin.cases <;> simp [e, consC]
      have hcomp_eq : (fun z : Fin (n + 1) → Circle ↦
            ‖∑ α ∈ S, c α * ∏ j : Fin (n + 1), (z j : ℂ) ^ (α j)‖) ∘ e.symm =
          fun p : Circle × (Fin n → Circle) ↦
            ‖∑ α ∈ S, c α * ∏ j : Fin (n + 1), (consC p.1 p.2 j : ℂ) ^ (α j)‖ :=
        funext fun ⟨w, z'⟩ ↦ by rw [Function.comp_apply, hsymm (w, z')]
      rw [hcomp_eq, ← haarProb_pi_eq n] at hint_prod; exact hint_prod.integral_prod_left
    calc Real.sqrt (∑ α ∈ S, (2 : ℝ)⁻¹ ^ (∑ j : Fin (n + 1), (α j).natAbs) * ‖c α‖ ^ 2)
        = Real.sqrt (∑ β ∈ T, (2 : ℝ)⁻¹ ^ (∑ i : Fin n, (β i).natAbs) *
            ∑ k ∈ Finset.range (d + 1), (2 : ℝ)⁻¹ ^ k * ‖cExt k β‖ ^ 2) := by
          congr 1; rw [hS_bij]; refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [cExt]
          split_ifs with hmem
          · rw [Fin.sum_univ_succ]; simp only [consZ, Fin.cons_zero, Fin.cons_succ,
              Int.natAbs_natCast, pow_add]; ring
          · simp
      _ ≤ Real.sqrt (∑ β ∈ T, (∫ w : Circle, hβ β w ∂TauCeti.haarProb Circle) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun β _ ↦ ?_)
          dsimp [hβ]; rw [integral_const_mul, mul_pow, Real.sq_sqrt (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (weissler_one_dim d (fun k ↦ cExt k β)) 2
          rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)] at this
      _ ≤ ∫ w : Circle, Real.sqrt (∑ β ∈ T, (hβ β w) ^ 2) ∂TauCeti.haarProb Circle :=
          minkowski_l2_circle T hβ hhβ_cont
      _ ≤ ∫ w : Circle, (∫ z' : Fin n → Circle,
            ‖∑ α ∈ S, c α * ∏ j : Fin (n + 1), (consC w z' j : ℂ) ^ (α j)‖
            ∂TauCeti.haarProb (Fin n → Circle)) ∂TauCeti.haarProb Circle :=
          integral_mono (integrable_of_continuous_haarProb
            ((continuous_finsetSum T fun β hT ↦ (hhβ_cont β hT).pow 2).sqrt)) hint_inner hinner_ge

/-- Integer-exponent (`zpow`) form of `Circle.weissler_pi` on `Fin n → Circle`. -/
theorem weissler_pi_zpow {n : ℕ} (S : Finset (Fin n → ℤ)) (hS : ∀ α ∈ S, ∀ j : Fin n, 0 ≤ α j)
    (c : (Fin n → ℤ) → ℂ) :
    Real.sqrt (∑ α ∈ S, (2 : ℝ) ^ (-(∑ j : Fin n, α j)) * ‖c α‖ ^ 2) ≤
      ∫ z : Fin n → Circle, ‖∑ α ∈ S, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle) := by
  refine (le_of_eq ?_).trans (weissler_pi S hS c)
  congr 1; refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ j : Fin n, α j = ((∑ j : Fin n, (α j).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ (Int.natAbs_of_nonneg (hS α hα j)).symm
  rw [hsum, zpow_neg, zpow_natCast, inv_pow]

/-- **Two-sided $L^1$ character-sum bounds for bounded-degree analytic spectra**
$S \subseteq \Lambda_1(\le m, n)$ on `Fin n → Circle`. -/
theorem analytic_l1_subset_bounds {m n : ℕ} {S : Finset (Fin n → ℤ)}
    (hS : S ⊆ torusAnalyticL1Ball m n) :
    (2 : ℝ) ^ (-(m : ℝ) / 2) * Real.sqrt S.card ≤
      ∫ z : Fin n → Circle, ‖∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle) ∧
    ∫ z : Fin n → Circle, ‖∑ α ∈ S, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
      ∂TauCeti.haarProb (Fin n → Circle) ≤ Real.sqrt S.card := by
  refine ⟨?_, integral_norm_dirichlet_le_sqrt_card S⟩
  have hw := weissler_pi S (fun α hα ↦ (mem_torusAnalyticL1Ball.mp (hS hα)).1) (fun _ ↦ 1)
  simp only [norm_one, one_pow, mul_one, one_mul] at hw
  have hpow : (2 : ℝ) ^ (-(m : ℝ) / 2) = Real.sqrt ((2 : ℝ)⁻¹ ^ m) := by
    rw [← show ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = (2 : ℝ)⁻¹ ^ m by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le,
        show -(m : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(m : ℝ) by push_cast; ring,
        Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow],
      Real.sqrt_sq (Real.rpow_nonneg two_pos.le _)]
  rw [hpow, ← Real.sqrt_mul (by positivity)]; refine (Real.sqrt_le_sqrt ?_).trans hw
  rw [show (2 : ℝ)⁻¹ ^ m * S.card = ∑ _ ∈ S, (2 : ℝ)⁻¹ ^ m by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
  exact Finset.sum_le_sum fun α hα ↦ pow_le_pow_of_le_one (by positivity) (by norm_num)
    (mem_torusAnalyticL1Ball_iff_natAbs.mp (hS hα)).2

/-- Two-sided $L^1$ bounds on `torusAnalyticL1Sphere m n` (`1 ≤ n`). -/
theorem torusAnalyticL1Sphere_norm_bounds (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-(m : ℝ) / 2) * Real.sqrt (Nat.choose (n + m - 1) m) ≤
      ∫ z : Fin n → Circle, ‖∑ α ∈ torusAnalyticL1Sphere m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle) ∧
    ∫ z : Fin n → Circle, ‖∑ α ∈ torusAnalyticL1Sphere m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
      ∂TauCeti.haarProb (Fin n → Circle) ≤ Real.sqrt (Nat.choose (n + m - 1) m) :=
  card_torusAnalyticL1Sphere m hn ▸
    analytic_l1_subset_bounds (torusAnalyticL1Sphere_subset_torusAnalyticL1Ball m n)

/-- Two-sided $L^1$ bounds on `torusAnalyticL1Ball m n`. -/
theorem torusAnalyticL1Ball_norm_bounds (m n : ℕ) :
    (2 : ℝ) ^ (-(m : ℝ) / 2) * Real.sqrt (Nat.choose (n + m) m) ≤
      ∫ z : Fin n → Circle, ‖∑ α ∈ torusAnalyticL1Ball m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle) ∧
    ∫ z : Fin n → Circle, ‖∑ α ∈ torusAnalyticL1Ball m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
      ∂TauCeti.haarProb (Fin n → Circle) ≤ Real.sqrt (Nat.choose (n + m) m) :=
  card_torusAnalyticL1Ball m n ▸ analytic_l1_subset_bounds (Finset.Subset.refl _)

end Circle

end
