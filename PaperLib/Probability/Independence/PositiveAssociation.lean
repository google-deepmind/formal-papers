module

public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Statistics.Dependence.Correlation
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Chebyshev's Monotone Covariance Inequality and Positive Association

This module develops Chebyshev's monotone and antitone covariance inequalities and the Esary–
Proschan–Walkup theory of positively associated families (`ProbabilityTheory.IsPosAssociated`):
variance superadditivity, functorial and algebraic closure laws, product total covariance,
independent-union closure, positive association of mutually independent families, and non-degenerate
witnesses on `TauCeti.Probability.rademacherMeasure`.

## Main declarations

* `Monotone.mul_sub_nonneg`, `ProbabilityTheory.integral_mul_sub_eq_covariance_add`,
  `Monotone.covariance_comp_nonneg`, `Monotone.covariance_nonneg`, `Antitone.covariance_nonneg`.
* `ProbabilityTheory.IsPosAssociated`, `ProbabilityTheory.isPosAssociated_iff`,
  `ProbabilityTheory.IsPosAssociated.covariance_nonneg`,
  `ProbabilityTheory.IsPosAssociated.sum_variance_le_variance_finsetSum`,
  `ProbabilityTheory.IsPosAssociated.comp_monotone_fin`, `IsPosAssociated.finsetSum`.
* `ProbabilityTheory.covariance_prod_eq_add`, `ProbabilityTheory.IsPosAssociated.prod`,
  `ProbabilityTheory.IndepFun.isPosAssociated_sumElim`,
  `ProbabilityTheory.iIndepFun.isPosAssociated`, `ProbabilityTheory.exists_isPosAssociated`,
  `ProbabilityTheory.exists_not_isPosAssociated`.

## References

* Frédérique Watbled, *Sharp asymptotics for the free energy of 1+1 dimensional directed
  polymers in an infinitely divisible environment*, arXiv:1208.1024 (2012) (source licensed
  under CC BY 3.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Pointwise order-ring difference inequalities -/

section MonotoneOrder

variable {α R : Type*} [LinearOrder α] [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Monotone maps `f, g : α → R` from a linear order into a linearly ordered ring satisfy
`0 ≤ (f x - f y) * (g x - g y)` . -/
theorem Monotone.mul_sub_nonneg {f g : α → R} (hf : Monotone f) (hg : Monotone g) (x y : α) :
    0 ≤ (f x - f y) * (g x - g y) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hxy)) (sub_nonpos.mpr (hg hxy))
  · exact mul_nonneg (sub_nonneg.mpr (hf hyx)) (sub_nonneg.mpr (hg hyx))

/-- Antitone maps `f, g : α → R` from a linear order into a linearly ordered ring satisfy
`0 ≤ (f x - f y) * (g x - g y)` . -/
theorem Antitone.mul_sub_nonneg {f g : α → R} (hf : Antitone f) (hg : Antitone g) (x y : α) :
    0 ≤ (f x - f y) * (g x - g y) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg (sub_nonneg.mpr (hf hxy)) (sub_nonneg.mpr (hg hxy))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hyx)) (sub_nonpos.mpr (hg hyx))

/-- A monotone map `f : α → R` and an antitone map `g : α → R` into a linearly ordered ring
satisfy `(f x - f y) * (g x - g y) ≤ 0` . -/
theorem Monotone.mul_sub_nonpos_of_antitone {f g : α → R}
    (hf : Monotone f) (hg : Antitone g) (x y : α) : (f x - f y) * (g x - g y) ≤ 0 := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hxy)) (sub_nonneg.mpr (hg hxy))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf hyx)) (sub_nonpos.mpr (hg hyx))

/-- An antitone map `f : α → R` and a monotone map `g : α → R` into a linearly ordered ring
satisfy `(f x - f y) * (g x - g y) ≤ 0` . -/
theorem Antitone.mul_sub_nonpos_of_monotone {f g : α → R}
    (hf : Antitone f) (hg : Monotone g) (x y : α) : (f x - f y) * (g x - g y) ≤ 0 := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf hxy)) (sub_nonpos.mpr (hg hxy))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hyx)) (sub_nonneg.mpr (hg hyx))

end MonotoneOrder

namespace ProbabilityTheory

/-! ### Centered section identity and Chebyshev's covariance inequalities -/

section ChebyshevCovariance

variable {Ω β : Type*} [MeasurableSpace Ω] [LinearOrder β]

/-- Centered section integral identity: for `F, G ∈ L^2(P)` on a probability space `(Ω, P)` and
`ω' : Ω` , `∫ ω, (F ω - F ω') * (G ω - G ω') ∂P` equals
`cov[F, G; P] + (F ω' - ∫ x, F x ∂P) * (G ω' - ∫ x, G x ∂P)` . -/
theorem integral_mul_sub_eq_covariance_add {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P) (ω' : Ω) :
    ∫ ω, (F ω - F ω') * (G ω - G ω') ∂P =
      cov[F, G; P] + (F ω' - ∫ x, F x ∂P) * (G ω' - ∫ x, G x ∂P) := by
  let mF : ℝ := ∫ x, F x ∂P
  let mG : ℝ := ∫ x, G x ∂P
  have hF_int : Integrable F P := hF.integrable one_le_two
  have hG_int : Integrable G P := hG.integrable one_le_two
  have hFG : Integrable (fun ω ↦ (F ω - mF) * (G ω - mG)) P :=
    (hF.sub (memLp_const mF)).integrable_mul (hG.sub (memLp_const mG))
  have hF1 : Integrable (fun ω ↦ (F ω - mF) * (G ω' - mG)) P :=
    (hF_int.sub (integrable_const mF)).mul_const (G ω' - mG)
  have hG1 : Integrable (fun ω ↦ (F ω' - mF) * (G ω - mG)) P :=
    (hG_int.sub (integrable_const mG)).const_mul (F ω' - mF)
  have hexp : ∀ ω : Ω, (F ω - F ω') * (G ω - G ω') =
      (F ω - mF) * (G ω - mG) - (F ω - mF) * (G ω' - mG) -
      (F ω' - mF) * (G ω - mG) + (F ω' - mF) * (G ω' - mG) := fun _ ↦ by ring
  simp_rw [hexp]
  rw [integral_add, integral_sub, integral_sub hFG hF1, integral_mul_const, integral_const_mul,
    integral_sub hF_int (integrable_const mF), integral_sub hG_int (integrable_const mG)]
  · simp_rw [integral_const, probReal_univ, one_smul, mF, mG, sub_self, zero_mul, mul_zero,
      sub_zero]
    rfl
  · exact hFG.sub hF1
  · exact hG1
  · exact (hFG.sub hF1).sub hG1
  · exact integrable_const _

/-- **Chebyshev's monotone covariance inequality**: for `Z : Ω → β` into a linear order `β` and
monotone `f, g : β → ℝ` with `f ∘ Z, g ∘ Z ∈ L^2(P)` on a probability space `(Ω, P)` ,
`0 ≤ cov[f ∘ Z, g ∘ Z; P]` . -/
theorem _root_.Monotone.covariance_comp_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : β → ℝ} (hf : Monotone f) (hg : Monotone g) (Z : Ω → β)
    (hf2 : MemLp (fun ω ↦ f (Z ω)) 2 P) (hg2 : MemLp (fun ω ↦ g (Z ω)) 2 P) :
    0 ≤ cov[fun ω ↦ f (Z ω), fun ω ↦ g (Z ω); P] := by
  let F : Ω → ℝ := fun ω ↦ f (Z ω)
  let G : Ω → ℝ := fun ω ↦ g (Z ω)
  have h_inner : ∀ ω' : Ω,
      0 ≤ cov[F, G; P] + (F ω' - ∫ x, F x ∂P) * (G ω' - ∫ x, G x ∂P) := fun ω' ↦ by
    rw [← integral_mul_sub_eq_covariance_add hf2 hg2 ω']
    exact integral_nonneg fun ω ↦ hf.mul_sub_nonneg hg (Z ω) (Z ω')
  have hFG : Integrable (fun ω' ↦ (F ω' - ∫ x, F x ∂P) * (G ω' - ∫ x, G x ∂P)) P :=
    (hf2.sub (memLp_const _)).integrable_mul (hg2.sub (memLp_const _))
  have h_int : 0 ≤ ∫ ω', (cov[F, G; P] + (F ω' - ∫ x, F x ∂P) * (G ω' - ∫ x, G x ∂P)) ∂P :=
    integral_nonneg h_inner
  rw [integral_add (integrable_const _) hFG, integral_const, probReal_univ, one_smul] at h_int
  have h_cov : ∫ ω', (F ω' - ∫ x, F x ∂P) * (G ω' - ∫ x, G x ∂P) ∂P = cov[F, G; P] := rfl
  linarith

/-- For `Z : Ω → β` into a linear order `β` and antitone `f, g : β → ℝ` with
`f ∘ Z, g ∘ Z ∈ L^2(P)` on a probability space `(Ω, P)` , `0 ≤ cov[f ∘ Z, g ∘ Z; P]` . -/
theorem covariance_comp_nonneg_of_antitone {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → β) {f g : β → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hf2 : MemLp (fun ω ↦ f (Z ω)) 2 P) (hg2 : MemLp (fun ω ↦ g (Z ω)) 2 P) :
    0 ≤ cov[fun ω ↦ f (Z ω), fun ω ↦ g (Z ω); P] := by
  have h := hf.neg.covariance_comp_nonneg hg.neg Z hf2.neg hg2.neg
  change 0 ≤ cov[-(fun ω ↦ f (Z ω)), -(fun ω ↦ g (Z ω)); P] at h
  rwa [covariance_neg_left, covariance_neg_right, neg_neg] at h

/-- For `Z : Ω → β` into a linear order `β` , antitone `f : β → ℝ` , and monotone `g : β → ℝ` with
`f ∘ Z, g ∘ Z ∈ L^2(P)` on a probability space `(Ω, P)` , `cov[f ∘ Z, g ∘ Z; P] ≤ 0` . -/
theorem covariance_comp_nonpos_of_antitone_monotone {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Ω → β) {f g : β → ℝ} (hf : Antitone f) (hg : Monotone g)
    (hf2 : MemLp (fun ω ↦ f (Z ω)) 2 P) (hg2 : MemLp (fun ω ↦ g (Z ω)) 2 P) :
    cov[fun ω ↦ f (Z ω), fun ω ↦ g (Z ω); P] ≤ 0 := by
  rw [covariance_comm]
  exact covariance_comp_nonpos_of_monotone_antitone Z hg hf hg2 hf2

/-- **One-dimensional Chebyshev monotone covariance inequality**: for a probability measure `μ` on
a linearly ordered measurable space `β` (in particular `β = ℝ` ) and monotone `f, g : β → ℝ` in
`L^2(μ)` , `0 ≤ cov[f, g; μ]` . -/
theorem _root_.Monotone.covariance_nonneg [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {f g : β → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ) :
    0 ≤ cov[f, g; μ] := by exact hf.covariance_comp_nonneg hg id hf2 hg2

/-- Antitone functions `f, g : β → ℝ` in `L^2(μ)` on a linearly ordered probability space `(β, μ)`
satisfy `0 ≤ cov[f, g; μ]` . -/
theorem _root_.Antitone.covariance_nonneg [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {f g : β → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ) :
    0 ≤ cov[f, g; μ] := by exact covariance_comp_nonneg_of_antitone id hf hg hf2 hg2

/-- A monotone `f : β → ℝ` and an antitone `g : β → ℝ` in `L^2(μ)` on a linearly ordered
probability space `(β, μ)` satisfy `cov[f, g; μ] ≤ 0` . -/
theorem _root_.Monotone.covariance_nonpos_of_antitone [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {f g : β → ℝ} (hf : Monotone f) (hg : Antitone g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ) :
    cov[f, g; μ] ≤ 0 := by exact covariance_comp_nonpos_of_monotone_antitone id hf hg hf2 hg2

/-- An antitone `f : β → ℝ` and a monotone `g : β → ℝ` in `L^2(μ)` on a linearly ordered
probability space `(β, μ)` satisfy `cov[f, g; μ] ≤ 0` . -/
theorem _root_.Antitone.covariance_nonpos_of_monotone [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {f g : β → ℝ} (hf : Antitone f) (hg : Monotone g)
    (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ) :
    cov[f, g; μ] ≤ 0 := by exact covariance_comp_nonpos_of_antitone_monotone id hf hg hf2 hg2

end ChebyshevCovariance

/-! ### Positively associated random families, pairwise covariance, and variance superadditivity -/

section PositiveAssociationCore

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- An indexed family `X : ι → Ω → ℝ` is **positively associated** under `P` if for every `k : ℕ`
, every coordinate selection `τ : Fin k → ι` , and all coordinatewise nondecreasing measurable
maps `f, g : (Fin k → ℝ) → ℝ` with `f (X ∘ τ), g (X ∘ τ) ∈ L^2(P)` , their covariance is
nonnegative. -/
def IsPosAssociated (X : ι → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ (k : ℕ) (τ : Fin k → ι) (f g : (Fin k → ℝ) → ℝ),
    Monotone f → Monotone g → Measurable f → Measurable g →
    MemLp (fun ω ↦ f (fun j ↦ X (τ j) ω)) 2 P → MemLp (fun ω ↦ g (fun j ↦ X (τ j) ω)) 2 P →
    0 ≤ cov[fun ω ↦ f (fun j ↦ X (τ j) ω), fun ω ↦ g (fun j ↦ X (τ j) ω); P]

/-- Definitional equality for `ProbabilityTheory.IsPosAssociated` . -/
theorem isPosAssociated_def (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsPosAssociated X P =
      ∀ (k : ℕ) (τ : Fin k → ι) (f g : (Fin k → ℝ) → ℝ),
        Monotone f → Monotone g → Measurable f → Measurable g →
        MemLp (fun ω ↦ f (fun j ↦ X (τ j) ω)) 2 P →
        MemLp (fun ω ↦ g (fun j ↦ X (τ j) ω)) 2 P →
        0 ≤ cov[fun ω ↦ f (fun j ↦ X (τ j) ω), fun ω ↦ g (fun j ↦ X (τ j) ω); P] := by rfl

/-- Characterization of `ProbabilityTheory.IsPosAssociated` . -/
@[simp, grind =] theorem isPosAssociated_iff {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsPosAssociated X P ↔
      ∀ (k : ℕ) (τ : Fin k → ι) (f g : (Fin k → ℝ) → ℝ),
        Monotone f → Monotone g → Measurable f → Measurable g →
        MemLp (fun ω ↦ f (fun j ↦ X (τ j) ω)) 2 P →
        MemLp (fun ω ↦ g (fun j ↦ X (τ j) ω)) 2 P →
        0 ≤ cov[fun ω ↦ f (fun j ↦ X (τ j) ω), fun ω ↦ g (fun j ↦ X (τ j) ω); P] := by rfl

/-- Elimination rule for `ProbabilityTheory.IsPosAssociated` along `τ : Fin k → ι` . -/
theorem IsPosAssociated.covariance_comp_nonneg {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) {k : ℕ} (τ : Fin k → ι) {f g : (Fin k → ℝ) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp (fun ω ↦ f (fun j ↦ X (τ j) ω)) 2 P)
    (hg2 : MemLp (fun ω ↦ g (fun j ↦ X (τ j) ω)) 2 P) :
    0 ≤ cov[fun ω ↦ f (fun j ↦ X (τ j) ω), fun ω ↦ g (fun j ↦ X (τ j) ω); P] := by
  exact hX k τ f g hf hg hfm hgm hf2 hg2

/-- Square-integrable coordinates `X i, X j ∈ L^2(P)` of a positively associated family satisfy
`0 ≤ cov[X i, X j; P]` . -/
theorem IsPosAssociated.covariance_nonneg {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (i j : ι) (hi : MemLp (X i) 2 P) (hj : MemLp (X j) 2 P) :
    0 ≤ cov[X i, X j; P] := by
  exact hX.covariance_comp_nonneg ![i, j] (fun _ _ hxy ↦ hxy 0) (fun _ _ hxy ↦ hxy 1)
    (measurable_pi_apply 0) (measurable_pi_apply 1) hi hj

/-- **Variance superadditivity for positively associated families**: on a finite measure space
`(Ω, P)` , for any `s : Finset ι` with `X i ∈ L^2(P)` (`i ∈ s`),
`∑ i ∈ s, variance (X i) P ≤ variance (fun ω ↦ ∑ i ∈ s, X i ω) P` . -/
theorem IsPosAssociated.sum_variance_le_variance_finsetSum {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} (hX : IsPosAssociated X P) {s : Finset ι} (h2 : ∀ i ∈ s, MemLp (X i) 2 P) :
    ∑ i ∈ s, variance (X i) P ≤ variance (fun ω ↦ ∑ i ∈ s, X i ω) P := by
  rw [variance_fun_sum' h2]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← covariance_self (h2 i hi).aemeasurable]
  exact Finset.single_le_sum (fun j hj ↦ hX.covariance_nonneg i j (h2 i hi) (h2 j hj)) hi

/-- **Partial-sum variance monotonicity**: for a positively associated `L^2(P)` sequence `X` on a
finite measure space `(Ω, P)` , `n ↦ variance (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) P` is
monotone. -/
theorem IsPosAssociated.variance_sum_range_mono {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} (hX : IsPosAssociated X P) (h2 : ∀ k, MemLp (X k) 2 P) :
    Monotone (fun n ↦ variance (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) P) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, X k ω
  have hS : MemLp S 2 P := memLp_finsetSum (Finset.range n) fun k _ ↦ h2 k
  have h_eq : (fun ω ↦ ∑ k ∈ Finset.range (n + 1), X k ω) = S + X n := by
    ext ω; simp [S, Finset.sum_range_succ]
  rw [h_eq, variance_add hS (h2 n)]
  let f : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, x i.castSucc
  let g : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ x (Fin.last n)
  have hf_eq : (fun ω ↦ f (fun j : Fin (n + 1) ↦ X j ω)) = S := by
    ext ω; simp [f, S, ← Fin.sum_univ_eq_sum_range]
  have hg_eq : (fun ω ↦ g (fun j : Fin (n + 1) ↦ X j ω)) = X n := rfl
  have h_cov : 0 ≤ cov[S, X n; P] := by
    have h0 := hX.covariance_comp_nonneg (fun j : Fin (n + 1) ↦ (j : ℕ)) (f := f) (g := g)
      (fun _ _ hxy ↦ Finset.sum_le_sum fun (i : Fin n) _ ↦ hxy i.castSucc)
      (fun _ _ hxy ↦ hxy (Fin.last n))
      (Finset.measurable_sum _ fun (i : Fin n) _ ↦ measurable_pi_apply i.castSucc)
      (measurable_pi_apply (Fin.last n)) (hf_eq ▸ hS) (hg_eq ▸ h2 n)
    simpa only [hf_eq, hg_eq] using h0
  have h_var : 0 ≤ Var[X n; P] := variance_nonneg (X n) P
  linarith

/-- Finite-index characterization of `ProbabilityTheory.IsPosAssociated` . -/
theorem isPosAssociated_fintype_iff [Finite ι] {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsPosAssociated X P ↔
      ∀ (f g : (ι → ℝ) → ℝ), Monotone f → Monotone g → Measurable f → Measurable g →
        MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P →
        MemLp (fun ω ↦ g (fun i ↦ X i ω)) 2 P →
        0 ≤ cov[fun ω ↦ f (fun i ↦ X i ω), fun ω ↦ g (fun i ↦ X i ω); P] := by
  cases nonempty_fintype ι
  constructor
  · intro hX f g hf hg hfm hgm hf2 hg2
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let r : (Fin (Fintype.card ι) → ℝ) → (ι → ℝ) := fun y i ↦ y (e i)
    have hr_mono : Monotone r := fun _ _ hxy i ↦ hxy (e i)
    have hr_meas : Measurable r := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
    have h_eq : (fun ω (i : ι) ↦ X (e.symm (e i)) ω) = fun ω i ↦ X i ω := by ext ω i; simp
    simpa [r, Function.comp_def, h_eq] using
      hX (Fintype.card ι) e.symm (f ∘ r) (g ∘ r) (hf.comp hr_mono) (hg.comp hr_mono)
        (hfm.comp hr_meas) (hgm.comp hr_meas)
        (by simpa [r, Function.comp_def, h_eq] using hf2)
        (by simpa [r, Function.comp_def, h_eq] using hg2)
  · intro hX k τ f g hf hg hfm hgm hf2 hg2
    let r : (ι → ℝ) → (Fin k → ℝ) := fun x j ↦ x (τ j)
    exact hX (f ∘ r) (g ∘ r) (hf.comp fun _ _ hxy j ↦ hxy (τ j))
      (hg.comp fun _ _ hxy j ↦ hxy (τ j))
      (hfm.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (τ j)))
      (hgm.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (τ j))) hf2 hg2

/-- Elimination rule for `ProbabilityTheory.IsPosAssociated` over a finite index type `ι` . -/
theorem IsPosAssociated.covariance_comp_fintype_nonneg [Finite ι] {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) {f g : (ι → ℝ) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 P) (hg2 : MemLp (fun ω ↦ g (fun i ↦ X i ω)) 2 P) :
    0 ≤ cov[fun ω ↦ f (fun i ↦ X i ω), fun ω ↦ g (fun i ↦ X i ω); P] := by
  exact isPosAssociated_fintype_iff.mp hX f g hf hg hfm hgm hf2 hg2

end PositiveAssociationCore

/-! ### Functorial and algebraic closure calculus for positive association -/

section ClosureProperties

variable {Ω Ω' ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Reindexing a positively associated family along any map `σ : κ → ι` preserves positive
association. -/
theorem IsPosAssociated.reindex {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (σ : κ → ι) : IsPosAssociated (fun j ↦ X (σ j)) P := by
  intro k τ f g hf hg hfm hgm hf2 hg2
  exact hX k (σ ∘ τ) f g hf hg hfm hgm hf2 hg2

/-- Positive association is invariant under reindexing by an equivalence `e : κ ≃ ι` . -/
theorem _root_.Equiv.isPosAssociated_iff (e : κ ≃ ι) {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsPosAssociated (fun j ↦ X (e j)) P ↔ IsPosAssociated X P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex e⟩
  have h_eq : (fun i ↦ X (e (e.symm i))) = X := by ext i ω; simp
  simpa only [h_eq] using h.reindex e.symm

/-- Positive association is preserved under coordinatewise `P` -almost everywhere equality. -/
theorem IsPosAssociated.congr {X Y : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (hXY : ∀ i, X i =ᵐ[P] Y i) : IsPosAssociated Y P := by
  intro k τ f g hf hg hfm hgm hf2 hg2
  have h_all : ∀ᵐ ω ∂P, ∀ j : Fin k, X (τ j) ω = Y (τ j) ω := ae_all_iff.mpr fun j ↦ hXY (τ j)
  have hf_ae : (fun ω ↦ f (fun j ↦ X (τ j) ω)) =ᵐ[P] fun ω ↦ f (fun j ↦ Y (τ j) ω) :=
    h_all.mono fun ω hω ↦ congrArg f (funext hω)
  have hg_ae : (fun ω ↦ g (fun j ↦ X (τ j) ω)) =ᵐ[P] fun ω ↦ g (fun j ↦ Y (τ j) ω) :=
    h_all.mono fun ω hω ↦ congrArg g (funext hω)
  have hcov : cov[fun ω ↦ f (fun j ↦ X (τ j) ω), fun ω ↦ g (fun j ↦ X (τ j) ω); P] =
      cov[fun ω ↦ f (fun j ↦ Y (τ j) ω), fun ω ↦ g (fun j ↦ Y (τ j) ω); P] := by
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hg_ae] with ω hωf hωg
    rw [hωf, hωg, integral_congr_ae hf_ae, integral_congr_ae hg_ae]
  rw [← hcov]
  exact hX k τ f g hf hg hfm hgm (MemLp.ae_eq hf_ae.symm hf2) (MemLp.ae_eq hg_ae.symm hg2)

/-- Coordinatewise `P` -almost everywhere equal families have equivalent positive association. -/
theorem isPosAssociated_congr {X Y : ι → Ω → ℝ} {P : Measure Ω} (hXY : ∀ i, X i =ᵐ[P] Y i) :
    IsPosAssociated X P ↔ IsPosAssociated Y P := by
  exact ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr fun i ↦ (hXY i).symm⟩

/-- Positive association transfers across equality of finite-dimensional marginal pushforward laws
of almost everywhere measurable families. -/
theorem IsPosAssociated.of_map_eq {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    {P : Measure Ω} {P' : Measure Ω'} (hX : IsPosAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hY_meas : ∀ i, AEMeasurable (Y i) P')
    (h_map : ∀ (k : ℕ) (τ : Fin k → ι),
      Measure.map (fun ω j ↦ X (τ j) ω) P = Measure.map (fun ω' j ↦ Y (τ j) ω') P') :
    IsPosAssociated Y P' := by
  intro k τ f g hf hg hfm hgm hf2 hg2
  let ΦX : Ω → Fin k → ℝ := fun ω j ↦ X (τ j) ω
  let ΦY : Ω' → Fin k → ℝ := fun ω' j ↦ Y (τ j) ω'
  have hΦX : AEMeasurable ΦX P := aemeasurable_pi_iff.mpr fun j ↦ hX_meas (τ j)
  have hΦY : AEMeasurable ΦY P' := aemeasurable_pi_iff.mpr fun j ↦ hY_meas (τ j)
  have h_eq := h_map k τ
  have hfX2 : MemLp (fun ω ↦ f (ΦX ω)) 2 P :=
    (memLp_map_measure_iff hfm.aestronglyMeasurable hΦX).mp
      (h_eq.symm ▸ (memLp_map_measure_iff hfm.aestronglyMeasurable hΦY).mpr hf2)
  have hgX2 : MemLp (fun ω ↦ g (ΦX ω)) 2 P :=
    (memLp_map_measure_iff hgm.aestronglyMeasurable hΦX).mp
      (h_eq.symm ▸ (memLp_map_measure_iff hgm.aestronglyMeasurable hΦY).mpr hg2)
  have h_cov := hX k τ f g hf hg hfm hgm hfX2 hgX2
  rwa [← covariance_map_fun hfm.aestronglyMeasurable hgm.aestronglyMeasurable hΦX, h_eq,
    covariance_map_fun hfm.aestronglyMeasurable hgm.aestronglyMeasurable hΦY] at h_cov

/-- Equivalence of positive association under identical finite-dimensional marginal pushforward
laws. -/
theorem isPosAssociated_iff_of_map_eq {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    {P : Measure Ω} {P' : Measure Ω'}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hY_meas : ∀ i, AEMeasurable (Y i) P')
    (h_map : ∀ (k : ℕ) (τ : Fin k → ι),
      Measure.map (fun ω j ↦ X (τ j) ω) P = Measure.map (fun ω' j ↦ Y (τ j) ω') P') :
    IsPosAssociated X P ↔ IsPosAssociated Y P' := by
  exact ⟨fun h ↦ h.of_map_eq hX_meas hY_meas h_map,
    fun h ↦ h.of_map_eq hY_meas hX_meas fun k τ ↦ (h_map k τ).symm⟩

/-- Equivalence of positive association under identical joint pushforward laws on `ι → ℝ` . -/
theorem isPosAssociated_iff_of_joint_map_eq {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    {P : Measure Ω} {P' : Measure Ω'}
    (hX_meas : AEMeasurable (fun ω i ↦ X i ω) P) (hY_meas : AEMeasurable (fun ω' i ↦ Y i ω') P')
    (h_map : Measure.map (fun ω i ↦ X i ω) P = Measure.map (fun ω' i ↦ Y i ω') P') :
    IsPosAssociated X P ↔ IsPosAssociated Y P' := by
  refine isPosAssociated_iff_of_map_eq
    (fun i ↦ (measurable_pi_apply i).comp_aemeasurable hX_meas)
    (fun i ↦ (measurable_pi_apply i).comp_aemeasurable hY_meas) fun k τ ↦ ?_
  have hr : Measurable (fun (x : ι → ℝ) (j : Fin k) ↦ x (τ j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (τ j)
  exact ((hr.aemeasurable.map_map_of_aemeasurable hX_meas).symm.trans
    (congrArg (Measure.map (fun x j ↦ x (τ j))) h_map)).trans
    (hr.aemeasurable.map_map_of_aemeasurable hY_meas)

/-- Closure under coordinatewise nondecreasing measurable maps `Φ : κ → (ι → ℝ) → ℝ` on a finite
index type `ι` . -/
theorem IsPosAssociated.comp_monotone [Finite ι] {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (Φ : κ → (ι → ℝ) → ℝ)
    (hΦ_mono : ∀ j, Monotone (Φ j)) (hΦ_meas : ∀ j, Measurable (Φ j)) :
    IsPosAssociated (fun j ω ↦ Φ j (fun i ↦ X i ω)) P := by
  intro k τ f g hf hg hfm hgm hf2 hg2
  let Ψ : (ι → ℝ) → (Fin k → ℝ) := fun x r ↦ Φ (τ r) x
  exact isPosAssociated_fintype_iff.mp hX (f ∘ Ψ) (g ∘ Ψ)
    (hf.comp fun _ _ hxy r ↦ hΦ_mono (τ r) hxy) (hg.comp fun _ _ hxy r ↦ hΦ_mono (τ r) hxy)
    (hfm.comp (measurable_pi_iff.mpr fun r ↦ hΦ_meas (τ r)))
    (hgm.comp (measurable_pi_iff.mpr fun r ↦ hΦ_meas (τ r))) hf2 hg2

/-- Closure under finite-arity coordinatewise nondecreasing measurable maps over an arbitrary
index type `ι` . -/
theorem IsPosAssociated.comp_monotone_fin {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (m : κ → ℕ) (σ : ∀ j : κ, Fin (m j) → ι)
    (Φ : ∀ j : κ, (Fin (m j) → ℝ) → ℝ)
    (hΦ_mono : ∀ j, Monotone (Φ j)) (hΦ_meas : ∀ j, Measurable (Φ j)) :
    IsPosAssociated (fun j ω ↦ Φ j (fun r ↦ X (σ j r) ω)) P := by
  intro k τ f g hf hg hfm hgm hf2 hg2
  let S := Σ r : Fin k, Fin (m (τ r))
  let Ψ : (S → ℝ) → (Fin k → ℝ) := fun z r ↦ Φ (τ r) fun s ↦ z ⟨r, s⟩
  have hΨ_mono : Monotone Ψ := fun _ _ hxy r ↦ hΦ_mono (τ r) fun s ↦ hxy ⟨r, s⟩
  have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun r ↦
    (hΦ_meas (τ r)).comp (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (⟨r, s⟩ : S))
  exact isPosAssociated_fintype_iff.mp (hX.reindex fun p : S ↦ σ (τ p.1) p.2) (f ∘ Ψ) (g ∘ Ψ)
    (hf.comp hΨ_mono) (hg.comp hΨ_mono) (hfm.comp hΨ_meas) (hgm.comp hΨ_meas) hf2 hg2

/-- Postcomposing each coordinate `X i` with a nondecreasing measurable map `φ i : ℝ → ℝ`
preserves positive association. -/
theorem IsPosAssociated.comp_monotone_coord {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (φ : ι → ℝ → ℝ)
    (hφ_mono : ∀ i, Monotone (φ i)) (hφ_meas : ∀ i, Measurable (φ i)) :
    IsPosAssociated (fun i ω ↦ φ i (X i ω)) P := by
  exact hX.comp_monotone_fin (fun _ ↦ 1) (fun i _ ↦ i) (fun i x ↦ φ i (x 0))
    (fun i _ _ hxy ↦ hφ_mono i (hxy 0))
    (fun i ↦ (hφ_meas i).comp (measurable_pi_apply (0 : Fin 1)))

/-- Finite subset sums `fun j ω ↦ ∑ i ∈ s j, X i ω` of a positively associated family are
positively associated. -/
theorem IsPosAssociated.finsetSum {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (s : κ → Finset ι) :
    IsPosAssociated (fun j ω ↦ ∑ i ∈ s j, X i ω) P := by
  classical
  intro k τ f g hf hg hfm hgm hf2 hg2
  let U : Finset ι := Finset.univ.biUnion fun r : Fin k ↦ s (τ r)
  let s' : Fin k → Finset U := fun r ↦ Finset.univ.filter fun u : U ↦ (u : ι) ∈ s (τ r)
  have h_sum_eq : ∀ (r : Fin k) (ω : Ω),
      (∑ i ∈ s (τ r), X i ω) = ∑ u ∈ s' r, X (u : ι) ω := fun r ω ↦ by
    symm
    refine Finset.sum_bij (fun u _ ↦ (u : ι)) (fun u hu ↦ by simpa [s'] using hu)
      (fun _ _ _ _ h12 ↦ Subtype.ext h12)
      (fun i hi ↦ ⟨⟨i, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hi⟩⟩, by simp [s', hi], rfl⟩)
      (fun _ _ ↦ rfl)
  let Ψ : (U → ℝ) → (Fin k → ℝ) := fun z r ↦ ∑ u ∈ s' r, z u
  have hΨ_mono : Monotone Ψ := fun _ _ hxy r ↦ Finset.sum_le_sum fun u _ ↦ hxy u
  have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun r ↦
    Finset.measurable_sum (s' r) fun u _ ↦ measurable_pi_apply u
  have h_fun_eq : ∀ h : (Fin k → ℝ) → ℝ,
      (fun ω ↦ h (fun r ↦ ∑ i ∈ s (τ r), X i ω)) =
        fun ω ↦ (h ∘ Ψ) fun u : U ↦ X (u : ι) ω := fun h ↦ by ext ω; simp [Ψ, h_sum_eq]
  rw [h_fun_eq f, h_fun_eq g]
  exact isPosAssociated_fintype_iff.mp (hX.reindex (Subtype.val : U → ι)) (f ∘ Ψ) (g ∘ Ψ)
    (hf.comp hΨ_mono) (hg.comp hΨ_mono) (hfm.comp hΨ_meas) (hgm.comp hΨ_meas)
    (h_fun_eq f ▸ hf2) (h_fun_eq g ▸ hg2)

/-- Coordinatewise negation preserves positive association. -/
theorem IsPosAssociated.neg {X : ι → Ω → ℝ} {P : Measure Ω} (hX : IsPosAssociated X P) :
    IsPosAssociated (fun i ω ↦ -X i ω) P := by
  intro k τ f g hf hg hfm hgm hf2 hg2
  let f' : (Fin k → ℝ) → ℝ := fun x ↦ -f (-x)
  let g' : (Fin k → ℝ) → ℝ := fun x ↦ -g (-x)
  have h_neg_meas : Measurable (fun x : Fin k → ℝ ↦ -x) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).neg
  have hf'_eq : (fun ω ↦ f' (fun j ↦ X (τ j) ω)) = -(fun ω ↦ f (fun j ↦ -X (τ j) ω)) := by
    ext ω; simp [f', Pi.neg_def]
  have hg'_eq : (fun ω ↦ g' (fun j ↦ X (τ j) ω)) = -(fun ω ↦ g (fun j ↦ -X (τ j) ω)) := by
    ext ω; simp [g', Pi.neg_def]
  have h_cov := hX k τ f' g'
    (fun _ _ hxy ↦ neg_le_neg (hf fun j ↦ neg_le_neg (hxy j)))
    (fun _ _ hxy ↦ neg_le_neg (hg fun j ↦ neg_le_neg (hxy j)))
    (hfm.comp h_neg_meas).neg (hgm.comp h_neg_meas).neg (hf'_eq ▸ hf2.neg) (hg'_eq ▸ hg2.neg)
  rwa [hf'_eq, hg'_eq, covariance_neg_left, covariance_neg_right, neg_neg] at h_cov

/-- Coordinatewise negation equivalence for `ProbabilityTheory.IsPosAssociated` . -/
theorem isPosAssociated_neg_iff {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsPosAssociated (fun i ω ↦ -X i ω) P ↔ IsPosAssociated X P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.neg⟩
  simpa only [neg_neg] using h.neg

/-- Right translation by deterministic constants preserves positive association. -/
theorem IsPosAssociated.add_const {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (c : ι → ℝ) : IsPosAssociated (fun i ω ↦ X i ω + c i) P := by
  exact hX.comp_monotone_coord (fun i x ↦ x + c i)
    (fun i _ _ hxy ↦ add_le_add_left hxy (c i)) (fun i ↦ measurable_id.add_const (c i))

/-- Right translation equivalence for `ProbabilityTheory.IsPosAssociated` . -/
theorem isPosAssociated_add_const_iff {X : ι → Ω → ℝ} {P : Measure Ω} (c : ι → ℝ) :
    IsPosAssociated (fun i ω ↦ X i ω + c i) P ↔ IsPosAssociated X P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_const c⟩
  simpa only [add_neg_cancel_right] using h.add_const fun i ↦ -c i

/-- Left translation by deterministic constants preserves positive association. -/
theorem IsPosAssociated.const_add {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (c : ι → ℝ) : IsPosAssociated (fun i ω ↦ c i + X i ω) P := by
  simp_rw [add_comm (c _)]
  exact hX.add_const c

/-- Subtracting deterministic constants preserves positive association. -/
theorem IsPosAssociated.sub_const {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (c : ι → ℝ) : IsPosAssociated (fun i ω ↦ X i ω - c i) P := by
  simp_rw [sub_eq_add_neg]
  exact hX.add_const fun i ↦ -c i

/-- Coordinatewise scaling by nonnegative constants preserves positive association. -/
theorem IsPosAssociated.const_mul_of_nonneg {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsPosAssociated (fun i ω ↦ c i * X i ω) P := by
  exact hX.comp_monotone_coord (fun i x ↦ c i * x)
    (fun i _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (hc i)) (fun i ↦ measurable_id.const_mul (c i))

/-- Coordinatewise scaling by nonpositive constants preserves positive association. -/
theorem IsPosAssociated.const_mul_of_nonpos {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) {c : ι → ℝ} (hc : ∀ i, c i ≤ 0) :
    IsPosAssociated (fun i ω ↦ c i * X i ω) P := by
  have h_eq : (fun i ω ↦ c i * X i ω) = fun i ω ↦ (-c i) * (-X i ω) := by ext i ω; ring
  rw [h_eq]
  exact hX.neg.const_mul_of_nonneg fun i ↦ neg_nonneg.mpr (hc i)

/-- Scaling all coordinates on the left by any uniform real constant `c` preserves positive
association. -/
theorem IsPosAssociated.const_mul {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (c : ℝ) : IsPosAssociated (fun i ω ↦ c * X i ω) P := by
  rcases le_total 0 c with hc | hc
  · exact hX.const_mul_of_nonneg fun _ ↦ hc
  · exact hX.const_mul_of_nonpos fun _ ↦ hc

/-- Scaling all coordinates on the right by any uniform real constant `c` preserves positive
association. -/
theorem IsPosAssociated.mul_const {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsPosAssociated X P) (c : ℝ) : IsPosAssociated (fun i ω ↦ X i ω * c) P := by
  simp_rw [mul_comm _ c]
  exact hX.const_mul c

end ClosureProperties

/-! ### Product total covariance, independent-union closure, and Esary–Proschan–Walkup -/

section ProductCovarianceAndIndependence

variable {Ω Ω₁ Ω₂ ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

private lemma sq_integral_le_measureReal_univ_mul_integral_sq {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Ω → ℝ} (hF : MemLp F 2 μ) : (∫ ω, F ω ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ ω, (F ω) ^ 2 ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · have hne : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
    have hlt : μ Set.univ < ⊤ := measure_lt_top μ Set.univ
    have hpos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hne hlt.ne
    let P : Measure Ω := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_mul_cancel hne hlt.ne]⟩
    have hFP : MemLp F 2 P :=
      (memLp_two_iff_integrable_sq (hF.aestronglyMeasurable.smul_measure _)).mpr
        (hF.integrable_sq.smul_measure (ENNReal.inv_ne_top.mpr hne))
    have hvar : 0 ≤ Var[F; P] := variance_nonneg F P
    rw [variance_eq_sub hFP] at hvar
    simp only [P, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, Pi.pow_apply] at hvar
    rw [measureReal_def]
    have hmul := mul_le_mul_of_nonneg_left hvar (sq_nonneg (μ Set.univ).toReal)
    have hid : (μ Set.univ).toReal ^ 2 *
        ((μ Set.univ).toReal⁻¹ * (∫ x, F x ^ 2 ∂μ) - ((μ Set.univ).toReal⁻¹ * ∫ x, F x ∂μ) ^ 2) =
        (μ Set.univ).toReal * (∫ x, F x ^ 2 ∂μ) - (∫ x, F x ∂μ) ^ 2 := by
      generalize (μ Set.univ).toReal = m, (∫ x, F x ^ 2 ∂μ) = I2, (∫ x, F x ∂μ) = I1 at hpos ⊢
      have hm : m ≠ 0 := hpos.ne'
      field_simp
    linarith

/-- For `F ∈ L^2(μ.prod ν)` with `ν` finite, `x ↦ ∫ y, F (x, y) ∂ν` lies in `L^2(μ)` . -/
theorem memLp_two_integral_prod_left {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsFiniteMeasure ν] {F : Ω₁ × Ω₂ → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (fun x ↦ ∫ y, F (x, y) ∂ν) 2 μ := by
  have h_meas : AEStronglyMeasurable (fun x ↦ ∫ y, F (x, y) ∂ν) μ :=
    hF.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq h_meas]
  refine (hF.integrable_sq.integral_prod_left.const_mul (ν.real Set.univ)).mono' (h_meas.pow 2) ?_
  filter_upwards [hF.ae_memLp_prod_right] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le_measureReal_univ_mul_integral_sq hx

/-- For `F ∈ L^2(μ.prod ν)` with `μ` finite and `ν` s-finite, `y ↦ ∫ x, F (x, y) ∂μ` lies in
`L^2(ν)` . -/
theorem memLp_two_integral_prod_right {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsFiniteMeasure μ] [SFinite ν] {F : Ω₁ × Ω₂ → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (fun y ↦ ∫ x, F (x, y) ∂μ) 2 ν := by
  exact memLp_two_integral_prod_left (hF.comp_measurePreserving Measure.measurePreserving_swap)

/-- For `F, G ∈ L^2(μ.prod ν)` with `ν` a probability measure, the section covariance
`x ↦ cov[fun y ↦ F (x, y), fun y ↦ G (x, y); ν]` is `μ` -integrable. -/
theorem integrable_covariance_prod_right {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure ν]
    {F G : Ω₁ × Ω₂ → ℝ} (hF : MemLp F 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν)) :
    Integrable (fun x ↦ cov[fun y ↦ F (x, y), fun y ↦ G (x, y); ν]) μ := by
  refine ((hF.integrable_mul hG).integral_prod_left.sub
    ((memLp_two_integral_prod_left hF).integrable_mul (memLp_two_integral_prod_left hG))).congr ?_
  filter_upwards [hF.ae_memLp_prod_right, hG.ae_memLp_prod_right] with x hFx hGx
  exact (covariance_eq_sub hFx hGx).symm

/-- **Law of total covariance on a product probability space**: for `F, G ∈ L^2(μ.prod ν)` ,
`cov[F, G; μ.prod ν]` equals the `μ` -integral of the `ν` -section covariance plus the `μ`
-covariance of the `ν` -section means. -/
theorem covariance_prod_eq_add {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F G : Ω₁ × Ω₂ → ℝ} (hF : MemLp F 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν)) :
    cov[F, G; μ.prod ν] =
      (∫ x, cov[fun y ↦ F (x, y), fun y ↦ G (x, y); ν] ∂μ) +
      cov[fun x ↦ ∫ y, F (x, y) ∂ν, fun x ↦ ∫ y, G (x, y) ∂ν; μ] := by
  let fBar : Ω₁ → ℝ := fun x ↦ ∫ y, F (x, y) ∂ν
  let gBar : Ω₁ → ℝ := fun x ↦ ∫ y, G (x, y) ∂ν
  have hfBar : MemLp fBar 2 μ := memLp_two_integral_prod_left hF
  have hgBar : MemLp gBar 2 μ := memLp_two_integral_prod_left hG
  have hFG : Integrable (fun z ↦ F z * G z) (μ.prod ν) := hF.integrable_mul hG
  have h_cov_ae : (fun x ↦ cov[fun y ↦ F (x, y), fun y ↦ G (x, y); ν]) =ᵐ[μ]
      fun x ↦ (∫ y, F (x, y) * G (x, y) ∂ν) - fBar x * gBar x := by
    filter_upwards [hF.ae_memLp_prod_right, hG.ae_memLp_prod_right] with x hFx hGx
    exact covariance_eq_sub hFx hGx
  have hfBgB : Integrable (fun x ↦ fBar x * gBar x) μ := hfBar.integrable_mul hgBar
  rw [integral_congr_ae h_cov_ae, integral_sub hFG.integral_prod_left hfBgB,
    ← integral_prod _ hFG, covariance_eq_sub hF hG, covariance_eq_sub hfBar hgBar,
    integral_prod F (hF.integrable one_le_two), integral_prod G (hG.integrable one_le_two)]
  dsimp only [Pi.mul_apply, fBar, gBar]
  ring

private def clampNat (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma continuous_clampNat (n : ℕ) : Continuous (clampNat n) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma monotone_clampNat (n : ℕ) : Monotone (clampNat n) :=
  monotone_const.max (monotone_const.min monotone_id)

private lemma abs_clampNat_le_nat (n : ℕ) (x : ℝ) : |clampNat n x| ≤ n := by
  dsimp [clampNat]; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

private lemma abs_clampNat_le_abs (n : ℕ) (x : ℝ) : |clampNat n x| ≤ |x| := by
  dsimp [clampNat]; rw [abs_le]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨(le_min (by linarith [abs_nonneg x]) (neg_abs_le x)).trans (le_max_right _ _),
    max_le (by linarith [abs_nonneg x]) ((min_le_right _ x).trans (le_abs_self x))⟩

private lemma tendsto_clampNat (x : ℝ) : Tendsto (fun n : ℕ ↦ clampNat n x) atTop (𝓝 x) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun n hn ↦ ?_
  have h_abs : |x| ≤ (n : ℝ) := (Nat.le_ceil |x|).trans (by exact_mod_cast hn)
  dsimp [clampNat]
  rw [min_eq_right ((le_abs_self x).trans h_abs), max_eq_right (by linarith [neg_abs_le x])]

private lemma memLp_clampNat_comp {μ : Measure Ω} {F : Ω → ℝ} (hF : MemLp F 2 μ) (n : ℕ) :
    MemLp (fun ω ↦ clampNat n (F ω)) 2 μ :=
  hF.mono ((continuous_clampNat n).comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_clampNat_le_abs n (F ω))

private lemma tendsto_integral_clampNat_comp {μ : Measure Ω} {F : Ω → ℝ} (hF : Integrable F μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, clampNat n (F ω) ∂μ) atTop (𝓝 (∫ ω, F ω ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun ω ↦ |F ω|)
    (fun n ↦ (continuous_clampNat n).comp_aestronglyMeasurable hF.aestronglyMeasurable) hF.norm
    (fun n ↦ Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_clampNat_le_abs n (F ω))
    (Eventually.of_forall fun ω ↦ tendsto_clampNat (F ω))

private lemma tendsto_covariance_clampNat {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Tendsto (fun n : ℕ ↦ cov[fun ω ↦ clampNat n (F ω), fun ω ↦ clampNat n (G ω); μ])
      atTop (𝓝 cov[F, G; μ]) := by
  have hFG_t : Tendsto (fun n : ℕ ↦ ∫ ω, clampNat n (F ω) * clampNat n (G ω) ∂μ)
      atTop (𝓝 (∫ ω, F ω * G ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |F ω| * |G ω|)
      (fun n ↦ ((memLp_clampNat_comp hF n).aestronglyMeasurable).mul
        (memLp_clampNat_comp hG n).aestronglyMeasurable)
      (hF.norm.integrable_mul hG.norm)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_clampNat_le_abs n (F ω)) (abs_clampNat_le_abs n (G ω))
          (abs_nonneg _) (abs_nonneg _))
      (Eventually.of_forall fun ω ↦ (tendsto_clampNat (F ω)).mul (tendsto_clampNat (G ω)))
  rw [covariance_eq_sub hF hG]
  exact (hFG_t.sub ((tendsto_integral_clampNat_comp (hF.integrable one_le_two)).mul
    (tendsto_integral_clampNat_comp (hG.integrable one_le_two)))).congr fun n ↦
    (covariance_eq_sub (memLp_clampNat_comp hF n) (memLp_clampNat_comp hG n)).symm

private lemma covariance_prod_nonneg_of_isPosAssociated_of_bdd {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k₁ k₂ : ℕ} {X : Fin k₁ → Ω₁ → ℝ} {Y : Fin k₂ → Ω₂ → ℝ}
    (hX : IsPosAssociated X μ) (hY : IsPosAssociated Y ν)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hY_meas : ∀ j, Measurable (Y j))
    {f g : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) (hg_bdd : ∀ z, |g z| ≤ M) :
    0 ≤ cov[fun p : Ω₁ × Ω₂ ↦ f (fun i ↦ X i p.1, fun j ↦ Y j p.2),
            fun p : Ω₁ × Ω₂ ↦ g (fun i ↦ X i p.1, fun j ↦ Y j p.2); μ.prod ν] := by
  let ΦX : Ω₁ → Fin k₁ → ℝ := fun ω₁ i ↦ X i ω₁
  let ΦY : Ω₂ → Fin k₂ → ℝ := fun ω₂ j ↦ Y j ω₂
  have hΦY : Measurable ΦY := measurable_pi_iff.mpr hY_meas
  have hΦXY : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ (ΦX p.1, ΦY p.2)) (μ.prod ν) :=
    ((aemeasurable_pi_iff.mpr hX_meas).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).prodMk
      (hΦY.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have h_sec : ∀ (h : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) → ℝ), Measurable h → (∀ z, |h z| ≤ M) →
      ∀ x : Fin k₁ → ℝ, MemLp (fun ω₂ ↦ h (x, ΦY ω₂)) 2 ν := fun h hhm hhb x ↦
    MemLp.of_bound (hhm.comp (measurable_const.prodMk hΦY)).aestronglyMeasurable M
      (Eventually.of_forall fun ω₂ ↦ by simpa [Real.norm_eq_abs] using hhb (x, ΦY ω₂))
  have hF2 : MemLp (fun p : Ω₁ × Ω₂ ↦ f (ΦX p.1, ΦY p.2)) 2 (μ.prod ν) :=
    MemLp.of_bound (hfm.comp_aemeasurable hΦXY).aestronglyMeasurable M
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
  have hG2 : MemLp (fun p : Ω₁ × Ω₂ ↦ g (ΦX p.1, ΦY p.2)) 2 (μ.prod ν) :=
    MemLp.of_bound (hgm.comp_aemeasurable hΦXY).aestronglyMeasurable M
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hg_bdd _)
  rw [covariance_prod_eq_add hF2 hG2]
  have h_term1 : 0 ≤ ∫ ω₁, cov[fun ω₂ ↦ f (ΦX ω₁, ΦY ω₂), fun ω₂ ↦ g (ΦX ω₁, ΦY ω₂); ν] ∂μ :=
    integral_nonneg fun ω₁ ↦ isPosAssociated_fintype_iff.mp hY
      (fun y ↦ f (ΦX ω₁, y)) (fun y ↦ g (ΦX ω₁, y))
      (fun _ _ hy ↦ hf ⟨le_rfl, hy⟩) (fun _ _ hy ↦ hg ⟨le_rfl, hy⟩)
      (hfm.comp (measurable_const.prodMk measurable_id))
      (hgm.comp (measurable_const.prodMk measurable_id))
      (h_sec f hfm hf_bdd (ΦX ω₁)) (h_sec g hgm hg_bdd (ΦX ω₁))
  have h_term2 : 0 ≤ cov[fun ω₁ ↦ ∫ ω₂, f (ΦX ω₁, ΦY ω₂) ∂ν,
      fun ω₁ ↦ ∫ ω₂, g (ΦX ω₁, ΦY ω₂) ∂ν; μ] :=
    isPosAssociated_fintype_iff.mp hX (fun x ↦ ∫ ω₂, f (x, ΦY ω₂) ∂ν)
      (fun x ↦ ∫ ω₂, g (x, ΦY ω₂) ∂ν)
      (fun x₁ x₂ hx ↦ integral_mono ((h_sec f hfm hf_bdd x₁).integrable one_le_two)
        ((h_sec f hfm hf_bdd x₂).integrable one_le_two) fun _ ↦ hf ⟨hx, le_rfl⟩)
      (fun x₁ x₂ hx ↦ integral_mono ((h_sec g hgm hg_bdd x₁).integrable one_le_two)
        ((h_sec g hgm hg_bdd x₂).integrable one_le_two) fun _ ↦ hg ⟨hx, le_rfl⟩)
      ((hfm.comp (measurable_fst.prodMk
        (hΦY.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
      ((hgm.comp (measurable_fst.prodMk
        (hΦY.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
      (memLp_two_integral_prod_left hF2) (memLp_two_integral_prod_left hG2)
  exact add_nonneg h_term1 h_term2

/-- Coordinatewise nondecreasing measurable `L^2(μ.prod ν)` functions of positively associated
finite families on `(Ω₁, μ)` and `(Ω₂, ν)` have nonnegative covariance under `μ.prod ν` . -/
theorem covariance_prod_nonneg_of_isPosAssociated {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k₁ k₂ : ℕ} {X : Fin k₁ → Ω₁ → ℝ} {Y : Fin k₂ → Ω₂ → ℝ}
    (hX : IsPosAssociated X μ) (hY : IsPosAssociated Y ν)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hY_meas : ∀ j, Measurable (Y j))
    {f g : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp (fun p : Ω₁ × Ω₂ ↦ f (fun i ↦ X i p.1, fun j ↦ Y j p.2)) 2 (μ.prod ν))
    (hg2 : MemLp (fun p : Ω₁ × Ω₂ ↦ g (fun i ↦ X i p.1, fun j ↦ Y j p.2)) 2 (μ.prod ν)) :
    0 ≤ cov[fun p : Ω₁ × Ω₂ ↦ f (fun i ↦ X i p.1, fun j ↦ Y j p.2),
            fun p : Ω₁ × Ω₂ ↦ g (fun i ↦ X i p.1, fun j ↦ Y j p.2); μ.prod ν] := by
  exact ge_of_tendsto (tendsto_covariance_clampNat hf2 hg2)
    (Eventually.of_forall fun n ↦ covariance_prod_nonneg_of_isPosAssociated_of_bdd
      hX hY hX_meas hY_meas ((monotone_clampNat n).comp hf) ((monotone_clampNat n).comp hg)
      ((continuous_clampNat n).measurable.comp hfm) ((continuous_clampNat n).measurable.comp hgm)
      (fun z ↦ abs_clampNat_le_nat n (f z)) (fun z ↦ abs_clampNat_le_nat n (g z)))

private lemma IsPosAssociated.sumElim_zero_right {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : IsPosAssociated X P) {k : ℕ} (τ : Fin k → ι ⊕ κ) :
    IsPosAssociated (fun r ω ↦ Sum.elim X (fun _ _ ↦ 0) (τ r) ω) P := by
  let m : ι ⊕ κ → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let σ : ∀ s : ι ⊕ κ, Fin (m s) → ι := Sum.rec (fun i _ ↦ i) (fun _ ↦ Fin.elim0)
  let Φ : ∀ s : ι ⊕ κ, (Fin (m s) → ℝ) → ℝ :=
    Sum.rec (fun _ z ↦ z ⟨0, Nat.zero_lt_one⟩) (fun _ _ ↦ 0)
  have h_eq : (fun r ω ↦ Sum.elim X (fun _ _ ↦ 0) (τ r) ω) =
      fun r ω ↦ Φ (τ r) fun s ↦ X (σ (τ r) s) ω := by ext r ω; dsimp [Φ, σ, m]; cases τ r <;> rfl
  rw [h_eq]
  exact hX.comp_monotone_fin (fun r ↦ m (τ r)) (fun r ↦ σ (τ r)) (fun r ↦ Φ (τ r))
    (fun r ↦ by rcases τ r with _ | _ <;> intro _ _ hxy; exacts [hxy ⟨0, Nat.zero_lt_one⟩, le_rfl])
    (fun r ↦ by
      rcases τ r with _ | _
      exacts [measurable_pi_apply (⟨0, Nat.zero_lt_one⟩ : Fin 1), measurable_const])

/-- **Product-space closure of positive association**: lifting positively associated almost
everywhere measurable families `X` on `(Ω₁, μ)` and `Y` on `(Ω₂, ν)` to `Ω₁ × Ω₂` yields a
positively associated family on `(Ω₁ × Ω₂, μ.prod ν)` . -/
theorem IsPosAssociated.prod {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : ι → Ω₁ → ℝ} {Y : κ → Ω₂ → ℝ}
    (hX : IsPosAssociated X μ) (hY : IsPosAssociated Y ν)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hY_meas : ∀ j, AEMeasurable (Y j) ν) : IsPosAssociated
      (Sum.elim (fun i (p : Ω₁ × Ω₂) ↦ X i p.1) (fun j (p : Ω₁ × Ω₂) ↦ Y j p.2)) (μ.prod ν) := by
  let Ym : κ → Ω₂ → ℝ := fun j ↦ (hY_meas j).mk (Y j)
  have hYm_pos : IsPosAssociated Ym ν := hY.congr fun j ↦ (hY_meas j).ae_eq_mk
  suffices h_prod_m : IsPosAssociated
      (Sum.elim (fun i (p : Ω₁ × Ω₂) ↦ X i p.1) (fun j (p : Ω₁ × Ω₂) ↦ Ym j p.2)) (μ.prod ν) by
    refine h_prod_m.congr ?_
    rintro (i | j)
    · exact Eventually.of_forall fun _ ↦ rfl
    · exact Measure.quasiMeasurePreserving_snd.ae_eq_comp (hY_meas j).ae_eq_mk.symm
  intro k τ f g hf hg hfm hgm hf2 hg2
  let τ' : Fin k → κ ⊕ ι := fun r ↦ (τ r).swap
  let X' : Fin k → Ω₁ → ℝ := fun r ω₁ ↦ Sum.elim X (fun _ _ ↦ 0) (τ r) ω₁
  let Y' : Fin k → Ω₂ → ℝ := fun r ω₂ ↦ Sum.elim Ym (fun _ _ ↦ 0) (τ' r) ω₂
  let sel : (Fin k → ℝ) × (Fin k → ℝ) → (Fin k → ℝ) := fun z r ↦
    Sum.elim (fun _ ↦ z.1 r) (fun _ ↦ z.2 r) (τ r)
  have hsel_mono : Monotone sel := fun _ _ hxy r ↦ by
    dsimp [sel]; cases τ r; exacts [hxy.1 r, hxy.2 r]
  have hsel_meas : Measurable sel := measurable_pi_iff.mpr fun r ↦ by
    dsimp [sel]; cases τ r; exacts [(measurable_pi_apply r).comp measurable_fst,
      (measurable_pi_apply r).comp measurable_snd]
  have h_eq : ∀ p : Ω₁ × Ω₂, sel (fun r ↦ X' r p.1, fun r ↦ Y' r p.2) =
      fun r ↦ Sum.elim (fun i (q : Ω₁ × Ω₂) ↦ X i q.1)
        (fun j (q : Ω₁ × Ω₂) ↦ Ym j q.2) (τ r) p := fun p ↦ by
    ext r; dsimp [sel, X', Y', τ']; cases τ r <;> rfl
  simp_rw [← h_eq] at hf2 hg2 ⊢
  exact covariance_prod_nonneg_of_isPosAssociated
    (hX.sumElim_zero_right τ) (hYm_pos.sumElim_zero_right τ')
    (fun r ↦ by rcases τ r with i | _; exacts [hX_meas i, aemeasurable_const])
    (fun r ↦ by rcases τ' r with j | _; exacts [(hY_meas j).measurable_mk, measurable_const])
    (hf.comp hsel_mono) (hg.comp hsel_mono) (hfm.comp hsel_meas) (hgm.comp hsel_meas) hf2 hg2

private lemma IsPosAssociated.id_map_pi {P : Measure Ω} {k : ℕ} {Z : Fin k → Ω → ℝ}
    (hZ : IsPosAssociated Z P) (hZ_ae : AEMeasurable (fun ω r ↦ Z r ω) P) :
    IsPosAssociated (fun (r : Fin k) (x : Fin k → ℝ) ↦ x r) (P.map fun ω r ↦ Z r ω) := by
  refine hZ.of_map_eq (fun r ↦ (measurable_pi_apply r).comp_aemeasurable hZ_ae)
    (fun r ↦ (measurable_pi_apply r).aemeasurable) fun m τ ↦ ?_
  exact ((measurable_pi_iff.mpr fun s : Fin m ↦
    measurable_pi_apply (τ s)).aemeasurable.map_map_of_aemeasurable hZ_ae).symm

/-- **Independent-union closure of positive association**: if positively associated almost
everywhere measurable families `X : ι → Ω → ℝ` and `Y : κ → Ω → ℝ` on `(Ω, P)` are independent as
processes, then `Sum.elim X Y` on `ι ⊕ κ` is positively associated under `P` . -/
theorem IndepFun.isPosAssociated_sumElim {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ} (h_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX : IsPosAssociated X P) (hY : IsPosAssociated Y P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hY_meas : ∀ j, AEMeasurable (Y j) P) :
    IsPosAssociated (Sum.elim X Y) P := by
  intro k τ f g hf hg hfm hgm hf2 hg2
  let τ' : Fin k → κ ⊕ ι := fun r ↦ (τ r).swap
  let X' : Fin k → Ω → ℝ := fun r ω ↦ Sum.elim X (fun _ _ ↦ 0) (τ r) ω
  let Y' : Fin k → Ω → ℝ := fun r ω ↦ Sum.elim Y (fun _ _ ↦ 0) (τ' r) ω
  have hφ : Measurable (fun (x : ι → ℝ) (r : Fin k) ↦
      Sum.elim (fun i ↦ x i) (fun _ ↦ (0 : ℝ)) (τ r)) :=
    measurable_pi_iff.mpr fun r ↦ by cases τ r; exacts [measurable_pi_apply _, measurable_const]
  have hψ : Measurable (fun (y : κ → ℝ) (r : Fin k) ↦
      Sum.elim (fun j ↦ y j) (fun _ ↦ (0 : ℝ)) (τ' r)) :=
    measurable_pi_iff.mpr fun r ↦ by
      dsimp [τ']; cases τ r; exacts [measurable_const, measurable_pi_apply _]
  have hX'_ae : AEMeasurable (fun ω r ↦ X' r ω) P := aemeasurable_pi_iff.mpr fun r ↦ by
    dsimp [X']; cases τ r; exacts [hX_meas _, aemeasurable_const]
  have hY'_ae : AEMeasurable (fun ω r ↦ Y' r ω) P := aemeasurable_pi_iff.mpr fun r ↦ by
    dsimp [Y', τ']; cases τ r; exacts [aemeasurable_const, hY_meas _]
  let μ₁ : Measure (Fin k → ℝ) := P.map fun ω r ↦ X' r ω
  let μ₂ : Measure (Fin k → ℝ) := P.map fun ω r ↦ Y' r ω
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX'_ae .univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY'_ae .univ, Set.preimage_univ, measure_univ]⟩
  have h_prod_pos := ((hX.sumElim_zero_right τ).id_map_pi hX'_ae).prod
    ((hY.sumElim_zero_right τ').id_map_pi hY'_ae)
    (fun r ↦ (measurable_pi_apply r).aemeasurable) (fun r ↦ (measurable_pi_apply r).aemeasurable)
  have h_indep' : IndepFun (fun ω r ↦ X' r ω) (fun ω r ↦ Y' r ω) P := by
    convert h_indep.comp hφ hψ using 1 <;> (ext ω r; dsimp [X', Y', τ']; cases τ r <;> rfl)
  have h_map_prod : P.map (fun ω ↦ (fun r ↦ X' r ω, fun r ↦ Y' r ω)) = μ₁.prod μ₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hX'_ae hY'_ae).mp h_indep'
  have h_pull : IsPosAssociated (Sum.elim X' Y') P := by
    refine h_prod_pos.of_map_eq
      (Sum.rec (fun r ↦ ((measurable_pi_apply r).comp measurable_fst).aemeasurable)
        (fun r ↦ ((measurable_pi_apply r).comp measurable_snd).aemeasurable))
      (Sum.rec (fun r ↦ (measurable_pi_apply r).comp_aemeasurable hX'_ae)
        (fun r ↦ (measurable_pi_apply r).comp_aemeasurable hY'_ae)) fun m σ ↦ ?_
    have hr : Measurable (fun (p : (Fin k → ℝ) × (Fin k → ℝ)) (s : Fin m) ↦
        Sum.elim (fun r (q : (Fin k → ℝ) × (Fin k → ℝ)) ↦ q.1 r)
          (fun r (q : (Fin k → ℝ) × (Fin k → ℝ)) ↦ q.2 r) (σ s) p) :=
      measurable_pi_iff.mpr fun s ↦ Sum.rec (fun r ↦ (measurable_pi_apply r).comp measurable_fst)
        (fun r ↦ (measurable_pi_apply r).comp measurable_snd) (σ s)
    rw [← h_map_prod, hr.aemeasurable.map_map_of_aemeasurable (hX'_ae.prodMk hY'_ae)]
    congr 1; ext ω s; dsimp [Function.comp_def]; rcases σ s with r | r <;> rfl
  let selIdx : Fin k → Fin k ⊕ Fin k := fun r ↦
    Sum.elim (fun _ ↦ Sum.inl r) (fun _ ↦ Sum.inr r) (τ r)
  have h_sel_eq : ∀ ω : Ω,
      (fun j ↦ Sum.elim X Y (τ j) ω) = fun j ↦ Sum.elim X' Y' (selIdx j) ω := fun ω ↦ by
    ext j; dsimp [selIdx, X', Y', τ']; rcases h : τ j with i | j' <;> simp [h]
  simp_rw [h_sel_eq] at hf2 hg2 ⊢
  exact h_pull k selIdx f g hf hg hfm hgm hf2 hg2

variable (ι) in
/-- Replicating `Z : Ω → ℝ` across `ι` on a probability space `(Ω, P)` yields a positively
associated family. -/
theorem isPosAssociated_replicate {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → ℝ) :
    IsPosAssociated (fun _ : ι ↦ Z) P := by
  intro k _ f g hf hg _ _ hf2 hg2
  exact (hf.comp fun _ _ hxy (_ : Fin k) ↦ hxy).covariance_comp_nonneg
    (hg.comp fun _ _ hxy (_ : Fin k) ↦ hxy) Z hf2 hg2

/-- Every family indexed by a subsingleton type `ι` on a probability space `(Ω, P)` is positively
associated. -/
theorem isPosAssociated_of_subsingleton {P : Measure Ω} [IsProbabilityMeasure P]
    [Subsingleton ι] (X : ι → Ω → ℝ) : IsPosAssociated X P := by
  rcases isEmpty_or_nonempty ι with h_empty | h_ne
  · exact (isPosAssociated_replicate ι fun _ ↦ 0).congr fun i ↦ h_empty.elim i
  · obtain ⟨i₀⟩ := h_ne
    have h_eq : X = fun _ ↦ X i₀ := by ext i ω; rw [Subsingleton.elim i i₀]
    rw [h_eq]
    exact isPosAssociated_replicate ι (X i₀)

/-- Every deterministic family `fun i _ ↦ c i` on a probability space `(Ω, P)` is positively
associated. -/
theorem isPosAssociated_const {P : Measure Ω} [IsProbabilityMeasure P] (c : ι → ℝ) :
    IsPosAssociated (fun i (_ : Ω) ↦ c i) P := by
  have h_eq : (fun i (_ : Ω) ↦ c i) = fun i (_ : Ω) ↦ (0 : ℝ) + c i := by ext i ω; simp
  rw [h_eq]
  exact (isPosAssociated_replicate ι fun _ : Ω ↦ (0 : ℝ)).add_const c

/-- **Esary–Proschan–Walkup independence theorem**: every mutually independent family
`X : ι → Ω → ℝ` of `P` -almost everywhere measurable random variables on a probability space
`(Ω, P)` is positively associated under `P` . -/
theorem iIndepFun.isPosAssociated {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P) :
    IsPosAssociated X P := by
  classical
  let Xm : ι → Ω → ℝ := fun i ↦ (hX_meas i).mk (X i)
  have hXm_indep : iIndepFun Xm P := h_indep.congr fun i ↦ (hX_meas i).ae_eq_mk
  have hXm_meas : ∀ i, Measurable (Xm i) := fun i ↦ (hX_meas i).measurable_mk
  have h_finset : ∀ s : Finset ι, IsPosAssociated (fun u : ↥s ↦ Xm u) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact isPosAssociated_of_subsingleton fun u : ↥(∅ : Finset ι) ↦ Xm u
    | @insert a s ha ih =>
      have h_ind_pair :
          IndepFun (fun ω (u : ↥({a} : Finset ι)) ↦ Xm u ω) (fun ω (v : ↥s) ↦ Xm v ω) P :=
        hXm_indep.indepFun_finset ({a} : Finset ι) s
          (Finset.disjoint_singleton_left.mpr ha) hXm_meas
      have h_sum := h_ind_pair.isPosAssociated_sumElim (isPosAssociated_of_subsingleton _) ih
        (fun u ↦ (hXm_meas u).aemeasurable) (fun v ↦ (hXm_meas v).aemeasurable)
      let σ : ↥(insert a s) → ↥({a} : Finset ι) ⊕ ↥s := fun w ↦
        if hwa : (w : ι) = a then Sum.inl ⟨a, Finset.mem_singleton_self a⟩
        else Sum.inr ⟨w, (Finset.mem_insert.mp w.property).resolve_left hwa⟩
      have h_eq : (fun w : ↥(insert a s) ↦ Xm w) =
          fun w ↦ Sum.elim (fun u : ↥({a} : Finset ι) ↦ Xm u) (fun v : ↥s ↦ Xm v) (σ w) := by
        ext w ω; dsimp [σ]; split_ifs with hwa; exacts [by simp [hwa], rfl]
      rw [h_eq]
      exact h_sum.reindex σ
  have hXm_pos : IsPosAssociated Xm P := fun k τ f g hf hg hfm hgm hf2 hg2 ↦
    h_finset (Finset.univ.image τ) k
      (fun j ↦ ⟨τ j, Finset.mem_image_of_mem τ (Finset.mem_univ j)⟩) f g hf hg hfm hgm hf2 hg2
  exact hXm_pos.congr fun i ↦ (hX_meas i).ae_eq_mk.symm

/-- An independent pair of `P` -almost everywhere measurable random variables `X, Y : Ω → ℝ` on a
probability space `(Ω, P)` forms a positively associated family `![X, Y]` . -/
theorem IndepFun.isPosAssociated_pair {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (h_indep : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IsPosAssociated ![X, Y] P := by
  have h_sum := (h_indep.comp (measurable_pi_iff.mpr fun _ : Fin 1 ↦ measurable_id)
    (measurable_pi_iff.mpr fun _ : Fin 1 ↦ measurable_id)).isPosAssociated_sumElim
    (isPosAssociated_of_subsingleton fun _ : Fin 1 ↦ X)
    (isPosAssociated_of_subsingleton fun _ : Fin 1 ↦ Y) (fun _ ↦ hX) (fun _ ↦ hY)
  let σ : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0, Sum.inr 0]
  have h_eq : (![X, Y] : Fin 2 → Ω → ℝ) =
      fun j ↦ Sum.elim (fun _ : Fin 1 ↦ X) (fun _ : Fin 1 ↦ Y) (σ j) := by
    ext j ω; fin_cases j <;> rfl
  rw [h_eq]
  exact h_sum.reindex σ

/-- Coordinate projections on `ι → ℝ` are positively associated under any finite product
`Measure.pi μ` of Borel probability measures on `ℝ` . -/
theorem isPosAssociated_pi [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    IsPosAssociated (fun (i : ι) (x : ι → ℝ) ↦ x i) (Measure.pi μ) := by
  exact (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).isPosAssociated
    fun i ↦ (measurable_pi_apply i).aemeasurable

/-! ### Negative-covariance obstructions and Rademacher witnesses -/

/-- Strictly negative covariance `cov[X i, X j; P] < 0` between `L^2(P)` coordinates obstructs
positive association. -/
theorem not_isPosAssociated_of_covariance_lt_zero {P : Measure Ω}
    {X : ι → Ω → ℝ} {i j : ι}
    (hi : MemLp (X i) 2 P) (hj : MemLp (X j) 2 P) (h_neg : cov[X i, X j; P] < 0) :
    ¬ IsPosAssociated X P := by exact fun hX ↦ not_le_of_gt h_neg (hX.covariance_nonneg i j hi hj)

/-- Opposite coordinates `X j = -X i` with `X i ∈ L^2(P)` and `0 < variance (X i) P` obstruct
positive association. -/
theorem not_isPosAssociated_of_neg {P : Measure Ω}
    {X : ι → Ω → ℝ} {i j : ι}
    (hi : MemLp (X i) 2 P) (hVar : 0 < variance (X i) P) (h_neg : X j = -X i) :
    ¬ IsPosAssociated X P := by
  have hj : MemLp (X j) 2 P := h_neg ▸ hi.neg
  refine not_isPosAssociated_of_covariance_lt_zero hi hj ?_
  rw [h_neg, covariance_neg_right, covariance_self hi.aemeasurable]
  linarith

/-- For `Z ∈ L^2(P)` with `0 < variance Z P` , the antithetic pair `![Z, -Z]` fails positive
association. -/
theorem not_isPosAssociated_pair_neg {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hVar : 0 < variance Z P) : ¬ IsPosAssociated ![Z, -Z] P := by
  exact not_isPosAssociated_of_neg (i := (0 : Fin 2)) (j := (1 : Fin 2)) hZ hVar rfl

private lemma variance_two_mul_add_one_rademacherMeasure :
    variance (fun x : ℝ ↦ 2 * x + 1) TauCeti.Probability.rademacherMeasure = 4 := by
  rw [variance_add_const (by fun_prop) 1, variance_const_mul]
  change 2 ^ 2 * variance id TauCeti.Probability.rademacherMeasure = 4
  rw [TauCeti.Probability.variance_id_rademacherMeasure]
  norm_num

private lemma variance_cube_rademacherMeasure :
    variance (fun x : ℝ ↦ x ^ 3) TauCeti.Probability.rademacherMeasure = 1 := by
  have hmean : ∫ x : ℝ, x ^ 3 ∂TauCeti.Probability.rademacherMeasure = 0 := by
    rw [TauCeti.Probability.integral_pow_rademacherMeasure, ite_eq_right_iff]
    exact fun h ↦ absurd h (by decide)
  rw [variance_eq_integral (by fun_prop), hmean]
  simp only [sub_zero]
  rw [TauCeti.Probability.integral_rademacherMeasure]
  norm_num

/-- On `(ℝ × ℝ, rademacherMeasure.prod rademacherMeasure)` , the pair
`((x, y) ↦ 2 * x + 1, (x, y) ↦ y ^ 3)` is positively associated. -/
theorem isPosAssociated_pair_rademacherMeasure :
    IsPosAssociated
      ![fun p : ℝ × ℝ ↦ 2 * p.1 + 1, fun p : ℝ × ℝ ↦ p.2 ^ 3]
      (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
  have h_fst_snd : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact Measure.map_id
  have h1 : Measurable fun x : ℝ ↦ 2 * x + 1 := by fun_prop
  have h2 : Measurable fun x : ℝ ↦ x ^ 3 := by fun_prop
  exact (h_fst_snd.comp h1 h2).isPosAssociated_pair
    (h1.comp measurable_fst).aemeasurable (h2.comp measurable_snd).aemeasurable

/-- On `(ℝ, rademacherMeasure)` , the antithetic pair `(x ↦ 2 * x + 1, x ↦ -(2 * x + 1))` fails
positive association. -/
theorem not_isPosAssociated_pair_rademacherMeasure :
    ¬ IsPosAssociated
      ![fun x : ℝ ↦ 2 * x + 1, fun x : ℝ ↦ -(2 * x + 1)]
      TauCeti.Probability.rademacherMeasure := by
  have hmem : MemLp (fun x : ℝ ↦ 2 * x + 1) 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hvar : 0 < variance (fun x : ℝ ↦ 2 * x + 1) TauCeti.Probability.rademacherMeasure := by
    rw [variance_two_mul_add_one_rademacherMeasure]; norm_num
  exact not_isPosAssociated_pair_neg hmem hvar

/-- Non-vacuity witness for `ProbabilityTheory.IsPosAssociated` over any `[Nontrivial ι]` : there
exists a family `X : ι → ℝ × ℝ → ℝ` with distinct coordinates and strictly positive coordinate
variances under `rademacherMeasure.prod rademacherMeasure` that is positively associated. -/
theorem exists_isPosAssociated [Nontrivial ι] :
    ∃ X : ι → ℝ × ℝ → ℝ,
      (∃ i j : ι, X i ≠ X j) ∧
      (∀ i : ι, 0 < variance (X i)
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure)) ∧
      IsPosAssociated X
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let P := TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure
  let pair : Fin 2 → ℝ × ℝ → ℝ := ![fun p ↦ 2 * p.1 + 1, fun p ↦ p.2 ^ 3]
  let σ : ι → Fin 2 := fun i ↦ if i = i₀ then 0 else 1
  refine ⟨fun i ↦ pair (σ i), ⟨i₀, i₁, ?_⟩, fun i ↦ ?_,
    isPosAssociated_pair_rademacherMeasure.reindex σ⟩
  · intro heq
    have hval := congrFun heq (0, 0)
    simp [pair, σ, hne.symm] at hval
  · have h_fst : P.map Prod.fst = TauCeti.Probability.rademacherMeasure := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h_snd : P.map Prod.snd = TauCeti.Probability.rademacherMeasure := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    dsimp [σ]; split_ifs
    · change 0 < variance ((fun x : ℝ ↦ 2 * x + 1) ∘ Prod.fst) P
      rw [← variance_map (by fun_prop) measurable_fst.aemeasurable, h_fst,
        variance_two_mul_add_one_rademacherMeasure]
      norm_num
    · change 0 < variance ((fun x : ℝ ↦ x ^ 3) ∘ Prod.snd) P
      rw [← variance_map (by fun_prop) measurable_snd.aemeasurable, h_snd,
        variance_cube_rademacherMeasure]
      norm_num

/-- Non-tautology witness for `ProbabilityTheory.IsPosAssociated` over any `[Nontrivial ι]` :
there exists a family `X : ι → ℝ → ℝ` whose coordinates all have strictly positive variance under
`TauCeti.Probability.rademacherMeasure` and which fails positive association. -/
theorem exists_not_isPosAssociated [Nontrivial ι] :
    ∃ X : ι → ℝ → ℝ,
      (∀ i : ι, 0 < variance (X i) TauCeti.Probability.rademacherMeasure) ∧
      ¬ IsPosAssociated X TauCeti.Probability.rademacherMeasure := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let pair : Fin 2 → ℝ → ℝ := ![fun x ↦ 2 * x + 1, fun x ↦ -(2 * x + 1)]
  let σ : ι → Fin 2 := fun i ↦ if i = i₀ then 0 else 1
  refine ⟨fun i ↦ pair (σ i), fun i ↦ ?_, fun hX ↦ not_isPosAssociated_pair_rademacherMeasure ?_⟩
  · dsimp [σ]
    split_ifs
    · dsimp [pair]; rw [variance_two_mul_add_one_rademacherMeasure]; norm_num
    · have hv : variance (pair 1) TauCeti.Probability.rademacherMeasure =
          variance (fun x : ℝ ↦ 2 * x + 1) TauCeti.Probability.rademacherMeasure := variance_neg
      rw [hv, variance_two_mul_add_one_rademacherMeasure]; norm_num
  · let τ : Fin 2 → ι := ![i₀, i₁]
    have h_eq : (fun j : Fin 2 ↦ pair (σ (τ j))) = pair := by
      ext j x; fin_cases j <;> simp [pair, σ, τ, hne.symm]
    simpa only [h_eq] using hX.reindex τ

end ProductCovarianceAndIndependence

end ProbabilityTheory
